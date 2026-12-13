import RandomizedExact
import SearchSize
namespace KMeansHistory
open KMeansBudget
open scoped BigOperators

/-- All restrictions whose outputs the exact-k reduction can inspect.
Duplicates can either be sampled afresh or served from a cache. -/
def queryList [LinearOrder X] (d : X → X → ℚ) (F : Finset X) (t : ℕ) :=
  (guesses (F.sort (· ≤ ·) ×ˢ F.sort (· ≤ ·)) t).map (qRestricted d F)

theorem queryList_bound [LinearOrder X] (d : X → X → ℚ) (F : Finset X) (t : ℕ) :
    (queryList d F t).length ≤ (1+F.card^2)^t := by
  simpa only [queryList,List.length_map,List.length_product,Finset.length_sort,pow_two] using
    guesses_count (F.sort (· ≤ ·) ×ˢ F.sort (· ≤ ·)) t

theorem qExact_on_queries [LinearOrder X] (d : X → X → ℚ) (C F : Finset X)
    (u v : Finset X → Finset X) (k t c : ℕ) (same : ∀ G ∈ queryList d F t, u G = v G) :
    qExact d C F u k t c = qExact d C F v k t c := by
  have raw : qRaw d C F u t c = qRaw d C F v t c := by
    unfold qRaw
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro w hw
    rw [same _ (List.mem_map_of_mem hw)]
  simp only [qExact,raw]

/-- Collect the requested answers with an actual monadic sampler. After
a timeout the caller can retry. Lookup in the resulting table uses the
first answer for duplicate restrictions. -/
def collectAnswers {M : Type u → Type v} [Monad M] {G A : Type u} (draw : G → M (Option A)) :
    List G → M (Option (List (G × A)))
  | [] => pure (some [])
  | g::gs => do
    let a ← draw g
    match a with
    | none => pure none
    | some x =>
      let tail ← collectAnswers draw gs
      pure (tail.map (fun xs => (g,x)::xs))

def collectLaw (draw : G → Law (Option A)) (gs : List G) :=
  @collectAnswers Law lawMonad G A draw gs


theorem collectLaw_cons (draw : G → Law (Option A)) (g : G) (gs : List G) :
    collectLaw draw (g::gs) = bind (draw g) (fun u => match u with
      | none => start none
      | some x => bind (collectLaw draw gs) (fun xs => start (xs.map (fun l => (g,x)::l)))) := rfl

private theorem exp_start_dec (a : A) (f : A → ℝ) : expect (start a) f = f a := exp_start _ _

/-- A union bound for actual sequential calls, with explicit timeout as a
possible output. Each successful answer is independent of later retries. -/
theorem collect_timeout (draw : G → Law (Option A)) (gs : List G) (δ : ℝ)
    (fails : ∀ g ∈ gs, eventMass (draw g) Option.isNone ≤ δ) :
    eventMass (collectLaw draw gs) Option.isNone ≤ gs.length*δ := by
  induction gs with
  | nil =>
    change eventMass (start (some [])) Option.isNone ≤ _
    simp [eventMass,exp_start]
  | cons g gs ih =>
    let tail := collectLaw draw gs
    let t := eventMass tail Option.isNone
    have nonneg : 0 ≤ t := (eventMass_bounds tail Option.isNone).1
    have smaller := ih (fun z hz => fails z (List.mem_cons_of_mem _ hz))
    change t ≤ _ at smaller
    have head := fails g (List.mem_cons_self ..)
    rw [collectLaw_cons,eventMass,tower]
    have h : expect (draw g) (fun u => expect (match u with
          | none => start none
          | some x => bind tail (fun xs => start (xs.map (fun l => (g,x)::l))))
        (fun o => if o.isNone then 1 else 0)) ≤
        expect (draw g) (fun u => (if u.isNone then 1 else 0)+t) := by
      apply exp_mono
      intro entry _
      cases v : entry.2 with
      | none => simpa [exp_start] using nonneg
      | some x =>
        simp only [tower,exp_start,Option.isNone_some,Bool.false_eq_true,ite_false,zero_add]
        change expect tail _ ≤ expect tail _
        apply exp_mono
        intro e _
        cases e.2 <;> simp
    apply h.trans
    rw [exp_add,exp_const]
    change eventMass (draw g) Option.isNone+t ≤ _
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

private theorem reached_bind {l : Law σ} {f : σ → Law τ} {v : ℚ × τ}
    (hit : v ∈ (bind l f).atoms) :
    ∃ a ∈ l.atoms, ∃ w, (w,v.2) ∈ (f a.2).atoms := by
  obtain ⟨a,ha,found⟩ := List.mem_flatMap.mp hit
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp found
  exact ⟨a,ha,z.1,(congrArg Prod.snd eq) ▸ hz⟩

def tableAnswer [DecidableEq G] (g : G) : List (G × A) → Option A
  | [] => none
  | (key,x)::rest => if key=g then some x else tableAnswer g rest

/-- Every queried key in a successful returned table has a certified
answer, even when the query list contains repeated restrictions. -/
theorem collect_valid [DecidableEq G] (draw : G → Law (Option A)) (rel : G → A → Prop)
    (valid : ∀ g w x, (w,some x) ∈ (draw g).atoms → rel g x) (gs : List G)
    (answers : List (G × A)) (found : ∃ w, (w,some answers) ∈ (collectLaw draw gs).atoms) :
    ∀ g ∈ gs, ∃ x, tableAnswer g answers = some x ∧ rel g x := by
  induction gs generalizing answers with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨w,hit⟩ := found
    rw [collectLaw_cons] at hit
    obtain ⟨v,hv,m,hm⟩ := reached_bind hit
    cases h : v.2 with
    | none => simp [h,start] at hm
    | some x =>
      have good := valid g v.1 x (by simpa only [←h] using hv)
      simp only [h] at hm
      obtain ⟨tail,ht,_,hs⟩ := reached_bind hm
      simp only [start,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
      cases ht' : tail.2 with
      | none => simp [ht'] at hs
      | some xs =>
        have iden : (g,x)::xs = answers := by simpa [ht'] using hs.2.symm
        subst answers
        have rest := ih xs ⟨tail.1,by simpa only [←ht'] using ht⟩
        intro z hz
        by_cases eq : g=z
        · subst z; exact ⟨x,by simp [tableAnswer],good⟩
        · obtain ⟨y,lookup,ok⟩ := rest z (List.mem_cons.mp hz |>.resolve_left (Ne.symm eq))
          exact ⟨y,by simp [tableAnswer,eq,lookup],ok⟩

end KMeansHistory
