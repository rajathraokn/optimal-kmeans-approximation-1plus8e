import ChordObjective
import PhysicalPrepared

/-! Instantiation of squared-affine rounding for the near and far terms
of Stage B. Variable openings are stored relative to their original floor.
Fixed openings may be included in singleton, zero-width blocks. -/
namespace KMeansStageB

open KMeansLinkedGrid KMeansBundleClosing KMeansChordObjective KMeansPhysicalGrid
open scoped BigOperators

variable {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]

inductive Plan (ι κ : Type*) where
  | near (backup variablePieces : Finset ι) (fixedOffer : ι → ℚ) (L ν : ℚ)
  | far (groups : Finset κ) (owner : ι → κ) (own : κ) (need ceiling : κ → ℚ)

def cap (g : ℚ) (q x : Point ι) (i : ι) := g*((⌊q i⌋₊ : ℕ)+x i)
def baseOffer (g : ℚ) (q : Point ι) (T : Finset ι) (v : Point ι) (i : ι) :=
  if i ∈ T then g*(⌊q i⌋₊ : ℕ) else v i

def charge (g : ℚ) (q x : Point ι) : Plan ι κ → ClientCharge ι κ
  | .near H T v L ν => .near H (fun i => baseOffer g q T v i+(if i ∈ T then g*x i else 0)) L ν
  | .far G owner own need ceil => .far G owner own need ceil

def weightsValid : Plan ι κ → Prop
  | .near _ _ _ L ν => 0 ≤ L ∧ 0 < ν
  | .far _ _ _ _ _ => True

structure Model (ι : Type*) where
  base : Quadratic ι
  terms : List (Term ι)

def affine (F : Finset ι) (c : ℚ) (a : Point ι) : Quadratic ι :=
  ⟨c,(F.sort (· ≤ ·)).map (fun i => (i,a i)),[]⟩

private theorem sort_sum (F : Finset ι) (v : ι → ℚ) :
    ((F.sort (· ≤ ·)).map v).sum = ∑ i ∈ F, v i :=
  ((F.sort_perm_toList _).map v).sum_eq.trans (Finset.sum_map_toList _ _)

theorem eval_affine (F : Finset ι) (c : ℚ) (a x : Point ι) :
    (affine F c a).eval x = c+∑ i ∈ F, a i*x i := by
  simp [Quadratic.eval,affine,Function.comp_def,sort_sum]

def model (F : Finset ι) (g : ℚ) (q price : Point ι) : Plan ι κ → Model ι
  | .near _ T v L ν =>
    let A := F.filter (· ∈ T)
    let w := baseOffer g q T v
    ⟨affine A ((∑ i ∈ F, price i*w i)+L*ν) (fun i => price i*g),
      [⟨L/(4*ν),1-∑ i ∈ F, w i, fun _ => -g, A.sort (· ≤ ·)⟩]⟩
  | .far G owner own need ceil =>
    let A := if own ∈ G then F.filter (fun i => owner i=own) else ∅
    let B := ∑ k ∈ G, if k=own then 0 else ceil k*need k
    ⟨affine A ((∑ i ∈ A, price i*(g*(⌊q i⌋₊ : ℕ)))+B) (fun i => price i*g),[]⟩

private theorem active_sum (F T : Finset ι) (w : Point ι) :
    (∑ i ∈ F, if i ∈ T then w i else 0) = ∑ i ∈ F.filter (· ∈ T),w i := by
  rw [Finset.sum_filter]

theorem model_value (F : Finset ι) (g : ℚ) (q price x : Point ι) (p : Plan ι κ) :
    actual (model F g q price p).base (model F g q price p).terms x =
      (charge g q x p).value F (cap g q x) price := by
  cases p with
  | near H T v L ν =>
    let A := F.filter (· ∈ T)
    let b := baseOffer g q T v
    have bill : (∑ i ∈ F, price i*(b i+(if i ∈ T then g*x i else 0))) =
        (∑ i ∈ F, price i*b i)+∑ i ∈ A,(price i*g)*x i := by
      simp only [mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,active_sum,mul_assoc,A]
    have mass : (∑ i ∈ F, (b i+(if i ∈ T then g*x i else 0))) =
        (∑ i ∈ F, b i)+∑ i ∈ A,g*x i := by rw [Finset.sum_add_distrib,active_sum]
    simp only [model,actual,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,eval_affine,
      affineValue,sort_sum,charge,ClientCharge.value]
    change _ = (∑ i ∈ F, price i*(b i+(if i ∈ T then g*x i else 0))) +
      L*((1-∑ i ∈ F,(b i+(if i ∈ T then g*x i else 0)))^2/(4*ν)+ν)
    rw [bill,mass]
    simp only [neg_mul,Finset.sum_neg_distrib]
    dsimp only [A,b]
    ring
  | far G owner own need ceil =>
    let ownBill := fun k => ∑ i ∈ F.filter (fun i => owner i=k),price i*cap g q x i
    let B := ∑ k ∈ G, if k=own then 0 else ceil k*need k
    let A := if own ∈ G then F.filter (fun i => owner i=own) else ∅
    have sum : (∑ k ∈ G, if k=own then ownBill k else ceil k*need k) =
        (∑ i ∈ A,price i*cap g q x i)+B := by
      calc
        _ = ∑ k ∈ G, ((if k=own then ownBill k else 0)+(if k=own then 0 else ceil k*need k)) := by
          apply Finset.sum_congr rfl
          intro k _
          split <;> simp
        _ = _ := by
          rw [Finset.sum_add_distrib]
          by_cases h : own ∈ G <;> simp [h,A,B,ownBill]
    simp only [model,actual,List.map_nil,List.sum_nil,add_zero,eval_affine,charge,ClientCharge.value]
    change (∑ i ∈ A,price i*(g*(⌊q i⌋₊ : ℕ)))+B+(∑ i ∈ A,price i*g*x i) =
      (∑ k ∈ G, if k=own then ownBill k else ceil k*need k)
    rw [sum]
    simp only [cap,mul_add,Finset.sum_add_distrib,mul_assoc]
    ring

def join (m n : Model ι) : Model ι := ⟨plus m.base n.base,m.terms++n.terms⟩
def combine (m : J → Model ι) : List J → Model ι
  | [] => ⟨⟨0,[],[]⟩,[]⟩
  | j :: l => join (m j) (combine m l)

omit [LinearOrder ι] [LinearOrder J] in
theorem combine_value (m : J → Model ι) (l : List J) (x : Point ι) :
    actual (combine m l).base (combine m l).terms x =
      (l.map (fun j => actual (m j).base (m j).terms x)).sum := by
  induction l with
  | nil => simp [combine,actual,Quadratic.eval]
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons,combine,join,actual,List.map_append,List.sum_append,eval_plus] at ⊢
    unfold actual at ih
    linarith only [ih]

def combined (C : Finset J) (F : Finset ι) (g : ℚ) (q : Point ι)
    (price : J → Point ι) (p : J → Plan ι κ) :=
  combine (fun j => model F g q (price j) (p j)) (C.sort (· ≤ ·))

theorem combined_value (C : Finset J) (F : Finset ι) (g : ℚ) (q x : Point ι)
    (price : J → Point ι) (p : J → Plan ι κ) :
    actual (combined C F g q price p).base (combined C F g q price p).terms x =
      ∑ j ∈ C, (charge g q x (p j)).value F (cap g q x) (price j) := by
  simp only [combined,combine_value,model_value,sort_sum]

def Model.ok (F S : Finset ι) (m : Model ι) : Prop :=
  m.base.admissible S ∧ ∀ t ∈ m.terms, 0 ≤ t.weight ∧ t.indices.Nodup ∧
    (∀ i ∈ t.indices, i ∈ F) ∧ ∀ i ∈ t.indices, ∀ j ∈ t.indices, 0 ≤ t.coeff i*t.coeff j

theorem model_ok (F S : Finset ι) (g : ℚ) (q price : Point ι) (p : Plan ι κ)
    (w : weightsValid p) : (model F g q price p).ok F S := by
  cases p with
  | near H T v L ν =>
    obtain ⟨hl,hn⟩ := w
    constructor
    · simp [model,affine,Quadratic.admissible]
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      refine ⟨div_nonneg hl (by positivity),Finset.sort_nodup _ _,?_,?_⟩
      · intro i hi
        exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp hi)).1
      · intro i _ j _
        change 0 ≤ -g * -g
        nlinarith only [sq_nonneg g]
  | far G owner own need ceil => simp [Model.ok,model,affine,Quadratic.admissible]

theorem combined_ok (C : Finset J) (F S : Finset ι) (g : ℚ) (q : Point ι)
    (price : J → Point ι) (p : J → Plan ι κ) (w : ∀ j ∈ C, weightsValid (p j)) :
    (combined C F g q price p).ok F S := by
  let f := fun j => model F g q (price j) (p j)
  have joined (l : List J) (good : ∀ j ∈ l, (f j).ok F S) : (combine f l).ok F S := by
    induction l with
    | nil => simp [Model.ok,combine,Quadratic.admissible]
    | cons j l ih =>
      have ⟨base,terms⟩ := good j (by simp)
      have ⟨base',terms'⟩ := ih (fun i hi => good i (by simp [hi]))
      exact ⟨admissible_plus _ _ S base base',fun t ht => (List.mem_append.mp ht).elim (terms t) (terms' t)⟩
  exact joined _ fun j hj => model_ok F S g q (price j) (p j) (w j ((Finset.mem_sort _).mp hj))

def stageModel (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι)
    (price : J → Point ι) (p : J → Plan ι κ) :=
  combined C F (1/(d : ℚ)) q price p

def stagePolynomial (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι)
    (price : J → Point ι) (p : J → Plan ι κ) :=
  let m := stageModel C F d q price p
  aggregate (intervalWidth q) m.base m.terms

def outputResidual (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι)
    (price : J → Point ι) (p : J → Plan ι κ) (blocks : List (Finset ι)) :=
  closeAll (stagePolynomial C F d q price p) (intervalWidth q) blocks (remainder q)

def outputCounts (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι)
    (price : J → Point ι) (p : J → Plan ι κ) (blocks : List (Finset ι)) :=
  roundedCounts (stagePolynomial C F d q price p) blocks q

def startingBound (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι)
    (price : J → Point ι) (p : J → Plan ι κ) :=
  let m := stageModel C F d q price p
  actual m.base m.terms (remainder q)+variance (intervalWidth q) m.terms (remainder q)

/-- From the rational Stage A to B handoff, run Stage B and return the
opening counts and each client's physical Δ-element witness. The objective
bound is on the *starting* point. No upper bound on the final objective
or on the final physical assignment is assumed. The supply conditions are
uniform over feasible rounded counts and can be verified from the bundles. -/
theorem stage_b_output (C : Finset J) (F : Finset ι) (d : ℕ) (hd : 0<d) (q : Point ι)
    (price : J → Point ι) (p : J → Plan ι κ) (blocks : List (Finset ι))
    (disj : blocks.Pairwise Disjoint) (inside : ∀ S ∈ blocks, S ⊆ F)
    (covers : ∀ i ∈ F, ∃ S ∈ blocks, i ∈ S)
    (range : ∀ i ∈ F, 0 ≤ q i ∧ q i ≤ d)
    (mass : ∀ S ∈ blocks, ∃ n : ℕ, (∑ i ∈ S,q i)=(n:ℚ))
    (w : ∀ j ∈ C, weightsValid (p j)) (hp : ∀ j ∈ C, ∀ i ∈ F, 0 ≤ price j i)
    (supplies : ∀ (x : Point ι) (n : ι → ℕ),
      (∀ i ∈ F, (n i : ℚ)=(⌊q i⌋₊ : ℕ)+x i ∧ (n i=⌊q i⌋₊ ∨ n i=⌈q i⌉₊)) →
      (∀ S ∈ blocks, (∑ i ∈ S, (n i : ℚ))=∑ i ∈ S,q i) →
      ∀ j ∈ C, (charge (1/(d:ℚ)) q x (p j)).valid F (fun i => (1/(d:ℚ))*(n i : ℚ)) (price j)) :
    let n := outputCounts C F d q price p blocks
    (∀ i ∈ F, n i ≤ d) ∧
    (∀ S ∈ blocks, (∑ i ∈ S, (n i : ℚ))=∑ i ∈ S,q i) ∧
    (∀ j ∈ C, (selected F n (price j) d).card=d ∧
      ∀ z ∈ selected F n (price j) d, z.1 ∈ F ∧ z.2<n z.1) ∧
    (∑ j ∈ C, (1/(d:ℚ))*(∑ z ∈ selected F n (price j) d, price j z.1)) ≤ startingBound C F d q price p := by
  let g : ℚ := 1/(d:ℚ)
  let m := stageModel C F d q price p
  let y := outputResidual C F d q price p blocks
  let n := outputCounts C F d q price p blocks
  have good (S : Finset ι) : m.ok F S := combined_ok C F S g q price p w
  have term_in (t : Term ι) (ht : t ∈ m.terms) := ((good ∅).2 t ht).2.2.1
  obtain ⟨out,cost⟩ := round_actual blocks q m.base m.terms disj
    (fun S hs i hi => (range i (inside S hs hi)).1) mass (fun S _ => (good S).1)
    (fun S _ t ht => ⟨((good S).2 t ht).1,((good S).2 t ht).2.1,
      fun i hi j hj _ _ => ((good S).2 t ht).2.2.2 i hi j hj⟩)
    (fun t ht i hi => covers i (term_in t ht i hi))
  have spec (i : ι) (hi : i ∈ F) : (n i : ℚ)=(⌊q i⌋₊ : ℕ)+y i ∧
      (n i=⌊q i⌋₊ ∨ n i=⌈q i⌉₊) := by
    obtain ⟨S,hs,hh⟩ := covers i hi
    exact (out S hs).1 i hh
  have same (S : Finset ι) (hs : S ∈ blocks) : (∑ i ∈ S,(n i : ℚ)) = ∑ i ∈ S,q i := (out S hs).2
  obtain ⟨witness,physical⟩ := physical_output C F d hd n price (fun j => charge g q y (p j)) hp
    (supplies y n spec same)
  refine ⟨?_,same,witness,physical.trans ?_⟩
  · intro i hi
    change n i ≤ d
    have ceilBound := Nat.ceil_le.mpr (range i hi).2
    rcases (spec i hi).2 with low|high
    · rw [low]
      exact (Nat.floor_le_ceil _).trans ceilBound
    · exact high.le.trans ceilBound
  · have eq (j : J) : (charge g q y (p j)).value F (fun i => g*(n i : ℚ)) (price j) =
        (charge g q y (p j)).value F (cap g q y) (price j) := by
      cases h : charge g q y (p j) with
      | near => rfl
      | far G owner own need ceil =>
        apply Finset.sum_congr rfl
        intro k _
        split <;> try rfl
        apply Finset.sum_congr rfl
        intro i hi
        change price j i*(g*(n i : ℚ)) = price j i*cap g q y i
        rw [show (n i : ℚ) = (⌊q i⌋₊ : ℕ)+y i from (spec i (Finset.mem_filter.mp hi).1).1]
        rfl
    change (∑ j ∈ C,(charge g q y (p j)).value F (fun i => g*(n i : ℚ)) (price j)) ≤ _
    rw [Finset.sum_congr rfl (fun j _ => eq j),← combined_value]
    exact cost

#print axioms stage_b_output
end KMeansStageB
