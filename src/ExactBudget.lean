import BudgetSearch
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Composition of sparse restriction, sparse search, cost minimization and
exact padding. The pseudo-solution routine is the only algorithmic input.
Lengths count candidates and calls, not rational bit operations. -/
namespace KMeansBudget
open scoped BigOperators Classical
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

def pad (F S : Finset X) (k : ℕ) :=
  S ∪ ((F \ S).toList.take (k-S.card)).toFinset

omit [PseudoMetricSpace X] in
theorem pad_spec (F S : Finset X) (k : ℕ) (sub : S ⊆ F) (lo : S.card ≤ k) (hi : k ≤ F.card) :
    S ⊆ pad F S k ∧ pad F S k ⊆ F ∧ (pad F S k).card=k := by
  let P := ((F \ S).toList.take (k-S.card)).toFinset
  have pm {x : X} (h : x ∈ P) : x ∈ F \ S :=
    Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp h))
  have dis : Disjoint S P := Finset.disjoint_left.mpr fun _ hs hp => (Finset.mem_sdiff.mp (pm hp)).2 hs
  have pc : P.card=k-S.card := by
    rw [show P.card = _ from List.toFinset_card_of_nodup
      (List.Nodup.sublist (List.take_sublist _ _) (Finset.nodup_toList _)), List.length_take,
      Finset.length_toList,Finset.card_sdiff_of_subset sub,min_eq_left (by omega)]
  exact ⟨Finset.subset_union_left,Finset.union_subset sub (fun _ hp => (Finset.mem_sdiff.mp (pm hp)).1),
    (Finset.card_union_of_disjoint dis).trans (by omega)⟩

private def restrictionCandidates (C F : Finset X) (run : Finset X → Finset X)
    (t c : ℕ) (w : List (X × X)) :=
  let G := restricted F w
  if G.Nonempty then candidates C G (run G) t c else []

def rawList (C F : Finset X) (run : Finset X → Finset X) (t c : ℕ) :=
  (guesses (F.toList ×ˢ F.toList) t).flatMap (restrictionCandidates C F run t c)

private theorem flat_bound {xs : List Y} (f : Y → List Z) (N : ℕ) (h : ∀ x ∈ xs, (f x).length ≤ N) :
    (xs.flatMap f).length ≤ xs.length*N := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    have ha := h a (by simp)
    have hh := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    omega

/-- An explicit bound on the number of raw candidates across all
restrictions. Each nonempty restriction needs only one pseudo-solution call. -/
theorem raw_count (C F : Finset X) (run : Finset X → Finset X) (t c : ℕ)
    (valid : ∀ G ⊆ F, G.Nonempty → run G ⊆ G) :
    (guesses (F.toList ×ˢ F.toList) t).length ≤ (1+F.card^2)^t ∧
    (rawList C F run t c).length ≤ (1+F.card^2)^t*((c+1)*(1+((1+F.card)^t)^2)) := by
  have calls : (guesses (F.toList ×ˢ F.toList) t).length ≤ (1+F.card^2)^t := by
    simpa only [List.length_product, Finset.length_toList,pow_two] using guesses_count (F.toList ×ˢ F.toList) t
  refine ⟨calls,(flat_bound _ _ ?_).trans (Nat.mul_le_mul_right _ calls)⟩
  intro w _
  let G := restricted F w
  have sub : G ⊆ F := Finset.filter_subset _ _
  by_cases hn : G.Nonempty
  · have step := candidate_count C G (run G) t c (valid G sub hn)
    have comp : G.card ≤ F.card := Finset.card_le_card sub
    change (if G.Nonempty then candidates C G (run G) t c else []).length ≤ _
    rw [if_pos hn]
    exact step.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.add_le_add_left comp 1) t) 2) 1))
  · change (if G.Nonempty then candidates C G (run G) t c else []).length ≤ _
    simp [hn]

/-- Search depth t is a fixed integer depending only on the accuracy,
pseudo-approximation factor and additive center excess. -/
def searchParameter (α η : ℝ) (c : ℕ) : ℕ := 1+⌈5184*c*(1+α+η)/η⌉₊

theorem good_restriction_with (E : Choices X) (L : Choices.Valid E) (C F O : Finset X) (hO : O.Nonempty) (sub : O ⊆ F)
    (run : Finset X → Finset X) (α η : ℝ) (hα : 25/9 ≤ α) (hη : 0 < η) (c : ℕ)
    (oracle : ∀ G ⊆ F, O ⊆ G → ∃ hT : (run G).Nonempty,
      run G ⊆ G ∧ (run G).card ≤ O.card+c ∧ squaredCost C (run G) hT ≤ α*squaredCost C O hO) (t : ℕ) (ht : 0 < t)
    (size : 5184*(c:ℝ)*(1+α+η) ≤ η*t) :
    ∃ w ∈ guesses (F.toList ×ˢ F.toList) t, (restricted F w).Nonempty ∧
      ∃ S ∈ Using.candidates E C (restricted F w) (run (restricted F w)) t c,
        S ⊆ F ∧ S.card ≤ O.card ∧ ∃ hs : S.Nonempty, squaredCost C S hs ≤ (α+η)*squaredCost C O hO := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  obtain ⟨_,w,hw,keep,spar⟩ := enumerated_sparse_instance C F O hO sub t ht
  let G := restricted F w
  have gF : G ⊆ F := Finset.filter_subset _ _
  obtain ⟨hT,hsub,nT,costT⟩ := oracle G gF keep
  let opt := squaredCost C O hO
  let M := (α+η)*opt
  let B := 5184*(opt/t+M/t)
  have nonneg : 0 ≤ opt := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have Bpos : 0 ≤ B := by
    have hh : 0 ≤ α+η := by linarith
    exact mul_nonneg (by norm_num) (add_nonneg (div_nonneg nonneg ht'.le)
      (div_nonneg (mul_nonneg hh nonneg) ht'.le))
  have budget : (c:ℝ)*B ≤ η*opt := by
    have eq : (c:ℝ)*B = (5184*(c:ℝ)*(1+α+η)*opt)/t := by dsimp [B,M]; ring
    rw [eq,div_le_iff₀ ht']
    nlinarith only [mul_le_mul_of_nonneg_right size nonneg]
  have deficit : (run G).card-O.card ≤ c := by omega
  have slack : squaredCost C (run G) hT+(((run G).card-O.card:ℕ):ℝ)*B ≤ M := by
    change squaredCost C (run G) hT ≤ α*opt at costT
    have d : ((((run G).card-O.card):ℕ):ℝ) ≤ c := by exact_mod_cast deficit
    dsimp only [M]
    linarith only [costT,budget,mul_le_mul_of_nonneg_right d Bpos,add_mul α η opt]
  have rbound : 25/9*opt ≤ M := mul_le_mul_of_nonneg_right (by linarith) nonneg
  obtain ⟨S,hm,hSF,card,hs,cost⟩ := Using.sparse_search E L C G O (run G) hO keep t c ht (opt/t) B M Bpos
    spar le_rfl rbound hT hsub nT slack
  exact ⟨w,hw,hO.mono keep,S,hm,Finset.Subset.trans hSF gF,card,hs,cost⟩

private theorem good_raw (C F O : Finset X) (hO : O.Nonempty) (sub : O ⊆ F)
    (run : Finset X → Finset X) (α η : ℝ) (hα : 25/9 ≤ α) (hη : 0 < η) (c : ℕ)
    (oracle : ∀ G ⊆ F, O ⊆ G → ∃ hT : (run G).Nonempty,
      run G ⊆ G ∧ (run G).card ≤ O.card+c ∧ squaredCost C (run G) hT ≤ α*squaredCost C O hO) :
    ∃ S ∈ rawList C F run (searchParameter α η c) c, S ⊆ F ∧ S.card ≤ O.card ∧
      ∃ hs : S.Nonempty, squaredCost C S hs ≤ (α+η)*squaredCost C O hO := by
  let t := searchParameter α η c
  have ht : 0<t := by dsimp [t,searchParameter]; omega
  have size : 5184*(c:ℝ)*(1+α+η) ≤ η*t := by
    have low := Nat.le_ceil (5184*(c:ℝ)*(1+α+η)/η)
    have h : 5184*(c:ℝ)*(1+α+η)/η ≤ (t:ℝ) := low.trans (by dsimp [t,searchParameter]; push_cast; linarith)
    linarith only [(div_le_iff₀ hη).mp h,mul_comm (t:ℝ) η]
  obtain ⟨w,hw,nh,S,hm,sF,card,hs,cost⟩ := good_restriction_with classicalChoices classicalChoices_valid
    C F O hO sub run α η hα hη c oracle t ht size
  exact ⟨S,List.mem_flatMap.mpr ⟨w,hw,by
    change S ∈ (if (restricted F w).Nonempty then candidates C (restricted F w) (run (restricted F w)) t c else [])
    rwa [if_pos nh]⟩,sF,card,hs,cost⟩

private def validList (C F : Finset X) (run : Finset X → Finset X) (k t c : ℕ) :=
  (rawList C F run t c).filter (fun S => decide (S.Nonempty ∧ S ⊆ F ∧ S.card ≤ k))

private def leastScan (C : Finset X) (a : Finset X) : List (Finset X) → Finset X
  | [] => a
  | b::bs => leastScan C (if score C b < score C a then b else a) bs

private theorem scan_spec (C a : Finset X) (xs : List (Finset X)) :
    leastScan C a xs ∈ a::xs ∧ ∀ S ∈ a::xs, score C (leastScan C a xs) ≤ score C S := by
  induction xs generalizing a with
  | nil => simp [leastScan]
  | cons b bs ih =>
    let m := if score C b < score C a then b else a
    have hm : (m=a ∨ m=b) ∧ score C m ≤ score C a ∧ score C m ≤ score C b := by
      by_cases h : score C b < score C a
      · simp [m,h,h.le]
      · simp [m,h,le_of_not_gt h]
    obtain ⟨isin,low⟩ := ih m
    change leastScan C m bs ∈ a::b::bs ∧ _
    constructor
    · rcases List.mem_cons.mp isin with eq | tail
      · rw [eq]; rcases hm.1 with h | h <;> simp [h]
      · simp [tail]
    · intro S h
      change score C (leastScan C m bs) ≤ score C S
      rcases List.mem_cons.mp h with eq | h
      · rw [eq]; exact (low _ (List.mem_cons_self ..)).trans hm.2.1
      · rcases List.mem_cons.mp h with eq | h
        · rw [eq]; exact (low _ (List.mem_cons_self ..)).trans hm.2.2
        · exact low _ (List.mem_cons_of_mem _ h)

def exactOutput (C F : Finset X) (run : Finset X → Finset X) (k t c : ℕ) : Finset X :=
  match validList C F run k t c with
  | [] => ∅
  | a::xs => pad F (leastScan C a xs) k

/-- Exact-budget conversion for the ratio in the manuscript. The same
output works for every nonempty reference set O of exactly k centers.
The hypothesis is the additive-budget inequality (33) on restrictions. -/
theorem exact_budget_from_pseudo (C F : Finset X) (k c : ℕ) (ε : ℝ) (hε : 0 < ε)
    (run : Finset X → Finset X)
    (oracle : ∀ G ⊆ F, ∀ O ⊆ G, ∀ hO : O.Nonempty, O.card=k →
      ∃ hT : (run G).Nonempty, run G ⊆ G ∧ (run G).card ≤ k+c ∧
      squaredCost C (run G) hT ≤ (1+8/Real.exp 1+ε/2)*squaredCost C O hO)
    (O : Finset X) (sub : O ⊆ F) (hO : O.Nonempty) (kO : O.card=k) :
    let S := exactOutput C F run k (searchParameter (1+8/Real.exp 1+ε/2) (ε/2) c) c
    S ⊆ F ∧ S.card=k ∧ ∃ hs : S.Nonempty,
      squaredCost C S hs ≤ (1+8/Real.exp 1+ε)*squaredCost C O hO := by
  let α := 1+8/Real.exp 1+ε/2
  let t := searchParameter α (ε/2) c
  have ha : 25/9 ≤ α := by
    have low : (2:ℝ) ≤ 8/Real.exp 1 := (le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_lt_d9])
    dsimp only [α]; linarith
  obtain ⟨W,hw,wF,wk,hn,wcost⟩ := good_raw C F O hO sub run α (ε/2) ha (by linarith) c
    (fun G gF oG => by simpa [kO,α] using oracle G gF O oG hO kO)
  have wmem : W ∈ validList C F run k t c :=
    List.mem_filter.mpr ⟨hw, by simp [hn,wF,show W.card ≤ k from kO ▸ wk]⟩
  change let S := exactOutput C F run k t c; _
  unfold exactOutput
  cases eq : validList C F run k t c with
  | nil => simp [eq] at wmem
  | cons a xs =>
    obtain ⟨mem,low⟩ := scan_spec C a xs
    rw [← eq] at mem
    have ⟨ns,sF,sk⟩ : (leastScan C a xs).Nonempty ∧ leastScan C a xs ⊆ F ∧ (leastScan C a xs).card ≤ k :=
      of_decide_eq_true (List.mem_filter.mp mem).2
    have cs := low W (eq ▸ wmem)
    simp only [score,dif_pos ns,dif_pos hn] at cs
    obtain ⟨pp,pF,pk⟩ := pad_spec F _ k sF sk (kO ▸ Finset.card_le_card sub)
    have pc : squaredCost C (pad F (leastScan C a xs) k) (ns.mono pp) ≤ squaredCost C (leastScan C a xs) ns :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg (radius_antitone pp ns j) 2
    exact ⟨pF,pk,ns.mono pp, (pc.trans cs).trans (by convert wcost using 1; dsimp only [α]; ring)⟩

#print axioms raw_count
#print axioms exact_budget_from_pseudo
end
end KMeansBudget
