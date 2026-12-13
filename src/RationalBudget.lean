import RationalChoices
import ExactBudget

namespace KMeansHistory
open KMeansBudget

def qRestricted (d : X → X → ℚ) (F : Finset X) (w : List (X × X)) : Finset X :=
  F.filter fun j => w.all fun p => decide (d p.1 p.2 ≤ d p.1 j)

theorem qRestricted_eq [PseudoMetricSpace X] (d : X → X → ℚ)
    (m : ∀ i j, (d i j:ℝ) = dist i j) (F : Finset X) (w : List (X × X)) :
    qRestricted d F w = restricted F w := by
  ext j
  simp only [qRestricted,restricted,Finset.mem_filter,List.all_eq_true,decide_eq_true_eq]
  simp_rw [← m]
  norm_cast

def orderedPad [LinearOrder X] (F S : Finset X) (k : ℕ) : Finset X :=
  S ∪ (((F \ S).sort (· ≤ ·)).take (k-S.card)).toFinset

theorem orderedPad_spec [LinearOrder X] (F S : Finset X) (k : ℕ) (sub : S ⊆ F)
    (lo : S.card ≤ k) (hi : k ≤ F.card) :
    S ⊆ orderedPad F S k ∧ orderedPad F S k ⊆ F ∧ (orderedPad F S k).card=k := by
  let P := (((F \ S).sort (· ≤ ·)).take (k-S.card)).toFinset
  have pm {x : X} (h : x ∈ P) : x ∈ F \ S :=
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp h))
  have dis : Disjoint S P := Finset.disjoint_left.mpr fun _ hs hp => (Finset.mem_sdiff.mp (pm hp)).2 hs
  have pc : P.card=k-S.card := by
    rw [show P.card = _ from List.toFinset_card_of_nodup
      (List.Nodup.sublist (List.take_sublist _ _) (Finset.sort_nodup _ _)), List.length_take,
      Finset.length_sort,Finset.card_sdiff_of_subset sub,min_eq_left (by omega)]
  exact ⟨Finset.subset_union_left,Finset.union_subset sub (fun _ hp => (Finset.mem_sdiff.mp (pm hp)).1),
    (Finset.card_union_of_disjoint dis).trans (by omega)⟩

def qRaw [LinearOrder X] (d : X → X → ℚ) (C F : Finset X)
    (solve : Finset X → Finset X) (t c : ℕ) : List (Finset X) :=
  let ids := F.sort (· ≤ ·)
  (guesses (ids ×ˢ ids) t).flatMap fun w =>
    let G := qRestricted d F w
    if G.Nonempty then Using.candidates (rationalChoices d) C G (solve G) t c else []

def validCenters [DecidableEq X] (F : Finset X) (k : ℕ) (S : Finset X) : Bool :=
  decide (S.Nonempty ∧ S ⊆ F ∧ S.card ≤ k)

def qExact [LinearOrder X] (d : X → X → ℚ) (C F : Finset X)
    (solve : Finset X → Finset X) (k t c : ℕ) : Finset X :=
  match cheapest (rationalCost d C) ((qRaw d C F solve t c).filter (validCenters F k)) with
  | none => ∅
  | some S => orderedPad F S k

/-- All distances, local comparisons, tie choices, restrictions and padding
in qExact are executable on the given rational input. The supplied routine
solve is called on restrictions independently of any comparison solution. -/
theorem qExact_bound [LinearOrder X] [PseudoMetricSpace X] (d : X → X → ℚ)
    (m : ∀ i j, (d i j:ℝ) = dist i j) (C F O : Finset X) (sub : O ⊆ F)
    (hO : O.Nonempty) (k c t : ℕ) (ko : O.card=k) (α η : ℝ)
    (ha : 25/9 ≤ α) (he : 0 < η) (ht : 0 < t)
    (depth : 5184*(c:ℝ)*(1+α+η) ≤ η*t) (solve : Finset X → Finset X)
    (restricted_cost : ∀ G ⊆ F, O ⊆ G → (solve G).Nonempty ∧ solve G ⊆ G ∧
      (solve G).card ≤ k+c ∧ (rationalCost d C (solve G):ℝ) ≤ α*(rationalCost d C O:ℝ)) :
    let S := qExact d C F solve k t c
    S ⊆ F ∧ S.card=k ∧ S.Nonempty ∧
      (rationalCost d C S:ℝ) ≤ (α+η)*(rationalCost d C O:ℝ) := by
  let E := rationalChoices d
  have L := rationalChoices_valid d m
  have oracle G (gF : G ⊆ F) (oG : O ⊆ G) := restricted_cost G gF oG
  obtain ⟨w,hw,ng,W,hm,wF,wk,nw,cmp⟩ := good_restriction_with E L C F O hO sub solve
    α η ha he c (by
      intro G gF oG
      obtain ⟨n,s,size,bound⟩ := oracle G gF oG
      rw [rationalCost_eq d m _ _ n,rationalCost_eq d m _ _ hO] at bound
      exact ⟨n,s,ko ▸ size,bound⟩) t ht depth
  have word := (mem_guesses _ _ _).mp hw
  have mem : w ∈ guesses (F.sort (· ≤ ·) ×ˢ F.sort (· ≤ ·)) t := by
    apply (mem_guesses _ _ _).mpr
    refine ⟨word.1,?_⟩
    rintro ⟨i,j⟩ hp
    simpa only [List.mem_product,Finset.mem_sort,Finset.mem_toList] using word.2 (i,j) hp
  let xs := (qRaw d C F solve t c).filter (validCenters F k)
  have gs : W ∈ qRaw d C F solve t c := by
    apply List.mem_flatMap.mpr
    refine ⟨w,mem,?_⟩
    rw [qRestricted_eq d m,if_pos ng]
    have de : (fun a b : X => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq X) := Subsingleton.elim _ _
    rw [de] at hm; exact hm
  have wx : W ∈ xs := List.mem_filter.mpr ⟨gs,decide_eq_true ⟨nw,wF,ko ▸ wk⟩⟩
  cases h : cheapest (rationalCost d C) xs with
  | none =>
    have e := (cheapest_none_iff _ _).mp h
    simp [e] at wx
  | some A =>
    obtain ⟨a,low⟩ := cheapest_spec _ xs A h
    obtain ⟨ne,sF,sk⟩ := of_decide_eq_true (List.mem_filter.mp a).2
    have padded := orderedPad_spec F A k sF sk (ko ▸ Finset.card_le_card sub)
    obtain ⟨ss,ff,kk⟩ := padded
    have n := ne.mono ss
    have less : squaredCost C (orderedPad F A k) n ≤ squaredCost C A ne :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg (radius_antitone ss ne j) 2
    have cost : (rationalCost d C A:ℝ) ≤ (rationalCost d C W:ℝ) := by exact_mod_cast low W wx
    rw [rationalCost_eq d m _ _ ne,rationalCost_eq d m _ _ nw] at cost
    change (match cheapest (rationalCost d C) xs with | none => ∅ | some S => orderedPad F S k) ⊆ F ∧ _
    simp only [qExact,show (qRaw d C F solve t c).filter (validCenters F k) = xs from rfl,h]
    exact ⟨ff,kk,n,by rw [rationalCost_eq d m _ _ n,rationalCost_eq d m _ _ hO]; exact less.trans (cost.trans cmp)⟩

#print axioms qExact_bound
end KMeansHistory
