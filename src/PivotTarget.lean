import FixedSizeLaw
import RationalBudget

namespace KMeansPivot
open KMeansTargetLaw
open private KMeansTargetLaw.chosen KMeansTargetLaw.chosen_spec KMeansTargetLaw.weight
  KMeansTargetLaw.capacity KMeansTargetLaw.residue from FixedSizeLaw
variable {X : Type*} [LinearOrder X]

/-- Fill the saturated coordinates first, breaking ties in the input order. -/
def pickTarget (F : Finset X) (k L : ℕ) (m : X → ℕ) : Finset X :=
  KMeansHistory.orderedPad (F.filter fun i => 0<m i) (F.filter fun i => m i=L) k

private theorem pickTarget_spec (F : Finset X) (k L : ℕ) (m : X → ℕ) (pos : 0<L)
    (bound : ∀ i ∈ F, m i ≤ L) (total : ∑ i ∈ F, m i=k*L) :
    (F.filter (fun i => m i=L)) ⊆ pickTarget F k L m ∧
    pickTarget F k L m ⊆ F.filter (fun i => 0<m i) ∧ (pickTarget F k L m).card=k := by
  obtain ⟨inc,sub,card⟩ := KMeansTargetLaw.chosen_spec F k L m pos bound total
  apply KMeansHistory.orderedPad_spec
  · intro i hi
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h,e ▸ pos⟩
  · exact (Finset.card_le_card inc).trans_eq card
  · exact card ▸ Finset.card_le_card sub

def targetWeight (F H : Finset X) (L : ℕ) (m : X → ℕ) : ℕ :=
  let vals := F.image fun i => if i ∈ H then m i else L-m i
  if hn : vals.Nonempty then vals.min' hn else L

private theorem targetWeight_eq (F H : Finset X) (L : ℕ) (m : X → ℕ) :
    targetWeight F H L m = KMeansTargetLaw.weight F H L m := by
  let c := KMeansTargetLaw.capacity H L m
  have defc (i : X) : (if i ∈ H then m i else L-m i) = c i := by
    by_cases h : i ∈ H <;> simp [c,KMeansTargetLaw.capacity,h]
  simp only [targetWeight, defc, KMeansTargetLaw.weight, Finset.image_nonempty]
  split_ifs with h
  · let e := F.exists_min_image c h
    apply Nat.le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem c e.choose_spec.1)
    · obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp (Finset.min'_mem (F.image c) (h.image c))
      rw [← hv]
      exact e.choose_spec.2 j hj
  · rfl

/-- Natural-number decomposition. At each step the denominator falls by w. -/
def targetCounts (F : Finset X) (k : ℕ) : ℕ → ℕ → (X → ℕ) → List (ℕ × Finset X)
  | 0, _, _ => []
  | n+1, L, m =>
    let H := pickTarget F k L m
    let w := targetWeight F H L m
    (w,H) :: (if w=L then [] else targetCounts F k n (L-w) (fun i => if i ∈ H then m i-w else m i))

private theorem targetCounts_eq (F : Finset X) (k n L : ℕ) (m : X → ℕ) :
    targetCounts F k n L m = decomposeWith F (pickTarget F k) n L m := by
  induction n generalizing L m with
  | zero => rfl
  | succ n ih =>
    simp only [targetCounts, decomposeWith, targetWeight_eq]
    split_ifs
    · rfl
    · rw [ih]
      congr 2
      funext i
      by_cases h : i ∈ pickTarget F k L m <;> simp [KMeansTargetLaw.residue,h]

theorem targetCounts_spec (F : Finset X) (k L : ℕ) (m : X → ℕ) (pos : 0<L)
    (bound : ∀ i ∈ F, m i ≤ L) (total : ∑ i ∈ F, m i=k*L) :
    let ls := targetCounts F k (F.card+1) L m
    ls.length ≤ F.card+1 ∧ (ls.map Prod.fst).sum=L ∧
    (∀ a ∈ ls, 0<a.1 ∧ a.2 ⊆ F ∧ a.2.card=k) ∧
    ∀ i ∈ F, (ls.map (fun a => if i ∈ a.2 then a.1 else 0)).sum=m i := by
  simp only [targetCounts_eq]
  obtain ⟨len,ws,ok,marg⟩ := target_support_with F k (pickTarget F k) (pickTarget_spec F k) L m pos bound total
  refine ⟨len,ws,ok,?_⟩
  intro i hi
  convert marg i hi using 2
  congr 1
  funext a
  by_cases h : i ∈ a.2 <;> simp [h]

/-- Executable rational incoming-edge law with exact target cardinality. -/
def target (F : Finset X) (k : ℕ) (q : X → ℚ) : List (ℚ × Finset X) :=
  let L := ∏ i ∈ F, (q i).den
  let m := fun i => (q i).num.toNat*(L/(q i).den)
  (targetCounts F k (F.card+1) L m).map fun a => ((a.1:ℚ)/L,a.2)

theorem target_spec (F : Finset X) (k : ℕ) (q : X → ℚ) (range : ∀ i ∈ F, 0 ≤ q i ∧ q i ≤ 1)
    (total : ∑ i ∈ F, q i=k) :
    let law := target F k q
    law.length ≤ F.card+1 ∧ (law.map Prod.fst).sum=1 ∧
    (∀ a ∈ law, 0<a.1 ∧ a.2 ⊆ F ∧ a.2.card=k ∧ ∀ i ∈ F, q i=1 → i ∈ a.2) ∧
    ∀ i ∈ F, (law.map (fun a => if i ∈ a.2 then a.1 else 0)).sum=q i := by
  have facts := normalized_target_law F k q (targetCounts F k (F.card+1)) (by
    intro L m pos bound eq
    obtain ⟨len,ws,ok,marg⟩ := targetCounts_spec F k L m pos bound eq
    refine ⟨len,ws,ok,?_⟩
    intro i hi
    convert marg i hi using 2
    congr 1
    funext a
    by_cases h : i ∈ a.2 <;> simp [h]) range total
  obtain ⟨len,ws,ok,marg⟩ := facts
  refine ⟨len,ws,ok,?_⟩
  intro i hi
  convert marg i hi using 2
  congr 1
  funext a
  by_cases h : i ∈ a.2 <;> simp [h]

#print axioms target_spec
end KMeansPivot
