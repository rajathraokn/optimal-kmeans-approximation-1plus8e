import RationalSelection
import BudgetSearch

namespace KMeansHistory
open KMeansBudget

/-- Fix the order once so every tie is resolved by a reproducible scan. -/
def sortedPick [LinearOrder X] (S : Finset X) (price : X → ℚ) (fallback : X) : X :=
  (cheapest price (S.sort (· ≤ ·))).getD fallback

theorem sortedPick_spec [LinearOrder X] (S : Finset X) (price : X → ℚ) (fallback f : X)
    (hf : f ∈ S) :
    sortedPick S price fallback ∈ S ∧ price (sortedPick S price fallback) ≤ price f := by
  let xs := S.sort (· ≤ ·)
  have fmem : f ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr hf
  cases h : cheapest price xs with
  | none =>
    have nil : xs=[] := (cheapest_none_iff price xs).mp h
    simp [nil] at fmem
  | some g =>
    obtain ⟨gm,low⟩ := cheapest_spec price xs g h
    have eq : sortedPick S price fallback = g := by
      change (cheapest price xs).getD fallback = g
      rw [h]; rfl
    rw [eq]
    exact ⟨(Finset.mem_sort (· ≤ ·)).mp gm,low f fmem⟩

def qErase [LinearOrder X] (d : X → X → ℚ) (C T : Finset X) : Finset X :=
  if h : T.Nonempty then
    T.erase (sortedPick T (fun i => rationalCost d C (T.erase i)) (T.min' h))
  else T

def qIsolation [DecidableEq X] (d : X → X → ℚ) (T : Finset X) (i : X) : ℚ :=
  if h : (T.erase i).Nonempty then (((T.erase i).image (d i)).min' (h.image _)) else 0

def qChoose [LinearOrder X] (d : X → X → ℚ) (C F V T : Finset X) (i : X) : X :=
  let L := qIsolation d T i
  let group := F.filter fun f => 12*d i f < L
  let clients := C.filter fun j => 3*d i j < L
  sortedPick group (fun f => rationalCost d clients (insert f V)) i

def rationalChoices [LinearOrder X] (d : X → X → ℚ) : Choices X where
  enum := fun S => S.sort (· ≤ ·)
  erase := qErase d
  choose := qChoose d

theorem qIsolation_eq [DecidableEq X] [PseudoMetricSpace X] (d : X → X → ℚ)
    (m : ∀ i j, (d i j : ℝ) = dist i j) (T : Finset X) (i : X) :
    (qIsolation d T i:ℝ) = isolation T i := by
  have de : (fun a b : X => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq X) := Subsingleton.elim _ _
  by_cases h : (T.erase i).Nonempty
  · simp only [qIsolation,isolation,backup]; rw [de]; simp only [dif_pos h]
    simpa [h,radius] using rational_radius d m (T.erase i) h i
  · simp only [qIsolation,isolation,backup]; rw [de]; simp [h]

theorem rationalScore [DecidableEq X] [PseudoMetricSpace X] (d : X → X → ℚ)
    (m : ∀ i j, (d i j:ℝ) = dist i j) (C S : Finset X) :
    (rationalCost d C S:ℝ) = score C S := by
  by_cases h : S.Nonempty
  · simpa only [score,dif_pos h] using rationalCost_eq d m C S h
  · simp [rationalCost,score,h]

theorem rationalChoices_valid [LinearOrder X] [PseudoMetricSpace X] (d : X → X → ℚ)
    (m : ∀ i j, (d i j:ℝ) = dist i j) : Choices.Valid (rationalChoices d) where
  perm := fun S => S.sort_perm_toList _
  erase_empty := fun C T h => by simp [rationalChoices,qErase,h]
  erase_spec := by
    intro C T h
    have de : (fun a b : X => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq X) := Subsingleton.elim _ _
    rw [de]
    let price := fun i => rationalCost d C (T.erase i)
    let i := sortedPick T price (T.min' h)
    have mem := (sortedPick_spec T price (T.min' h) _ (T.min'_mem h)).1
    refine ⟨i,mem,by simp [rationalChoices,qErase,h,i,price],?_⟩
    intro j hj
    rw [← rationalScore d m,← rationalScore d m]
    change (price i:ℝ) ≤ (price j:ℝ)
    exact_mod_cast (sortedPick_spec T price (T.min' h) j hj).2
  choose_spec := by
    intro C F V T i f hf
    let L := qIsolation d T i
    let group := F.filter fun f => 12*d i f < L
    let clients := C.filter fun j => 3*d i j < L
    let price := fun f => rationalCost d clients (insert f V)
    have rad : (L:ℝ) = isolation T i := qIsolation_eq d m T i
    have G : group = closeFacilities F (isolation T) i := by
      ext z
      simp only [group,closeFacilities,Finset.mem_filter]
      rw [← rad,← m]
      norm_cast
    have J : clients = clientsNear C i (isolation T i) := by
      ext z
      simp only [clients,clientsNear,Finset.mem_filter]
      rw [← rad,← m]
      constructor
      · rintro ⟨c,le⟩
        refine ⟨c,?_⟩
        have a : (3:ℝ)*(d i z:ℝ) < (L:ℝ) := by exact_mod_cast le
        linarith
      · rintro ⟨c,le⟩
        refine ⟨c,?_⟩
        have a : (3:ℝ)*(d i z:ℝ) < (L:ℝ) := by linarith
        exact_mod_cast a
    have val z : (price z:ℝ) = localCost C V (isolation T) i z := by
      dsimp only [price]
      rw [J,rationalCost_eq d m _ _ (Finset.insert_nonempty _ _)]
      have de : (fun a b : X => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq X) := Subsingleton.elim _ _
      simp only [localCost,withCenter]; congr; exact Subsingleton.elim _ _
    change sortedPick group price i ∈ _ ∧ _
    have good := sortedPick_spec group price i f (G ▸ hf)
    refine ⟨G ▸ good.1,?_⟩
    change localCost C V (isolation T) i (sortedPick group price i) ≤ _
    rw [← val,← val]
    exact_mod_cast good.2

#print axioms rationalChoices_valid
end KMeansHistory
