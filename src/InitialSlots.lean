import StageB

/-! Initial copy slots on F × Fin Δ as used by the physical round engine. -/
namespace KMeansInitialSlots
open KMeansStageB KMeansPhysicalGrid KMeansLinkedGrid
open scoped BigOperators

variable {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]

def toNat (d : ℕ) : (ι × Fin d) ↪ (ι × ℕ) :=
  ⟨fun p => (p.1,p.2.val),fun ⟨_,_⟩ ⟨_,_⟩ h => by
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    exact Prod.ext rfl (Fin.ext e)⟩

def active (F : Finset ι) (n : ι → ℕ) (d : ℕ) : Finset (ι × Fin d) :=
  (F ×ˢ Finset.univ).filter (fun z => z.2.val<n z.1)

def witness (F : Finset ι) (n : ι → ℕ) (d : ℕ) (price : Point ι) : Finset (ι × Fin d) :=
  (active F n d).filter (fun z => toNat d z ∈ selected F n price d)

theorem slots_of_selected (F : Finset ι) (n : ι → ℕ) (d : ℕ) (price : Point ι)
    (bound : ∀ i ∈ F, n i ≤ d) (size : (selected F n price d).card=d)
    (existsCopy : ∀ z ∈ selected F n price d, z.1 ∈ F ∧ z.2<n z.1) :
    witness F n d price ⊆ active F n d ∧ (witness F n d price).card=d ∧
    (∑ z ∈ witness F n d price, price z.1) = ∑ z ∈ selected F n price d, price z.1 := by
  have eq : (witness F n d price).map (toNat d) = selected F n price d := by
    ext z
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
      exact (Finset.mem_filter.mp hp).2
    · intro h
      obtain ⟨member,slot⟩ := existsCopy z h
      let i : Fin d := ⟨z.2,slot.trans_le (bound z.1 member)⟩
      refine Finset.mem_map.mpr ⟨(z.1,i),Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨member,Finset.mem_univ _⟩,slot⟩
      · exact h
      · rfl
  refine ⟨Finset.filter_subset _ _,?_,?_⟩
  · rw [← eq,Finset.card_map] at size
    exact size
  · rw [← eq,Finset.sum_map]
    rfl

theorem site_count (F : Finset ι) (n : ι → ℕ) (d : ℕ) (i : ι) (hi : i ∈ F)
    (cap : n i ≤ d) : ((active F n d).filter (fun z => z.1=i)).card = n i := by
  let embed : Fin (n i) ↪ ι × Fin d :=
    ⟨fun t => (i,Fin.castLE cap t),fun a b e => Fin.ext (congrArg (fun z : Fin d => z.val) (Prod.mk.inj e).2)⟩
  have eq : (active F n d).filter (fun z => z.1=i) = Finset.univ.map embed := by
    ext z
    constructor
    · intro h
      obtain ⟨ha,e⟩ := Finset.mem_filter.mp h
      have small := (Finset.mem_filter.mp ha).2
      refine Finset.mem_map.mpr ⟨⟨z.2.val,by simpa only [e] using small⟩,Finset.mem_univ _,?_⟩
      exact Prod.ext e.symm (Fin.ext rfl)
    · intro h
      obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,t.isLt⟩,rfl⟩
  rw [eq]
  simp

/-- All occupied physical slots over F have their exact desired multiplicity. -/
theorem active_card (F : Finset ι) (n : ι → ℕ) (d : ℕ) (cap : ∀ i ∈ F, n i ≤ d) :
    (active F n d).card = ∑ i ∈ F,n i := by
  let A := active F n d
  have maps : ∀ z ∈ A, z.1 ∈ F := fun _ h => (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  have sum := Finset.sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))
  simp only [Finset.sum_const_nat,one_mul,mul_one] at sum
  calc
    A.card = ∑ i ∈ F,(A.filter (fun z => z.1=i)).card := by simpa using sum.symm
    _ = _ := Finset.sum_congr rfl fun i hi => site_count F n d i hi (cap i hi)

#print axioms slots_of_selected
#print axioms active_card
end KMeansInitialSlots
