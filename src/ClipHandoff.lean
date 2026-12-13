import Stars
import Handoff

/-! GP.18–GP.21: construct the Stage B blocks and rescaled rational
coordinates from the actual Stage A opening and activation counts. -/
namespace KMeansClipHandoff
open KMeansStarPlan KMeansLinkedGrid KMeansGridHandoff
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

def clipped (d activations : ℕ) := min activations (d/2)

def mass (F : Finset ι) (owner : ι → Option κ) (y : Point ι) (s : κ) :=
  ∑ i ∈ pieces F owner (some s),y i

def handoff (F : Finset ι) (owner : ι → Option κ) (y : Point ι) (d : ℕ)
    (openCount : ι → ℕ) (activations : κ → ℕ) : Point ι := fun i =>
  match owner i with
  | none => openCount i
  | some s => ((d-clipped d (activations s) : ℕ):ℚ)*y i/mass F owner y s

def blocks (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) : List (Finset ι) :=
  (S.sort (· ≤ ·)).map (fun s => pieces F owner (some s)) ++
    ((pieces F owner none).sort (· ≤ ·)).map (fun i => {i})

theorem block_mem (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (B : Finset ι) :
    B ∈ blocks F S owner ↔ (∃ s ∈ S, B=pieces F owner (some s)) ∨
      ∃ i ∈ pieces F owner none,B={i} := by
  simp only [blocks,List.mem_append,List.mem_map,Finset.mem_sort]
  constructor <;> rintro (⟨a,ma,e⟩|⟨a,ma,e⟩)
  · exact Or.inl ⟨a,ma,e.symm⟩
  · exact Or.inr ⟨a,ma,e.symm⟩
  · exact Or.inl ⟨a,ma,e.symm⟩
  · exact Or.inr ⟨a,ma,e.symm⟩

theorem block_disjoint (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) :
    (blocks F S owner).Pairwise Disjoint := by
  rw [blocks,List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · rw [List.pairwise_map]
    exact (S.sort_nodup _).imp fun {s t} diff => Finset.disjoint_left.mpr
      fun _ hs ht => diff (Option.some.inj ((Finset.mem_filter.mp hs).2.symm.trans (Finset.mem_filter.mp ht).2))
  · rw [List.pairwise_map]
    exact ((pieces F owner none).sort_nodup _).imp fun {i j} diff => by
      exact Finset.disjoint_singleton.mpr (by simpa using diff)
  · intro B b U u
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp b
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp u
    have outside := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hi)).2
    exact Finset.disjoint_singleton_right.mpr fun h => by have e := outside.symm.trans (Finset.mem_filter.mp h).2; simp at e

theorem block_cover (F : Finset ι) (S : Finset κ) (owner : ι → Option κ)
    (maps : ∀ i ∈ F,owner i ∈ S.insertNone) :
    (∀ B ∈ blocks F S owner,B ⊆ F) ∧ (∀ i ∈ F,∃ B ∈ blocks F S owner,i ∈ B) := by
  constructor
  · intro B hb
    rcases (block_mem F S owner B).mp hb with ⟨_,_,rfl⟩|⟨i,hm,rfl⟩
    · exact Finset.filter_subset _ _
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hm).1
  · intro i hi
    cases e : owner i with
    | none =>
      exact ⟨{i},(block_mem _ _ _ _).mpr (Or.inr ⟨i,Finset.mem_filter.mpr ⟨hi,e⟩,rfl⟩),by simp⟩
    | some s =>
      have mem : s ∈ S := Finset.some_mem_insertNone.mp (e ▸ (maps i hi))
      exact ⟨_,(block_mem _ _ _ _).mpr (Or.inl ⟨s,mem,rfl⟩),Finset.mem_filter.mpr ⟨hi,e⟩⟩

omit [LinearOrder ι] in
theorem bundle_total (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (y : Point ι) (d : ℕ)
    (o : ι → ℕ) (a : κ → ℕ) (positive : ∀ s ∈ S,0 < mass F owner y s) (s : κ) (hs : s ∈ S) :
    (∑ i ∈ pieces F owner (some s),handoff F owner y d o a i)=((d-clipped d (a s):ℕ):ℚ) := by
  let B := pieces F owner (some s)
  let n : ℚ := (d-clipped d (a s):ℕ)
  calc
    _ = ∑ i ∈ B,n*y i/mass F owner y s := Finset.sum_congr rfl fun i hi => by
      simp only [handoff,(Finset.mem_filter.mp hi).2,n]
    _ = n := by
      rw [← Finset.sum_div,← Finset.mul_sum]
      change n*mass F owner y s/mass F owner y s=n
      field_simp [(positive s hs).ne']

theorem handoff_spec (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (y : Point ι) (d : ℕ)
    (o : ι → ℕ) (a : κ → ℕ) (maps : ∀ i ∈ F,owner i ∈ S.insertNone)
    (hy : ∀ i ∈ F,0≤y i) (positive : ∀ s ∈ S,0 < mass F owner y s)
    (bound : ∀ i ∈ pieces F owner none,o i≤d) :
    let q := handoff F owner y d o a
    (∀ i ∈ F,0≤q i ∧ q i≤d) ∧
    (∀ B ∈ blocks F S owner, ∃ n : ℕ,(∑ i ∈ B,q i)=(n:ℚ)) ∧
    (∑ i ∈ F,q i)=(∑ i ∈ pieces F owner none,(o i:ℚ))+∑ s ∈ S,((d-clipped d (a s):ℕ):ℚ) := by
  let q := handoff F owner y d o a
  have noneVal (i : ι) (hi : i ∈ pieces F owner none) : q i=(o i:ℚ) := by
    simp [q,handoff,(Finset.mem_filter.mp hi).2]
  have budget := bundle_total F S owner y d o a positive
  refine ⟨?_,?_,?_⟩
  · intro i hi
    cases e : owner i with
    | none =>
      have mem : i ∈ pieces F owner none := Finset.mem_filter.mpr ⟨hi,e⟩
      change 0 ≤ q i ∧ q i ≤ d
      rw [noneVal i mem]
      exact ⟨Nat.cast_nonneg _,by exact_mod_cast bound i mem⟩
    | some s =>
      have mem : s ∈ S := Finset.some_mem_insertNone.mp (e ▸ maps i hi)
      have inB : i ∈ pieces F owner (some s) := Finset.mem_filter.mpr ⟨hi,e⟩
      have part : y i ≤ mass F owner y s := Finset.single_le_sum (fun j hj => hy j (Finset.mem_filter.mp hj).1) inB
      have size := Nat.sub_le d (clipped d (a s))
      have pos := positive s mem
      simp only [handoff,e]
      refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hy i hi)) pos.le,?_⟩
      apply (div_le_iff₀ pos).mpr
      exact mul_le_mul (by exact_mod_cast size) part (hy i hi) (Nat.cast_nonneg _)
  · intro B hb
    rcases (block_mem F S owner B).mp hb with ⟨s,mem,rfl⟩|⟨i,mem,rfl⟩
    · exact ⟨_,budget s mem⟩
    · exact ⟨o i,by simpa using noneVal i mem⟩
  · rw [KMeansStarPlan.split F S owner _ maps]
    congr 1
    · exact Finset.sum_congr rfl noneVal
    · exact Finset.sum_congr rfl budget

/-- Conversion of the integer clipping operation to GP.19 when d is
even. It discards exactly the excess above half a unit. -/
theorem clipped_mass (d a : ℕ) (hd : 0<d) (even : Even d) :
    (clipped d a : ℚ)/(d:ℚ) = min ((a:ℚ)/d) (1/2) := by
  obtain ⟨m,hm⟩ := even
  have h : d/2=m := by omega
  have pos : (0:ℚ)<d := by exact_mod_cast hd
  have half : (m:ℚ)/(d:ℚ)=1/2 := by
    apply (div_eq_iff pos.ne').mpr
    have z : (d:ℚ)=(m:ℚ)+m := by exact_mod_cast hm
    linarith
  by_cases le : a≤m
  · rw [clipped,h,min_eq_left le,← half,min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast le) pos.le)]
  · have le' := le_of_not_ge le
    rw [clipped,h,min_eq_right le',← half,min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast le') pos.le)]

def rawMass (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (d : ℕ)
    (o : ι → ℕ) (a : κ → ℕ) := (1/(d:ℚ))*(∑ i ∈ pieces F owner none,(o i:ℚ))+
      ∑ s ∈ S,(1-(a s:ℚ)/d)

theorem final_mass (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (y : Point ι) (d : ℕ)
    (hd : 0<d) (even : Even d) (o : ι → ℕ) (a : κ → ℕ)
    (maps : ∀ i ∈ F,owner i ∈ S.insertNone) (hy : ∀ i ∈ F,0≤y i)
    (positive : ∀ s ∈ S,0 < mass F owner y s) (bound : ∀ i ∈ pieces F owner none,o i≤d) :
    (1/(d:ℚ))*(∑ i ∈ F,handoff F owner y d o a i)=rawMass F S owner d o a+
      ∑ s ∈ S,((a s:ℚ)/d-min ((a s:ℚ)/d) (1/2)) := by
  obtain ⟨_,_,total⟩ := handoff_spec F S owner y d o a maps hy positive bound
  rw [total,mul_add,rawMass,add_assoc,← Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have fit : clipped d (a s)≤d := (min_le_right _ _).trans (Nat.div_le_self _ _)
  rw [Nat.cast_sub fit,← clipped_mass d (a s) hd even]
  field_simp [show (d:ℚ)≠0 by exact_mod_cast hd.ne']
  ring

/-- The nonzero-deficit and zero-deficit branches of GP.31. This budget
uses the actual raw mass and activation counts. -/
theorem opening_budget (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (y : Point ι) (d : ℕ)
    (hd : 0<d) (even : Even d) (o : ι → ℕ) (a : κ → ℕ) (c : κ → ℚ) (γ k : ℚ)
    (maps : ∀ i ∈ F,owner i ∈ S.insertNone) (hy : ∀ i ∈ F,0≤y i)
    (positive : ∀ s ∈ S,0 < mass F owner y s) (bound : ∀ i ∈ pieces F owner none,o i≤d)
    (raw : rawMass F S owner d o a ≤ k-γ*(∑ s ∈ S,c s)+3/d)
    (small : ∀ s ∈ S,(1+γ)*c s ≤ 1/4)
    (penalty : 4*(∑ s ∈ S,((a s:ℚ)/d-(1+γ)*c s)^2)≤γ*(∑ s ∈ S,c s)) :
    (1/(d:ℚ))*(∑ i ∈ F,handoff F owner y d o a i)≤k+3/d := by
  rw [final_mass F S owner y d hd even o a maps hy positive bound]
  have clip (s : κ) (hs : s ∈ S) :
      (a s:ℚ)/d-min ((a s:ℚ)/d) (1/2) ≤ 4*((a s:ℚ)/d-(1+γ)*c s)^2 := by
    by_cases h : (a s:ℚ)/d≤1/2
    · rw [min_eq_left h]; nlinarith only [sq_nonneg ((a s:ℚ)/d-(1+γ)*c s)]
    · rw [min_eq_right (le_of_not_ge h)]
      nlinarith only [sq_nonneg (2*((a s:ℚ)/d-(1+γ)*c s)-1/2),small s hs]
  have charge := Finset.sum_le_sum clip
  rw [← Finset.mul_sum] at charge
  linarith

#print axioms opening_budget
#print axioms handoff_spec
#print axioms clipped_mass
end KMeansClipHandoff
