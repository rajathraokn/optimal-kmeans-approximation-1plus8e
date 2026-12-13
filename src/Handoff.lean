import InitialSlots

/-! Concrete Stage A handoff: only initial quotas and supplier geometry are
needed to validate the nominal and backup assignments after Stage B. -/
namespace KMeansGridHandoff
open KMeansStageB KMeansPhysicalGrid KMeansLinkedGrid KMeansInitialSlots
open scoped BigOperators

variable {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]

def unionBlocks : List (Finset ι) → Finset ι
  | [] => ∅
  | S::l => S ∪ unionBlocks l

theorem mem_union (l : List (Finset ι)) (i : ι) : i ∈ unionBlocks l ↔ ∃ S ∈ l, i ∈ S := by
  induction l with
  | nil => simp [unionBlocks]
  | cons S l ih => simp [unionBlocks,ih]

theorem sum_union (f : Point ι) (l : List (Finset ι)) (disj : l.Pairwise Disjoint) :
    (∑ i ∈ unionBlocks l,f i)=(l.map (fun S => ∑ i ∈ S,f i)).sum := by
  induction l with
  | nil => simp [unionBlocks]
  | cons S l ih =>
    obtain ⟨apart,paired⟩ := List.pairwise_cons.mp disj
    have d : Disjoint S (unionBlocks l) := by
      apply Finset.disjoint_left.mpr
      intro i hi hu
      obtain ⟨T,hm,ht⟩ := (mem_union _ _).mp hu
      exact Finset.disjoint_left.mp (apart T hm) hi ht
    simp [unionBlocks,Finset.sum_union d,ih paired]

/-- Supplier and backup sets are unions of complete rounding blocks. -/
def whole (l : List (Finset ι)) (H : Finset ι) :=
  ∀ S ∈ l, S ⊆ H ∨ Disjoint S H

theorem restricted_total (F H : Finset ι) (l : List (Finset ι))
    (sub : H ⊆ F) (cover : ∀ i ∈ F, ∃ S ∈ l, i ∈ S) (disj : l.Pairwise Disjoint)
    (h : whole l H) (f g : Point ι) (same : ∀ S ∈ l, (∑ i ∈ S,f i)=∑ i ∈ S,g i) :
    (∑ i ∈ H,f i)=∑ i ∈ H,g i := by
  let kept := l.filter (fun S => decide (S ⊆ H))
  have eq : H=unionBlocks kept := by
    ext i
    rw [mem_union]
    constructor
    · intro hi
      obtain ⟨S,hm,hs⟩ := cover i (sub hi)
      rcases h S hm with inc|out
      · exact ⟨S,List.mem_filter.mpr ⟨hm,by simpa using inc⟩,hs⟩
      · exact False.elim (Finset.disjoint_left.mp out hs hi)
    · rintro ⟨S,hm,hs⟩
      have hh : S ⊆ H := by simpa using (List.mem_filter.mp hm).2
      exact hh hs
  have paired : kept.Pairwise Disjoint := disj.filter _
  rw [eq,sum_union _ _ paired,sum_union _ _ paired]
  congr 1
  apply List.map_congr_left
  intro S hs
  exact same S (List.mem_filter.mp hs).1

def supplied (F : Finset ι) (blocks : List (Finset ι)) (g : ℚ) (q price : Point ι) : Plan ι κ → Prop
  | .near H T v L _ => H ⊆ F ∧ whole blocks H ∧ 1 ≤ g*∑ i ∈ H,q i ∧
      (∀ i ∈ H,price i ≤ L) ∧ ∀ i ∈ F, i ∉ T → 0 ≤ v i ∧ v i ≤ g*(⌊q i⌋₊ : ℕ)
  | .far G owner own need ceil => (∀ i ∈ F, owner i ∈ G) ∧
      (∀ k ∈ G, 0 ≤ need k) ∧ (∑ k ∈ G, need k=1) ∧
      (∀ k ∈ G, whole blocks (F.filter (fun i => owner i=k)) ∧
        need k ≤ g*∑ i ∈ F.filter (fun i => owner i=k),q i) ∧
      (∀ i ∈ F, owner i ≠ own → price i ≤ ceil (owner i))

theorem supplies_after (F : Finset ι) (blocks : List (Finset ι)) (g : ℚ) (q price x : Point ι)
    (p : Plan ι κ) (n : ι → ℕ) (hg : 0 ≤ g)
    (cover : ∀ i ∈ F, ∃ S ∈ blocks, i ∈ S) (disj : blocks.Pairwise Disjoint)
    (bounded : ∀ i ∈ F, (n i : ℚ)=(⌊q i⌋₊ : ℕ)+x i ∧ (n i=⌊q i⌋₊ ∨ n i=⌈q i⌉₊))
    (same : ∀ S ∈ blocks, (∑ i ∈ S,(n i : ℚ))=∑ i ∈ S,q i)
    (w : weightsValid p) (sup : supplied F blocks g q price p) :
    (charge g q x p).valid F (fun i => g*(n i : ℚ)) price := by
  have group (H : Finset ι) (hs : H ⊆ F) (full : whole blocks H) :
      (∑ i ∈ H,g*(n i : ℚ)) = g*∑ i ∈ H,q i := by
    rw [← Finset.mul_sum,restricted_total F H blocks hs cover disj full _ _ same]
  cases p with
  | near H T v L ν =>
    obtain ⟨hs,full,backup,cheap,fixed⟩ := sup
    obtain ⟨hl,hn⟩ := w
    refine ⟨hs,?_,cheap,(group H hs full).symm ▸ backup,hl,hn⟩
    intro i hi
    have ⟨eq,endpoint⟩ := bounded i hi
    by_cases inT : i ∈ T
    · simp only [baseOffer,if_pos inT]
      rw [← mul_add,← eq]
      exact ⟨mul_nonneg hg (Nat.cast_nonneg _),le_rfl⟩
    · simp only [baseOffer,if_neg inT,add_zero]
      have fl : ⌊q i⌋₊ ≤ n i := by
        rcases endpoint with e|e
        · exact e.ge
        · exact (Nat.floor_le_ceil _).trans e.ge
      exact ⟨(fixed i hi inT).1,(fixed i hi inT).2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast fl) hg)⟩
  | far G owner own need ceil =>
    obtain ⟨maps,nn,mass,avail,priced⟩ := sup
    refine ⟨maps,nn,?_,mass,priced⟩
    intro k hk
    have ⟨full,enough⟩ := avail k hk
    rw [group _ (Finset.filter_subset _ _) full]
    exact enough

/-- Each output slot is a physical site paired with an index in Fin d, as
in physical rounds. The near/far objective upper bound is evaluated only
at the original handoff q. Conditions on supply use q and the fixed plan. -/
theorem prepared_slots (C : Finset J) (F : Finset ι) (d : ℕ) (hd : 0<d) (q : Point ι)
    (price : J → Point ι) (p : J → Plan ι κ) (blocks : List (Finset ι))
    (disj : blocks.Pairwise Disjoint) (inside : ∀ S ∈ blocks, S ⊆ F)
    (cover : ∀ i ∈ F, ∃ S ∈ blocks, i ∈ S)
    (range : ∀ i ∈ F, 0 ≤ q i ∧ q i ≤ d)
    (mass : ∀ S ∈ blocks, ∃ n : ℕ, (∑ i ∈ S,q i)=(n:ℚ))
    (w : ∀ j ∈ C, weightsValid (p j)) (hp : ∀ j ∈ C, ∀ i ∈ F, 0 ≤ price j i)
    (sup : ∀ j ∈ C, supplied F blocks (1/(d:ℚ)) q (price j) (p j)) :
    let n := outputCounts C F d q price p blocks
    ((active F n d).card : ℚ) = ∑ i ∈ F,q i ∧
    (∀ i ∈ F, ((active F n d).filter (fun z => z.1=i)).card=n i ∧ n i≤d) ∧
    (∀ j ∈ C, witness F n d (price j) ⊆ active F n d ∧ (witness F n d (price j)).card=d) ∧
    (∑ j ∈ C, (1/(d:ℚ))*(∑ z ∈ witness F n d (price j),price j z.1)) ≤ startingBound C F d q price p := by
  let n := outputCounts C F d q price p blocks
  obtain ⟨cap,totals,counts,bill⟩ := stage_b_output C F d hd q price p blocks disj inside cover range mass w hp
    (fun x n bounded same j hj => supplies_after F blocks _ q (price j) x (p j) n (by positivity)
      cover disj bounded same (w j hj) (sup j hj))
  have slots (j : J) (hj : j ∈ C) := slots_of_selected F n d (price j) cap (counts j hj).1 (counts j hj).2
  refine ⟨?_,fun i hi => ⟨site_count F n d i hi (cap i hi),cap i hi⟩,
    fun j hj => ⟨(slots j hj).1,(slots j hj).2.1⟩,?_⟩
  · rw [active_card F n d cap,Nat.cast_sum]
    exact restricted_total F F blocks (fun _ h => h) cover disj (fun S hs => Or.inl (inside S hs)) _ _ totals
  · exact (Finset.sum_congr rfl fun j hj => congrArg (fun x : ℚ => (1/(d:ℚ))*x) (slots j hj).2.2).le.trans bill

#print axioms prepared_slots
end KMeansGridHandoff
