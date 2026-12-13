import PhysicalBounds
import PhysicalIncidence

/-! Sum the actual action scores back into the manuscript's full-source
generator. Replacing a heavy external outgoing set by singleton chunks
can only decrease its positive quadratic cross term. -/
namespace KMeansPhysicalCopies
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

def optionsAt (A : Finset (Copy F Δ)) (G : Graph F Δ) (Bth : ℚ) (h : Copy F Δ) :
    Finset (Action F Δ) :=
  if h ∈ balanced A G ∨ h ∉ heavy A G Bth then {(h,none)}
  else (outgoing A G h).image (fun i => (h,some i))

theorem options_source (A : Finset (Copy F Δ)) (G : Graph F Δ) (Bth : ℚ) (h : Copy F Δ) (e : Action F Δ)
    (em : e ∈ optionsAt A G Bth h) : e.1=h := by
  unfold optionsAt at em
  split_ifs at em
  · obtain rfl := Finset.mem_singleton.mp em; rfl
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp em; rfl

theorem options_union (A : Finset (Copy F Δ)) (G : Graph F Δ) (Bth : ℚ) :
    possible A G Bth = A.biUnion (optionsAt A G Bth) := by
  ext e
  constructor
  · intro can
    rcases Finset.mem_union.mp can with ordinary | other
    · obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp ordinary
      exact Finset.mem_biUnion.mpr ⟨h,(Finset.mem_filter.mp hh).1,by simp [optionsAt,hh]⟩
    · obtain ⟨h,hh,mem⟩ := Finset.mem_biUnion.mp other
      obtain ⟨active,nb⟩ := Finset.mem_sdiff.mp hh
      refine Finset.mem_biUnion.mpr ⟨h,active,?_⟩
      by_cases hv : h ∈ heavy A G Bth <;> simpa [optionsAt,nb,hv] using mem
  · intro can
    obtain ⟨h,ha,em⟩ := Finset.mem_biUnion.mp can
    by_cases bal : h ∈ balanced A G
    · have eq : e=(h,none) := by simpa [optionsAt,bal] using em
      exact Finset.mem_union_left _ (eq ▸ Finset.mem_image_of_mem _ bal)
    · apply Finset.mem_union_right _
      refine Finset.mem_biUnion.mpr ⟨h,Finset.mem_sdiff.mpr ⟨ha,bal⟩,?_⟩
      by_cases hv : h ∈ heavy A G Bth <;> simpa [optionsAt,bal,hv] using em

private theorem score_chunks (A S : Finset (Copy F Δ)) (G : Graph F Δ) (h : Copy F Δ)
    (outside : h ∉ S) (price : F → ℝ) (g m B b : ℝ)
    (hg : 0 ≤ g) (hb : 0 ≤ B) (nn : ∀ s, 0 ≤ price s) :
    (∑ i ∈ outgoing A G h, actionScore A S G price g m B b (h,some i)) ≤
      actionScore A S G price g m B b (h,none) := by
  let E := outgoing A G h
  let D := S ∩ E
  let c := fun (i : Copy F Δ) => price i.1
  let a := 1+m+B*oldMass g S
  let V := oldCost g c S
  let Y := oldCost g c D
  let δ := oldMass g D
  let bH := min b (price h.1)
  let row := fun (i : Copy F Δ) => (g*bH-B*g*V)+(B*g-a)*(g*c i)
  have each (i) (hi : i ∈ E) : actionScore A S G price g m B b (h,some i) =
      if i ∈ S then row i else 0 := by
    have single : outgoing A G h ∩ {i}={i} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hi)
    by_cases old : i ∈ S
    · have mem : S ∩ {i}={i} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr old)
      simp [actionScore,chunk,outside,single,old,mem,oldCost,oldMass,row,V,a,bH,c]
      ring
    · have empty : S ∩ {i}=∅ := Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr old)
      simp [actionScore,chunk,outside,single,old,empty,oldCost,oldMass]
  have equal : E.filter (· ∈ S)=D := by ext i; simp [D,and_comm]
  have sums : (∑ i ∈ E, actionScore A S G price g m B b (h,some i)) =
      (D.card:ℝ)*(g*bH-B*g*V)+(B*g-a)*Y := by
    rw [Finset.sum_congr rfl each,← Finset.sum_filter,equal]
    dsimp only [row,Y,oldCost]
    rw [Finset.sum_add_distrib,← Finset.mul_sum D (fun i => g*c i) (B*g-a)]
    simp; ring
  change (∑ i ∈ E, actionScore A S G price g m B b (h,some i)) ≤ _
  rw [sums]
  simp only [actionScore,outside,if_false,chunk]
  change (D.card:ℝ)*(g*bH-B*g*V)+(B*g-a)*Y ≤ δ*bH-a*Y-B*δ*(V-Y)
  have delta : δ=g*D.card := rfl
  rcases D.eq_empty_or_nonempty with empty | nonempty
  · have zero : Y=0 := by simp [Y,oldCost,empty]
    simp [delta,zero,empty]
  · have size : (1:ℝ) ≤ D.card := by exact_mod_cast nonempty.card_pos
    have dLarge : g ≤ δ := by rw [delta]; linarith only [mul_le_mul_of_nonneg_left size hg]
    have posY : 0 ≤ Y := Finset.sum_nonneg fun i _ => mul_nonneg hg (nn i.1)
    have cmp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dLarge hb) posY
    rw [delta] at cmp ⊢
    linarith only [cmp]

/-- Equation (17), at a single graph, before multiplying by the
common source mass. All irrelevant possible actions have score zero. -/
theorem sum_scores_le_full (A S : Finset (Copy F Δ)) (G : Graph F Δ) (Bth : ℚ)
    (price : F → ℝ) (g m B b : ℝ) (hg : 0 ≤ g) (hb : 0 ≤ B) (nn : ∀ s, 0 ≤ price s)
    (clear : ∀ i ∈ S, i.1 ∉ forcedSites A G Bth) :
    (∑ e ∈ relevantSet S A G (possible A G Bth), actionScore A S G price g m B b e) ≤
      ∑ h ∈ A, actionScore A S G price g m B b (h,none) := by
  let score := actionScore A S G price g m B b
  let U := possible A G Bth
  let Q := relevantSet S A G U
  have sub : Q ⊆ U := Finset.filter_subset ..
  have skip (e) (_ : e ∈ U) (out : e ∉ Q) : score e=0 := by
    classical
    by_cases rel : e.1∈S ∨ (S ∩ chunk A G e).Nonempty
    · exact (out (Finset.mem_filter.mpr ⟨‹e ∈ U›,rel⟩)).elim
    · have empty := Finset.not_nonempty_iff_eq_empty.mp (fun h => rel (.inr h))
      simp [score,actionScore,show e.1∉S from fun h => rel (.inl h),empty,oldMass,oldCost]
  have collect : ∑ e ∈ Q, score e = ∑ e ∈ U, score e := Finset.sum_subset sub skip
  have sep : (A:Set (Copy F Δ)).PairwiseDisjoint (optionsAt A G Bth) := by
    intro h _ k _ ne
    apply Finset.disjoint_left.mpr
    intro e left right
    exact ne ((options_source A G Bth h e left).symm.trans (options_source A G Bth k e right))
  change (∑ e ∈ Q, score e) ≤ _
  rw [collect,show U=A.biUnion (optionsAt A G Bth) from options_union A G Bth,Finset.sum_biUnion sep]
  apply Finset.sum_le_sum
  intro h _
  by_cases ordinary : h ∈ balanced A G ∨ h ∉ heavy A G Bth
  · simp [optionsAt,ordinary,score]
  · have hv : h ∈ heavy A G Bth := by by_contra no; exact ordinary (.inr no)
    have outside : h ∉ S := fun hs => clear h hs (Finset.mem_image_of_mem _ hv)
    rw [optionsAt,if_neg ordinary,Finset.sum_image]
    · exact score_chunks A S G h outside price g m B b hg hb nn
    · intro i _ j _ eq
      exact Option.some.inj (congrArg Prod.snd eq)

#print axioms sum_scores_le_full
end
end KMeansPhysicalCopies
