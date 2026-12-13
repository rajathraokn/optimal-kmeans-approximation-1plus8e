import SparseDeletion

/-! A threshold-free version of Algorithm 7 for squared distances. Visit
all prefixes of cheapest deletion. At each prefix enumerate two short
words describing the undetermined centers and the residual candidates.
The search never needs the unknown optimum or its cost. -/
namespace KMeansBudget
open scoped BigOperators Classical
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

def score (C S : Finset X) : ℝ := if h : S.Nonempty then squaredCost C S h else 0

/-- Finite data operations used by exact-budget search. Their proof of
correctness is separate, so rational implementations can supply their own
order and resolve equal costs deterministically. -/
structure Choices (X : Type*) where
  enum : Finset X → List X
  erase : Finset X → Finset X → Finset X
  choose : Finset X → Finset X → Finset X → Finset X → X → X

structure Choices.Valid (E : Choices X) : Prop where
  perm : ∀ S, (E.enum S).Perm S.toList
  erase_empty : ∀ C T, ¬T.Nonempty → E.erase C T = T
  erase_spec : ∀ C T, T.Nonempty → ∃ i ∈ T, E.erase C T = T.erase i ∧
    ∀ j ∈ T, score C (T.erase i) ≤ score C (T.erase j)
  choose_spec : ∀ C F V T i f, f ∈ closeFacilities F (isolation T) i →
    E.choose C F V T i ∈ closeFacilities F (isolation T) i ∧
      localCost C V (isolation T) i (E.choose C F V T i) ≤ localCost C V (isolation T) i f

theorem Choices.Valid.len {E : Choices X} (L : Choices.Valid E) (S : Finset X) :
    (E.enum S).length = S.card := (L.perm S).length_eq.trans (Finset.length_toList _)

theorem Choices.Valid.mem {E : Choices X} (L : Choices.Valid E) (S : Finset X) (x : X) :
    x ∈ E.enum S ↔ x ∈ S := (L.perm S).mem_iff.trans Finset.mem_toList

theorem Choices.Valid.enum_set {E : Choices X} (L : Choices.Valid E) (S : Finset X) :
    (E.enum S).toFinset = S := by ext x; simp [L.mem]

namespace Using
variable (E : Choices X) (L : Choices.Valid E)
section
variable [DecidableEq X]

def localOutput (C F T U V : Finset X) : Finset X :=
  V ∪ (T \ U).image (E.choose C F V T)

def atPrefix (C F T : Finset X) (t : ℕ) : List (Finset X) :=
  T :: ((guesses (E.enum T) t) ×ˢ (guesses (E.enum F) t)).map
    (fun p => localOutput E C F T p.1.toFinset p.2.toFinset)

def candidates (C F T : Finset X) (t : ℕ) : ℕ → List (Finset X)
  | 0 => atPrefix E C F T t
  | s+1 => atPrefix E C F T t ++ candidates C F (E.erase C T) t s

end

omit [PseudoMetricSpace X] in
private theorem current_prefix (C F T : Finset X) (t s : ℕ) :
    ∀ S ∈ atPrefix E C F T t, S ∈ candidates E C F T t s := by
  intro S hs
  cases s with
  | zero => exact hs
  | succ s => exact List.mem_append_left _ hs

include L

private theorem pair_atPrefix (C F T U V : Finset X) (t : ℕ)
    (hu : U ⊆ T) (hv : V ⊆ F) (cu : U.card ≤ t) (cv : V.card ≤ t) :
    localOutput E C F T U V ∈ atPrefix E C F T t := by
  have mem {G H : Finset X} (sub : G ⊆ H) (card : G.card ≤ t) : (E.enum G) ∈ guesses (E.enum H) t :=
    (mem_guesses _ _ _).mpr ⟨by simpa only [L.len] using card,fun _ h => (L.mem _ _).mpr (sub ((L.mem _ _).mp h))⟩
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  exact ⟨(E.enum U,E.enum V),List.mem_product.mpr ⟨mem hu cu,mem hv cv⟩,by simp [L.enum_set]⟩

/-- A good leaf exists on any sparse restriction. M bounds the accumulated
cost, B is the analysis-only cost for one deletion, and s is search depth. -/
theorem sparse_search (C F O T : Finset X) (hO : O.Nonempty) (hOF : O ⊆ F)
    (t s : ℕ) (ht : 0 < t) (A B M : ℝ) (hB : 0 ≤ B)
    (sparse : ∀ i ∈ F, (2*radius O hO i/3)^2*(clientsNear C i (radius O hO i)).card ≤ A)
    (threshold : 5184*(A+M/t) ≤ B) (replaceBound : 25/9*squaredCost C O hO ≤ M)
    (hT : T.Nonempty) (hTF : T ⊆ F) (depth : T.card ≤ O.card+s)
    (slack : squaredCost C T hT+((T.card-O.card : ℕ):ℝ)*B ≤ M) :
    ∃ S ∈ candidates E C F T t s, S ⊆ F ∧ S.card ≤ O.card ∧ ∃ hs : S.Nonempty, squaredCost C S hs ≤ M := by
  induction s generalizing T with
  | zero =>
    have card : T.card ≤ O.card := by omega
    exact ⟨T,by simp [candidates,atPrefix],hTF,card,hT,by simpa [Nat.sub_eq_zero_of_le card] using slack⟩
  | succ s ih =>
    by_cases card : T.card ≤ O.card
    · exact ⟨T,current_prefix E _ _ _ _ _ _ (by simp [atPrefix]),hTF,card,hT,
        by simpa [Nat.sub_eq_zero_of_le card] using slack⟩
    have large : 1 < T.card := by have := Finset.card_pos.mpr hO; omega
    have er i (hi : i ∈ T) : (T.erase i).Nonempty :=
      (Finset.erase_nonempty hi).mpr (Finset.one_lt_card_iff_nontrivial.mp large)
    obtain ⟨i,hi,eq,mn⟩ := L.erase_spec C T hT
    have size := Finset.card_erase_add_one hi
    have c0 : squaredCost C T hT ≤ M := by
      linarith only [slack,mul_nonneg (Nat.cast_nonneg (T.card-O.card)) hB]
    by_cases cheap : squaredCost C (T.erase i) (er i hi) ≤ squaredCost C T hT+B
    · have dd : (T.erase i).card ≤ O.card+s := by omega
      have del : T.card-O.card = ((T.erase i).card-O.card)+1 := by omega
      rw [del, Nat.cast_add,Nat.cast_one,add_mul,one_mul] at slack
      obtain ⟨S,hm,hSF,hc,hs,hcost⟩ := ih _ (er i hi) (Finset.Subset.trans (Finset.erase_subset _ _) hTF) dd
        (by linarith only [cheap,slack])
      exact ⟨S,by simp only [candidates,List.mem_append,eq]; exact Or.inr hm,hSF,hc,hs,hcost⟩
    · have stuck j (hj : j ∈ T) :
          squaredCost C T hT+B < squaredCost C (T.erase j) (er j hj) := by
        have h := mn j hj
        simp only [score,dif_pos (er i hi),dif_pos (er j hj)] at h
        exact (lt_of_not_ge cheap).trans_le h
      have cB : 5184*(A+squaredCost C T hT/t) ≤ B := by
        linarith only [div_le_div_of_nonneg_right c0 (Nat.cast_nonneg t),threshold]
      let D := determinedSet T O hO
      let U := T \ D
      let V := O \ D.image (nearest O hO)
      have dT : D ⊆ T := Finset.filter_subset _ _
      have ud : T \ U = D := by ext x; simp [U]; exact fun h => dT h
      have cu : U.card ≤ t := few_undetermined C T O hT hO t ht A B
        (fun j hj => sparse j (hTF hj)) er stuck cB
      have sep i (hi : i ∈ D) j (hj : j ∈ D) (hne : i ≠ j) :=
        isolation_le T (dT hj) hne.symm
      have det i (hi : i ∈ D) : 12*radius O hO i < isolation T i := (Finset.mem_filter.mp hi).2
      obtain ⟨count,sub,cardS,hs,cost⟩ := replacement_candidate_using C F O D hO hOF (isolation T) sep det (fun V => E.choose C F V T) (fun V => L.choose_spec C F V T)
      change D.card+V.card=O.card at count
      have total : U.card+D.card=T.card := Finset.card_sdiff_add_card_eq_card dT
      have cv : V.card ≤ t := by omega
      have hm := pair_atPrefix E L C F T U V t Finset.sdiff_subset (Finset.Subset.trans Finset.sdiff_subset hOF) cu cv
      unfold localOutput at hm
      rw [ud] at hm
      exact ⟨_,current_prefix E _ _ _ _ _ _ hm,sub,cardS,hs,cost.trans replaceBound⟩

end Using

end
end KMeansBudget
