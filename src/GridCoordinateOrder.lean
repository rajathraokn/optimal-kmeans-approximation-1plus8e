import GridPieceEnumeration
import StarCoordinates
namespace KMeansLP.GridGeometry
open KMeansHistory KMeansPieces KMeansNearestPieces KMeansStarPlan KMeansConcreteBundles KMeansGridInput
open GridEncoding
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder

local instance (priority := high) {n : ℕ} : LT (Label (Fin n)) := KMeansGridInput.labelOrder.toLT
local instance (priority := high) {n : ℕ} : LE (Label (Fin n)) := KMeansGridInput.labelOrder.toLE

local instance (priority := high) {n : ℕ} : Preorder (Label (Fin n)) := KMeansGridInput.labelOrder.toPreorder
local instance (priority := high) {n : ℕ} : PartialOrder (Label (Fin n)) := KMeansGridInput.labelOrder.toPartialOrder

theorem ordered_flatMap {α β : Type*} [LT α] [LT β] (l : List α) (f : α → List β)
    (hl : l.Pairwise (· < ·)) (each : ∀ a ∈ l,(f a).Pairwise (· < ·))
    (cross : ∀ a ∈ l,∀ b ∈ l,a < b → ∀ u ∈ f a,∀ v ∈ f b,u < v) :
    (l.flatMap f).Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨after,ordered⟩ := List.pairwise_cons.mp hl
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨each a (by simp),ih ordered (fun b hb => each b (by simp [hb]))
      (fun b hb c hc => cross b (by simp [hb]) c (by simp [hc])),?_⟩
    intro u hu v hv
    obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp hv
    exact cross a (by simp) b (by simp [hb]) (after b hb) u hu v hv

private theorem sequence_lower (lo : ℚ) (xs : List ℚ) (hs : xs.Pairwise (· < ·)) (above : ∀ a ∈ xs,lo<a) :
    (sequence lo xs).Pairwise (fun a b => a.1 < b.1) := by
  induction xs generalizing lo with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    obtain ⟨gt,rest⟩ := List.pairwise_cons.mp hs
    refine List.pairwise_cons.mpr ⟨?_,ih a rest gt⟩
    intro p hp
    exact (above a (by simp)).trans_le (intervals a xs rest gt p hp).1

private theorem label_lower {n : ℕ} (a : Fin n) (p q : ℚ × ℚ) (h : p.1 < q.1) :
    (a,p) < (show Label (Fin n) from (a,q)) := by
  change toLex (a,toLex p) < toLex (a,toLex q)
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)⟩)

private theorem label_site {n : ℕ} (a b : Fin n) (p q : ℚ × ℚ) (h : a < b) :
    (a,p) < (show Label (Fin n) from (b,q)) := by
  change toLex (a,toLex p) < toLex (b,toLex q)
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

theorem ordered_labels (x : Instance) (h M δ : ℚ) :
    (ordPieces x).map (origPiece x) = (x.setup h M δ).facilities.sort := by
  refine List.SortedLT.eq_of_mem_iff ?_ (x.setup h M δ).facilities.sortedLT_sort ?_
  · rw [List.sortedLT_iff_pairwise,ordPieces,List.map_flatMap]
    apply ordered_flatMap _ _ (List.sortedLT_finRange _).pairwise
    · intro i _
      simp only [List.map_map,List.pairwise_map,Function.comp_def,origPiece]
      unfold family slices
      rw [←cuts_exact]
      apply List.Pairwise.imp _ (sequence_lower 0 _ (GridCutList.cuts x.offered x.taken i).sortedLT_sort.pairwise _)
      · intro a b hab
        exact label_lower _ a b hab
      · intro a ha
        have hm : a ∈ GridCutList.cuts x.offered x.taken i := (Finset.mem_sort (r:=fun a b : ℚ => a ≤ b)).mp ha
        exact (Finset.mem_filter.mp hm).2
    · intro i _ j _ hij p hp q hq
      simp only [List.map_map,Function.comp_def,origPiece,List.mem_map] at hp hq
      obtain ⟨a,_,rfl⟩ := hp
      obtain ⟨b,_,rfl⟩ := hq
      exact label_site _ _ a b ((enum x.F).strictMono hij)
  · intro p
    rw [Finset.mem_sort,←labels x h M δ,List.mem_toFinset]

theorem sorted_coordinates {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) :
    (coordinates F S owner).sort =
      (pieces F owner none).sort.map (Id.direct (κ:=κ)) ++
        (S.sort.flatMap (fun s => S.sort.map (Id.transport (ι:=ι) s)) ++ S.sort.map (Id.extra (ι:=ι))) := by
  symm
  refine List.SortedLT.eq_of_mem_iff ?_ (coordinates F S owner).sortedLT_sort ?_
  · have hd (a b : ι) (h : a<b) : (Id.direct a : Id ι κ) < .direct b := by
      change Id.code (Id.direct a : Id ι κ) < Id.code (.direct b); simpa [Id.code] using h
    have hp (s t u v : κ) (h : s<u ∨ s=u ∧ t<v) : (Id.transport s t : Id ι κ) < .transport u v := by
      change Id.code (Id.transport s t : Id ι κ) < Id.code (.transport u v)
      simpa only [Id.code,Sum.Lex.inr_lt_inr_iff,Sum.Lex.inl_lt_inl_iff,Prod.Lex.toLex_lt_toLex] using h
    have he (a b : κ) (h : a<b) : (Id.extra a : Id ι κ) < .extra b := by
      change Id.code (Id.extra a : Id ι κ) < Id.code (.extra b); simpa [Id.code] using h
    rw [List.sortedLT_iff_pairwise,List.pairwise_append,List.pairwise_append]
    refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
    · rw [List.pairwise_map]; exact (pieces F owner none).sortedLT_sort.pairwise.imp (fun h => hd _ _ h)
    · apply ordered_flatMap _ _ S.sortedLT_sort.pairwise
      · intro s _; rw [List.pairwise_map]; exact S.sortedLT_sort.pairwise.imp (fun h => hp _ _ _ _ (Or.inr ⟨rfl,h⟩))
      · intro a _ b _ hab u hu v hv
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
        exact hp _ _ _ _ (Or.inl hab)
    · rw [List.pairwise_map]; exact S.sortedLT_sort.pairwise.imp (fun h => he _ _ h)
    · intro u hu v hv
      obtain ⟨i,_,hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
      change Id.code (Id.transport i j : Id ι κ) < Id.code (.extra k)
      simp [Id.code]
    · intro u hu v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      rcases List.mem_append.mp hv with tr|ex
      · obtain ⟨s,_,tr⟩ := List.mem_flatMap.mp tr
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp tr
        change Id.code (Id.direct i : Id ι κ) < Id.code (.transport s t); simp [Id.code]
      · obtain ⟨t,_,rfl⟩ := List.mem_map.mp ex
        change Id.code (Id.direct i : Id ι κ) < Id.code (.extra t); simp [Id.code]
  · intro e
    simp only [List.mem_append,List.mem_map,List.mem_flatMap,Finset.mem_sort,coordinates,Finset.mem_union,Finset.mem_map,Finset.mem_product]
    change _ ↔ ((_ ∨ ∃ p : κ × κ,(p.1 ∈ S ∧ p.2 ∈ S) ∧ Id.transport p.1 p.2 = e) ∨ _)
    constructor
    · rintro (hd | ht | he)
      · exact Or.inl (Or.inl hd)
      · obtain ⟨s,hs,t,ht,eq⟩ := ht
        exact Or.inl (Or.inr ⟨(s,t),⟨hs,ht⟩,eq⟩)
      · exact Or.inr he
    · rintro ((hd | ht) | he)
      · exact Or.inl hd
      · obtain ⟨⟨s,t⟩,⟨hs,ht⟩,eq⟩ := ht
        exact Or.inr (Or.inl ⟨s,hs,t,ht,eq⟩)
      · exact Or.inr (Or.inr he)

#print axioms ordered_labels
#print axioms sorted_coordinates
end
end KMeansLP.GridGeometry
