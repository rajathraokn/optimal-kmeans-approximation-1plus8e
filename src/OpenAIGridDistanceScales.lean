import OpenAIGridClientChoices
import FarUnits
import OAI.Combinatorics.KMedian.Programs.MaximumProgram

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder

def radiusRows (z : GeometryData) (s : ℕ) :=
  ((pieceList z.1).filter (isAssigned (allocationRows z.1) s)).map (fun p => atPair z.1.2.1.1 s p.1)

def otherRows (z : GeometryData) (s : ℕ) :=
  ((idsTrue z.2).filter (fun t => decide (t ≠ s))).map (atPair z.1.2.1.2 s)

def scale (δ : ℚ) (z : GeometryData) (s : ℕ) :=
  if decide (deficitData δ z s = 0) then MaskProgram.maximum (0::radiusRows z s) else LPBinary.minimum (otherRows z s)

@[fun_prop] theorem radiusRows_poly : Poly (fun v : GeometryData × ℕ => radiusRows v.1 v.2) := by
  unfold radiusRows
  apply Poly.list_map
  · unfold atPair atRat; fun_prop
  · apply Poly.list_filter
    · unfold isAssigned atPair atRat; fun_prop
    · exact Poly.comp pieceList_poly (g:=fun v : GeometryData × ℕ => v.1.1) (by fun_prop)

@[fun_prop] theorem otherRows_poly : Poly (fun v : GeometryData × ℕ => otherRows v.1 v.2) := by
  unfold otherRows
  apply Poly.list_map
  · unfold atPair atRat; fun_prop
  · apply Poly.list_filter
    · simp only [ne_eq,decide_not]
      fun_prop
    · exact Poly.comp idsTrue_poly (g:=fun v : GeometryData × ℕ => v.1.2) (by fun_prop)

@[fun_prop] theorem scale_poly (δ : ℚ) : Poly (fun v : GeometryData × ℕ => scale δ v.1 v.2) := by
  unfold scale
  apply Poly.ite
  · have hd := deficitData_poly δ
    fun_prop (disch := assumption)
  · apply Poly.comp (g:=fun v : GeometryData × ℕ => (0:ℚ)::radiusRows v.1 v.2) MaskProgram.maximum_poly
    have zero : Poly (fun _ : GeometryData × ℕ => (0:ℚ)) := by fun_prop
    exact Poly.comp (g:=fun v : GeometryData × ℕ => ((0:ℚ),radiusRows v.1 v.2)) Poly.list_cons (Poly.pair zero radiusRows_poly)
  · exact Poly.comp (show Poly LPBinary.minimum from ⟨LPBinary.Program.minimumProgram⟩) otherRows_poly

private theorem tab {n m : ℕ} (f : Fin n → Fin m → ℚ) (i : Fin n) (j : Fin m) :
    atPair (List.ofFn fun a => List.ofFn (f a)) i j = f i j := by simp [atPair,atRat]

theorem distCF (x : Instance) (h : ℚ) (s : Fin x.I.clients.card) (i : Fin x.F.card) :
    atPair (x.view h).2.1.1 s i = x.I.d (enum x.I.clients s) (enum x.F i) := by
  simp only [Instance.view,submatrix_enum,tab]

theorem distCC (x : Instance) (h : ℚ) (s t : Fin x.I.clients.card) :
    atPair (x.view h).2.1.2 s t = x.I.d (enum x.I.clients s) (enum x.I.clients t) := by
  simp only [Instance.view,submatrix_enum,tab]

theorem radius_exact (x : Instance) (h M δ : ℚ) (s : Fin x.I.clients.card) :
    MaskProgram.maximum (0::radiusRows (encodedGeometry x h M) s) =
      unitRadius ((x.setup h M δ).unit (enum x.I.clients s)) x.I.d (enum x.I.clients s) := by
  apply MaskProgram.maximum_eq_finset
  intro q
  simp only [List.mem_cons,Finset.mem_insert]
  apply or_congr_right
  unfold radiusRows
  change _ ∈ List.map _ (List.filter _ (pieceList (x.view h))) ↔ _
  rw [←pack_ord]
  constructor
  · intro hm
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp hm
    obtain ⟨pm,asg⟩ := List.mem_filter.mp hp
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp pm
    exact Finset.mem_image.mpr ⟨origPiece x t,(assigned_exact x h M δ s t mt).mp asg,
      (distCF x h s t.1).symm.trans eq⟩
  · intro hm
    obtain ⟨p,hu,eq⟩ := Finset.mem_image.mp hm
    have hf : p ∈ (x.setup h M δ).facilities := (Finset.mem_filter.mp hu).1
    rw [←labels,List.mem_toFinset] at hf
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hf
    exact List.mem_map.mpr ⟨packPiece x t,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨t,mt,rfl⟩,(assigned_exact x h M δ s t mt).mpr hu⟩,
      (distCF x h s t.1).trans eq⟩

private theorem in_sorted {α : Type*} [LinearOrder α] (S : Finset α) (a : α) : a ∈ S.sort ↔ a ∈ S := by simp
theorem other_rows_mem (x : Instance) (h M δ : ℚ) (s : Fin x.I.clients.card) (q : ℚ) :
    q ∈ otherRows (encodedGeometry x h M) s ↔ q ∈ (((x.setup h M δ).reps.erase
      (enum x.I.clients s)).image (x.I.d (enum x.I.clients s))) := by
  let S : Finset (Fin x.I.clients.card) := x.repSet h M
  let e := x.I.clients.orderEmbOfFin (k:=x.I.clients.card) rfl
  change q ∈ List.map _ (List.filter _ (idsTrue (SparseGraph.ListOperation.setView _))) ↔ _
  rw [ids_sorted,setup_reps]
  change q ∈ List.map _ (List.filter _ (S.sort.map Fin.val)) ↔ q ∈ (((S.image e).erase (e s)).image (x.I.d (e s)))
  constructor
  · intro hm
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hm
    obtain ⟨vm,ne⟩ := List.mem_filter.mp hv
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp vm
    have diff : e t ≠ e s := fun he => (of_decide_eq_true ne) (congrArg Fin.val (e.injective he))
    exact Finset.mem_image.mpr ⟨e t,Finset.mem_erase.mpr ⟨diff,Finset.mem_image.mpr
      ⟨t,(in_sorted S t).mp mt,rfl⟩⟩,(distCC x h s t).symm.trans eq⟩
  · intro hm
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
    obtain ⟨diff,vm⟩ := Finset.mem_erase.mp hv
    obtain ⟨t,mt,rfl⟩ := Finset.mem_image.mp vm
    have ne : t.val ≠ s.val := fun he => diff (congrArg e (Fin.ext he))
    exact List.mem_map.mpr ⟨t.val,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨t,(in_sorted S t).mpr mt,rfl⟩,decide_eq_true ne⟩,(distCC x h s t).trans eq⟩

theorem other_exact (x : Instance) (h M δ : ℚ) (s : Fin x.I.clients.card) :
    LPBinary.minimum (otherRows (encodedGeometry x h M) s) =
    other (x.setup h M δ).reps x.I.d (enum x.I.clients s) := by
  unfold other
  split
  next hn => exact LPBinary.minimum_eq_finset _ _ _ (other_rows_mem x h M δ s)
  next hn =>
    have en := Finset.not_nonempty_iff_eq_empty.mp hn
    have empty : otherRows (encodedGeometry x h M) s = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q
      rw [other_rows_mem x h M δ s,en,Finset.image_empty]
      exact Finset.notMem_empty _
    rw [empty]; rfl

theorem scale_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (s : Fin x.I.clients.card) :
    scale δ (encodedGeometry x h M) s =
    farScale (x.setup h M δ) x.I.d (fun p => heft p.2) (enum x.I.clients s) := by
  unfold scale farScale
  rw [deficitData_exact x h M δ hδ s,radius_exact x h M δ s,other_exact x h M δ s]
  simp only [decide_eq_true_eq]

#print axioms scale_poly
#print axioms scale_exact
end
end KMeansLP.GridEncoding
