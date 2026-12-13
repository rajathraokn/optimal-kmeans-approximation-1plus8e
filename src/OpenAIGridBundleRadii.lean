import OpenAIGridDistanceScales
import OpenAITotalGridGeometry
import FarPrices
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder

def bundleRadius (δ : ℚ) (z : GeometryData) (j s : ℕ) :=
  MaskProgram.maximum (0::(((pieceList z.1).filter (memberBit δ z s)).map (fun p => atPair z.1.2.1.1 j p.1)))

@[fun_prop] theorem bundleRadius_poly (δ : ℚ) :
    Poly (fun v : GeometryData × ℕ × ℕ => bundleRadius δ v.1 v.2.1 v.2.2) := by
  let data := fun v : GeometryData × ℕ × ℕ =>
    ((pieceList v.1.1).filter (memberBit δ v.1 v.2.2)).map (fun p => atPair v.1.1.2.1.1 v.2.1 p.1)
  have pd : Poly data := by
    apply Poly.list_map
    · unfold atPair atRat; fun_prop
    · apply Poly.list_filter
      · exact Poly.comp (memberBit_poly δ) (g:=fun v : (GeometryData × ℕ × ℕ) × PieceRow => (v.1.1,v.1.2.2,v.2)) (by fun_prop)
      · exact Poly.comp pieceList_poly (g:=fun v : GeometryData × ℕ × ℕ => v.1.1) (by fun_prop)
  have zero : Poly (fun _ : GeometryData × ℕ × ℕ => (0:ℚ)) := by fun_prop
  exact Poly.comp MaskProgram.maximum_poly (g:=fun v => (0:ℚ)::data v)
    (Poly.comp Poly.list_cons (g:=fun v => ((0:ℚ),data v)) (Poly.pair zero pd))

theorem bundleRadius_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (j s : Fin x.I.clients.card) :
    bundleRadius δ (encodedGeometry x h M) j s =
    unitRadius ((x.setup h M δ).bundle (enum x.I.clients s)) x.I.d (enum x.I.clients j) := by
  let B := x.setup h M δ
  let t := (enum x.I.clients s : Fin x.I.n)
  have subset : B.bundle t ⊆ B.unit t := by
    change bundle B.reps x.I.d B.unit (fun k a => x.I.d k a.1) δ t ⊆ _
    unfold bundle
    split
    · exact Finset.filter_subset _ _
    · exact fun _ h => h
  apply MaskProgram.maximum_eq_finset
  intro q
  simp only [List.mem_cons,Finset.mem_insert]
  apply or_congr_right
  change _ ∈ List.map _ (List.filter _ (pieceList (x.view h))) ↔ _
  rw [←pack_ord]
  have packed (p : OrdPiece x) (hp : p ∈ ordPieces x) : packPiece x p ∈ pieceList (x.view h) := by
    rw [←pack_ord]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have good (p : OrdPiece x) (hp : p ∈ ordPieces x) :
      memberBit δ (encodedGeometry x h M) s (packPiece x p) = true ↔ origPiece x p ∈ B.bundle t := by
    exact bundle_exact x h M δ hδ s p.1 p.2.1 p.2.2 (packed p hp)
  constructor
  · intro hm
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp hm
    obtain ⟨pm,asg⟩ := List.mem_filter.mp hp
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp pm
    exact Finset.mem_image.mpr ⟨origPiece x v,(good v vm).mp asg,(distCF x h j v.1).symm.trans eq⟩
  · intro hm
    obtain ⟨p,hu,eq⟩ := Finset.mem_image.mp hm
    have hf : p ∈ (x.setup h M δ).facilities := (Finset.mem_filter.mp (subset hu)).1
    rw [←labels,List.mem_toFinset] at hf
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp hf
    exact List.mem_map.mpr ⟨packPiece x v,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨v,vm,rfl⟩,(good v vm).mpr hu⟩,(distCF x h j v.1).trans eq⟩

def bundlePrices (δ : ℚ) (z : GeometryData) :=
  (List.range z.2.length).map (fun j => (idsTrue z.2).map (fun s =>
    let r := bundleRadius δ z j s
    r*r))

@[fun_prop] theorem bundlePrices_poly (δ : ℚ) : Poly (bundlePrices δ) := by
  unfold bundlePrices
  apply Poly.list_map
  · apply Poly.list_map
    · have h := Poly.comp (bundleRadius_poly δ) (g:=fun v : (GeometryData × ℕ) × ℕ => (v.1.1,v.1.2,v.2)) (by fun_prop)
      fun_prop (disch := assumption)
    · exact Poly.comp idsTrue_poly (g:=fun v : GeometryData × ℕ => v.1.2) (by fun_prop)
  · exact Poly.comp Poly.list_indices (g:=fun v : GeometryData => v.2) (by fun_prop)

#print axioms bundleRadius_exact
#print axioms bundlePrices_poly
end
end KMeansLP.GridEncoding
