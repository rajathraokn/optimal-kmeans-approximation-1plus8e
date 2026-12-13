import OpenAIGridRawData
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
@[fun_prop] theorem varyingParams_poly (M δ T g p0 ν : ℚ) :
    Poly (fun v : GeometryData × ℕ => nearParams δ g p0 (lossScale M δ T v.1 v.2) ν v.1 v.2) := by
  have hl := lossScale_poly M δ T
  have inside := Poly.comp hl (g:=fun v : (GeometryData × ℕ) × ℕ => v.1) Poly.fst
  have free := Poly.comp (chargeSum_poly δ false) (g:=fun v : GeometryData × ℕ => (v.1,((true,(0:ℕ)),v.2,v.2))) (by fun_prop)
  have hd := Poly.comp (deficitData_poly δ) (g:=fun v : (GeometryData × ℕ) × ℕ => (v.1.1,v.2)) (by fun_prop)
  have ov := Poly.comp (overlap_poly δ) (g:=fun v : (GeometryData × ℕ) × ℕ => (v.1.1,v.1.2,v.2)) (by fun_prop)
  let tail := fun v : GeometryData × ℕ => (idsTrue v.1.2).map
    (fun s => (g,deficitData δ v.1 s,lossScale M δ T v.1 v.2*(2*(1/p0)*clientOverlap δ v.1 v.2 s)/(4*ν)))
  have ht : Poly tail := by
    apply Poly.list_map
    · fun_prop (disch := assumption)
    · exact Poly.comp idsTrue_poly (g:=fun v : GeometryData × ℕ => v.1.2) (by fun_prop)
  apply Poly.comp Poly.list_cons (g:=fun v : GeometryData × ℕ => ((g,freeMass δ v.1 v.2,lossScale M δ T v.1 v.2*2/(4*ν)),tail v))
  apply Poly.pair _ ht
  unfold freeMass
  fun_prop (disch := assumption)


#print axioms varyingParams_poly
end
end KMeansLP.GridEncoding
