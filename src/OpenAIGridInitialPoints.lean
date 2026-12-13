import OpenAIGridObjectiveInput
import GridCoordinateOrder
import OpenAIWindowSettlement
import StageA

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open KMeansBundleClosing KMeansStageA KMeansSignedGrid
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder

private theorem filteredSort {α : Type*} [LinearOrder α] (S : Finset α) (test : α → Bool) :
    S.sort.filter test = (S.filter (fun a => test a = true)).sort := by
  apply List.SortedLT.eq_of_mem_iff (S.sortedLT_sort.pairwise.filter _).sortedLT (Finset.sortedLT_sort _)
  intro a; simp only [List.mem_filter,Finset.mem_sort,Finset.mem_filter]

private theorem imageFilterCard {α β : Type*} [LinearOrder α] [DecidableEq β] (S : Finset α) (e : α ↪ β)
    (test : α → Bool) (T : Finset β) (cover : T ⊆ S.image e) (ok : ∀ a ∈ S,test a = true ↔ e a ∈ T) :
    (S.sort.filter test).length = T.card := by
  let U := S.filter (fun a => test a = true)
  have he : U.image e = T := by
    ext b
    constructor
    · intro hm
      obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨sa,ta⟩ := Finset.mem_filter.mp ma
      exact (ok a sa).mp ta
    · intro hm
      obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp (cover hm)
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ma,(ok a ma).mpr hm⟩,rfl⟩
  rw [←he,Finset.card_image_of_injective _ e.injective,filteredSort,Finset.length_sort]

theorem targetLength_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (p : OrdPiece x) (hp : p ∈ ordPieces x) :
    let B := x.setup h M δ
    (directTargets δ (encodedGeometry x h M) (packPiece x p)).length =
      (targets B.reps B.unit B.owner (.direct (origPiece x p))).card := by
  let B := x.setup h M δ
  let S : Finset (Fin x.I.clients.card) := x.repSet h M
  let e := x.I.clients.orderEmbOfFin (k:=x.I.clients.card) rfl
  change ((idsTrue (SparseGraph.ListOperation.setView S)).filter _).length = _
  rw [ids_sorted,List.filter_map,List.length_map]
  apply imageFilterCard S e.toEmbedding
  · intro j hj
    have hm : j ∈ B.reps := (Finset.mem_filter.mp hj).1
    rw [setup_reps] at hm
    exact hm
  · intro j hs
    change outsideBit δ (encodedGeometry x h M) j (packPiece x p) = true ↔ e j ∈ _
    rw [outside_exact x h M δ hδ j p hp,targets,Finset.mem_filter]
    exact (and_iff_right ((rep_mem x h M δ j).mpr hs)).symm

/-- Count, signed constraint coefficient, normalized width, and starting coordinate. -/
abbrev StartRow := ℚ × ℚ × ℚ × ℚ
def initial (Δ : ℕ) (mass sign : ℚ) : StartRow :=
  let q := (Δ:ℚ)*mass
  let β := if decide (sign<0) then -sign else 1
  let floor := (⌊q⌋₊ : ℚ)
  (q,sign,β*(if decide (q=floor) then 0 else 1),β*(q-floor))

@[fun_prop] theorem initial_poly (Δ : ℕ) : Poly (fun v : ℚ × ℚ => initial Δ v.1 v.2) := by
  unfold initial; fun_prop

def pointRows (Δ : ℕ) (data : StarTables) :=
  data.1.map (fun r => initial Δ r.2.1 (1-(r.2.2.length:ℚ))) ++
    (data.2.1.map (fun r => initial Δ r.2 (-1)) ++ data.2.2.map (fun r => initial Δ r.2 (-1)))

@[fun_prop] theorem pointRows_poly (Δ : ℕ) : Poly (pointRows Δ) := by
  have one {α : Type} [Coding α] [Inhabited α] (ls : StarTables → List α) (hl : Poly ls)
      (f : α → ℚ × ℚ) (hf : Poly f) : Poly (fun t => (ls t).map (fun r => initial Δ (f r).1 (f r).2)) := by
    apply Poly.list_map
    · exact Poly.comp (initial_poly Δ) (Poly.comp hf (g:=fun v : StarTables × α => v.2) (by fun_prop))
    · exact hl
  have d := one (fun v : StarTables => v.1) (by fun_prop) (fun v : DirectRow => (v.2.1,1-(v.2.2.length:ℚ))) (by fun_prop)
  have t := one (fun v : StarTables => v.2.1) (by fun_prop) (fun v : TransportRow => (v.2,(-1:ℚ))) (by fun_prop)
  have e := one (fun v : StarTables => v.2.2) (by fun_prop) (fun v : ExtraRow => (v.2,(-1:ℚ))) (by fun_prop)
  have join {α β : Type} [Coding α] [Coding β] [Inhabited β] {f g : α → List β}
      (hf : Poly f) (hg : Poly g) : Poly (fun v => f v ++ g v) :=
    Poly.comp (g:=fun v => (f v,g v)) Poly.list_append (Poly.pair hf hg)
  exact join d (join t e)

def truePoint {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (Δ : ℕ) (mass : Id ι κ → ℚ) (D : Id ι κ → ℚ) (i : Id ι κ) : StartRow :=
  let q := fun e => (Δ:ℚ)*mass e
  (q i,D i,width (weight D) q i,KMeansStageA.start (weight D) q i)

theorem initial_exact {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (Δ : ℕ) (mass : Id ι κ → ℚ) (D : Id ι κ → ℚ) (i : Id ι κ) :
    initial Δ (mass i) (D i) = truePoint Δ mass D i := by
  simp only [initial,truePoint,width,KMeansStageA.start,intervalWidth,remainder,weight,decide_eq_true_eq]

theorem directPoint_exact (x : Instance) (h M δ γ : ℚ) (hδ : 0 ≤ δ) (Δ : ℕ) (p : OrdPiece x) (hp : p ∈ ordPieces x) :
    let B := x.setup h M δ
    let d := directTargets δ (encodedGeometry x h M) (packPiece x p)
    initial Δ (p.2.2-p.2.1) (1-(d.length:ℚ)) =
      truePoint Δ (wt B.unit B.owner (fun p => heft p.2) γ) (signed B.reps B.unit B.owner) (.direct (origPiece x p)) := by
  dsimp only
  rw [←initial_exact,targetLength_exact x h M δ hδ p hp]
  simp only [signed,flag,wt,origPiece,heft]
  congr 4
  ext s
  simp [targets,outside]

theorem transportPoint_exact {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (Δ : ℕ) (S : Finset κ) (u : κ → Finset ι) (o : ι → Option κ) (m : Id ι κ → ℚ) (s t : κ) :
    initial Δ (m (.transport s t)) (-1) = truePoint Δ m (signed S u o) (.transport s t) := by
  rw [←initial_exact]; simp [signed,flag,targets]

theorem extraPoint_exact {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (Δ : ℕ) (S : Finset κ) (u : κ → Finset ι) (o : ι → Option κ) (m : Id ι κ → ℚ) (s : κ) :
    initial Δ (m (.extra s)) (-1) = truePoint Δ m (signed S u o) (.extra s) := by
  rw [←initial_exact]; simp [signed,flag,targets]

def initialWords (h M δ γ : ℚ) (Δ : ℕ) (w : List Bool) :=
  enc (pointRows Δ (starsFromRaw M δ γ (WordReader.read (α:=Raw) (gridInput h w))))
def initialMachine (h M δ γ : ℚ) (Δ : ℕ) : OAI.MetricKMedianRecovery.BitMachine.PolyComputes (initialWords h M δ γ Δ) :=
  prepareWordProgram h (fun r => pointRows Δ (starsFromRaw M δ γ r)) ((starsFromRawProgram M δ γ).comp (pointRows_poly Δ).program)

#print axioms initialMachine
#print axioms directPoint_exact
end
end KMeansLP.GridEncoding
