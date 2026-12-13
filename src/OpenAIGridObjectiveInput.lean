import OpenAIGridDistanceScales
import OpenAITotalGridGeometry
import ComputedGridPlans

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
open OAI.MetricKMedianRecovery.BitMachine
noncomputable section

def nearBit (M δ T : ℚ) (z : GeometryData) (c : ℕ) :=
  let v := scale δ z (repOf M z c)
  decide (v*v ≤ T*T*atRat (floored z.1) c)

@[fun_prop] theorem nearBit_poly (M δ T : ℚ) : Poly (fun v : GeometryData × ℕ => nearBit M δ T v.1 v.2) := by
  have rep := repOf_poly M
  have sc := Poly.comp (scale_poly δ) (g:=fun v : GeometryData × ℕ => (v.1,repOf M v.1 v.2)) (Poly.pair Poly.fst rep)
  unfold nearBit atRat
  fun_prop (disch := assumption)

def clientModes (M δ T : ℚ) (z : GeometryData) :=
  (List.range z.2.length).map (fun c => (repOf M z c,nearBit M δ T z c))

@[fun_prop] theorem clientModes_poly (M δ T : ℚ) : Poly (clientModes M δ T) := by
  unfold clientModes
  apply Poly.list_map
  · exact Poly.pair (repOf_poly M) (nearBit_poly M δ T)
  · exact Poly.comp Poly.list_indices (g:=fun z : GeometryData => z.2) (by fun_prop)

theorem atFloor (x : Instance) (h M δ : ℚ) (c : Fin x.I.clients.card) :
    atRat (floored (x.view h)) c = (x.setup h M δ).floorCost (enum x.I.clients c) := by
  rw [floored_exact]
  simp only [atRat,List.getElem?_ofFn,dite_eq_left c.isLt,Option.getD_some]
  rfl

theorem nearBit_exact (x : Instance) (h M δ T : ℚ) (hδ : 0 ≤ δ) (c : Fin x.I.clients.card) :
    let B := x.setup h M δ
    let j := (enum x.I.clients c : Fin x.I.n)
    let r := representative B.reps B.floorCost x.I.d M j
    nearBit M δ T (encodedGeometry x h M) c = true ↔
      ¬ (T^2*B.floorCost j < (farScale B x.I.d (fun p => heft p.2) r)^2) := by
  obtain ⟨r,rep,hr⟩ := repOf_exact x h M δ c
  dsimp only
  unfold nearBit
  rw [rep,scale_exact x h M δ hδ r,hr,decide_eq_true_eq,not_lt]
  change _ ≤ _*atRat (floored (x.view h)) c ↔ _
  rw [atFloor x h M δ c]
  simp only [pow_two]

def totalDeficit (δ : ℚ) (z : GeometryData) := ((idsTrue z.2).map (deficitData δ z)).sum
def normalization (δ γ : ℚ) (z : GeometryData) :=
  let q := totalDeficit δ z
  (1 / (floored z.1).sum,if decide (q=0) then 0 else 4 / (γ*q))

@[fun_prop] theorem totalDeficit_poly (δ : ℚ) : Poly (totalDeficit δ) := by
  unfold totalDeficit
  apply Poly.comp Poly.rat_sum
  apply Poly.list_map
  · exact deficitData_poly δ
  · exact Poly.comp idsTrue_poly (g:=fun v : GeometryData => v.2) (by fun_prop)

@[fun_prop] theorem normalization_poly (δ γ : ℚ) : Poly (normalization δ γ) := by
  unfold normalization
  have hd := totalDeficit_poly δ
  fun_prop (disch := assumption)

private theorem sumSortedImage {α β : Type*} [LinearOrder α] [DecidableEq β] (S : Finset α)
    (f : α ↪ β) (g : β → ℚ) : (S.sort.map (fun a => g (f a))).sum = ∑ b ∈ S.image f,g b := by
  rw [Finset.sum_image (fun _ _ _ _ eq => f.injective eq)]
  simpa only [Finset.sort_toFinset] using (List.sum_toFinset (fun a => g (f a)) (S.sort_nodup (· ≤ ·))).symm

theorem totalDeficit_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) :
    let B := x.setup h M δ
    totalDeficit δ (encodedGeometry x h M) = ∑ s ∈ B.reps, deficit B.unit B.owner (fun p => heft p.2) s := by
  dsimp only
  let e := x.I.clients.orderEmbOfFin (k:=x.I.clients.card) rfl
  let S : Finset (Fin x.I.clients.card) := x.repSet h M
  let g := deficit (x.setup h M δ).unit (x.setup h M δ).owner (fun p => heft p.2)
  change ((idsTrue (SparseGraph.ListOperation.setView _)).map _).sum = _
  rw [ids_sorted,setup_reps,List.map_map]
  apply Eq.trans _ (sumSortedImage S e.toEmbedding g)
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  exact deficitData_exact x h M δ hδ s

theorem floorSum_exact (x : Instance) (h M δ : ℚ) :
    (floored (x.view h)).sum = ∑ j ∈ x.I.clients,(x.setup h M δ).floorCost j := by
  rw [floored_exact,List.sum_ofFn]
  calc
    _ = ∑ j : x.I.clients,(x.setup h M δ).floorCost j := Fintype.sum_equiv (enum x.I.clients).toEquiv _ _ (fun _ => rfl)
    _ = _ := Finset.sum_coe_sort ..


theorem normalization_exact (x : Instance) (h M δ γ : ℚ) (hδ : 0 ≤ δ) :
    let B := x.setup h M δ
    let C0 := ∑ s ∈ B.reps, deficit B.unit B.owner (fun p => heft p.2) s
    normalization δ γ (encodedGeometry x h M) =
      (1 / ∑ j ∈ x.I.clients,B.floorCost j,if C0=0 then 0 else 4/(γ*C0)) := by
  dsimp only
  unfold normalization
  simp only [totalDeficit_exact x h M δ hδ,decide_eq_true_eq]
  exact Prod.ext (congrArg (fun q : ℚ => 1/q) (floorSum_exact x h M δ)) rfl

def objectiveInput (M δ T γ : ℚ) (z : GeometryData) :=
  (clientModes M δ T z,normalization δ γ z,starTables δ γ z)

def objectiveInput_poly (M δ T γ : ℚ) : Binary.PolyProgram enc enc (fun raw => objectiveInput M δ T γ (geometryOf M raw)) :=
  (Poly.comp (Poly.pair (clientModes_poly M δ T) (Poly.pair (normalization_poly δ γ) (starsPolynomial δ γ))) (geometryOf_poly M)).program

def objectiveWord (h M δ T γ : ℚ) (w : List Bool) :=
  enc (objectiveInput M δ T γ (geometryOf M (WordReader.read (α:=Raw) (gridInput h w))))
def objectiveWordMachine (h M δ T γ : ℚ) : PolyComputes (objectiveWord h M δ T γ) :=
  prepareWordProgram h (fun r : Raw => objectiveInput M δ T γ (geometryOf M r)) (objectiveInput_poly M δ T γ)

theorem objectiveWord_exact (x : Instance) (h M δ T γ : ℚ) : objectiveWord h M δ T γ x.query =
    enc (objectiveInput M δ T γ (encodedGeometry x h M)) := by
  have eq : x.query = x.word := (word_queryCode x).symm
  rw [objectiveWord,eq,gridInput_exact,WordReader.read_enc,geometryOf_exact]

#print axioms objectiveWordMachine
#print axioms nearBit_exact
#print axioms normalization_exact
end
end KMeansLP.GridEncoding
