import OpenAIGridClientCharges

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder

def lossScale (M δ T : ℚ) (z : GeometryData) (j : ℕ) :=
  let v := 2*M+(1+δ)*T
  v*v*atRat (floored z.1) j

def fixedTerm (M δ T g ν : ℚ) (z : GeometryData) (j : ℕ) :=
  let p0 := 1-1/(δ*M)
  if nearBit M δ T z j then nearBase δ g p0 (lossScale M δ T z j) ν z j else farBase δ p0 z j (repOf M z j)

@[fun_prop] theorem lossScale_poly (M δ T : ℚ) : Poly (fun v : GeometryData × ℕ => lossScale M δ T v.1 v.2) := by
  unfold lossScale atRat; fun_prop

@[fun_prop] theorem fixedTerm_poly (M δ T g ν : ℚ) : Poly (fun v : GeometryData × ℕ => fixedTerm M δ T g ν v.1 v.2) := by
  have rep := repOf_poly M
  have nearSum := Poly.comp (chargeSum_poly δ true) (g:=fun v : GeometryData × ℕ => (v.1,((true,(2:ℕ)),v.2,v.2))) (by fun_prop)
  have farSum := Poly.comp (chargeSum_poly δ true) (g:=fun v : GeometryData × ℕ => (v.1,((false,(1:ℕ)),v.2,repOf M v.1 v.2))) (by fun_prop (disch := assumption))
  have loss := lossScale_poly M δ T
  have near := nearBit_poly M δ T
  unfold fixedTerm nearBase farBase
  fun_prop (disch := assumption)

def fixedTerms (M δ T g ν : ℚ) (z : GeometryData) := (List.range z.2.length).map (fixedTerm M δ T g ν z)
@[fun_prop] theorem fixedTerms_poly (M δ T g ν : ℚ) : Poly (fixedTerms M δ T g ν) := by
  unfold fixedTerms
  apply Poly.list_map
  · exact fixedTerm_poly M δ T g ν
  · exact Poly.comp Poly.list_indices (g:=fun v : GeometryData => v.2) (by fun_prop)

def actualFixed (x : Instance) (h M δ T g ν : ℚ) (j : Fin x.I.n) :=
  let B := x.setup h M δ
  let y := fun p : Label (Fin x.I.n) => heft p.2
  let s := representative B.reps B.floorCost x.I.d M j
  let near := ¬ (T^2*B.floorCost j < (farScale B x.I.d y s)^2)
  let price := fun p : Label (Fin x.I.n) => (x.I.d j p.1)^2
  let L := (2*M+(1+δ)*T)^2*B.floorCost j
  let p0 := 1-1/(δ*M)
  let supplier := supplierPrice price (fun t => (unitRadius (B.bundle t) x.I.d j)^2) (nearestOther B.reps x.I.d)
  (if near then nearObjective (B.unit j) B.facilities B.reps B.unit B.owner y price g p0 L ν
   else farObjective B.facilities B.reps B.unit B.owner y price supplier s g p0).fixed

theorem fixedTerm_exact (x : Instance) (h M δ T g ν : ℚ) (hδ : 0 ≤ δ) (j : Fin x.I.clients.card) :
    fixedTerm M δ T g ν (encodedGeometry x h M) j = actualFixed x h M δ T g ν (enum x.I.clients j) := by
  let B := x.setup h M δ
  let c := (enum x.I.clients j : Fin x.I.n)
  let p0 := 1-1/(δ*M)
  let z := encodedGeometry x h M
  have loss : lossScale M δ T z j = (2*M+(1+δ)*T)^2*B.floorCost c := by
    unfold lossScale
    change _*atRat (floored (x.view h)) j = _
    rw [atFloor x h M δ j,pow_two]
  obtain ⟨r,rep,hr⟩ := repOf_exact x h M δ j
  unfold fixedTerm actualFixed
  dsimp only
  by_cases hn : nearBit M δ T z j = true
  · rw [ite_eq_left hn,ite_eq_left ((nearBit_exact x h M δ T hδ j).mp hn),loss]
    exact nearBase_exact x h M δ g p0 _ ν hδ j
  · have far := mt (nearBit_exact x h M δ T hδ j).mpr hn
    rw [ite_eq_right hn,ite_eq_right far,rep,←hr]
    exact farBase_exact x h M δ g p0 hδ j r _

def fixedWord (h M δ T g ν : ℚ) (w : List Bool) :=
  enc (fixedTerms M δ T g ν (geometryOf M (WordReader.read (α:=Raw) (gridInput h w))))
def fixedWordMachine (h M δ T g ν : ℚ) : OAI.MetricKMedianRecovery.BitMachine.PolyComputes (fixedWord h M δ T g ν) :=
  prepareWordProgram h (fun r : Raw => fixedTerms M δ T g ν (geometryOf M r))
    ((Poly.comp (fixedTerms_poly M δ T g ν) (geometryOf_poly M)).program)

theorem fixedWord_exact (x : Instance) (h M δ T g ν : ℚ) (hδ : 0 ≤ δ) :
    fixedWord h M δ T g ν x.query = enc (List.ofFn (fun j => actualFixed x h M δ T g ν (enum x.I.clients j))) := by
  have eq : x.query = x.word := (word_queryCode x).symm
  rw [fixedWord,eq,gridInput_exact,WordReader.read_enc,geometryOf_exact]
  apply congrArg enc
  apply List.ext_getElem
  · simp [fixedTerms,encodedGeometry,SparseGraph.ListOperation.setView]
    rfl
  · intro i h1 h2
    have hi : i < x.I.clients.card := by simpa only [List.length_ofFn] using h2
    simp only [fixedTerms,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact fixedTerm_exact x h M δ T g ν hδ ⟨i,hi⟩

#print axioms fixedWordMachine
#print axioms fixedWord_exact
end
end KMeansLP.GridEncoding
