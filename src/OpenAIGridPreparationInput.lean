import OpenAIMetricSubmatrix
import OpenAIMetricGridFloor
import OpenAIOpeningTable
import OpenAIGridEncodings
import OAI.Combinatorics.KMedian.Binary.BinaryAutomatic

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansBoxQuery QueryInput QueryBridge FieldMachines MetricSolver
open OAI.MetricKMedian OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations Binary.Automatic
noncomputable section

abbrev Raw := ((List ℕ × List ℕ) × List ℚ) × ((List (List ℚ) × List (List ℚ)) × ℚ)
structure Instance where
  I : MetricInput
  F : Finset (Fin I.n)
  eligible : F.Nonempty

def Instance.word (x : Instance) := restrictedInput (tableOf x.I) x.F

def siteIds {n : ℕ} (S : Finset (Fin n)) := (QueryInput.ascending S).map (fun i : S => i.val.val)

def Instance.view (h : ℚ) (x : Instance) : Raw :=
  let W := assignment x.I x.F x.eligible
  (((siteIds x.I.clients,siteIds x.F),(QueryInput.ascending x.F).map W.opening),
    (submatrix x.I.d x.I.clients x.F,submatrix x.I.d x.I.clients x.I.clients),lpFloor x.I.d x.I.clients x.F x.I.k W h)

def gridInput (h : ℚ) (w : List Bool) : List Bool :=
  let sites := fun bs => convertList id (maskIndices bs)
  let ids := pairBits (sites (clientMaskOf w),sites (facMaskOf w))
  let opens := convertList ratio (openingTable w)
  let matrix := fun clients => convertList (convertList ratio) (submatrixOf clients w)
  pairBits (pairBits (ids,opens),pairBits (pairBits (matrix false,matrix true),ratio (BinaryRational.encode (floorValue h w))))

private def followWord {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun w => g (f w)) := hf.comp hg

def gridInputMachine (h : ℚ) : PolyComputes (gridInput h) := by
  let ns := convertListMachine id_computes
  let cm := followWord (maskIndices_computes clientMaskOf_computes) ns
  let fm := followWord (maskIndices_computes facMaskOf_computes) ns
  let row := convertListMachine ratioMachine
  let op := followWord openingTableMachine row
  let mx := fun b => followWord (submatrixMachine b) (convertListMachine row)
  let floor := followWord (floorMachine h) ratioMachine
  let result := ((cm.pair fm).pair op).pair (((mx false).pair (mx true)).pair floor)
  exact result

private theorem ids_exact {n} (S : Finset (Fin n)) :
    convertList id (maskIndices (QueryInput.mask S)) = Binary.encodeList Nat.bits (siteIds S) := by
  rw [maskIndices_mask]
  change convertList id _ = Binary.encodeList Nat.bits ((QueryInput.ascending S).map _)
  have e := convertList_exact (e:=Nat.bits) (b:=Nat.bits) id (fun _ => rfl) (siteIds S)
  unfold siteIds at e
  simp only [List.map_map,Function.comp_def] at e
  exact e

private theorem row_exact (xs : List ℚ) :
    convertList ratio (RationalArray.encode xs) = Binary.encodeList Binary.Ratio.encode xs :=
  convertList_exact ratio ratio_exact xs

private theorem opening_word (x : Instance) :
    openingTable x.word = RationalArray.encode
      ((QueryInput.ascending x.F).map (assignment x.I x.F x.eligible).opening) := by
  unfold Instance.word
  rw [openingTable_exact x.I x.F x.eligible]
  simp only [RationalArray.encode,List.map_map,Function.comp_def]
  rfl

private theorem matrix_word (x : Instance) (b : Bool) :
    convertList (convertList ratio) (submatrixOf b x.word) =
      Binary.encodeList (Binary.encodeList Binary.Ratio.encode)
        (submatrix x.I.d x.I.clients (if b then x.I.clients else x.F)) := by
  unfold Instance.word
  rw [submatrixOf_exact]
  exact convertList_exact (convertList ratio) row_exact _

theorem gridInput_exact (h : ℚ) (x : Instance) : gridInput h x.word = enc (x.view h) := by
  have cm := clientMaskOf_restricted (tableOf x.I) x.F
  have fm := facMaskOf_restricted (tableOf x.I) x.F
  change clientMaskOf x.word = @QueryInput.mask x.I.n x.I.clients at cm
  change facMaskOf x.word = @QueryInput.mask x.I.n x.F at fm
  have fl := floorValue_exact h x.I x.F x.eligible
  change floorValue h x.word = _ at fl
  dsimp only [gridInput]
  rw [cm,fm,ids_exact x.I.clients,ids_exact x.F,opening_word,row_exact,matrix_word x false,matrix_word x true,fl,ratio_exact]
  simp only [pair_eq]
  rfl

def preparationProgram (h : ℚ) : Binary.PolyProgram Instance.word enc (Instance.view h) :=
  (KMeansPhysicalCopies.MachineInterop.fromRecovery (gridInputMachine h)).recode Instance.word
    (fun _ => rfl) (gridInput_exact h)

#print axioms preparationProgram
end
end KMeansLP.GridEncoding
