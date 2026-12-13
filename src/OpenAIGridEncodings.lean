import OpenAIMachineInterop
import OAI.Combinatorics.KMedian.Binary.BinaryLists
import OpenAIColumnReadout
import OAI.Combinatorics.KMedian.Binary.BinaryRational

namespace KMeansLP.GridEncoding
open OAI.MetricKMedian OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations FieldMachines

theorem quote_eq (w : List Bool) : Binary.quote w = w.flatMap (fun b => [true,b]) ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [Binary.quote,List.flatMap_cons,List.cons_append,List.nil_append,ih]

theorem pair_eq (u v : List Bool) : pairBits (u,v) = Binary.quote u ++ v := by
  simp only [pairBits,quote_eq,List.append_assoc]

def numeral (w : List Bool) : List Bool := pairBits ([w.head?.getD false],w.tail)
def ratio (w : List Bool) : List Bool := pairBits (numeral (extractPrefix w),discardPrefix w)

private noncomputable def afterWord {f g : List Bool → List Bool} (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun w => g (f w)) := hf.comp hg

noncomputable def numeralMachine : PolyComputes numeral := head_computes.pair WordOperations.tail_computes
noncomputable def ratioMachine : PolyComputes ratio := (extractPrefix_computes.comp numeralMachine).pair discardPrefix_computes

theorem ratio_exact (q : ℚ) : ratio (BinaryRational.encode q) = Binary.Ratio.encode q := by
  simp only [ratio,BinaryRational.encode,extractPrefix_pairBits,discardPrefix_pairBits,numeral,
    Signed.encode,List.head?_cons,Option.getD_some,List.tail_cons]
  rw [pair_eq,pair_eq]
  rfl

noncomputable def convertList (f : List Bool → List Bool) (w : List Bool) :=
  concatWords (WordList.mapWith (fun z => pairBits (f (discardPrefix z),[])) (pairBits ([],w)))

noncomputable def convertListMachine {f} (hf : PolyComputes f) : PolyComputes (convertList f) := by
  let op := (afterWord discardPrefix_computes hf).pair (const_computes [])
  let items := afterWord ((const_computes []).pair id_computes) (WordList.mapWith_computes op)
  let result := concatWords_computes items
  exact result

theorem convertList_exact {α : Type} {e b : α → List Bool}
    (f : List Bool → List Bool) (h : ∀ a, f (e a) = b a) (xs : List α) :
    convertList f (WordList.encode (xs.map e)) = Binary.encodeList b xs := by
  rw [convertList,WordList.mapWith_encode,concatWords_encode,List.map_map]
  simp only [Function.comp_def,discardPrefix_pairBits,h]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.flatten_cons,Binary.encodeList,ih]
    rw [pair_eq,List.append_nil]

end KMeansLP.GridEncoding
