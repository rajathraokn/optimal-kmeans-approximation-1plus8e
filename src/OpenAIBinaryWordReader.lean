import OpenAIGridEncodings
import ClaudeFinishBridge
import ClaudeFormatCompose
import OAI.Combinatorics.KMedian.Binary.BinaryAutomatic

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansLP.FieldMachines KMeansRuntime.Finish KMeansRuntime.Format
open OAI.MetricKMedian OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic Binary.Automatic
open KMeansPhysicalCopies.MachineInterop
noncomputable section

/-- A decoder with a normalization machine on arbitrary words, including malformed ones.
The reader is a left inverse on canonical inputs. -/
class WordReader (α : Type) [Coding α] where
  read : List Bool → α
  normalize : PolyComputes (fun w => enc (read w))
  read_enc : ∀ a : α, read (enc a) = a

private def sameWord {f g : List Bool → List Bool} (m : PolyComputes f)
    (agree : ∀ w, f w = g w) : PolyComputes g := funext agree ▸ m

private def wordOfRatio (w : List Bool) :=
  let n := extractPrefix w
  pairBits ([((extractPrefix n).head?.getD false)] ++ discardPrefix n,discardPrefix w)

private def wordOfRatioMachine : PolyComputes wordOfRatio := by
  let sign := (extractPrefix_computes.comp extractPrefix_computes).comp head_computes
  let mag := extractPrefix_computes.comp discardPrefix_computes
  exact (sign.append mag).pair discardPrefix_computes

private theorem wordOfRatio_eq (q : ℚ) : wordOfRatio (Binary.Ratio.encode q) = BinaryRational.encode q := by
  rw [←ratio_exact]
  simp only [wordOfRatio,ratio,numeral,extractPrefix_pairBits,discardPrefix_pairBits,List.head?_cons,Option.getD_some,
    BinaryRational.encode,extractPrefix_pairBits,discardPrefix_pairBits,Signed.encode,List.tail_cons,List.cons_append,List.nil_append]

instance : WordReader ℚ where
  read w := BinaryRational.decode (wordOfRatio w)
  normalize := sameWord ((RatOps.ofWords wordOfRatioMachine).comp ratioMachine) (fun w => ratio_exact _)
  read_enc q := by rw [show (enc q) = Binary.Ratio.encode q from rfl,wordOfRatio_eq,BinaryRational.decode_encode]

instance : WordReader ℕ where
  read := value
  normalize := sameWord BinaryArithmetic.normalize_computes normalize_eq_bits
  read_enc := value_bits

instance : WordReader Bool where
  read w := w.head?.getD false
  normalize := head_computes
  read_enc _ := rfl

instance {α β} [Coding α] [Coding β] [WordReader α] [WordReader β] : WordReader (α × β) where
  read w := (WordReader.read (extractPrefix w),WordReader.read (discardPrefix w))
  normalize := by
    let a := extractPrefix_computes.comp (WordReader.normalize (α:=α))
    let b := discardPrefix_computes.comp (WordReader.normalize (α:=β))
    apply sameWord (a.pair b)
    intro w
    exact pair_eq _ _
  read_enc p := by
    change (WordReader.read (extractPrefix (Binary.encodePair enc enc p)),WordReader.read (discardPrefix (Binary.encodePair enc enc p))) = p
    rw [Binary.encodePair,←pair_eq,extractPrefix_pairBits,discardPrefix_pairBits,WordReader.read_enc,WordReader.read_enc]

private inductive Phase where
  | start | body | bit
  deriving DecidableEq

private instance : Fintype Phase := ⟨{.start,.body,.bit}, fun q => by cases q <;> decide⟩

private def markList : Binary.Transducer where
  Q := Phase
  initial := .start
  next q b := match q with
    | .start => (if b then .bit else .start,[true,b])
    | .body => (if b then .bit else .start,[b])
    | .bit => (.body,[b])
  finish _ := []

private theorem mark_body (u v : List Bool) :
    markList.run Phase.body (Binary.quote u ++ v) = Binary.quote u ++ markList.run Phase.start v := by
  induction u with
  | nil => rfl
  | cons b u ih => change true::b::markList.run Phase.body (Binary.quote u ++ v) = true::b::(Binary.quote u ++ markList.run Phase.start v); rw [ih]

private theorem mark_item (u v : List Bool) :
    markList.run Phase.start (Binary.quote u ++ v) = true::(Binary.quote u ++ markList.run Phase.start v) := by
  cases u with
  | nil => rfl
  | cons b u => change true::true::b::markList.run Phase.body (Binary.quote u ++ v) = _; rw [mark_body]; rfl

private theorem marked {α : Type} (e : α → List Bool) (xs : List α) :
    markList.run Phase.start (Binary.encodeList e xs) = WordList.encode (xs.map e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Binary.encodeList,mark_item,ih]
    simp only [List.map_cons,WordList.encode,WordList.cons,pair_eq]

private def words (w : List Bool) := itemsW (markList.run Phase.start w)
private def wordsMachine : PolyComputes (fun w => WordList.encode (words w)) := by
  have m := (toRecovery markList.program).comp normM_computes
  exact sameWord m fun w => normM_spec _

private theorem words_exact {α : Type} (e : α → List Bool) (xs : List α) :
    words (Binary.encodeList e xs) = xs.map e := by
  rw [words,marked,wordListEncode_eq,itemsW_listWord]

instance {α} [Coding α] [WordReader α] : WordReader (List α) where
  read w := (words w).map WordReader.read
  normalize := by
    let normal := fun b => enc (WordReader.read (α:=α) b)
    have m := wordsMachine.comp (convertListMachine (WordReader.normalize (α:=α)))
    apply sameWord m
    intro w
    have e := convertList_exact (e:=id) (b:=normal) normal (fun _ => rfl) (words w)
    simp only [List.map_id_fun,id_eq] at e
    change convertList normal (WordList.encode (words w)) = _
    rw [e]
    change Binary.encodeList normal (words w) = Binary.encodeList enc ((words w).map WordReader.read)
    induction words w with
    | nil => rfl
    | cons a xs ih => simp only [Binary.encodeList,List.map_cons,ih,normal]
  read_enc xs := by
    change (words (Binary.encodeList enc xs)).map WordReader.read = xs
    rw [words_exact,List.map_map]
    simp [Function.comp_def,WordReader.read_enc]

/-- Every typed upstream program on readable data has a total polynomial-time word implementation. -/
def totalProgram {α β} [Coding α] [Coding β] [WordReader α] {f : α → β}
    (p : Binary.PolyProgram enc enc f) :
    PolyComputes (fun w => enc (f (WordReader.read w))) := by
  let first := fromRecovery (WordReader.normalize (α:=α))
  let parse : Binary.PolyProgram id enc (WordReader.read (α:=α)) := first.recode id (fun _ => rfl) (fun _ => rfl)
  let run := parse.comp p
  let frame : Binary.PolyProgram id id (fun w => enc (f (WordReader.read w))) :=
    run.recode id (fun _ => rfl) (fun _ => rfl)
  exact toRecovery frame

#print axioms totalProgram
end
end KMeansLP.GridEncoding
