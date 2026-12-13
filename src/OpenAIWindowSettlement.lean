import SpecialStar
import OAI.Combinatorics.KMedian.Binary.BinaryFloor
import OAI.Combinatorics.KMedian.Binary.BinaryAutoExtras

namespace KMeansSpecialStar.BinarySettlement
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
abbrev Row := List (ℚ × ℚ)
abbrev Data := ℚ × Row × Row
def minimumTest (t : List ℚ × ℚ) : Bool := (t.1.filter fun s => decide (s < t.2)).isEmpty
@[fun_prop] theorem minimum_poly : Poly minimumTest := by
  unfold minimumTest
  apply Poly.comp Poly.list_empty
  apply Poly.list_filter <;> fun_prop

def minimumIndex (xs : List ℚ) := xs.findIdx (fun y => minimumTest (xs,y))
@[fun_prop] theorem minimumIndex_poly : Poly minimumIndex := by unfold minimumIndex; apply Poly.list_findIdx <;> fun_prop

private theorem min_true {n : ℕ} (f : Fin n → ℚ) (q : ℚ) :
    minimumTest (List.ofFn f,q) = true ↔ ∀ i, q ≤ f i := by
  simp [minimumTest,List.filter_eq_nil_iff,not_lt,List.mem_ofFn]

theorem minimumIndex_eq {n : ℕ} [NeZero n] (f : Fin n → ℚ) :
    minimumIndex (List.ofFn f) = (bestShift f).val := by
  let R := Finset.univ.image f
  let best := R.min' (Finset.univ_nonempty.image f)
  let tied := Finset.univ.filter (fun i => f i = best)
  have ex : tied.Nonempty := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp (R.min'_mem (Finset.univ_nonempty.image f))
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  let win := tied.min' ex
  have hw : f win = best := (Finset.mem_filter.mp (tied.min'_mem ex)).2
  have low (i) : best ≤ f i := Finset.min'_le R _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  change (List.ofFn f).findIdx _ = win.val
  apply (List.findIdx_eq (by simpa only [List.length_ofFn] using win.isLt)).mpr
  constructor
  · rw [List.getElem_ofFn]
    exact (min_true f _).mpr (fun i => hw ▸ low i)
  · intro j hj
    let i : Fin n := ⟨j,hj.trans win.isLt⟩
    rw [List.getElem_ofFn]
    apply Bool.eq_false_iff.mpr
    intro test
    have le := (min_true f (f i)).mp test win
    have eq := le_antisymm (le.trans_eq hw) (low i)
    have order := Finset.min'_le tied i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    exact (Nat.not_le_of_lt hj) order

def vals (z : ℚ × Row) := z.2.map (fun q => mix z.1 q.1 q.2)
@[fun_prop] theorem vals_poly : Poly vals := by unfold vals; apply Poly.list_map; unfold mix; fun_prop; fun_prop

def mean (xs : List ℚ) := xs.sum / (xs.length:ℚ)
@[fun_prop] theorem mean_poly : Poly mean := by unfold mean; fun_prop

def choice (z : ℚ × ℚ × ℚ) := chooseBit z.1 z.2.1 z.2.2
@[fun_prop] theorem choice_poly : Poly choice := by unfold choice chooseBit; fun_prop

def extraWord (z : ℚ × Row) := extra z.1 z.2.length
@[fun_prop] theorem extra_poly : Poly extraWord := by unfold extraWord extra floorCount; fun_prop

def high (z : Data) := choice (extraWord (z.1,z.2.1),mean (vals (z.1,z.2.1)),mean (vals (z.1,z.2.2)))
@[fun_prop] theorem high_poly : Poly high := by unfold high; fun_prop
def pickedRow (z : Data) := if high z then z.2.2 else z.2.1
@[fun_prop] theorem pickedRow_poly : Poly pickedRow := by unfold pickedRow; fun_prop
def offset (z : Data) := minimumIndex (vals (z.1,pickedRow z))
@[fun_prop] theorem offset_poly : Poly offset := by unfold offset; fun_prop
def result (z : Data) : Bool × ℕ × Bool :=
  let v := (pickedRow z)[offset z]?.getD (0,0)
  (high z,offset z,choice (z.1,v.1,v.2))
@[fun_prop] theorem result_poly : Poly result := by unfold result; fun_prop

def table {n : ℕ} (f : Bool → Fin n → Bool → ℚ) (h : Bool) : Row := List.ofFn fun i => (f h i false,f h i true)
theorem vals_table {n : ℕ} (ξ : ℚ) (f : Bool → Fin n → Bool → ℚ) (h : Bool) :
    vals (ξ,table f h) = List.ofFn (rowValue ξ f h) := by rw [vals,table,List.map_ofFn]; rfl
theorem mean_values {n : ℕ} (v : Fin n → ℚ) : mean (List.ofFn v) = uniform v := by
  simp only [mean,uniform,List.length_ofFn,Fin.sum_ofFn]
theorem result_table {n : ℕ} [NeZero n] (ξ : ℚ) (f : Bool → Fin n → Bool → ℚ) :
    let a := settle ξ f
    result (ξ,table f false,table f true) = (a.1,a.2.1.val,a.2.2) := by
  let z : Data := (ξ,table f false,table f true)
  let l := chooseBit (extra ξ n) (uniform (rowValue ξ f false)) (uniform (rowValue ξ f true))
  let r := bestShift (rowValue ξ f l)
  have eh : high z = l := by
    change chooseBit (extra ξ (table f false).length) (mean (vals (ξ,table f false))) (mean (vals (ξ,table f true))) = _
    rw [vals_table,vals_table,mean_values,mean_values,show (table f false).length = n from List.length_ofFn]
  have er : pickedRow z = table f l := by unfold pickedRow; rw [eh]; cases l <;> rfl
  have eo : offset z = r.val := by
    unfold offset
    rw [er]
    exact (congrArg minimumIndex (vals_table ξ f l)).trans (minimumIndex_eq _)
  change result z = (l,r.val,chooseBit ξ (f l r false) (f l r true))
  unfold result
  rw [eh,eo,er]
  simp only [table,List.getElem?_ofFn,dite_eq_left r.isLt,Option.getD_some]
  rfl

/-- Binary polynomial-time settlement for all 4n frozen objective values. -/
def settlementMachine := result_poly.program
#print axioms settlementMachine
#print axioms result_table
end
end KMeansSpecialStar.BinarySettlement
