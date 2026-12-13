import OpenAIWindowSettlement

namespace KMeansSpecialStar.BinarySettlement
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

/-- A frozen term is a nominal/target selector, target index, and three rational coefficients. -/
abbrev AtomData := (Bool × ℕ) × (ℚ × ℚ × ℚ)
abbrev FrozenData := (List ℕ × ℚ) × (ℚ × List AtomData)
abbrev Candidate := (ℕ × ℕ) × (ℕ × Bool)

def atomData {n : ℕ} (a : CostTerm n) : AtomData :=
  (match a.choice with | .nominal => (true,0) | .target t => (false,t.val),a.constant,a.linear,a.quadratic)

theorem mem_interval_iff {n h : ℕ} (t : Fin n) : t ∈ interval n h ↔ t.val < h := by
  constructor
  · intro ht
    obtain ⟨i,_,e⟩ := Finset.mem_map.mp ht
    have same : i.val = t.val := congrArg Fin.val e
    exact same ▸ lt_of_lt_of_le i.isLt (min_le_left _ _)
  · intro hh
    exact Finset.mem_map.mpr ⟨⟨t.val,lt_min hh t.isLt⟩,Finset.mem_univ _,Fin.ext rfl⟩

theorem mem_window_iff {n h : ℕ} [NeZero n] (t r : Fin n) :
    t ∈ window n h r ↔ (n-r.val+t.val)%n < h := by
  change _ ↔ (t-r).val < h
  rw [←mem_interval_iff]
  constructor
  · intro ht
    obtain ⟨i,hi,e⟩ := Finset.mem_map.mp ht
    change i+r=t at e
    rwa [←eq_sub_of_add_eq e]
  · intro ht
    exact Finset.mem_map.mpr ⟨t-r,ht,sub_add_cancel t r⟩

def flag (c : Candidate) (a : AtomData) : ℚ :=
  if a.1.1 then (if c.2.2 then 1 else 0)
  else if (c.1.1-c.2.1+a.1.2)%c.1.1 < c.1.2 then 1 else 0

def fee (c : Candidate) (a : AtomData) : ℚ :=
  let v := flag c a
  a.2.1 + a.2.2.1*v + a.2.2.2*(v*v)

@[fun_prop] theorem fee_poly : Poly (fun z : Candidate × AtomData => fee z.1 z.2) := by
  unfold fee flag
  fun_prop

def candidate (z : FrozenData) (up : Bool) (r : ℕ) (b : Bool) : Candidate :=
  ((z.1.1.length,⌊(z.1.1.length:ℚ)*z.1.2⌋₊ + if up then 1 else 0),(r,b))

def cost (z : FrozenData) (up : Bool) (r : ℕ) (b : Bool) : ℚ :=
  z.2.1 + (z.2.2.map (fee (candidate z up r b))).sum

@[fun_prop] theorem cost_poly (up b : Bool) : Poly (fun w : FrozenData × ℕ => cost w.1 up w.2 b) := by
  unfold cost
  have hm : Poly (fun w : FrozenData × ℕ => w.1.2.2.map (fee (candidate w.1 up w.2 b))) := by
    apply Poly.list_map
    · exact Poly.comp fee_poly (g := fun w : (FrozenData × ℕ) × AtomData =>
        (candidate w.1.1 up w.1.2 b,w.2)) (by unfold candidate; fun_prop)
    · fun_prop
  fun_prop (disch := assumption)

def fees (up : Bool) (z : FrozenData) : Row := z.1.1.map (fun r => (cost z up r false,cost z up r true))
@[fun_prop] theorem fees_poly (up : Bool) : Poly (fees up) := by
  unfold fees
  apply Poly.list_map
  · exact Poly.pair (cost_poly _ _) (cost_poly _ _)
  · fun_prop

def frozenOut (z : FrozenData) := result (z.1.2,fees false z,fees true z)
@[fun_prop] theorem frozen_poly : Poly frozenOut := by unfold frozenOut; fun_prop

def frozenInput {n : ℕ} (ξ c : ℚ) (ts : List (CostTerm n)) : FrozenData :=
  ((List.ofFn (Fin.val : Fin n → ℕ),ξ),c,ts.map atomData)

private theorem fee_eq {n : ℕ} [NeZero n] (ξ : ℚ) (a : CostTerm n) (up : Bool) (r : Fin n) (b : Bool) :
    fee ((n,length ξ n up),(r.val,b)) (atomData a) = atom ξ a up r b := by
  have he : flag ((n,length ξ n up),(r.val,b)) (atomData a) = indicator ξ a.choice up r b := by
    obtain ⟨ch,c,l,q⟩ := a
    cases ch with
    | nominal => rfl
    | target t =>
      by_cases h : t ∈ window n (length ξ n up) r
      · have hb := (mem_window_iff t r).mp h
        simp only [flag,atomData,indicator,demand,Bool.false_eq_true,ite_false,ite_eq_left h]
        exact ite_eq_left hb
      · have hb := mt (mem_window_iff t r).mpr h
        simp only [flag,atomData,indicator,demand,Bool.false_eq_true,ite_false,ite_eq_right h]
        exact ite_eq_right hb
  unfold fee atom
  rw [he]
  dsimp only
  rw [pow_two]
  rfl

theorem fees_eq {n : ℕ} [NeZero n] (ξ c : ℚ) (ts : List (CostTerm n)) (up : Bool) :
    fees up (frozenInput ξ c ts) = table (frozen ξ c ts) up := by
  have coeff (r : Fin n) (b : Bool) : cost (frozenInput ξ c ts) up r.val b = frozen ξ c ts up r b := by
    unfold cost frozen frozenInput candidate
    simp only [List.map_map,List.length_ofFn,Function.comp_def]
    congr 1
    exact congrArg List.sum (List.map_congr_left (fun a _ => fee_eq ξ a up r b))
  simp only [fees,frozenInput,List.map_ofFn,Function.comp_def,table]
  exact congrArg List.ofFn (funext fun i => Prod.ext (coeff i false) (coeff i true))

/-- The selected cyclic shift and bits are exactly those of the certified
Stage A settlement, from the frozen terms in binary. -/
theorem frozen_exact {n : ℕ} [NeZero n] (ξ c : ℚ) (ts : List (CostTerm n)) :
    let a := settle ξ (frozen ξ c ts)
    frozenOut (frozenInput ξ c ts) = (a.1,a.2.1.val,a.2.2) := by
  unfold frozenOut
  rw [fees_eq,fees_eq]
  exact result_table ξ _

def frozenMachine := frozen_poly.program
#print axioms frozenMachine
#print axioms frozen_exact
end
end KMeansSpecialStar.BinarySettlement
