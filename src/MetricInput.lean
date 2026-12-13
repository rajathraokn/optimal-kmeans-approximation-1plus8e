import RationalAlgorithm
import Mathlib.Computability.TuringMachine.Computable

namespace KMeansHistory

structure MetricInput where
  n : ℕ
  d : Fin n → Fin n → ℚ
  clients : Finset (Fin n)
  facilities : Finset (Fin n)
  k : ℕ
  positive : 0 < k
  capacity : k ≤ facilities.card
  diagonal : ∀ i, d i i = 0
  symmetry : ∀ i j, d i j = d j i
  triangle : ∀ i j f, d i f ≤ d i j + d j f
  separated : ∀ i j, d i j = 0 → i = j

noncomputable def MetricInput.space (I : MetricInput) : MetricSpace (Fin I.n) where
  dist i j := (I.d i j:ℝ)
  dist_self i := by simp [I.diagonal]
  dist_comm i j := by rw [I.symmetry i j]
  dist_triangle i j k := by exact_mod_cast I.triangle i j k
  eq_of_dist_eq_zero := by intro i j h; apply I.separated; exact_mod_cast h

def mask (S : Finset (Fin n)) : List Bool := List.ofFn fun i : Fin n => decide (i ∈ S)

def readMask (n : ℕ) (bits : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => bits[i.val]?.getD false

theorem readMask_mask (S : Finset (Fin n)) : readMask n (mask S) = S := by
  ext j
  simp [mask,readMask,j.isLt]

/-- Prefix-free frame. Every data bit is preceded by one, and zero terminates a block. -/
def frame : List Bool → List Bool
  | [] => [false]
  | b::bs => true::b::frame bs

def unframe : List Bool → Option (List Bool × List Bool)
  | false::rest => some ([],rest)
  | true::b::bs => (unframe bs).map fun p => (b::p.1,p.2)
  | _ => none

theorem unframe_frame (v rem : List Bool) : unframe (frame v ++ rem) = some (v,rem) := by
  induction v with
  | nil => simp [frame,unframe]
  | cons b bs ih => simpa [frame,unframe] using congrArg (Option.map (fun p : List Bool × List Bool => (b::p.1,p.2))) ih

theorem frame_length (v : List Bool) : (frame v).length = 2*v.length+1 := by
  induction v with
  | nil => simp [frame]
  | cons b bs ih => simp only [frame,List.length_cons,ih]; omega

/-- All distances are represented by a sign and ordinary binary encodings
of the reduced numerator magnitude and positive denominator. -/
def ratWord (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (frame (Computability.encodeNat q.num.natAbs) ++ frame (Computability.encodeNat q.den))

def MetricInput.encode (I : MetricInput) : List Bool :=
  frame (Computability.encodeNat I.n) ++ frame (Computability.encodeNat I.k) ++
  mask I.clients ++ mask I.facilities ++
  (List.ofFn fun i : Fin I.n => (List.ofFn fun j : Fin I.n => ratWord (I.d i j)).flatten).flatten

/-- Mathlib d13f23b: `TM2ComputableInPolyTime` takes raw encode functions
(alphabet `Bool`) instead of a `FinEncoding`. -/
def bitEncoding : List Bool → List Bool := id

/-- Every tape alphabet is finite, including the work tapes. The machine
and its polynomial are chosen only after fixing the accuracy. -/
def MetricKMeansTarget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : List Bool → List Bool,
    ∃ B : Turing.TM2ComputableInPolyTime bitEncoding bitEncoding f, (∀ a, Finite (B.tm.Γ a)) ∧
    ∀ I : MetricInput, let out := f I.encode
      let S := readMask I.n out
      out.length = I.n ∧ S ⊆ I.facilities ∧ S.card=I.k ∧
        ∀ O ⊆ I.facilities, O.card=I.k → (rationalCost I.d I.clients S:ℝ) ≤
          (1+8/Real.exp 1+ε)*(rationalCost I.d I.clients O:ℝ)

theorem accuracy_constants (ε : ℝ) (he : 0 < ε) : ∃ h : ℚ, 0 < h ∧ (h:ℝ)<1 ∧
    (((1+8/Real.exp 1)+(h:ℝ))*(1+h)^2+(h:ℝ)^2)/(1-h) ≤ 1+8/Real.exp 1+ε/2 ∧
    ∀ c : ℕ, ∃ t : ℕ, 0<t ∧ 5184*(c:ℝ)*(1+(1+8/Real.exp 1+ε/2)+ε/2) ≤ (ε/2)*t := by
  obtain ⟨h,hp,small,tol⟩ := KMeansAccuracy.leaf_tolerance (1+8/Real.exp 1) ε (by positivity) he
  refine ⟨h,hp,by linarith,tol,?_⟩
  intro c
  let a := 5184*(c:ℝ)*(1+(1+8/Real.exp 1+ε/2)+ε/2)
  let t := ⌈a/(ε/2)⌉₊+1
  refine ⟨t,by dsimp [t]; omega,?_⟩
  have b : a/(ε/2) ≤ (t:ℝ) := (Nat.le_ceil _).trans (by dsimp [t]; push_cast; linarith)
  have := (div_le_iff₀ (by linarith : 0 < ε/2)).mp b
  simpa only [mul_comm (t:ℝ)] using this

theorem MetricInput.output_of_rounds (I : MetricInput) (σ : Type*) (c t : ℕ) (ε h : ℝ)
    (he : 0 < ε) (hh : 0 ≤ h) (h1 : h<1)
    (tol : (((1+8/Real.exp 1)+h)*(1+h)^2+h^2)/(1-h) ≤ 1+8/Real.exp 1+ε/2)
    (ht : 0<t) (depth : 5184*(c:ℝ)*(1+(1+8/Real.exp 1+ε/2)+ε/2) ≤ (ε/2)*t)
    (P : Finset (Fin I.n) → Plan (Fin I.n) σ)
    (w : ∀ G ⊆ I.facilities, I.k < G.card → ¬(I.clients ⊆ G ∧ I.clients.card ≤ I.k) →
      RestrictionWitness (P G) I.d I.clients G I.k c h) :
    let S := rationalAlgorithm I.d I.clients I.facilities I.k t c P
    S ⊆ I.facilities ∧ S.card=I.k ∧ ∀ O ⊆ I.facilities, O.card=I.k →
      (rationalCost I.d I.clients S:ℝ) ≤ (1+8/Real.exp 1+ε)*(rationalCost I.d I.clients O:ℝ) := by
  letI : MetricSpace (Fin I.n) := I.space
  have de : instDecidableEqFin I.n =
      (fun a b : Fin I.n => LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  rw [de] at w
  have all O (sub : O ⊆ I.facilities) (card : O.card=I.k) :=
    rational_from_rounds I.d (fun _ _ => rfl) I.clients I.facilities O I.k c t ε h he hh h1 tol ht depth P w
      sub (Finset.card_pos.mp (card ▸ I.positive)) card
  obtain ⟨Q,sub,card⟩ := Finset.exists_subset_card_eq I.capacity
  rw [de]
  exact ⟨(all Q sub card).1,(all Q sub card).2.1,fun O hO ko => (all O hO ko).2.2.2⟩

#print axioms MetricInput.output_of_rounds
end KMeansHistory
