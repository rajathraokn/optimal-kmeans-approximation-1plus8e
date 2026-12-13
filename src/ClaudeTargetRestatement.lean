import RandomizedMetricKMeansTarget

/-!
# The 4.34.1 restatement of the target and its equivalence with the 4.20.1 reading

The restated target was reviewed and accepted as the Lean 4.34.1 reading of the original target.

On Lean 4.20.1, Mathlib 5c0c94b, the target used
`Turing.TM2ComputableInPolyTime (ea eb : Computability.FinEncoding _) f`, and `bitEncoding` was the
`FinEncoding (List Bool)` with alphabet `Bool`, `encode := id`, `decode := some`. On Lean 4.34.1,
Mathlib d13f23b, `FinEncoding` no longer exists. `Turing.TM2ComputableInPolyTime` now takes the
encoding functions `ea : α → List αΓ`, `eb : β → List βΓ` directly, and `EvalsTo`/`EvalsToInTime`
moved to `StateTransition`. In the port, `bitEncoding : List Bool → List Bool := id` (in
`MetricInput`), and the text of `RandomizedMetricKMeansTarget` is unchanged.

This file transcribes, verbatim except for namespacing, the 4.20.1 definitions that changed:
`Encoding`, `FinEncoding`, `EvalsTo`, `EvalsToInTime`, `TM2OutputsInTime`,
`TM2ComputableInPolyTime`, the old `bitEncoding`, and the old texts of `MetricKMeansTarget` and
`RandomizedMetricKMeansTarget`. The parts of the machine model that did not change between the two
Mathlib versions (`Turing.FinTM2`, `Turing.TM2.step`, `Turing.initList`, `Turing.haltList`,
`Turing.TM2ComputableAux`) are taken from 4.34.1 Mathlib; their sources are identical up to
comments and proof scripts.

The transcribed definitions are copied from Mathlib commit 5c0c94b, files
`Mathlib/Computability/Encoding.lean` and `Mathlib/Computability/TMComputable.lean`:
Copyright (c) 2020 Pim Spelier, Daan van Gent. All rights reserved.
Released under Apache 2.0 license as described in Mathlib's LICENSE file.
Authors: Pim Spelier, Daan van Gent.

It then proves:
* `legacyComputableEquiv`: for every pair of old `FinEncoding`s, an old polynomial-time machine
  certificate is the same data as a new one for the encoding functions `ea.encode`, `eb.encode`
  (an `Equiv` that keeps the machine, the alphabet equivalences and the time polynomial).
* `legacyBitComputableEquiv`: the special case of the old and new `bitEncoding`.
* `randomizedTarget_iff_legacy`, `metricTarget_iff_legacy`: the 4.34.1 targets are equivalent to
  the transcribed 4.20.1 targets.
-/

universe u v

namespace KMeansHistory.Legacy420

/-- Mathlib 5c0c94b `Computability.Encoding` (verbatim). -/
structure Encoding (α : Type u) where
  /-- The alphabet of the encoding -/
  Γ : Type v
  /-- The encoding function -/
  encode : α → List Γ
  /-- The decoding function -/
  decode : List Γ → Option α
  /-- Decoding and encoding are inverses of each other. -/
  decode_encode : ∀ x, decode (encode x) = some x

/-- Mathlib 5c0c94b `Computability.FinEncoding` (verbatim). -/
structure FinEncoding (α : Type u) extends Encoding.{u, 0} α where
  /-- The alphabet of the encoding is finite -/
  ΓFin : Fintype Γ

/-- Mathlib 5c0c94b `Turing.EvalsTo` (verbatim). -/
structure EvalsTo {σ : Type*} (f : σ → Option σ) (a : σ) (b : Option σ) where
  /-- number of steps taken -/
  steps : ℕ
  evals_in_steps : (flip Bind.bind f)^[steps] a = b

/-- Mathlib 5c0c94b `Turing.EvalsToInTime` (verbatim). -/
structure EvalsToInTime {σ : Type*} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) extends
  EvalsTo f a b where
  steps_le_m : steps ≤ m

/-- Mathlib 5c0c94b `Turing.TM2OutputsInTime` (verbatim). -/
def TM2OutputsInTime (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀))
    (l' : Option (List (tm.Γ tm.k₁))) (m : ℕ) :=
  EvalsToInTime tm.step (Turing.initList tm l) ((Option.map (Turing.haltList tm)) l') m

/-- Mathlib 5c0c94b `Turing.TM2ComputableInPolyTime` (verbatim). -/
structure TM2ComputableInPolyTime {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β)
  (f : α → β) extends Turing.TM2ComputableAux ea.Γ eb.Γ where
  /-- a polynomial time function -/
  time : Polynomial ℕ
  /-- proof that this machine outputs `f` in at most `time(input.length)` steps -/
  outputsFun :
    ∀ a,
      TM2OutputsInTime tm (List.map inputAlphabet.invFun (ea.encode a))
        (Option.some ((List.map outputAlphabet.invFun) (eb.encode (f a))))
        (time.eval (ea.encode a).length)

/-- The 4.20.1 `KMeansHistory.bitEncoding` (verbatim). -/
def bitEncoding : FinEncoding (List Bool) where
  Γ := Bool
  ΓFin := inferInstance
  encode := id
  decode := some
  decode_encode _ := rfl

/-- The 4.20.1 text of `KMeansHistory.MetricKMeansTarget`, over the transcribed definitions. -/
def MetricKMeansTarget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : List Bool → List Bool,
    ∃ B : TM2ComputableInPolyTime bitEncoding bitEncoding f, (∀ a, Finite (B.tm.Γ a)) ∧
    ∀ I : MetricInput, let out := f I.encode
      let S := readMask I.n out
      out.length = I.n ∧ S ⊆ I.facilities ∧ S.card=I.k ∧
        ∀ O ⊆ I.facilities, O.card=I.k → (rationalCost I.d I.clients S:ℝ) ≤
          (1+8/Real.exp 1+ε)*(rationalCost I.d I.clients O:ℝ)

/-- The 4.20.1 text of `KMeansHistory.RandomizedMetricKMeansTarget`, over the transcribed
definitions. -/
def RandomizedMetricKMeansTarget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (coins : Polynomial ℕ) (run : List Bool → List Bool),
    ∃ B : TM2ComputableInPolyTime bitEncoding bitEncoding run,
      (∀ a, Finite (B.tm.Γ a)) ∧ ∀ I : MetricInput,
        let Seed := Fin (coins.eval I.encode.length) → Bool
        let out := fun s : Seed => run (frame I.encode ++ List.ofFn s)
        (∀ s, out s = [] ∨ I.goodKMeansMask ε (out s)) ∧
        2 * Fintype.card Seed ≤ 3 * (Finset.univ.filter (fun s : Seed => out s ≠ [])).card

/-! ## Equivalence -/

/-- Old and new `EvalsToInTime` are the same structure (same fields, same types). -/
def evalsToInTimeEquiv {σ : Type*} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) :
    EvalsToInTime f a b m ≃ StateTransition.EvalsToInTime f a b m where
  toFun h := ⟨⟨h.steps, h.evals_in_steps⟩, h.steps_le_m⟩
  invFun h := ⟨⟨h.steps, h.evals_in_steps⟩, h.steps_le_m⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Old and new `TM2OutputsInTime` are the same proposition-valued data. -/
def outputsInTimeEquiv (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀))
    (l' : Option (List (tm.Γ tm.k₁))) (m : ℕ) :
    TM2OutputsInTime tm l l' m ≃ Turing.TM2OutputsInTime tm l l' m :=
  evalsToInTimeEquiv _ _ _ _

/-- **Meaning preservation, general form.** For any old finite encodings `ea`, `eb`, an old
polynomial-time certificate for `f` is the same data as a new certificate for the encoding
functions `ea.encode`, `eb.encode` over the alphabets `ea.Γ`, `eb.Γ`. -/
def legacyComputableEquiv {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β) (f : α → β) :
    TM2ComputableInPolyTime ea eb f ≃ Turing.TM2ComputableInPolyTime ea.encode eb.encode f where
  toFun B := ⟨B.toTM2ComputableAux, B.time, fun a => outputsInTimeEquiv _ _ _ _ (B.outputsFun a)⟩
  invFun B := ⟨B.toTM2ComputableAux, B.time,
    fun a => (outputsInTimeEquiv _ _ _ _).symm (B.outputsFun a)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem legacyComputableEquiv_tm {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β)
    (f : α → β) (B : TM2ComputableInPolyTime ea eb f) :
    (legacyComputableEquiv ea eb f B).tm = B.tm := rfl

@[simp] theorem legacyComputableEquiv_symm_tm {α β : Type} (ea : FinEncoding α)
    (eb : FinEncoding β) (f : α → β) (B : Turing.TM2ComputableInPolyTime ea.encode eb.encode f) :
    ((legacyComputableEquiv ea eb f).symm B).tm = B.tm := rfl

@[simp] theorem legacyComputableEquiv_time {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β)
    (f : α → β) (B : TM2ComputableInPolyTime ea eb f) :
    (legacyComputableEquiv ea eb f B).time = B.time := rfl

/-- The old `bitEncoding` has alphabet `Bool` and encoding function the new `bitEncoding`. -/
theorem bitEncoding_Γ : bitEncoding.Γ = Bool := rfl

theorem bitEncoding_encode : bitEncoding.encode = KMeansHistory.bitEncoding := rfl

/-- **Meaning preservation for the encodings of the target.** -/
def legacyBitComputableEquiv (f : List Bool → List Bool) :
    TM2ComputableInPolyTime bitEncoding bitEncoding f ≃
      Turing.TM2ComputableInPolyTime KMeansHistory.bitEncoding KMeansHistory.bitEncoding f :=
  legacyComputableEquiv bitEncoding bitEncoding f

@[simp] theorem legacyBitComputableEquiv_tm (f : List Bool → List Bool)
    (B : TM2ComputableInPolyTime bitEncoding bitEncoding f) :
    (legacyBitComputableEquiv f B).tm = B.tm := rfl

@[simp] theorem legacyBitComputableEquiv_symm_tm (f : List Bool → List Bool)
    (B : Turing.TM2ComputableInPolyTime KMeansHistory.bitEncoding KMeansHistory.bitEncoding f) :
    ((legacyBitComputableEquiv f).symm B).tm = B.tm := rfl

/-- **The restated randomized target is equivalent to the 4.20.1 reading.** -/
theorem randomizedTarget_iff_legacy :
    KMeansHistory.RandomizedMetricKMeansTarget ↔ RandomizedMetricKMeansTarget := by
  constructor
  · intro h ε hε
    obtain ⟨coins, run, B, fin, good⟩ := h ε hε
    exact ⟨coins, run, (legacyBitComputableEquiv run).symm B, fin, good⟩
  · intro h ε hε
    obtain ⟨coins, run, B, fin, good⟩ := h ε hε
    exact ⟨coins, run, legacyBitComputableEquiv run B, fin, good⟩

/-- **The restated deterministic target is equivalent to the 4.20.1 reading.** -/
theorem metricTarget_iff_legacy :
    KMeansHistory.MetricKMeansTarget ↔ MetricKMeansTarget := by
  constructor
  · intro h ε hε
    obtain ⟨f, B, fin, good⟩ := h ε hε
    exact ⟨f, (legacyBitComputableEquiv f).symm B, fin, good⟩
  · intro h ε hε
    obtain ⟨f, B, fin, good⟩ := h ε hε
    exact ⟨f, legacyBitComputableEquiv f B, fin, good⟩

/-- The machine hypothesis of the target in the form OpenAI's `PolyComputes.toTM2` produces:
encodings `id`. This is definitionally the target's (`bitEncoding := id`). -/
def ofIdComputable {f : List Bool → List Bool} (B : Turing.TM2ComputableInPolyTime id id f) :
    Turing.TM2ComputableInPolyTime KMeansHistory.bitEncoding KMeansHistory.bitEncoding f := B

@[simp] theorem ofIdComputable_tm {f : List Bool → List Bool}
    (B : Turing.TM2ComputableInPolyTime id id f) : (ofIdComputable B).tm = B.tm := rfl

end KMeansHistory.Legacy420

#print axioms KMeansHistory.Legacy420.legacyComputableEquiv
#print axioms KMeansHistory.Legacy420.randomizedTarget_iff_legacy
#print axioms KMeansHistory.Legacy420.metricTarget_iff_legacy
#print axioms KMeansHistory.Legacy420.ofIdComputable
