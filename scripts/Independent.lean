import RandomizedMetricKMeansStatement

/- Rephrase the release theorem using client assignments, explicit bit counts
and bounded iteration of the very same machine. -/
namespace KMeansAudit
open KMeansHistory
open scoped BigOperators

theorem nn (I : MetricInput) (x y : Fin I.n) : 0 ≤ I.d x y := by
  have t := I.triangle x y x
  rw [I.diagonal, I.symmetry y x] at t
  linarith

theorem assigns (I : MetricInput) (S : Finset (Fin I.n)) (hs : S.card = I.k) :
    ∃ a : Fin I.n → Fin I.n, (∀ j, a j ∈ S) ∧
      (∑ j ∈ I.clients, I.d j (a j) ^ 2) = rationalCost I.d I.clients S ∧
      ∀ b : Fin I.n → Fin I.n, (∀ j ∈ I.clients, b j ∈ S) →
        rationalCost I.d I.clients S ≤ ∑ j ∈ I.clients, I.d j (b j) ^ 2 := by
  have h : S.Nonempty := Finset.card_pos.mp (hs.symm ▸ I.positive)
  have pick (j : Fin I.n) : ∃ i ∈ S, I.d j i = (S.image (I.d j)).min' (h.image _) :=
    Finset.mem_image.mp (Finset.min'_mem _ _)
  choose a ha he using pick
  refine ⟨a, ha, ?_, ?_⟩
  · rw [rationalCost, dite_eq_left h]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun x : ℚ => x ^ 2) (he j)
  · intro b hb
    rw [rationalCost, dite_eq_left h]
    refine Finset.sum_le_sum fun j hj => ?_
    have hl := Finset.min'_le (S.image (I.d j)) _ (Finset.mem_image_of_mem _ (hb j hj))
    rw [← he j] at hl ⊢
    exact pow_le_pow_left₀ (nn I j (a j)) hl 2

def Solution (I : MetricInput) (ε : ℝ) (w : List Bool) : Prop :=
  ∃ (S : Finset (Fin I.n)) (a : Fin I.n → Fin I.n),
    w = List.ofFn (fun j : Fin I.n => decide (j ∈ S)) ∧
    S ⊆ I.facilities ∧ S.card = I.k ∧ S.Nonempty ∧ (∀ j ∈ I.clients, a j ∈ S) ∧
    ∀ O ⊆ I.facilities, O.card ≤ I.k →
      ∀ b : Fin I.n → Fin I.n, (∀ j ∈ I.clients, b j ∈ O) →
        (∑ j ∈ I.clients, (I.d j (a j) : ℝ) ^ 2) ≤
          (1 + 8 / Real.exp 1 + ε) * ∑ j ∈ I.clients, (I.d j (b j) : ℝ) ^ 2

theorem good (I : MetricInput) (ε : ℝ) (hε : 0 < ε) (w : List Bool)
    (hw : I.goodKMeansMask ε w) : Solution I ε w := by
  let S := readMask I.n w
  obtain ⟨len, sub, card, bound⟩ := hw
  obtain ⟨a, ha, ea, _⟩ := assigns I S card
  refine ⟨S, a, ?_, sub, card, Finset.card_pos.mp (by rw [show S.card = I.k from card]; exact I.positive),
      (fun j _ => ha j), ?_⟩
  · apply List.ext_getElem
    · simpa using len
    · intro i hi hj
      simp [S,readMask,List.getElem?_eq_getElem hi]
  · intro O ho co b hb
    obtain ⟨P, op, pf, cp⟩ := Finset.exists_subsuperset_card_eq ho co I.capacity
    obtain ⟨_, _, _, lowest⟩ := assigns I P cp
    have H := (bound P pf cp).trans (mul_le_mul_of_nonneg_left
      (Rat.cast_le (K := ℝ) |>.mpr (lowest b (fun j hj => op (hb j hj)))) (by positivity))
    change (rationalCost I.d I.clients S : ℝ) ≤ _ at H
    rw [← ea] at H
    push_cast at H
    exact H

theorem audit (ε : ℝ) (hε : 0 < ε) :
    ∃ (bits time : Polynomial ℕ) (run : List Bool → List Bool)
      (B : Turing.TM2ComputableInPolyTime bitEncoding bitEncoding run),
      (∀ k, Finite (B.tm.Γ k)) ∧
      ∀ I : MetricInput,
        let n := I.encode.length
        let Seed := Fin (bits.eval n) → Bool
        ∃ winners : Finset Seed, winners.Nonempty ∧ 2 * 2 ^ bits.eval n ≤ 3 * winners.card ∧
          ∀ s : Seed,
            let input := frame I.encode ++ List.ofFn s
            let output := run input
            (∃ t ≤ time.eval n, (fun r : Option B.tm.Cfg => r.bind B.tm.step)^[t]
              (some (Turing.initList B.tm (input.map B.inputAlphabet.invFun))) =
              some (Turing.haltList B.tm (output.map B.outputAlphabet.invFun))) ∧
            (s ∈ winners ↔ output ≠ []) ∧ (s ∈ winners → Solution I ε output) := by
  classical
  obtain ⟨bits,run,B,fin,H⟩ := randomized_metric_kmeans ε hε
  refine ⟨bits, B.time.comp (2 * Polynomial.X + 1 + bits), run, B, fin, ?_⟩
  intro I
  let out := fun s : Fin (bits.eval I.encode.length) → Bool => run (frame I.encode ++ List.ofFn s)
  obtain ⟨all, count⟩ := H I
  refine ⟨Finset.univ.filter (fun s => out s ≠ []), ?_, ?_, ?_⟩
  · apply Finset.card_pos.mp
    have hpos : 0 < 2 * Fintype.card (Fin (bits.eval I.encode.length) → Bool) := by positivity
    exact Nat.pos_of_mul_pos_left (lt_of_lt_of_le hpos count)
  · simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using count
  · intro s
    let x := frame I.encode ++ List.ofFn s
    have ht := B.outputsFun x
    refine ⟨⟨ht.steps, ?_, ht.evals_in_steps⟩, ?_, ?_⟩
    · simpa [bitEncoding, x, frame_length, Polynomial.eval_comp] using ht.steps_le_m
    · exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    · intro h
      exact good I ε hε _ ((all s).resolve_left (Finset.mem_filter.mp h).2)

#print axioms audit
end KMeansAudit

namespace KMeansAudit
open KMeansHistory

/-- If the optimum is zero, every successful mask contains every client.
In particular the zero cost assigned to the empty set cannot help. -/
theorem zero_opt (I : MetricInput) (ε : ℝ) (w : List Bool)
    (hw : I.goodKMeansMask ε w) (O : Finset (Fin I.n)) (ho : O ⊆ I.facilities)
    (hk : O.card = I.k) (hz : rationalCost I.d I.clients O = 0) :
    I.clients ⊆ readMask I.n w := by
  obtain ⟨_, _, hc, bound⟩ := hw
  obtain ⟨a, ha, ea, _⟩ := assigns I _ hc
  have H := bound O ho hk
  rw [hz, Rat.cast_zero, mul_zero, ← ea] at H
  have H' : (∑ j ∈ I.clients, I.d j (a j) ^ 2) ≤ 0 := by exact_mod_cast H
  intro j hj
  have le : I.d j (a j) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun i => I.d i (a i) ^ 2)
      (fun i _ => sq_nonneg _) hj).trans H'
  have e : j = a j := I.separated j (a j) (by nlinarith)
  rw [e]
  exact ha j

#print axioms zero_opt
end KMeansAudit

namespace KMeansAudit
open KMeansHistory

theorem input_injective : Function.Injective MetricInput.encode := by
  intro I J h
  have E := congrArg decodeTable h
  rw [decodeTable_encode, decodeTable_encode, Option.some.injEq] at E
  cases I with
  | mk n d c f k hp hc hd hs ht hz =>
    cases J with
    | mk m d' c' f' k' hp' hc' hd' hs' ht' hz' =>
      dsimp only [MetricInput.matrix] at E
      have hn := congrArg Decoded.n E
      change n = m at hn
      subst m
      simp only [Decoded.mk.injEq, heq_eq_eq, true_and] at E
      obtain ⟨rfl,rfl,rfl,r⟩ := E
      have he : d = d' := by
        funext i
        exact List.ofFn_injective (congrFun (List.ofFn_injective r) i)
      subst d'
      rfl

theorem joint_injective {b : ℕ} (I J : MetricInput) (s t : Fin b → Bool)
    (h : frame I.encode ++ List.ofFn s = frame J.encode ++ List.ofFn t) :
    I = J ∧ s = t := by
  have E := congrArg unframe h
  rw [unframe_frame, unframe_frame, Option.some.injEq, Prod.mk.injEq] at E
  exact ⟨input_injective E.1, List.ofFn_injective E.2⟩

#print axioms joint_injective
end KMeansAudit
