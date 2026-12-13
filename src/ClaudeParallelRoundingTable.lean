import RandomRoundWork
import OpenRandomGraphWidth
import OpenRandomPhysicalTriggerWidth
import OpenRandomRatSumWidth
import OpenRandomRatMulWidth
import OpenRandomRatInvWidth
import OpenRandomClippedWidth
import OpenRandomClipTotalDen
import OpenRandomClipTotalNum
import OpenRandomInterpolationBits
import RandomizedInput

/-!
# Denominator widths of the complete physical transition table

`orderedRound` (formal-physical/OrderedRound.lean) enumerates one physical round: a graph is
drawn from the compressed graph law, then a trigger sample is drawn from the mixed trigger law
computed on that realized graph, then the state is updated deterministically. This file bounds
the reduced denominator of every row (atom weight) of that complete table. It starts from the
parameters `orderedRound` receives: the state, the geometry (rational distances), the clock
(`τ`, `p`, `φ`), the number `Δ` of copies per site and the threshold rule.

* Graph rows. Every incoming-edge probability computed by `pivotNode` has a denominator of width
  `nodeWidth` (`node_den`, via `trial_den` and `random_clipped_width`), so the graph law has a
  common scale of width `graphWidth` (`graph_scale`, via `random_graph_width`). `pivotNode` calls
  `KMeansPivot.node`, which differs from `KMeansTargetLaw.targetNode` only in its zero-radius
  branch (ordered tie padding, values `0` or `1`), so `node_den` repeats the argument of
  `random_node_input_width` for the sampler that is actually used. `knot_bits` and `trial_den`
  restate `random_radius_knot_bits` and `random_radius_trial_den` with the same exponents, using
  the model-checked rational width lemmas instead of the OpenAI height library, so that this file
  does not import all of Mathlib.
* Trigger rows. For each realized graph `G` the mixed trigger law has its own common scale `D_G`
  (`trigger_scale`, via `random_physical_trigger_width`). The scales `D_G` differ between graphs:
  they depend on the balanced and unbalanced sets of `G`, on the threshold chosen for `G`, and
  on which actions receive the boost. Every `D_G` is nevertheless bounded by one power of two,
  because `G` has at most `u` balanced sources and `u*(u+1)` unbalanced actions, where
  `u = Fintype.card F * Δ` is the number of possible copies.
* A row of the complete table has weight `g * (t * 1)`, with `g` a graph weight and `t` a
  weight of the trigger law of that same graph. Its reduced denominator divides
  `den g * den t` (`random_bind_width`). No common scale across graphs is assumed. Separately,
  `orderedRound_common_scale` multiplies the graph-dependent scales together and obtains one
  common scale for the whole table, with an explicit width.

All results here bound reduced denominators, bit widths or bit counts of one ticket block.
None of them is a bound on binary machine steps.
-/

set_option autoImplicit false

namespace KMeansPhysicalCopies
namespace RoundingTable
open KMeansHistory

/-! ### Explicit widths -/

/-- Width of every candidate inverse radius of the exact radius search on `c` sources when
distances, the taper and the degree have width at most `w`. This is the exponent of
`KMeansTargetLaw.random_radius_trial_den`. -/
def trialWidth (c w : ℕ) : ℕ :=
  32*(8*(c+2)*(w+2) + c*(w+8*(c+2)*(w+2)+w) + c + w + 2 + 1)

/-- Width of one incoming-edge probability returned by the node sampler on `c` sources when
distances, the taper and the degree have width at most `w`. This is the exponent of
`KMeansTargetLaw.random_node_input_width`. -/
def nodeWidth (c w : ℕ) : ℕ := w + trialWidth c w + w

/-- Width of the common scale of the graph law on `c` copies with `b`-bit edge marginals.
This is the exponent of `KMeansPivot.random_graph_width`. -/
def graphWidth (c b : ℕ) : ℕ := c*(c*b+2*((1+c*c)^2+1)^2)

/-- Width of one compressed trigger branch with `t` candidates. This is the function `W` of
`random_physical_trigger_width`. -/
def branchWidth (x y t : ℕ) : ℕ := t*(x+y+2*((1+t)^4+1)^2)

/-- Uniform width of the mixed trigger law of any realized graph on `u` possible copies:
at most `u` balanced sources and at most `u*(u+1)` unbalanced actions. -/
def triggerWidth (u x y : ℕ) : ℕ := 1 + branchWidth x y u + branchWidth x y (u*(u+1))

/-- Width of every row of the complete graph-then-trigger table. -/
def rowWidth (u w x y : ℕ) : ℕ := graphWidth u (nodeWidth u w) + triggerWidth u x y

theorem nodeWidth_mono (w : ℕ) {c u : ℕ} (h : c ≤ u) : nodeWidth c w ≤ nodeWidth u w := by
  unfold nodeWidth trialWidth
  gcongr

theorem graphWidth_mono (b : ℕ) {c u : ℕ} (h : c ≤ u) : graphWidth c b ≤ graphWidth u b := by
  unfold graphWidth
  gcongr

theorem branchWidth_mono (x y : ℕ) {s t : ℕ} (h : s ≤ t) :
    branchWidth x y s ≤ branchWidth x y t := by
  unfold branchWidth
  gcongr

/-! ### Reduced denominators from integer scales -/

/-- If `D*q` is an integer for a positive natural number `D`, then `q.den ≤ D`. -/
theorem den_le_of_scale (q : ℚ) (a : ℤ) (D : ℕ) (pos : 0 < D) (integral : (a:ℚ) = D*q) :
    q.den ≤ D := by
  have eq : q = Rat.divInt a D := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
    apply (eq_div_iff (by exact_mod_cast pos.ne' : (D:ℚ) ≠ 0)).mpr
    rw [mul_comm]
    exact integral.symm
  have hh := Rat.den_dvd a (D:ℤ)
  rw [← eq] at hh
  exact Nat.le_of_dvd pos (Int.natCast_dvd_natCast.mp hh)

/-! ### The exact radius search -/

/-- Numerator and denominator width of every breakpoint used by the radius search. Same bound
as `random_radius_knot_bits`. -/
theorem knot_bits {X : Type*} (S : Finset X) (d : X → ℚ) (τ : ℚ) (B : ℕ)
    (hd : ∀ i ∈ S, (d i).num.natAbs ≤ 2^B ∧ (d i).den ≤ 2^B)
    (ht : τ.num.natAbs ≤ 2^B ∧ τ.den ≤ 2^B) (v : ℚ) (hv : v ∈ KMeansTargetLaw.knots S d τ) :
    v.num.natAbs ≤ 2^(8*(S.card+2)*(B+2)) ∧ v.den ≤ 2^(8*(S.card+2)*(B+2)) := by
  have grow {q : ℚ} {e f : ℕ} (h : q.num.natAbs ≤ 2^e ∧ q.den ≤ 2^e) (le : e ≤ f) :
      q.num.natAbs ≤ 2^f ∧ q.den ≤ 2^f :=
    ⟨h.1.trans (Nat.pow_le_pow_right (by decide) le),
      h.2.trans (Nat.pow_le_pow_right (by decide) le)⟩
  have add {x y : ℚ} {a b : ℕ} (hx : x.num.natAbs ≤ 2^a ∧ x.den ≤ 2^a)
      (hy : y.num.natAbs ≤ 2^b ∧ y.den ≤ 2^b) :
      (x+y).num.natAbs ≤ 2^(a+b+1) ∧ (x+y).den ≤ 2^(a+b+1) := by
    have ny : (-y).num.natAbs ≤ 2^b ∧ (-y).den ≤ 2^b := by
      rw [Rat.num_neg_eq_neg_num, Int.natAbs_neg, Rat.den_neg_eq_den]
      exact hy
    have h := KMeansTargetLaw.random_rat_sub_width x (-y) a b hx ny
    rw [sub_neg_eq_add] at h
    exact h
  have one : (1:ℚ).num.natAbs ≤ 2^0 ∧ (1:ℚ).den ≤ 2^0 := ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  have two : (2:ℚ).num.natAbs ≤ 2^1 ∧ (2:ℚ).den ≤ 2^1 := ⟨Nat.le_refl 2, Nat.one_le_two_pow⟩
  have large : S.card*(B+1) + (2*B+6) ≤ 8*(S.card+2)*(B+2) := by
    nlinarith only [Nat.zero_le (S.card*B), Nat.zero_le S.card, Nat.zero_le B]
  have sumd := KMeansTargetLaw.random_rat_sum_width S d B hd
  have suminv := KMeansTargetLaw.random_rat_sum_width S (fun i => (d i)⁻¹) B
    (fun i hi => KMeansTargetLaw.random_rat_inv_width (d i) B (hd i hi))
  rcases Finset.mem_insert.mp hv with rfl | hv
  · have h : (1/(2*(1+∑ i ∈ S, d i))).num.natAbs ≤ 2^(1+(0+S.card*(B+1)+1)) ∧
        (1/(2*(1+∑ i ∈ S, d i))).den ≤ 2^(1+(0+S.card*(B+1)+1)) := by
      rw [one_div]
      exact KMeansTargetLaw.random_rat_inv_width _ _
        (KMeansTargetLaw.random_rat_mul_width _ _ _ _ two (add one sumd))
    exact grow h (by omega)
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact grow (add one suminv) (by omega)
  rcases Finset.mem_union.mp hv with left | right
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp left
    have h : ((1-τ)/d i).num.natAbs ≤ 2^(0+B+1+B) ∧ ((1-τ)/d i).den ≤ 2^(0+B+1+B) := by
      rw [div_eq_mul_inv]
      exact KMeansTargetLaw.random_rat_mul_width _ _ _ _
        (KMeansTargetLaw.random_rat_sub_width 1 τ 0 B one ht)
        (KMeansTargetLaw.random_rat_inv_width (d i) B (hd i hi))
    exact grow h (by omega)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp right
    have h : (1/d i).num.natAbs ≤ 2^B ∧ (1/d i).den ≤ 2^B := by
      rw [one_div]
      exact KMeansTargetLaw.random_rat_inv_width (d i) B (hd i hi)
    exact grow h (by omega)

/-- Width of every candidate inverse radius computed by the exact radius search. Same bound as
`random_radius_trial_den`; the proof is the same with `knot_bits` for the breakpoints. -/
theorem trial_den {X : Type*} (S : Finset X) (d : X → ℚ) (τ : ℚ) (k B : ℕ)
    (hd : ∀ i ∈ S, (d i).num.natAbs ≤ 2^B ∧ (d i).den ≤ 2^B)
    (ht : τ.num.natAbs ≤ 2^B ∧ τ.den ≤ 2^B) (htpos : 0 < τ) (hk : k ≤ 2^B)
    (v : ℚ) (hv : v ∈ KMeansTargetLaw.radiusTrials S d τ k) :
    v.den ≤ 2^(trialWidth S.card B) := by
  let K := 8*(S.card+2)*(B+2)
  let M := K + S.card*(B+K+B) + S.card + B + 2
  have grow {q : ℚ} {u w : ℕ} (h : q.num.natAbs ≤ 2^u ∧ q.den ≤ 2^u) (le : u ≤ w) :
      q.num.natAbs ≤ 2^w ∧ q.den ≤ 2^w :=
    ⟨h.1.trans (Nat.pow_le_pow_right (by decide) le),
      h.2.trans (Nat.pow_le_pow_right (by decide) le)⟩
  have endpoint (z : ℚ) (hz : z ∈ KMeansTargetLaw.knots S d τ) :
      z.num.natAbs ≤ 2^K ∧ z.den ≤ 2^K :=
    knot_bits S d τ B hd ht z hz
  have weight (z : ℚ) (hz : z ∈ KMeansTargetLaw.knots S d τ) :
      (KMeansTargetLaw.incomingTotal S d τ z).num.natAbs ≤ 2^M ∧
        (KMeansTargetLaw.incomingTotal S d τ z).den ≤ 2^M := by
    have clipped (i : X) (hi : i ∈ S) :=
      KMeansTargetLaw.random_clipped_width τ (d i) z htpos B K B (hd i hi).2 (endpoint z hz).2 ht.1
    have den := KMeansTargetLaw.random_clip_total_den S d τ z (B+K+B) clipped
    have num := KMeansTargetLaw.random_clip_total_num S d τ z _ den
    exact ⟨num.trans (Nat.pow_le_pow_right (by decide) (by dsimp [M]; omega)),
      den.trans (Nat.pow_le_pow_right (by decide) (by dsimp [M]; omega))⟩
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  apply (KMeansTargetLaw.random_interpolation_bits S d τ k M a b
    (hk.trans (Nat.pow_le_pow_right (by decide) (by dsimp [M]; omega))) ?_).2
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact grow (endpoint _ ha) (by dsimp [M]; omega)
  · exact grow (endpoint _ hb) (by dsimp [M]; omega)
  · exact weight _ ha
  · exact weight _ hb

/-! ### The node sampler: incoming-edge probabilities of the graph -/

/-- Every incoming-edge probability returned by the actual node sampler `KMeansPivot.node`
(used by `pivotNode`, hence by `orderedGraph`) has a bounded reduced denominator. On the
zero-radius branch every value is `0` or `1`. On the positive-radius branch the value is a
clipped marginal at the largest verified radius trial. -/
theorem node_den {X : Type*} {instX : LinearOrder X} (S own : Finset X) (d : X → ℚ) (τ : ℚ)
    (k w : ℕ) (hd : ∀ i ∈ S, (d i).num.natAbs ≤ 2^w ∧ (d i).den ≤ 2^w)
    (ht : τ.num.natAbs ≤ 2^w ∧ τ.den ≤ 2^w) (htpos : 0 < τ) (hk : k ≤ 2^w)
    (i : X) (hi : i ∈ S) :
    ((KMeansPivot.node S own d τ k).2 i).den ≤ 2^(nodeWidth S.card w) := by
  have one : 1 ≤ 2^(nodeWidth S.card w) := Nat.one_le_two_pow
  have trial : ∀ v ∈ KMeansTargetLaw.radiusTrials S d τ k, v.den ≤ 2^(trialWidth S.card w) :=
    fun v hv => trial_den S d τ k w hd ht htpos hk v hv
  unfold KMeansPivot.node
  dsimp only
  split
  · dsimp only
    split <;> exact one
  · split
    · apply KMeansTargetLaw.random_clipped_width τ (d i) _ htpos w (trialWidth S.card w) w
        (hd i hi).2 _ ht.1
      apply trial
      exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).1
    · exact one

/-! ### The graph law -/

/-- Common scale of the graph law computed by `KMeansPivot.graph` on targets and sources `T`,
given `b`-bit incoming-edge probabilities. -/
theorem graph_scale {I : Type*} {instI : LinearOrder I} {instII : LinearOrder (I × I)}
    (T : Finset I) (k b c : ℕ) (q : I → I → ℚ)
    (bounds : ∀ i ∈ T, ∀ h ∈ T, 0 ≤ q i h ∧ q i h ≤ 1) (total : ∀ i ∈ T, ∑ h ∈ T, q i h = k)
    (size : T.card ≤ c) (bits : ∀ i ∈ T, ∀ h ∈ T, (q i h).den ≤ 2^b) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(graphWidth c b) ∧
      ∀ a ∈ (KMeansPivot.graph T T k q bounds total).val, ∃ z : ℤ, (z:ℚ) = (D:ℚ)*a.1 := by
  obtain ⟨D, hD, hDle, hint⟩ := KMeansPivot.random_graph_width T T k b q bounds total bits
  exact ⟨D, hD, Nat.le_trans hDle (Nat.pow_le_pow_right (by decide) (graphWidth_mono b size)),
    hint⟩

/-- Row denominators of the graph law. -/
theorem graph_den {I : Type*} {instI : LinearOrder I} {instII : LinearOrder (I × I)}
    (T : Finset I) (k b c : ℕ) (q : I → I → ℚ)
    (bounds : ∀ i ∈ T, ∀ h ∈ T, 0 ≤ q i h ∧ q i h ≤ 1) (total : ∀ i ∈ T, ∑ h ∈ T, q i h = k)
    (size : T.card ≤ c) (bits : ∀ i ∈ T, ∀ h ∈ T, (q i h).den ≤ 2^b) :
    ∀ a ∈ (KMeansPivot.graph T T k q bounds total).val, a.1.den ≤ 2^(graphWidth c b) := by
  intro a ha
  obtain ⟨D, hD, hDle, hint⟩ :=
    graph_scale (instI := instI) (instII := instII) T k b c q bounds total size bits
  obtain ⟨z, hz⟩ := hint a ha
  exact Nat.le_trans (den_le_of_scale a.1 z D hD hz) hDle

/-! ### The trigger law of one realized graph -/

/-- Common scale of the mixed trigger law computed on one realized graph `G`. The scale itself
depends on `G` and on the threshold `B`; its width is bounded in terms of the number of possible
copies only. The base probability `p` and the boost `φ` enter through their reduced
denominators. -/
theorem trigger_scale {F : Type*} {Δ : ℕ} {instC : LinearOrder (Copy F Δ)}
    {instA : LinearOrder (Action F Δ)} [Fintype F]
    (A : Finset (Copy F Δ)) (G : Graph F Δ) (B p φ : ℚ)
    (pn : 0 ≤ p) (hn : 0 ≤ φ) (legal : p*(1+φ) ≤ 1) (x y : ℕ)
    (hx : p.den ≤ 2^x) (hy : φ.den ≤ 2^y) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(triggerWidth (Fintype.card F*Δ) x y) ∧
      ∀ a ∈ mixBranches (pivotBranches A G B p φ pn hn legal).val.1
          (pivotBranches A G B p φ pn hn legal).val.2, ∃ z : ℤ, (z:ℚ) = (D:ℚ)*a.1 := by
  obtain ⟨D, hD, hDle, hint⟩ := random_physical_trigger_width A G B p φ pn hn legal
    p.den φ.den x y p.num φ.num p.den_pos φ.den_pos hx hy
    (Rat.den_mul_eq_num p).symm (Rat.den_mul_eq_num φ).symm
  have bc : (balanced A G).card ≤ Fintype.card F*Δ := by
    simpa [Copy] using Finset.card_le_univ (balanced A G)
  have uc : (unbalanced A G B).card ≤ Fintype.card F*Δ*(Fintype.card F*Δ+1) := by
    simpa [Action, Copy] using Finset.card_le_univ (unbalanced A G B)
  have wide : 1 + branchWidth x y (balanced A G).card + branchWidth x y (unbalanced A G B).card ≤
      triggerWidth (Fintype.card F*Δ) x y :=
    Nat.add_le_add (Nat.add_le_add_left (branchWidth_mono x y bc) 1) (branchWidth_mono x y uc)
  exact ⟨D, hD, Nat.le_trans hDle (Nat.pow_le_pow_right (by decide) wide), hint⟩

/-- Row denominators of the mixed trigger law of one realized graph. -/
theorem trigger_den {F : Type*} {Δ : ℕ} {instC : LinearOrder (Copy F Δ)}
    {instA : LinearOrder (Action F Δ)} [Fintype F]
    (A : Finset (Copy F Δ)) (G : Graph F Δ) (B p φ : ℚ)
    (pn : 0 ≤ p) (hn : 0 ≤ φ) (legal : p*(1+φ) ≤ 1) (x y : ℕ)
    (hx : p.den ≤ 2^x) (hy : φ.den ≤ 2^y) :
    ∀ a ∈ mixBranches (pivotBranches A G B p φ pn hn legal).val.1
        (pivotBranches A G B p φ pn hn legal).val.2,
      a.1.den ≤ 2^(triggerWidth (Fintype.card F*Δ) x y) := by
  intro a ha
  obtain ⟨D, hD, hDle, hint⟩ :=
    trigger_scale (instC := instC) (instA := instA) A G B p φ pn hn legal x y hx hy
  obtain ⟨z, hz⟩ := hint a ha
  exact Nat.le_trans (den_le_of_scale a.1 z D hD hz) hDle

/-! ### Composing the two draws -/

/-- A conditional draw followed by a deterministic update keeps the row denominators. -/
theorem bind_start_den {σ υ : Type*} (L : KMeansHistory.Law σ) (f : σ → υ) (C : ℕ)
    (h : ∀ a ∈ L.atoms, a.1.den ≤ 2^C) :
    ∀ b ∈ (KMeansHistory.bind L (fun w => KMeansHistory.start (f w))).atoms, b.1.den ≤ 2^C := by
  intro b hb
  have last : ∀ a ∈ L.atoms, ∀ e ∈ ((fun w => KMeansHistory.start (f w)) a.2).atoms,
      e.1.den ≤ 2^0 := by
    intro _ _ e he
    obtain rfl := List.mem_singleton.mp he
    exact Nat.le_refl 1
  have key := random_bind_width L (fun w => KMeansHistory.start (f w)) C 0 h last b hb
  rw [Nat.add_zero] at key
  exact key

/-- **Row denominators of the complete transition table.** For every state, geometry, clock
and threshold rule, every row of the graph-then-trigger table computed by `orderedRound` has
reduced denominator at most `2^(rowWidth u w x y)`, where `u = Fintype.card F * Δ` is the number
of possible copies, `w` bounds the widths of the distances, of the taper `τ` and of `Δ`, and
`x`, `y` bound the widths of the denominators of `p` and `φ`. The bound is uniform over the
realized graphs, although the trigger laws of different graphs have different scales. -/
theorem orderedRound_row_den {F C : Type*} {Δ : ℕ} [LinearOrder F] [Fintype F]
    (s : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F C Δ → Graph F Δ → ℚ) (w x y : ℕ)
    (hd : ∀ a b : F, (geom.d a b).num.natAbs ≤ 2^w ∧ (geom.d a b).den ≤ 2^w)
    (ht : clock.τ.num.natAbs ≤ 2^w ∧ clock.τ.den ≤ 2^w) (hk : Δ ≤ 2^w)
    (hx : clock.p.den ≤ 2^x) (hy : clock.φ.den ≤ 2^y) :
    ∀ z ∈ (orderedRound s geom clock threshold).atoms,
      z.1.den ≤ 2^(rowWidth (Fintype.card F*Δ) w x y) := by
  have card : s.active.card ≤ Fintype.card F*Δ := by
    simpa [Copy] using Finset.card_le_univ s.active
  intro z hz
  unfold orderedRound at hz
  refine random_bind_width _ _ (graphWidth (Fintype.card F*Δ) (nodeWidth (Fintype.card F*Δ) w))
    (triggerWidth (Fintype.card F*Δ) x y) ?_ ?_ z hz
  · refine graph_den s.active Δ (nodeWidth (Fintype.card F*Δ) w) (Fintype.card F*Δ) _ ?_ ?_
      card ?_
    · exact fun i _ h hh => ((orderedNode_spec s.active geom clock s.mass i).2.2.2 h hh).1
    · exact fun i _ => (orderedNode_spec s.active geom clock s.mass i).2.1
    intro i _ h hh
    exact Nat.le_trans
      (node_den s.active _ _ clock.τ Δ w (fun j _ => hd i.1 j.1) ht clock.taper.1 hk h hh)
      (Nat.pow_le_pow_right (by decide) (nodeWidth_mono w card))
  · intro a _ b hb
    refine bind_start_den _ _ (triggerWidth (Fintype.card F*Δ) x y) ?_ b hb
    exact trigger_den s.active a.2 _ clock.p clock.φ clock.nonnegative clock.boost.1 clock.legal
      x y hx hy

/-- **Bits of one ticket block of a physical round.** Specializes `conditional_block_width`
to the complete table of `orderedRound`, with the row count `8*(u+1)^12` of `orderedRound_rows`
and the row width of `orderedRound_row_den`. -/
theorem orderedRound_block_bits {F C : Type*} {Δ : ℕ} [LinearOrder F] [Fintype F]
    (s : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F C Δ → Graph F Δ → ℚ) (w x y : ℕ)
    (hd : ∀ a b : F, (geom.d a b).num.natAbs ≤ 2^w ∧ (geom.d a b).den ≤ 2^w)
    (ht : clock.τ.num.natAbs ≤ 2^w ∧ clock.τ.den ≤ 2^w) (hk : Δ ≤ 2^w)
    (hx : clock.p.den ≤ 2^x) (hy : clock.φ.den ≤ 2^y) :
    Nat.log2 (ticketDen (orderedRound s geom clock threshold)) + 1 ≤
      8*(Fintype.card F*Δ+1)^12 * rowWidth (Fintype.card F*Δ) w x y + 1 :=
  conditional_block_width _ _ _ (orderedRound_rows s geom clock threshold)
    (orderedRound_row_den s geom clock threshold w x y hd ht hk hx hy)

/-! ### Widths read off from the encoded parameters -/

/-- Largest binary length (in the input format `ratWord`) of a distance entry of the geometry. -/
def distanceWidth {F : Type*} [Fintype F] (geom : Geometry F) : ℕ :=
  Finset.univ.sup fun ab : F × F => (ratWord (geom.d ab.1 ab.2)).length

/-- One width covering the encoded distances, the encoded taper and the encoded degree `Δ`. -/
def samplerWidth {F : Type*} [Fintype F] {Δ : ℕ} (geom : Geometry F) (clock : Clock Δ) : ℕ :=
  max (distanceWidth geom) (max (ratWord clock.τ).length (Computability.encodeNat Δ).length)

theorem samplerWidth_spec {F : Type*} [Fintype F] {Δ : ℕ} (geom : Geometry F) (clock : Clock Δ) :
    (∀ a b : F, (geom.d a b).num.natAbs ≤ 2^(samplerWidth geom clock) ∧
      (geom.d a b).den ≤ 2^(samplerWidth geom clock)) ∧
    (clock.τ.num.natAbs ≤ 2^(samplerWidth geom clock) ∧
      clock.τ.den ≤ 2^(samplerWidth geom clock)) ∧
    Δ ≤ 2^(samplerWidth geom clock) := by
  have up {n m : ℕ} (h : n ≤ m) : 2^n ≤ 2^m := Nat.pow_le_pow_right (by decide) h
  refine ⟨fun a b => ?_, ?_, ?_⟩
  · have le : (ratWord (geom.d a b)).length ≤ samplerWidth geom clock :=
      le_trans (Finset.le_sup (f := fun ab : F × F => (ratWord (geom.d ab.1 ab.2)).length)
        (Finset.mem_univ (a, b))) (le_max_left _ _)
    exact ⟨(rat_fits_encoding _).1.trans (up le), (rat_fits_encoding _).2.trans (up le)⟩
  · have le : (ratWord clock.τ).length ≤ samplerWidth geom clock :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    exact ⟨(rat_fits_encoding _).1.trans (up le), (rat_fits_encoding _).2.trans (up le)⟩
  · have le : (Computability.encodeNat Δ).length ≤ samplerWidth geom clock :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    exact (nat_fits_encoding Δ).le.trans (up le)

/-- Row bound with all widths computed from the encoded parameters; no input hypotheses. -/
theorem orderedRound_row_den_encoded {F C : Type*} {Δ : ℕ} [LinearOrder F] [Fintype F]
    (s : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F C Δ → Graph F Δ → ℚ) :
    ∀ z ∈ (orderedRound s geom clock threshold).atoms,
      z.1.den ≤ 2^(rowWidth (Fintype.card F*Δ) (samplerWidth geom clock)
        (ratWord clock.p).length (ratWord clock.φ).length) := by
  obtain ⟨hd, ht, hk⟩ := samplerWidth_spec geom clock
  exact orderedRound_row_den s geom clock threshold _ _ _ hd ht hk
    (rat_fits_encoding clock.p).2 (rat_fits_encoding clock.φ).2

/-- Block bound with all widths computed from the encoded parameters; no input hypotheses. -/
theorem orderedRound_block_bits_encoded {F C : Type*} {Δ : ℕ} [LinearOrder F] [Fintype F]
    (s : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F C Δ → Graph F Δ → ℚ) :
    Nat.log2 (ticketDen (orderedRound s geom clock threshold)) + 1 ≤
      8*(Fintype.card F*Δ+1)^12 * rowWidth (Fintype.card F*Δ) (samplerWidth geom clock)
        (ratWord clock.p).length (ratWord clock.φ).length + 1 := by
  obtain ⟨hd, ht, hk⟩ := samplerWidth_spec geom clock
  exact orderedRound_block_bits s geom clock threshold _ _ _ hd ht hk
    (rat_fits_encoding clock.p).2 (rat_fits_encoding clock.φ).2

/-- In the selection pipeline (`MetricInput.orderedChoice`) the geometry reads the input
matrix: `geom.d a b = I.d (site a) (site b)` holds by definition there. Then every distance
entry fits in the length of the encoded input. -/
theorem input_distance_width {F : Type*} (I : MetricInput) (site : F → Fin I.n)
    (geom : Geometry F) (hg : ∀ a b, geom.d a b = I.d (site a) (site b)) (a b : F) :
    (geom.d a b).num.natAbs ≤ 2^I.encode.length ∧ (geom.d a b).den ≤ 2^I.encode.length := by
  rw [hg]
  have le := I.cell_width (site a) (site b)
  exact ⟨(rat_fits_encoding _).1.trans (Nat.pow_le_pow_right (by decide) le),
    (rat_fits_encoding _).2.trans (Nat.pow_le_pow_right (by decide) le)⟩

/-- Block bound for a geometry read from an encoded metric input `I`, as in
`MetricInput.orderedChoice`. The distance width is the input length `I.encode.length`; the
clock and `Δ` contribute the lengths of their encodings, which depend only on the accuracy. -/
theorem orderedRound_block_bits_input {F C : Type*} {Δ : ℕ} [LinearOrder F] [Fintype F]
    (I : MetricInput) (site : F → Fin I.n)
    (s : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F C Δ → Graph F Δ → ℚ) (hg : ∀ a b, geom.d a b = I.d (site a) (site b)) :
    Nat.log2 (ticketDen (orderedRound s geom clock threshold)) + 1 ≤
      8*(Fintype.card F*Δ+1)^12 *
        rowWidth (Fintype.card F*Δ)
          (max I.encode.length (max (ratWord clock.τ).length (Computability.encodeNat Δ).length))
          (ratWord clock.p).length (ratWord clock.φ).length + 1 := by
  have up {n m : ℕ} (h : n ≤ m) : 2^n ≤ 2^m := Nat.pow_le_pow_right (by decide) h
  refine orderedRound_block_bits s geom clock threshold _ _ _ ?_ ?_ ?_
    (rat_fits_encoding clock.p).2 (rat_fits_encoding clock.φ).2
  · intro a b
    have h := input_distance_width I site geom hg a b
    exact ⟨h.1.trans (up (le_max_left _ _)), h.2.trans (up (le_max_left _ _))⟩
  · have le : (ratWord clock.τ).length ≤
        max I.encode.length (max (ratWord clock.τ).length (Computability.encodeNat Δ).length) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    exact ⟨(rat_fits_encoding _).1.trans (up le), (rat_fits_encoding _).2.trans (up le)⟩
  · have le : (Computability.encodeNat Δ).length ≤
        max I.encode.length (max (ratWord clock.τ).length (Computability.encodeNat Δ).length) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    exact (nat_fits_encoding Δ).le.trans (up le)

/-! ### One common scale for the whole table -/

/-- The conditional laws attached to the rows of a list have one common scale: the product of
their individual scales, which may all differ. -/
theorem conditional_common_scale {σ τ : Type*} (next : σ → KMeansHistory.Law τ) (C : ℕ)
    (xs : List (ℚ × σ))
    (inner : ∀ a ∈ xs, ∃ D : ℕ, 0 < D ∧ D ≤ 2^C ∧
      ∀ b ∈ (next a.2).atoms, ∃ z : ℤ, (z:ℚ) = (D:ℚ)*b.1) :
    ∃ P : ℕ, 0 < P ∧ P ≤ 2^(C*xs.length) ∧
      ∀ a ∈ xs, ∀ b ∈ (next a.2).atoms, ∃ z : ℤ, (z:ℚ) = (P:ℚ)*b.1 := by
  induction xs with
  | nil =>
    refine ⟨1, Nat.one_pos, ?_, ?_⟩
    · simp
    · intro a ha
      simp at ha
  | cons a xs ih =>
    obtain ⟨Da, hpos, hcap, hint⟩ := inner a (List.mem_cons_self ..)
    obtain ⟨P, ppos, pcap, pint⟩ := ih (fun a' ha' => inner a' (List.mem_cons_of_mem a ha'))
    refine ⟨Da*P, Nat.mul_pos hpos ppos, ?_, ?_⟩
    · rw [List.length_cons, Nat.mul_add, Nat.mul_one, pow_add]
      calc Da*P ≤ 2^C*2^(C*xs.length) := Nat.mul_le_mul hcap pcap
        _ = 2^(C*xs.length)*2^C := Nat.mul_comm _ _
    · intro a' ha' b hb
      rcases List.mem_cons.mp ha' with rfl | ha'
      · obtain ⟨z, hz⟩ := hint b hb
        refine ⟨z*(P:ℤ), ?_⟩
        push_cast
        rw [hz]
        ring
      · obtain ⟨z, hz⟩ := pint a' ha' b hb
        refine ⟨(Da:ℤ)*z, ?_⟩
        push_cast
        rw [hz]
        ring

/-- A first draw with common scale of width `B`, followed by conditional draws whose common
scales have width at most `C` but may differ between the rows of the first draw, followed by a
deterministic update. The whole table has one common scale of width `B + C*R`, where `R` bounds
the number of rows of the first draw. -/
theorem staged_common_scale {σ τ υ : Type*} (L : KMeansHistory.Law σ)
    (next : σ → KMeansHistory.Law τ) (f : σ → τ → υ) (B C R : ℕ) (rows : L.atoms.length ≤ R)
    (outer : ∃ D : ℕ, 0 < D ∧ D ≤ 2^B ∧ ∀ a ∈ L.atoms, ∃ z : ℤ, (z:ℚ) = (D:ℚ)*a.1)
    (inner : ∀ a ∈ L.atoms, ∃ D : ℕ, 0 < D ∧ D ≤ 2^C ∧
      ∀ b ∈ (next a.2).atoms, ∃ z : ℤ, (z:ℚ) = (D:ℚ)*b.1) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(B + C*R) ∧
      ∀ z ∈ (KMeansHistory.bind L (fun G => KMeansHistory.bind (next G)
          (fun w => KMeansHistory.start (f G w)))).atoms,
        ∃ v : ℤ, (v:ℚ) = (D:ℚ)*z.1 := by
  obtain ⟨Dg, gpos, gcap, gint⟩ := outer
  obtain ⟨P, ppos, pcap, pint⟩ := conditional_common_scale next C L.atoms inner
  refine ⟨Dg*P, Nat.mul_pos gpos ppos, ?_, ?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul gcap
      (Nat.le_trans pcap (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left C rows)))
  · intro z hz
    rcases List.mem_flatMap.1 hz with ⟨a, ha, hz⟩
    rcases List.mem_map.1 hz with ⟨b, hb, rfl⟩
    rcases List.mem_flatMap.1 hb with ⟨c, hc, hb⟩
    rcases List.mem_map.1 hb with ⟨e, he, rfl⟩
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨u, hu⟩ := gint a ha
    obtain ⟨v, hv⟩ := pint a ha c hc
    refine ⟨u*v, ?_⟩
    show ((u*v : ℤ) : ℚ) = ((Dg*P : ℕ) : ℚ) * (a.1 * (c.1 * 1))
    push_cast
    rw [hu, hv]
    ring

/-- **One common scale for the complete table.** The trigger laws of the realized graphs have
different scales; their product with the graph scale is a common scale of every row of the
table of `orderedRound`, of width `graphWidth + triggerWidth * graphCount`. -/
theorem orderedRound_common_scale {F C : Type*} {Δ : ℕ} [LinearOrder F] [Fintype F]
    (s : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (threshold : State F C Δ → Graph F Δ → ℚ) (w x y : ℕ)
    (hd : ∀ a b : F, (geom.d a b).num.natAbs ≤ 2^w ∧ (geom.d a b).den ≤ 2^w)
    (ht : clock.τ.num.natAbs ≤ 2^w ∧ clock.τ.den ≤ 2^w) (hk : Δ ≤ 2^w)
    (hx : clock.p.den ≤ 2^x) (hy : clock.φ.den ≤ 2^y) :
    ∃ D : ℕ, 0 < D ∧
      D ≤ 2^(graphWidth (Fintype.card F*Δ) (nodeWidth (Fintype.card F*Δ) w) +
        triggerWidth (Fintype.card F*Δ) x y * graphCount (Fintype.card F*Δ)) ∧
      ∀ z ∈ (orderedRound s geom clock threshold).atoms, ∃ v : ℤ, (v:ℚ) = (D:ℚ)*z.1 := by
  have card : s.active.card ≤ Fintype.card F*Δ := by
    simpa [Copy] using Finset.card_le_univ s.active
  unfold orderedRound
  refine staged_common_scale _ _ _
    (graphWidth (Fintype.card F*Δ) (nodeWidth (Fintype.card F*Δ) w))
    (triggerWidth (Fintype.card F*Δ) x y) (graphCount (Fintype.card F*Δ)) ?_ ?_ ?_
  · exact graph_size s geom clock
  · refine graph_scale s.active Δ (nodeWidth (Fintype.card F*Δ) w) (Fintype.card F*Δ)
      _ ?_ ?_ card ?_
    · exact fun i _ h hh => ((orderedNode_spec s.active geom clock s.mass i).2.2.2 h hh).1
    · exact fun i _ => (orderedNode_spec s.active geom clock s.mass i).2.1
    intro i _ h hh
    exact Nat.le_trans
      (node_den s.active _ _ clock.τ Δ w (fun j _ => hd i.1 j.1) ht clock.taper.1 hk h hh)
      (Nat.pow_le_pow_right (by decide) (nodeWidth_mono w card))
  · intro a _
    exact trigger_scale s.active a.2 _ clock.p clock.φ clock.nonnegative clock.boost.1 clock.legal
      x y hx hy

/-! ### The rounds executed by the randomized program

`MetricInput.restrictedWithBlocks` (RandomizedInput.lean) runs, for each hard restriction `G`,
the plan `P := U.orderedPlan I.d (U.geometry I.d _) S (S.threshold A.plan.error)` with
`U := ((I.budgetedGrids A.plan).build G hg).run` and `S := A.plan.schedule`, through
`drawPlan` and `samplePath`. Round `r < S.rounds` draws one ticket block from `P.step r u`,
which is `orderedRound u (U.geometry I.d _) (S.clock r) (pivotThreshold b ·.active ·)`. -/

/-- Largest encoded length of the degree `Δ` and of the clock values `τ`, `p`, `φ` used in the
rounds of a schedule. It depends only on the schedule. -/
def scheduleWidth {Δ : ℕ} {h : ℝ} (S : Schedule Δ h) : ℕ :=
  max (Computability.encodeNat Δ).length ((Finset.range S.rounds).sup fun r =>
    max (ratWord (S.clock r).τ).length
      (max (ratWord (S.clock r).p).length (ratWord (S.clock r).φ).length))

theorem scheduleWidth_spec {Δ : ℕ} {h : ℝ} (S : Schedule Δ h) (r : ℕ) (hr : r < S.rounds) :
    (ratWord (S.clock r).τ).length ≤ scheduleWidth S ∧
    (ratWord (S.clock r).p).length ≤ scheduleWidth S ∧
    (ratWord (S.clock r).φ).length ≤ scheduleWidth S ∧
    (Computability.encodeNat Δ).length ≤ scheduleWidth S := by
  have mem := Finset.le_sup (f := fun r => max (ratWord (S.clock r).τ).length
      (max (ratWord (S.clock r).p).length (ratWord (S.clock r).φ).length))
    (Finset.mem_range.mpr hr)
  have top : ((Finset.range S.rounds).sup fun r => max (ratWord (S.clock r).τ).length
      (max (ratWord (S.clock r).p).length (ratWord (S.clock r).φ).length)) ≤ scheduleWidth S :=
    le_max_right _ _
  have all := mem.trans top
  exact ⟨(le_max_left _ _).trans all, ((le_max_left _ _).trans (le_max_right _ _)).trans all,
    ((le_max_right _ _).trans (le_max_right _ _)).trans all, le_max_left _ _⟩

theorem rowWidth_mono {u u' w w' x x' y y' : ℕ} (hu : u ≤ u') (hw : w ≤ w') (hx : x ≤ x')
    (hy : y ≤ y') : rowWidth u w x y ≤ rowWidth u' w' x' y' := by
  unfold rowWidth graphWidth nodeWidth trialWidth triggerWidth branchWidth
  gcongr

/-- Per-block bit budget of the randomized program on an input of length `N`, when the accuracy
fixes the degree `Δ` and the clock width `K`. For fixed `Δ` and `K` it is a polynomial in `N` of
degree at most 30. -/
def programBlockBits (Δ K N : ℕ) : ℕ :=
  8*((N*Δ+4)*Δ+1)^12 * rowWidth ((N*Δ+4)*Δ) (N+K) K K + 1

/-- On a hard restriction, `MetricInput.restrictedWithBlocks` is `drawPlan` applied to exactly
the plan `P` used in `program_row_den` and `program_block_bits`. `drawPlan` samples its path with
`samplePath`, which draws one block from `P.step r u` for each `r < P.rounds = S.rounds`. -/
theorem restrictedWithBlocks_plan {M : Type → Type*} [Monad M] {ε : ℝ} (I : MetricInput)
    (draw : (σ : Type) → σ → KMeansHistory.Law σ → M σ) (A : RandomAccuracy ε) (fuel : ℕ)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G) :
    letI : MetricSpace (Fin I.n) := I.space
    letI : DecidableEq (Fin I.n) := fun a b => LinearOrder.toDecidableEq a b
    let D := (I.budgetedGrids A.plan).build G hg
    let U := D.run
    let S := A.plan.schedule
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S (S.threshold A.plan.error)
    I.restrictedWithBlocks draw A fuel G =
      drawPlan (draw _ U.initial) P I.d U.clients G I.k (S.allowance A.plan.error) fuel A.threshold
        (dualValue U.clients G I.k (KMeansLP.extendZero U.clients D.lp.α)
          (KMeansLP.extendZero G D.lp.μ) D.lp.rent) := by
  intro D U S P
  simp only [MetricInput.restrictedWithBlocks, dif_pos hg]
  rfl

/-- **Row denominators in the rounds the program executes.** For a hard restriction `G` of the
input `I`, a round `r < A.plan.schedule.rounds` and any state `u`, every row of the transition
law `P.step r u` drawn by `MetricInput.restrictedWithBlocks` has reduced denominator at most
`2^(rowWidth ((N*Δ+4)*Δ) (N+K) K K)`, with `N = I.encode.length`, `Δ = 2^A.plan.exponent` and
`K = scheduleWidth A.plan.schedule`. The number of labels comes from the grid budget
`(I.budgetedGrids A.plan).bound`, the distances are input distances, and `Δ`, `K` depend only on
the accuracy `A`. -/
theorem program_row_den {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G)
    (r : ℕ) (hr : r < A.plan.schedule.rounds)
    (u : State (Fin ((I.budgetedGrids A.plan).count G)) (Fin I.n) (2^A.plan.exponent)) :
    letI : MetricSpace (Fin I.n) := I.space
    let U := ((I.budgetedGrids A.plan).build G hg).run
    let S := A.plan.schedule
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S (S.threshold A.plan.error)
    ∀ z ∈ (P.step r u).atoms, z.1.den ≤
      2^(rowWidth ((I.encode.length*2^A.plan.exponent+4)*2^A.plan.exponent)
        (I.encode.length + scheduleWidth A.plan.schedule) (scheduleWidth A.plan.schedule)
        (scheduleWidth A.plan.schedule)) := by
  intro U S P z hz
  letI : MetricSpace (Fin I.n) := I.space
  dsimp only [P, PreparedRun.orderedPlan] at hz
  have up {n m : ℕ} (h : n ≤ m) : 2^n ≤ 2^m := Nat.pow_le_pow_right (by decide) h
  have hk : I.k ≤ I.encode.length := I.capacity.trans
    ((show I.facilities.card ≤ I.n by simpa using Finset.card_le_univ I.facilities).trans
      I.dimension_length)
  have count : Fintype.card (Fin ((I.budgetedGrids A.plan).count G)) * 2^A.plan.exponent ≤
      (I.encode.length * 2^A.plan.exponent + 4) * 2^A.plan.exponent := by
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (((I.budgetedGrids A.plan).bound G).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 4))
  obtain ⟨wτ, wp, wφ, wΔ⟩ := scheduleWidth_spec A.plan.schedule r hr
  have side : scheduleWidth A.plan.schedule ≤ I.encode.length + scheduleWidth A.plan.schedule :=
    Nat.le_add_left _ _
  have hd : ∀ a b, ((U.geometry I.d (fun _ _ => rfl)).d a b).num.natAbs ≤
      2^(I.encode.length + scheduleWidth A.plan.schedule) ∧
      ((U.geometry I.d (fun _ _ => rfl)).d a b).den ≤
      2^(I.encode.length + scheduleWidth A.plan.schedule) := by
    intro a b
    have h := input_distance_width I U.site (U.geometry I.d (fun _ _ => rfl)) (fun _ _ => rfl) a b
    exact ⟨h.1.trans (up (Nat.le_add_right _ _)), h.2.trans (up (Nat.le_add_right _ _))⟩
  have ht : (S.clock r).τ.num.natAbs ≤ 2^(I.encode.length + scheduleWidth A.plan.schedule) ∧
      (S.clock r).τ.den ≤ 2^(I.encode.length + scheduleWidth A.plan.schedule) :=
    ⟨(rat_fits_encoding _).1.trans (up (wτ.trans side)),
      (rat_fits_encoding _).2.trans (up (wτ.trans side))⟩
  have hΔ : 2^A.plan.exponent ≤ 2^(I.encode.length + scheduleWidth A.plan.schedule) :=
    (nat_fits_encoding _).le.trans (up (wΔ.trans side))
  have row := orderedRound_row_den u (U.geometry I.d (fun _ _ => rfl)) (S.clock r) _
    (I.encode.length + scheduleWidth A.plan.schedule) (scheduleWidth A.plan.schedule)
    (scheduleWidth A.plan.schedule) hd ht hΔ ((rat_fits_encoding _).2.trans (up wp))
    ((rat_fits_encoding _).2.trans (up wφ)) z hz
  exact row.trans (up (rowWidth_mono count le_rfl le_rfl le_rfl))

/-- **Bits per ticket block in the rounds the program executes.** For a hard restriction `G`
of the input `I`, a round `r < A.plan.schedule.rounds` and any state `u`, one ticket block of
the law `P.step r u` drawn by `MetricInput.restrictedWithBlocks` uses at most
`programBlockBits (2^A.plan.exponent) (scheduleWidth A.plan.schedule) I.encode.length` fair
bits: a polynomial in the input length whose coefficients depend only on the accuracy. -/
theorem program_block_bits {ε : ℝ} (I : MetricInput) (A : RandomAccuracy ε)
    (G : Finset (Fin I.n)) (hg : HardRestriction I.clients I.facilities I.k G)
    (r : ℕ) (hr : r < A.plan.schedule.rounds)
    (u : State (Fin ((I.budgetedGrids A.plan).count G)) (Fin I.n) (2^A.plan.exponent)) :
    letI : MetricSpace (Fin I.n) := I.space
    let U := ((I.budgetedGrids A.plan).build G hg).run
    let S := A.plan.schedule
    let P := U.orderedPlan I.d (U.geometry I.d (fun _ _ => rfl)) S (S.threshold A.plan.error)
    Nat.log2 (ticketDen (P.step r u)) + 1 ≤
      programBlockBits (2^A.plan.exponent) (scheduleWidth A.plan.schedule) I.encode.length := by
  intro U S P
  letI : MetricSpace (Fin I.n) := I.space
  dsimp only [P, PreparedRun.orderedPlan]
  have hk : I.k ≤ I.encode.length := I.capacity.trans
    ((show I.facilities.card ≤ I.n by simpa using Finset.card_le_univ I.facilities).trans
      I.dimension_length)
  have count : Fintype.card (Fin ((I.budgetedGrids A.plan).count G)) * 2^A.plan.exponent ≤
      (I.encode.length * 2^A.plan.exponent + 4) * 2^A.plan.exponent := by
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (((I.budgetedGrids A.plan).bound G).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 4))
  obtain ⟨wτ, wp, wφ, wΔ⟩ := scheduleWidth_spec A.plan.schedule r hr
  have hw : max I.encode.length (max (ratWord (A.plan.schedule.clock r).τ).length
      (Computability.encodeNat (2^A.plan.exponent)).length) ≤
      I.encode.length + scheduleWidth A.plan.schedule :=
    max_le (Nat.le_add_right _ _) ((max_le wτ wΔ).trans (Nat.le_add_left _ _))
  refine (orderedRound_block_bits_input I U.site u (U.geometry I.d (fun _ _ => rfl)) (S.clock r) _
    (fun _ _ => rfl)).trans ?_
  unfold programBlockBits
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 8
    (Nat.pow_le_pow_left (Nat.add_le_add_right count 1) 12)) (rowWidth_mono count hw wp wφ)) 1

#print axioms restrictedWithBlocks_plan
#print axioms program_row_den
#print axioms program_block_bits
#print axioms knot_bits
#print axioms trial_den
#print axioms node_den
#print axioms graph_scale
#print axioms trigger_scale
#print axioms orderedRound_row_den
#print axioms orderedRound_block_bits
#print axioms orderedRound_row_den_encoded
#print axioms orderedRound_block_bits_encoded
#print axioms orderedRound_block_bits_input
#print axioms orderedRound_common_scale

end RoundingTable
end KMeansPhysicalCopies

open Lean Elab Command in
run_cmd do
  for name in [`KMeansPhysicalCopies.RoundingTable.knot_bits,
      `KMeansPhysicalCopies.RoundingTable.trial_den,
      `KMeansPhysicalCopies.RoundingTable.node_den,
      `KMeansPhysicalCopies.RoundingTable.graph_scale,
      `KMeansPhysicalCopies.RoundingTable.graph_den,
      `KMeansPhysicalCopies.RoundingTable.trigger_scale,
      `KMeansPhysicalCopies.RoundingTable.trigger_den,
      `KMeansPhysicalCopies.RoundingTable.bind_start_den,
      `KMeansPhysicalCopies.RoundingTable.orderedRound_row_den,
      `KMeansPhysicalCopies.RoundingTable.orderedRound_block_bits,
      `KMeansPhysicalCopies.RoundingTable.samplerWidth_spec,
      `KMeansPhysicalCopies.RoundingTable.orderedRound_row_den_encoded,
      `KMeansPhysicalCopies.RoundingTable.orderedRound_block_bits_encoded,
      `KMeansPhysicalCopies.RoundingTable.input_distance_width,
      `KMeansPhysicalCopies.RoundingTable.orderedRound_block_bits_input,
      `KMeansPhysicalCopies.RoundingTable.staged_common_scale,
      `KMeansPhysicalCopies.RoundingTable.orderedRound_common_scale,
      `KMeansPhysicalCopies.RoundingTable.scheduleWidth_spec,
      `KMeansPhysicalCopies.RoundingTable.rowWidth_mono,
      `KMeansPhysicalCopies.RoundingTable.restrictedWithBlocks_plan,
      `KMeansPhysicalCopies.RoundingTable.program_row_den,
      `KMeansPhysicalCopies.RoundingTable.program_block_bits] do
    for ax in (← collectAxioms name) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
