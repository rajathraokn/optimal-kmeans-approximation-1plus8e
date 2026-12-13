import Mathlib.Tactic

/-! Finite comparison inequality (4) from the pointwise certificate (5).
The certificate is supplied as a hypothesis on two scalar test functions,
for every ordered pair of types and both action probabilities. -/
namespace KMeansFCI
open scoped BigOperators

noncomputable def avg {ι : Type*} [Fintype ι] (π f : ι → ℝ) : ℝ := ∑ i, π i*f i

private theorem linAvg {ι : Type*} [Fintype ι] (π f h : ι → ℝ) (a b : ℝ) :
    avg π (fun i => a*f i + b*h i) = a*avg π f + b*avg π h := by
  simp only [avg, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem addAvg {ι : Type*} [Fintype ι] (π f h : ι → ℝ) :
    avg π (fun i => f i+h i) = avg π f+avg π h := by simpa using linAvg π f h 1 1

private theorem scaleAvg {ι : Type*} [Fintype ι] (π f : ι → ℝ) (a : ℝ) :
    avg π (fun i => a*f i) = a*avg π f := by
  simpa using linAvg π f f a 0

private theorem constAvg {ι : Type*} [Fintype ι] (π : ι → ℝ)
    (hp : ∑ i, π i = 1) (a : ℝ) : avg π (fun _ => a) = a := by
  simp [avg, ← Finset.sum_mul, hp]

private theorem monoAvg {ι : Type*} [Fintype ι] (π f h : ι → ℝ)
    (hp : ∀ i, 0 ≤ π i) (hle : ∀ i, f i ≤ h i) : avg π f ≤ avg π h :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hp i)

private theorem transposeAvg {ι : Type*} [Fintype ι] (π : ι → ℝ) (A : ι → ι → ℝ) :
    avg π (fun i => avg π (A i)) = avg π (fun t => avg π (fun i => A i t)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring

/-- Under normalized weights and second moment, the two multiplier terms
in the symmetric certificate have zero joint expectation. -/
theorem symmetric_kernel {ι : Type*} [Fintype ι] (π D mu : ι → ℝ) (A : ι → ι → ℝ)
    (bound : ℝ) (hπ : ∀ i, 0 ≤ π i) (hone : ∑ i, π i = 1) (hD : avg π D = 1)
    (hpair : ∀ i t, A i t + A t i ≤
      2*bound + (mu i*(D t-1) + mu t*(D i-1))) :
    avg π (fun i => avg π (A i)) ≤ bound := by
  let pair := fun H : ι → ι → ℝ => avg π (fun i => avg π (H i))
  have add (U W : ι → ι → ℝ) : pair (fun i t => U i t + W i t) = pair U + pair W := by
    dsimp [pair]; simp_rw [addAvg]
  have constant : pair (fun _ _ => 2*bound) = 2*bound := by simp [pair, constAvg π hone]
  have dz : avg π (fun t => D t-1) = 0 := by
    have hh := linAvg π D (fun _ => 1) 1 (-1)
    simpa [constAvg π hone, hD, sub_eq_add_neg] using hh
  have zero : pair (fun i t => mu i*(D t-1)) = 0 := by
    dsimp [pair]; simp_rw [scaleAvg, dz, mul_zero]; exact constAvg π hone 0
  have revzero : pair (fun i t => mu t*(D i-1)) = 0 :=
    (transposeAvg π (fun i t => mu i*(D t-1))).symm.trans zero
  have hh : pair (fun i t => A i t + A t i) ≤
      pair (fun i t => 2*bound + (mu i*(D t-1)+mu t*(D i-1))) :=
    monoAvg π _ _ hπ fun i => monoAvg π _ _ hπ (hpair i)
  rw [add A (fun i t => A t i), add (fun _ _ => 2*bound),
    add (fun i t => mu i*(D t-1)), constant, zero, revzero] at hh
  change avg π (fun i => avg π (A i)) + avg π (fun t => avg π (fun i => A i t)) ≤ _ at hh
  linarith only [hh, transposeAvg π A]

/-- Unclipped radius uses the binary endpoint type to choose its multiplier.
At q = 1 the geometric term has zero weight. -/
def endpoint (t : Bool) (u z q R τ a P y : ℝ) : ℝ :=
  (1-q)*(u+(if t then 1-τ else 1)*R)^2 + q*(a*u^2+2*P*y)
    + (if t then P*(1-y*q)*(1+u^2) else 0) - (1-q)*max 0 (z^2-a*u^2)

noncomputable def relaxed (t : Bool) (u z q τ a P y : ℝ) : ℝ :=
  endpoint t u z q ((u+z)/(1-τ*q)) τ a P y

private theorem radius_relax (t : Bool) (u z q R τ a P y : ℝ)
    (hu : 0 ≤ u) (hR : 0 ≤ R) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hτ : τ ≤ 1/2)
    (hrad : q < 1 → R*(1-τ*q) ≤ u+z) :
    endpoint t u z q R τ a P y ≤ relaxed t u z q τ a P y := by
  rcases eq_or_lt_of_le hq1 with eq | lt
  · simp [eq, relaxed, endpoint]
  have hden : 0 < 1-τ*q := by nlinarith only [mul_le_mul_of_nonneg_right hτ hq, hq1]
  have hr := (le_div_iff₀ hden).2 (hrad lt)
  let k : ℝ := if t then 1-τ else 1
  have hk : 0 ≤ k := by
    cases t
    · simp [k]
    · simp only [k, if_true]; linarith
  have hbase : 0 ≤ u+k*R := add_nonneg hu (mul_nonneg hk hR)
  have hs := pow_le_pow_left₀ hbase (add_le_add_right (mul_le_mul_of_nonneg_left hr hk) u) 2
  have hh := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hq1)
  unfold relaxed endpoint
  dsimp [k] at hh
  linarith only [hh]

/-- The oriented expression whose double average expands to the left of (4).
Its binary endpoint mixture is affine in the type parameter s. -/
def raw (u z q R τ a P y s : ℝ) : ℝ :=
  (1-q)*((u+R)^2-s*(2*τ*R*(u+R)-τ^2*R^2)) + q*(a*u^2+2*P*y)
    + s*P*(1-y*q)*(1+u^2) - (1-q)*max 0 (z^2-a*u^2)

private theorem raw_mix (u z q R τ a P y s : ℝ) :
    raw u z q R τ a P y s = (1-s)*endpoint false u z q R τ a P y +
                                   s*endpoint true u z q R τ a P y := by
  simp only [raw, endpoint, Bool.false_eq_true, if_false, if_true]
  ring

/-- Finite comparison at fixed parameters. Lean chooses the type separately
for each row, before averaging over the second endpoint. The certificate
is (5) with both maxima replaced by arbitrary q and q'. -/
theorem comparison_from_certificate {ι : Type*} [Fintype ι]
    (π u R s : ι → ℝ) (q : ι → ι → ℝ) (τ a P y bound : ℝ) (f : Bool → ℝ → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hone : ∑ i, π i = 1) (hunit : avg π (fun i => (u i)^2) = 1)
    (hu : ∀ i, 0 ≤ u i) (hR : ∀ i, 0 ≤ R i) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hq : ∀ i t, 0 ≤ q i t ∧ q i t ≤ 1) (hτ : τ ≤ 1/2)
    (hrad : ∀ i t, q i t < 1 → R i*(1-τ*q i t) ≤ u i+u t)
    (certificate : ∀ i t (e e' : Bool),
      relaxed e (u i) (u t) (q i t) τ a P y + relaxed e' (u t) (u i) (q t i) τ a P y ≤
        2*bound + (f e (u i)*((u t)^2-1) + f e' (u t)*((u i)^2-1))) :
    avg π (fun i => avg π (fun t => raw (u i) (u t) (q i t) (R i) τ a P y (s i))) ≤ bound := by
  classical
  let E := fun e i t => relaxed e (u i) (u t) (q i t) τ a P y
  let tag := fun i => decide (avg π (E false i) ≤ avg π (E true i))
  have row i : avg π (fun t => raw (u i) (u t) (q i t) (R i) τ a P y (s i))
      ≤ avg π (E (tag i) i) := by
    calc
      _ ≤ avg π (fun t => (1-s i)*E false i t + s i*E true i t) := by
        apply monoAvg _ _ _ hπ
        intro t
        rw [raw_mix]
        have relaxE (e : Bool) := radius_relax e (u i) (u t) (q i t) (R i) τ a P y
          (hu i) (hR i) (hq i t).1 (hq i t).2 hτ (hrad i t)
        exact add_le_add (mul_le_mul_of_nonneg_left (relaxE false) (sub_nonneg.mpr (hs i).2))
          (mul_le_mul_of_nonneg_left (relaxE true) (hs i).1)
      _ = (1-s i)*avg π (E false i) + s i*avg π (E true i) := linAvg _ _ _ _ _
      _ ≤ _ := by
        by_cases h : avg π (E false i) ≤ avg π (E true i)
        · simp only [tag, decide_eq_true h]
          nlinarith only [mul_nonneg (sub_nonneg.mpr (hs i).2) (sub_nonneg.mpr h)]
        · simp only [tag, decide_eq_false h]
          nlinarith only [mul_nonneg (hs i).1 (sub_nonneg.mpr (le_of_not_ge h))]
  exact (monoAvg _ _ _ hπ row).trans (symmetric_kernel π (fun i => (u i)^2)
    (fun i => f (tag i) (u i)) (fun i => E (tag i) i) bound hπ hone hunit
    (fun i t => certificate i t (tag i) (tag t)))

/-- The non-geometric part of the row is nondecreasing in y when
a = A + 2P(y-x), including the subtracted positive-part term. -/
private theorem raw_mono (u z q R τ A P x s y v : ℝ)
    (hP : 0 ≤ P) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hs : s ≤ 1) (hyv : y ≤ v) :
    raw u z q R τ (A+2*P*(y-x)) P y s ≤ raw u z q R τ (A+2*P*(v-x)) P v s := by
  let old := max 0 (z^2-(A+2*P*(y-x))*u^2)
  let new := max 0 (z^2-(A+2*P*(v-x))*u^2)
  have cut : new ≤ old := by
    apply max_le_max_left
    nlinarith only [mul_nonneg (mul_nonneg hP (sub_nonneg.mpr hyv)) (sq_nonneg u)]
  have pos : 0 ≤ P*q*(v-y)*(2-s)*(1+u^2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hP hq) (sub_nonneg.mpr hyv))
      (by linarith)) (by positivity)
  have hdiff : raw u z q R τ (A+2*P*(v-x)) P v s - raw u z q R τ (A+2*P*(y-x)) P y s =
      P*q*(v-y)*(2-s)*(1+u^2) + (1-q)*(old-new) := by unfold raw old new; ring
  linarith only [hdiff, pos, mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr cut)]

private theorem affine_row {ι : Type*} [Fintype ι] (π q w : ι → ℝ)
    (hp : ∑ i, π i = 1) (K L : ℝ) :
    avg π (fun t => K+L*q t-w t) = K+L*avg π q-avg π w := by
  have h₁ := linAvg π (fun _ => K) q 1 L
  have h₂ := linAvg π (fun t => K+L*q t) w 1 (-1)
  simp only [one_mul, neg_one_mul, constAvg π hp, ← sub_eq_add_neg] at h₁ h₂
  rw [h₂, h₁]

/-- The precise left-hand side of (4), for one row, with the notation
r = E_t q and penalty = E_t (1-q) (D_t-aD_i)_+. -/
def rowValue (u R τ a P y s r penalty : ℝ) : ℝ :=
  (1-r)*((u+R)^2-s*(2*τ*R*(u+R)-τ^2*R^2)) + a*r*u^2 + 2*P*y*r +
    P*s*(1-y*r)*(1+u^2) - penalty

private theorem row_eq {ι : Type*} [Fintype ι] (π z q : ι → ℝ)
    (hp : ∑ i, π i = 1) (u R τ a P y s : ℝ) :
    avg π (fun t => raw u (z t) (q t) R τ a P y s) =
      rowValue u R τ a P y s (avg π q) (avg π (fun t => (1-q t)*max 0 ((z t)^2-a*u^2))) := by
  let cap := (u+R)^2-s*(2*τ*R*(u+R)-τ^2*R^2)
  let K := cap+s*P*(1+u^2)
  let L := -cap+a*u^2+2*P*y-s*P*y*(1+u^2)
  let w := fun t => (1-q t)*max 0 ((z t)^2-a*u^2)
  have he (t : ι) : raw u (z t) (q t) R τ a P y s = K+L*q t-w t := by
    dsimp [raw, K, L, cap, w]; ring
  simp_rw [he]
  rw [affine_row π q w hp K L]
  unfold rowValue
  dsimp only [K, L, cap, w]; ring

/-- Scalar form of (5). A bound on the maxima in the manuscript implies
this bound for every q and q' separately. -/
def pairCertificate (τ a P y bound : ℝ) (f : Bool → ℝ → ℝ) : Prop :=
  ∀ (u z q q' : ℝ) (e e' : Bool), 0 ≤ u → 0 ≤ z →
    0 ≤ q → q ≤ 1 → 0 ≤ q' → q' ≤ 1 →
    relaxed e u z q τ a P y + relaxed e' z u q' τ a P y ≤
      2*bound + (f e u*(z^2-1)+f e' z*(u^2-1))

/-- The kernel-to-FCI proposition for (4), on the entire range 0 < y ≤ 1.
The only certificate hypothesis is the pointwise pair test for x ≤ v ≤ 1.
The notation q i t here means the manuscript's q_{ti}. -/
theorem finite_comparison {ι : Type*} [Fintype ι]
    (π u R s : ι → ℝ) (q : ι → ι → ℝ) (τ A P x y : ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hone : ∑ i, π i = 1) (hunit : avg π (fun i => (u i)^2) = 1)
    (hu : ∀ i, 0 ≤ u i) (hR : ∀ i, 0 ≤ R i) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hq : ∀ i t, 0 ≤ q i t ∧ q i t ≤ 1) (hτ : τ ≤ 1/2) (hP : 0 ≤ P)
    (hx : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hrad : ∀ i t, q i t < 1 → R i*(1-τ*q i t) ≤ u i+u t)
    (cert : ∀ v, x ≤ v → v ≤ 1 → ∃ f,
      pairCertificate τ (A+2*P*(v-x)) P v (9+2*P*(v-x)^2) f) :
    let a := A+2*P*(y-x)
    avg π (fun i => rowValue (u i) (R i) τ a P y (s i) (avg π (q i))
      (avg π (fun t => (1-q i t)*max 0 ((u t)^2-a*(u i)^2)))) ≤ 9+2*P*(y-x)^2/y := by
  let v := max x y
  have hv : v ≤ 1 := max_le hx hy1
  obtain ⟨f, hf⟩ := cert v (le_max_left _ _) hv
  have hbound := comparison_from_certificate π u R s q τ (A+2*P*(v-x)) P v
    (9+2*P*(v-x)^2) f hπ hone hunit hu hR hs hq hτ hrad
    (fun i t e e' => hf (u i) (u t) (q i t) (q t i) e e' (hu i) (hu t)
      (hq i t).1 (hq i t).2 (hq t i).1 (hq t i).2)
  dsimp only
  simp_rw [← row_eq π u _ hone]
  refine le_trans (monoAvg π _ _ hπ fun i => monoAvg π _ _ hπ fun t =>
    raw_mono (u i) (u t) (q i t) (R i) τ A P x (s i) y v hP
      (hq i t).1 (hq i t).2 (hs i).2 (le_max_right _ _)) (hbound.trans ?_)
  rcases le_total x y with hxy | hyx
  · rw [show v = y from max_eq_right hxy]
    have hn : 0 ≤ 2*P*(y-x)^2 := by positivity
    have hh := mul_le_mul_of_nonneg_left hy1 hn
    have hdiv : 2*P*(y-x)^2 ≤ 2*P*(y-x)^2/y := (le_div_iff₀ hy).mpr (by linarith)
    linarith
  · rw [show v = x from max_eq_left hyx]
    have hn : 0 ≤ 2*P*(y-x)^2/y := by positivity
    linarith

/-- Tangents to the two scalar functions in the non-affine part of φ.
This uses rational identities at any t, with no numerical maximization. -/
private theorem two_tangents (τ q t : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 2/3)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-q)/(1-τ*q) ≤ (1-t)/(1-τ*t) + (τ-1)/(1-τ*t)^2*(q-t) ∧
    (1-q)/(1-τ*q)^2 ≤ (1-t)/(1-τ*t)^2 + (2*τ-1-τ*t)/(1-τ*t)^3*(q-t) := by
  let a := 1-τ*t
  let b := 1-τ*q
  have ha : 0 < a := by dsimp [a]; nlinarith only [mul_le_mul_of_nonneg_left ht1 hτ, hτ1]
  have hb : 0 < b := by dsimp [b]; nlinarith only [mul_le_mul_of_nonneg_left hq1 hτ, hτ1]
  have ha1 : a ≤ 1 := by dsimp [a]; linarith only [mul_nonneg hτ ht]
  have hb1 : b ≤ 1 := by dsimp [b]; linarith only [mul_nonneg hτ hq]
  have hK : 0 ≤ (1-τ)*(2*b+a)-a*b := by
    have hab₁ : a*b ≤ b := by simpa using mul_le_mul_of_nonneg_right ha1 hb.le
    have hab₂ : a*b ≤ a := by simpa using mul_le_mul_of_nonneg_left hb1 ha.le
    rw [show (1-τ)*(2*b+a)-a*b = (2/3-τ)*(2*b+a) +
      (2*(b-a*b)+(a-a*b))/3 by ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hτ1) (by positivity))
      (div_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab₁))
        (sub_nonneg.mpr hab₂)) (by norm_num))
  have one : (1-t)/a+(τ-1)/a^2*(q-t)-(1-q)/b =
      τ*(1-τ)*(q-t)^2/(a^2*b) := by
    field_simp [ne_of_gt ha, ne_of_gt hb]; dsimp [a,b]; ring
  have two : (1-t)/a^2+(2*τ-1-τ*t)/a^3*(q-t)-(1-q)/b^2 =
      τ*(q-t)^2*((1-τ)*(2*b+a)-a*b)/(a^3*b^2) := by
    field_simp [ne_of_gt ha, ne_of_gt hb]; dsimp [a,b]; ring
  change (1-q)/b ≤ (1-t)/a+(τ-1)/a^2*(q-t) ∧
    (1-q)/b^2 ≤ (1-t)/a^2+(2*τ-1-τ*t)/a^3*(q-t)
  constructor
  · apply sub_nonneg.mp
    rw [one]
    exact div_nonneg (mul_nonneg (mul_nonneg hτ (by linarith)) (sq_nonneg _)) (by positivity)
  · apply sub_nonneg.mp
    rw [two]
    positivity

/-- An arbitrary affine term plus a nonnegative combination of the two
rational terms in φ is bounded on [0,1] by its tangent evaluated at 0 or 1.
The coefficients in φ are 2uκ(u+z) and (κ(u+z))², both nonnegative. -/
theorem tangent_endpoints (τ q t A L U V : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 2/3) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    let height := A+L*t + U*((1-t)/(1-τ*t)) + V*((1-t)/(1-τ*t)^2)
    let slope := L + U*((τ-1)/(1-τ*t)^2) + V*((2*τ-1-τ*t)/(1-τ*t)^3)
    A+L*q + U*((1-q)/(1-τ*q)) + V*((1-q)/(1-τ*q)^2) ≤
      max (height+slope*(0-t)) (height+slope*(1-t)) := by
  obtain ⟨h₁,h₂⟩ := two_tangents τ q t hτ hτ1 hq hq1 ht ht1
  let H := A+L*t + U*((1-t)/(1-τ*t)) + V*((1-t)/(1-τ*t)^2)
  let S := L+U*((τ-1)/(1-τ*t)^2)+V*((2*τ-1-τ*t)/(1-τ*t)^3)
  change _ ≤ max (H+S*(0-t)) (H+S*(1-t))
  refine le_trans (b := H+S*(q-t)) ?_ ?_
  · dsimp [H,S]
    linarith only [mul_le_mul_of_nonneg_left h₁ hU, mul_le_mul_of_nonneg_left h₂ hV]
  · rcases le_total S 0 with hn | hp
    · exact le_max_of_le_left (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg hn hq])
    · exact le_max_of_le_right (by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hq1)])

/-- Tangent certificate for the actual typed φ from the manuscript. A and L
are its constant and linear coefficients after expanding the square. -/
theorem relaxed_tangent_bound (e : Bool) (u z q t τ a P y : ℝ)
    (hu : 0 ≤ u) (hz : 0 ≤ z) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 2/3)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let k : ℝ := if e then 1-τ else 1
    let s : ℝ := if e then 1 else 0
    let pen := max 0 (z^2-a*u^2)
    let L := -u^2+a*u^2+2*P*y-s*P*y*(1+u^2)+pen
    let U := 2*u*k*(u+z)
    let V := (k*(u+z))^2
    let slope := L+U*((τ-1)/(1-τ*t)^2)+V*((2*τ-1-τ*t)/(1-τ*t)^3)
    relaxed e u z q τ a P y ≤ max
      (relaxed e u z t τ a P y+slope*(0-t)) (relaxed e u z t τ a P y+slope*(1-t)) := by
  let k : ℝ := if e then 1-τ else 1
  let s : ℝ := if e then 1 else 0
  let pen := max 0 (z^2-a*u^2)
  let A := u^2+s*P*(1+u^2)-pen
  let L := -u^2+a*u^2+2*P*y-s*P*y*(1+u^2)+pen
  let U := 2*u*k*(u+z)
  let V := (k*(u+z))^2
  have hk : 0 ≤ k := by
    cases e
    · simp [k]
    · simp only [k, if_true]; linarith
  have repr (v : ℝ) (hv : v ≤ 1) : relaxed e u z v τ a P y =
      A+L*v+U*((1-v)/(1-τ*v))+V*((1-v)/(1-τ*v)^2) := by
    have hden : 0 < 1-τ*v := by nlinarith only [mul_le_mul_of_nonneg_left hv hτ, hτ1]
    cases e <;> simp only [relaxed, endpoint, A, L, U, V, k, s, pen, Bool.false_eq_true,
      if_false, if_true] <;> field_simp [ne_of_gt hden, show 1-v*τ ≠ 0 by rw [mul_comm]; exact ne_of_gt hden] <;> ring
  change relaxed e u z q τ a P y ≤ max (relaxed e u z t τ a P y+_) (relaxed e u z t τ a P y+_)
  rw [repr q hq1, repr t ht1]
  exact tangent_endpoints τ q t A L U V hτ hτ1 hq hq1 ht ht1
    (by dsimp [U]; positivity) (sq_nonneg _)

#print axioms relaxed_tangent_bound
#print axioms tangent_endpoints
#print axioms finite_comparison
#print axioms symmetric_kernel
#print axioms comparison_from_certificate
end KMeansFCI
