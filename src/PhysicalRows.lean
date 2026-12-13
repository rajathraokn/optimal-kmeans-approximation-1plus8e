import PhysicalGraphData

/-! Quadratic cap and normalized second moment (15)-(16), for the
actual clipped rows of a physical state. -/
namespace KMeansPhysicalCopies
open KMeansSquared KMeansSupport KMeansPhysicalGenerator KMeansFCI
open scoped BigOperators Classical
noncomputable section
universe u v
variable {F : Type u} {C : Type v} {Δ : ℕ}

def realQ [SamplingOrder F] (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ) (i h : Copy F Δ) : ℝ :=
  (nodeData A geom clock.τ i).2 h

def rawRadius [SamplingOrder F] (A : Finset (Copy F Δ)) (geom : Geometry F) (clock : Clock Δ) (i : Copy F Δ) : ℝ :=
  (nodeData A geom clock.τ i).1

def sumRow {T : Type*} (I : Finset T) (g : ℝ) (q : T → ℝ) := ∑ h ∈ I, g*q h

def squareRatio {T : Type*} (E : Finset T) (g : ℝ) (q : T → ℝ) :=
  sumRow E g (fun h => (q h)^2) / sumRow E g q

theorem real_node [SamplingOrder F] (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ) (i : Copy F Δ) :
    let N := rawRadius S.active geom clock i
    let q := realQ S.active geom clock i
    0 ≤ N ∧ (∑ h ∈ S.active, q h)=(Δ:ℝ) ∧
    ∀ h ∈ S.active, (0 ≤ q h ∧ q h ≤ 1) ∧
      (q h<1 → N*(1-(clock.τ:ℝ)*q h) ≤ (geom.d i.1 h.1:ℝ)) ∧
      (0<q h → (geom.d i.1 h.1:ℝ) ≤ N*(1-(clock.τ:ℝ)*q h)) := by
  obtain ⟨hn,hs,_,edge⟩ := node_bounds S geom clock i
  dsimp only [realQ,rawRadius]
  refine ⟨by exact_mod_cast hn,by exact_mod_cast hs,?_⟩
  intro h hh
  obtain ⟨range,lo,hi⟩ := edge h hh
  exact ⟨⟨by exact_mod_cast range.1,by exact_mod_cast range.2⟩,
    fun lt => by exact_mod_cast lo (by exact_mod_cast lt),
    fun gt => by exact_mod_cast hi (by exact_mod_cast gt)⟩

theorem row_stats (A I : Finset (Copy F Δ)) (g : ℝ) (q : Copy F Δ → ℝ) (hg : 0 ≤ g)
    (live : I ⊆ A) (range : ∀ h ∈ A, 0 ≤ q h ∧ q h ≤ 1) (sum : ∑ h ∈ A, g*q h=1) :
    let E := A \ I
    let y := oldMass g I
    let w := sumRow I g q
    let s := squareRatio E g q
    (0 ≤ w ∧ w ≤ y) ∧ (0 ≤ s ∧ s ≤ 1) ∧ sumRow E g q=1-w ∧
      sumRow E g (fun h => (q h)^2)=(1-w)*s := by
  let E := A \ I
  let w := sumRow I g q
  let left := sumRow E g q
  let two := sumRow E g (fun h => (q h)^2)
  have cut : left+w=1 := (Finset.sum_sdiff live).trans sum
  have nonneg (h) (hh : h ∈ E) := (range h (Finset.mem_sdiff.mp hh).1).1
  have left0 : 0 ≤ left := Finset.sum_nonneg fun h hh => mul_nonneg hg (nonneg h hh)
  have two0 : 0 ≤ two := Finset.sum_nonneg fun h _ => mul_nonneg hg (sq_nonneg (q h))
  have small : two ≤ left := by
    apply Finset.sum_le_sum
    intro h hh
    have r := range h (Finset.mem_sdiff.mp hh).1
    have sq : (q h)^2 ≤ q h := by
      rw [pow_two]; exact (mul_le_mul_of_nonneg_left r.2 r.1).trans_eq (mul_one _)
    exact mul_le_mul_of_nonneg_left sq hg
  have w0 : 0 ≤ w := Finset.sum_nonneg fun h hh => mul_nonneg hg (range h (live hh)).1
  have wy : w ≤ oldMass g I := by
    have cmp := Finset.sum_le_sum (s:=I) fun h hh => mul_le_mul_of_nonneg_left (range h (live hh)).2 hg
    simpa [sumRow,w,oldMass,mul_comm] using cmp
  change (0≤w ∧ w≤oldMass g I) ∧ (0≤two/left ∧ two/left≤1) ∧ left=1-w ∧ two=(1-w)*(two/left)
  have lval : left=1-w := by linarith
  refine ⟨⟨w0,wy⟩,⟨div_nonneg two0 left0,?_⟩,lval,?_⟩
  · rcases left0.eq_or_lt with hz | hp
    · simp [← hz]
    · exact (div_le_one hp).mpr small
  · rw [← lval]
    rcases left0.eq_or_lt with hz | hp
    · linarith only [hz,two0,small,zero_mul (two/left),congrArg (·*(two/left)) hz]
    · field_simp

theorem node_stats [SamplingOrder F] (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (I : Finset (Copy F Δ)) (live : I ⊆ S.active) (g : ℝ) (hg : 0 ≤ g) (scale : g*(Δ:ℝ)=1)
    (i : Copy F Δ) :
    let A := S.active
    let E := A \ I
    let y := oldMass g I
    let q := realQ A geom clock i
    let w := sumRow I g q
    let s := squareRatio E g q
    (0 ≤ w ∧ w ≤ y) ∧ (0 ≤ s ∧ s ≤ 1) ∧ sumRow E g q=1-w ∧
      sumRow E g (fun h => (q h)^2)=(1-w)*s := by
  obtain ⟨_,sum,range⟩ := real_node S geom clock i
  apply row_stats S.active I g _ hg live (fun h hh => (range h hh).1)
  rw [← Finset.mul_sum,sum,scale]

/-- Metric inequality (16) with actual source prices, clipped edge
marginals, and the same cap as the generator's external score. -/
theorem metric_row_cap [SamplingOrder F] {X : Type*} [PseudoMetricSpace X]
    (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (I : Finset (Copy F Δ)) (live : I ⊆ S.active) (g : ℝ) (hg : 0 ≤ g) (scale : g*(Δ:ℝ)=1)
    (loc : F → X) (metric : ∀ i j, (geom.d i j:ℝ)=dist (loc i) (loc j)) (client : X)
    (unit : oldMass g I ≤ 1) (b : ℝ) (i : Copy F Δ) :
    let A := S.active
    let E := A \ I
    let y := oldMass g I
    let q := realQ A geom clock i
    let N := rawRadius A geom clock i
    let w := sumRow I g q
    let s := squareRatio E g q
    integrate (fun _ : E => g) (fun h => q h.1 * min b ((dist client (loc h.1.1))^2)) ≤
      (1-y)*b+(y-w)*capEnvelope (dist client (loc i.1)) N (clock.τ:ℝ) s := by
  let A := S.active
  let E := A \ I
  let q := realQ A geom clock i
  let N := rawRadius A geom clock i
  let w := sumRow I g q
  let s := squareRatio E g q
  have st := node_stats S geom clock I live g hg scale i
  have nd := real_node S geom clock i
  have cap := quadratic_external_cap E (fun h => loc h.1) client (loc i.1) q g (oldMass g I) w N (clock.τ:ℝ) s b
    hg st.1.2 unit (fun h hh => (nd.2.2 h (Finset.mem_sdiff.mp hh).1).1) st.2.2.1 st.2.2.2
    (fun h hh positive => by rw [← metric,mul_comm]; exact (nd.2.2 h (Finset.mem_sdiff.mp hh).1).2.2 positive)
  apply le_of_eq_of_le (integral_on E g (fun h => q h*min b ((dist client (loc h.1))^2)))
  convert cap using 1
  apply Finset.sum_congr rfl
  intro h _; ring

#print axioms node_stats
#print axioms metric_row_cap
end
end KMeansPhysicalCopies
