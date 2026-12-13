import PhysicalHistories
import PhysicalGenerator

/-! Source probabilities, radii, and graph indices used in the averaged
generator are extracted from the same clipped graph law as the process. -/
namespace KMeansPhysicalCopies
open KMeansSupport KMeansRounding KMeansTargetLaw KMeansPhysicalGenerator KMeansFCI
open scoped BigOperators Classical
noncomputable section
universe u v
variable {F : Type u} {C : Type v} {Δ : ℕ}

def nodeData [SamplingOrder F] (A : Finset (Copy F Δ)) (geom : Geometry F) (τ : ℚ) (i : Copy F Δ) :=
  orderedNode A geom τ i

theorem node_bounds [SamplingOrder F] (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ) (i : Copy F Δ) :
    let N := (nodeData S.active geom clock.τ i).1
    let q := (nodeData S.active geom clock.τ i).2
    0 ≤ N ∧ (∑ h ∈ S.active, q h)=Δ ∧ (∀ h ∈ own S.active i, q h=1) ∧
    ∀ h ∈ S.active, (0 ≤ q h ∧ q h ≤ 1) ∧
      (q h<1 → N*(1-clock.τ*q h) ≤ geom.d i.1 h.1) ∧ (0<q h → geom.d i.1 h.1 ≤ N*(1-clock.τ*q h)) := by
  exact orderedNode_spec S.active geom clock S.mass i

theorem graph_probs [SamplingOrder F] (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ) :
    let A := S.active
    let M := graphLaw S geom clock
    let q := fun i h => (nodeData A geom clock.τ i).2 h
    (∀ i ∈ A, ∀ h ∈ A, mean M (hit {(i,h)}) = q i h) ∧
    ∀ i ∈ A, ∀ j ∈ A, i≠j → ∀ h ∈ A, ∀ k ∈ A,
      mean M (hit {(i,h),(j,k)}) = q i h*q j k := by
  obtain ⟨one,two⟩ := (orderedGraph_spec S.active geom clock S.mass).2.2.2
  refine ⟨one, ?_⟩
  intro i hi j hj ne h hh k hk
  convert two i hi j hj ne h hh k hk using 3
  all_goals first | rfl | (ext x; simp)
theorem supported_edge [SamplingOrder F] (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (a) (ha : a ∈ graphLaw S geom clock) (i) (hi : i ∈ S.active) (h) (hh : h ∈ inbound S.active a.2 i) :
    0 < (nodeData S.active geom clock.τ i).2 h :=
  ((orderedGraph_spec S.active geom clock S.mass).2.2.1 a ha).2.2 i hi h hh

def indexWt {T : Type*} (L : Law T) (n : Fin L.length) : ℝ := ((L.get n).1 : ℝ)
def indexVal {T : Type*} (L : Law T) (n : Fin L.length) := (L.get n).2

private theorem list_index' {T : Type*} (L : List T) (f : T → ℝ) :
    (∑ i : Fin L.length, f (L.get i)) = (L.map f).sum := by
  rw [← List.sum_ofFn, ← List.ofFn_get L] at *
  simp

theorem index_expect {T : Type*} (L : Law T) (valid : IsLaw L) (f : T → ℝ) :
    integrate (indexWt L) (fun n => f (indexVal L n)) = KMeansHistory.expect (asHistory L valid) f :=
  list_index' L (fun v => (v.1:ℝ)*f v.2)

theorem index_mean {T : Type*} (L : Law T) (valid : IsLaw L) (f : T → ℚ) :
    integrate (indexWt L) (fun n => (f (indexVal L n):ℝ)) = (mean L f:ℝ) :=
  (index_expect L valid (fun w => (f w:ℝ))).trans (cast_mean L valid f)

theorem index_mass {T : Type*} (L : Law T) (valid : IsLaw L) : (∑ w, indexWt L w)=1 := by
  have mean1 := (index_expect L valid (fun _ => 1)).trans (KMeansHistory.exp_const ..)
  simpa [integrate,avg] using mean1

theorem edge_hit (A : Finset (Copy F Δ)) (G : Graph F Δ) (i h : Copy F Δ) (hi : i ∈ A) :
    edgeBit A G i h = (hit {(i,h)} G : ℝ) := by
  by_cases edge : (i,h) ∈ G <;> simp [edgeBit,outgoing,hi,edge,hit]

theorem real_edge_marginal [SamplingOrder F] (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (i h : Copy F Δ) (hi : i ∈ S.active) (hh : h ∈ S.active) :
    let M := graphLaw S geom clock
    integrate (indexWt M) (fun n => edgeBit S.active (indexVal M n) i h) =
      ((nodeData S.active geom clock.τ i).2 h:ℝ) := by
  let M := graphLaw S geom clock
  dsimp only
  simp_rw [edge_hit _ _ i h hi]
  rw [index_mean M (graphOK S geom clock).1 (hit {(i,h)}),(graph_probs S geom clock).1 i hi h hh]

theorem real_mixed_bound [SamplingOrder F] (S : State F C Δ) (geom : Geometry F) (clock : Clock Δ)
    (I E : Finset (Copy F Δ)) (isub : I ⊆ S.active) (esub : E ⊆ S.active)
    (g : ℚ) (price : Copy F Δ → ℚ) (hg : 0 ≤ g) (nonneg : ∀ i ∈ I, 0 ≤ price i)
    (normalize : g*(Δ:ℚ)=1) :
    let A := S.active
    let M := graphLaw S geom clock
    let q := fun i h => (nodeData A geom clock.τ i).2 h
    let r := fun (i : Copy F Δ) => (price i:ℝ)
    integrate (indexWt M) (fun n => integrate (fun _ : E => (g:ℝ)) (fun h =>
      (integrate (fun _ : I => (g:ℝ)) (fun i => edgeBit A (indexVal M n) i.1 h.1))*
      (integrate (fun _ : I => (g:ℝ)) (fun i => r i.1*edgeBit A (indexVal M n) i.1 h.1)))) ≤
      integrate (fun _ : I => (g:ℝ)) (fun i => integrate (fun _ : I => (g:ℝ)) (fun j =>
        (integrate (fun _ : E => (g:ℝ)) (fun h => (q i.1 h.1:ℝ)*(q j.1 h.1:ℝ)))*r j.1)) +
        (g:ℝ)*oldCost (g:ℝ) r I := by
  let A := S.active
  let M := graphLaw S geom clock
  let q := fun i h => (nodeData A geom clock.τ i).2 h
  let r := fun (i : Copy F Δ) => (price i:ℝ)
  have summ i (hi : i ∈ I) : ∑ h ∈ E, g*q i h ≤ 1 := by
    have nd := node_bounds S geom clock i
    apply (Finset.sum_le_sum_of_subset_of_nonneg esub (fun h ha _ => mul_nonneg hg (nd.2.2.2 h ha).1.1)).trans_eq
    rw [← Finset.mul_sum,show (∑ h ∈ A, q i h) = Δ from nd.2.1,normalize]
  have moments := graph_probs S geom clock
  have bound := graph_diagonal_bound M I E g price q hg nonneg summ
    (fun h hh i hi => moments.1 i (isub hi) h (esub hh))
    (fun h hh i hi j hj ne => by
      convert moments.2 i (isub hi) j (isub hj) ne h (esub hh) h (esub hh) using 3
      ext z; simp)
  let raw := fun (G : Graph F Δ) => ∑ h ∈ E, g*(erasedMass I g h G*erasedCost I g price h G)
  have eqM (G : Graph F Δ) (h) :
      integrate (fun _ : I => (g:ℝ)) (fun i => edgeBit A G i.1 h) = (erasedMass I g h G:ℝ) := by
    rw [integral_on I (g:ℝ) (fun i => edgeBit A G i h)]
    unfold erasedMass
    push_cast
    apply Finset.sum_congr rfl
    intro i hi; rw [edge_hit A G i h (isub hi)]
  have eqY (G : Graph F Δ) (h) :
      integrate (fun _ : I => (g:ℝ)) (fun i => r i.1*edgeBit A G i.1 h) = (erasedCost I g price h G:ℝ) := by
    rw [integral_on I (g:ℝ) (fun i => r i*edgeBit A G i h)]
    unfold erasedCost
    push_cast
    apply Finset.sum_congr rfl
    intro i hi; rw [edge_hit A G i h (isub hi)]; dsimp only [r]; ring
  have form (G : Graph F Δ) : integrate (fun _ : E => (g:ℝ)) (fun h =>
      (integrate (fun _ : I => (g:ℝ)) (fun i => edgeBit A G i.1 h.1))*
      (integrate (fun _ : I => (g:ℝ)) (fun i => r i.1*edgeBit A G i.1 h.1))) = (raw G:ℝ) := by
    simp_rw [eqM,eqY]
    rw [integral_on E (g:ℝ) (fun h => (erasedMass I g h G:ℝ)*(erasedCost I g price h G:ℝ))]
    dsimp only [raw]; push_cast; rfl
  change integrate (indexWt M) (fun n => _) ≤ _
  apply le_of_eq_of_le (congrArg (integrate (indexWt M)) (funext (fun n => form (indexVal M n))))
  rw [index_mean M (graphOK S geom clock).1 raw]
  have cast := (Rat.cast_le (K:=ℝ)).mpr bound
  push_cast at cast
  apply cast.trans_eq
  unfold integrate avg oldCost
  simp only [← Finset.sum_attach I,← Finset.sum_attach E]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring_nf
  rfl

#print axioms graph_probs
#print axioms real_mixed_bound
end
end KMeansPhysicalCopies
