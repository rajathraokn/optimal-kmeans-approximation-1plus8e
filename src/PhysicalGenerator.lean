import PhysicalSourceScores
import Generator

/-! Identify the actual sum of outgoing-set source scores with the
row/column generator used in the graph-average inequality (24). -/
namespace KMeansPhysicalCopies
open KMeansPhysicalGenerator KMeansFCI
open scoped BigOperators Classical
noncomputable section
universe u
variable {F : Type u} {Δ : ℕ}

def edgeBit (A : Finset (Copy F Δ)) (G : Graph F Δ) (i h : Copy F Δ) : ℝ :=
  if i ∈ outgoing A G h then 1 else 0

def fullGenerator (A S : Finset (Copy F Δ)) (G : Graph F Δ) (price : F → ℝ)
    (g m B b : ℝ) :=
  ∑ h ∈ A, g*actionScore A S G price g m B b (h,none)

theorem integral_on {T : Type*} (S : Finset T) (g : ℝ) (f : T → ℝ) :
    integrate (fun _ : S => g) (fun i => f i.1) = ∑ i ∈ S, g*f i :=
  Finset.sum_attach S (fun i => g*f i)

private theorem hit_integral (A S : Finset (Copy F Δ)) (G : Graph F Δ) (h : Copy F Δ) (g : ℝ)
    (f : Copy F Δ → ℝ) :
    integrate (fun _ : S => g) (fun i => f i.1 * edgeBit A G i.1 h) = oldCost g f (S ∩ outgoing A G h) := by
  rw [integral_on S g (fun i => f i*edgeBit A G i h)]
  unfold oldCost
  rw [← Finset.filter_mem_eq_inter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hit : i ∈ outgoing A G h <;> simp [edgeBit,hit]

private theorem out_mass (A S : Finset (Copy F Δ)) (G : Graph F Δ) (h : Copy F Δ) (g : ℝ) :
    integrate (fun _ : S => g) (fun i => edgeBit A G i.1 h) = oldMass g (S ∩ outgoing A G h) := by
  have one := hit_integral A S G h g (fun _ => 1)
  simpa [oldCost,oldMass,mul_comm] using one

private theorem retained_gain (A S : Finset (Copy F Δ)) (G : Graph F Δ) (h : Copy F Δ) (g : ℝ)
    (z : Copy F Δ → ℝ) :
    integrate (fun _ : S => g) (fun i => (1-edgeBit A G i.1 h)*max 0 (z i.1)) =
      ∑ i ∈ S \ outgoing A G h, g*max (z i) 0 := by
  rw [integral_on S g (fun i => (1-edgeBit A G i h)*max 0 (z i))]
  have ez : S.filter (fun i => i ∉ outgoing A G h) = S \ outgoing A G h := by ext i; simp
  rw [← ez,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hit : i ∈ outgoing A G h <;> simp [edgeBit,hit,max_comm]

/-- At each graph, the pre-existing algebraic generator equals the
physical sum over the actual active copies. -/
theorem fullGenerator_eq (A S : Finset (Copy F Δ)) (G : Graph F Δ) (price : F → ℝ)
    (g m B b : ℝ) (live : S ⊆ A) :
    let E := A \ S
    let c := fun (i : Copy F Δ) => price i.1
    let a := 1+m+B*oldMass g S
    let V := oldCost g c S
    let f := frozenValue g m B b c S
    fullGenerator A S G price g m B b =
      atGraph (fun _ : S => g) (fun i => c i.1) (fun _ : E => g) (fun h => min b (c h.1))
        (fun i h => edgeBit A G i.1 h.1) (fun i h => edgeBit A G i.1 h.1) a B V f := by
  let E := A \ S
  let c := fun (i : Copy F Δ) => price i.1
  let a := 1+m+B*oldMass g S
  let V := oldCost g c S
  let f := frozenValue g m B b c S
  let score := fun h => actionScore A S G price g m B b (h,none)
  have inside (h : S) : c h.1 - integrate (fun _ : S => g)
        (fun i => (1-edgeBit A G i.1 h.1)*max 0 (c h.1-a*c i.1)) - f = score h.1 := by
    rw [retained_gain A S G h.1 g (fun i => c h.1-a*c i)]
    simp only [score,actionScore,chunk,h.property,if_true]
    rfl
  have outside (h : E) :
    (integrate (fun _ : S => g) (fun i => edgeBit A G i.1 h.1))*min b (c h.1) -
      a*integrate (fun _ : S => g) (fun i => c i.1*edgeBit A G i.1 h.1) -
      B*(integrate (fun _ : S => g) (fun i => edgeBit A G i.1 h.1))*(V-
       integrate (fun _ : S => g) (fun i => c i.1*edgeBit A G i.1 h.1)) = score h.1 := by
    rw [out_mass,hit_integral]
    simp only [score,actionScore,chunk,(Finset.mem_sdiff.mp h.property).2,if_false]
    rfl
  unfold atGraph
  change _ = integrate (fun _ : S => g) _ + integrate (fun _ : E => g) _
  calc
    _ = integrate (fun _ : S => g) (fun h => score h.1) +
        integrate (fun _ : E => g) (fun h => score h.1) := by
      rw [integral_on S g score,integral_on E g score,add_comm]
      exact (Finset.sum_sdiff live).symm
    _ = _ := congrArg₂ (·+·) (congrArg (integrate (fun _ : S => g)) (funext inside).symm)
      (congrArg (integrate (fun _ : E => g)) (funext outside).symm)

/-- Only sources outside S are counted in this budget. Exact total
incoming degree supplies its upper bound. -/
theorem column_budget (A S : Finset (Copy F Δ)) (G : Graph F Δ) (g : ℝ) (i : Copy F Δ)
    (hi : i ∈ A) (degree : (inbound A G i).card=Δ) (hg : 0 ≤ g) (scale : g*(Δ:ℝ)=1) :
    integrate (fun _ : ↥(A \ S) => g) (fun h => edgeBit A G i h.1) ≤ 1 := by
  rw [integral_on (A \ S) g (fun h => edgeBit A G i h)]
  have incl : ∑ h ∈ A \ S, g*edgeBit A G i h ≤ ∑ h ∈ A, g*edgeBit A G i h :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun j _ _ => by
      unfold edgeBit; split <;> simp [hg])
  apply incl.trans_eq
  have form : ∑ h ∈ A, g*edgeBit A G i h = ∑ _h ∈ inbound A G i, g := by
    unfold inbound
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h _
    by_cases edge : (i,h) ∈ G <;> simp [edgeBit,outgoing,hi,edge]
  rw [form,Finset.sum_const,nsmul_eq_mul,degree,mul_comm,scale]

theorem generator_lower (A S : Finset (Copy F Δ)) (G : Graph F Δ) (price : F → ℝ)
    (g m B b : ℝ) (hg : 0 ≤ g) (hm : 0 ≤ m ∧ m ≤ 8) (hb : 0 ≤ B ∧ B ≤ 4)
    (cap : 0 ≤ b) (nn : ∀ s, 0 ≤ price s) (live : S ⊆ A) (unit : oldMass g S ≤ 1)
    (degree : ∀ i ∈ A, (inbound A G i).card=Δ) (scale : g*(Δ:ℝ)=1) :
    let Q := oldCost g (fun i => price i.1) S+(1-oldMass g S)*b
    (-(30*Q)) ≤ fullGenerator A S G price g m B b := by
  let E := A \ S
  let c := fun (i : Copy F Δ) => price i.1
  let y := oldMass g S
  let V := oldCost g c S
  let f := frozenValue g m B b c S
  let a := 1+m+B*y
  let Q := V+(1-y)*b
  have cf := coefficient_range S g m B hg hm hb unit
  have y0 : 0 ≤ y := mul_nonneg hg (Nat.cast_nonneg _)
  have V0 : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg hg (nn i.1)
  change 0 ≤ a ∧ a ≤ 13 at cf
  change y ≤ 1 at unit
  have diff := mul_nonneg (sub_nonneg.mpr unit) cap
  have Vle : V ≤ Q := le_add_of_nonneg_right diff
  have f0 : 0 ≤ f := add_nonneg (mul_nonneg cf.1 V0) diff
  have fQ : f ≤ 13*Q := by
    change a*V+(1-y)*b ≤ 13*(V+(1-y)*b)
    linarith only [mul_le_mul_of_nonneg_right cf.2 V0,diff]
  have mass : (∑ _i : S, g)=y := by simp [y,oldMass,mul_comm]
  have bits (i h : Copy F Δ) : 0 ≤ edgeBit A G i h ∧ edgeBit A G i h ≤ 1 := by
    unfold edgeBit; split <;> norm_num
  have sub := signed_generator (fun _ : S => g) (fun i => c i.1) (fun _ : E => g) (fun h => min b (c h.1))
    (fun i h => edgeBit A G i.1 h.1) (fun i h => edgeBit A G i.1 h.1) a B V f y
    (fun _ => hg) (fun i => nn _) (fun _ => hg) (fun h => le_min cap (nn _))
    (fun i h => bits _ _) (fun i h => (bits _ _).1)
    (fun i => column_budget A S G g i.1 (live i.property) (degree _ (live i.property)) hg scale) mass
    (integral_on S g c) unit cf.1 hb.1
  rw [fullGenerator_eq A S G price g m B b live]
  apply le_trans _ sub
  change -(30*Q) ≤ -y*f-a*V-B*V*y
  have p1 := mul_le_mul unit fQ f0 (by norm_num)
  have p2 := mul_le_mul cf.2 Vle V0 (by norm_num)
  have p3 := mul_le_mul (mul_le_mul hb.2 Vle V0 (by norm_num)) unit y0
    (mul_nonneg (by norm_num) (V0.trans Vle))
  linarith only [p1,p2,p3]

#print axioms fullGenerator_eq
#print axioms generator_lower
end
end KMeansPhysicalCopies
