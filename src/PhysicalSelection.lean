import PreparedClient
import RationalSelection

namespace KMeansHistory
def states (L : Law σ) := L.atoms.map Prod.snd

theorem states_bind (L : Law A) (step : A → Law B) :
    states (bind L step) = (states L).flatMap (fun x => states (step x)) := by
  change (L.atoms.flatMap (fun x => (step x.2).atoms.map (fun v => (x.1*v.1,v.2)))).map Prod.snd =
    (L.atoms.map Prod.snd).flatMap _
  simp only [List.flatMap_map,List.map_flatMap,List.map_map]
  rfl

theorem states_bind_map (L : Law A) (L' : Law A') (p : A → A') (q : B → B')
    (a : A → Law B) (b : A' → Law B') (inputs : (states L).map p=states L')
    (steps : ∀ u, (states (a u)).map q=states (b (p u))) :
    (states (bind L a)).map q=states (bind L' b) := by
  rw [states_bind,states_bind,← inputs,List.flatMap_map,List.map_flatMap]
  simp_rw [steps]

theorem cheapest_image (f : A → B) (price : B → ℚ) (xs : List A) :
    cheapest price (xs.map f) = (cheapest (price ∘ f) xs).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,cheapest,ih]
    cases v : cheapest (price ∘ f) xs with
    | none => rfl
    | some b =>
      by_cases h : price (f a) ≤ price (f b) <;> simp [h]

theorem pick_image (L : Law A) (L' : Law B) (f : A → B) (ok : B → Bool) (price : B → ℚ)
    (lists : (states L).map f=states L') :
    pick L' ok price=(pick L (ok ∘ f) (price ∘ f)).map f := by
  change cheapest price ((states L').filter ok)=_
  rw [← lists,List.filter_map,cheapest_image]
  rfl
theorem selected_image [DecidableEq X] (P : Plan X A) (Q : Plan X B) (f : A → B)
    (d : X → X → ℚ) (C G : Finset X) (k c : ℕ)
    (lists : (states P.finalLaw).map f=states Q.finalLaw) (centers : ∀ u, P.centers u=Q.centers (f u)) :
    Q.selected d C G k c=P.selected d C G k c := by
  let e := Q.eligible G k c
  let v := fun u => rationalCost d C (Q.centers u)
  have ep : P.eligible G k c = e ∘ f := by
    funext u
    simp only [Plan.eligible,e,Function.comp_apply,centers]
  have vp : (fun u => rationalCost d C (P.centers u)) = v ∘ f := by
    funext u
    exact congrArg (rationalCost d C) (centers u)
  have pickEq := pick_image P.finalLaw Q.finalLaw f e v lists
  unfold Plan.selected
  rw [ep,vp,pickEq]
  cases pick P.finalLaw (e ∘ f) (v ∘ f) with
  | none => rfl
  | some a => exact (centers a).symm

end KMeansHistory

namespace KMeansPhysicalCopies
open KMeansHistory
open scoped Classical
noncomputable section

theorem step_states [SamplingOrder F] (geom : Geometry F) (clock : Clock Δ) (threshold : State F X Δ → Graph F Δ → ℚ)
    (price : X → F → ℝ) (coef : X → Finset (Copy F Δ) → ℝ) (T : Tracked F X Δ) :
    (states (trackedStep geom clock threshold price coef T)).map Tracked.phys =
      states (adaptiveStep geom clock threshold T.phys) := by
  unfold trackedStep adaptiveStep
  apply states_bind_map _ _ id _ _ _ (by simp) 
  intro G
  dsimp only [id_eq]
  unfold trackBranch branchStep
  split
  · apply states_bind_map _ _ id _ _ _ (by simp)
    intro w
    rfl
  · rfl

theorem run_states [SamplingOrder F] (geom : Geometry F) (clock : ℕ → Clock Δ) (threshold : ℕ → State F X Δ → Graph F Δ → ℚ)
    (price : X → F → ℝ) (coef : ℕ → X → Finset (Copy F Δ) → ℝ) (u : Tracked F X Δ) (n : ℕ) :
    (states (run u (fun r => trackedStep geom (clock r) (threshold r) price (coef r)) n)).map Tracked.phys =
      states (run u.phys (fun r => adaptiveStep geom (clock r) (threshold r)) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact states_bind_map _ _ Tracked.phys Tracked.phys _ _ ih
      (step_states geom (clock n) (threshold n) price (coef n))

variable [LinearOrder F] [LinearOrder X] [PseudoMetricSpace X]
variable (U : PreparedRun F X Δ) (d : X → X → ℚ) (metric : ∀ i j, (d i j:ℝ)=dist i j)
variable (S : Schedule Δ h) (b : ℚ)

/-- The selection algorithm carries only the physical state. -/
def PreparedRun.physicalPlan : Plan X (State F X Δ) where
  startState := U.initial
  step r := adaptiveStep (U.geometry d metric) (S.clock r) (fun u G => heavyThreshold b u.active G)
  rounds := S.rounds
  centers := fun u => (physicalCenters U.clients U.initial.old (U.radius d) U.fallback u).image U.site

theorem PreparedRun.selection_eq (C G : Finset X) (k c : ℕ) :
    (U.physicalPlan d metric S b).selected d C G k c = (U.plan d metric S b).selected d C G k c := by
  apply selected_image (U.plan d metric S b) (U.physicalPlan d metric S b) Tracked.phys d C G k c _ (fun _ => rfl)
  exact run_states _ S.clock (fun _ u G => heavyThreshold b u.active G) U.price S.coefficient
    (initialTracked U.initial) S.rounds

#print axioms PreparedRun.selection_eq
end
end KMeansPhysicalCopies
