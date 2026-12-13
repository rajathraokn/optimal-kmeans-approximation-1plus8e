import RestrictedRun

namespace KMeansHistory

/-- Distances from a client to the open labels and their original facilities
give identical lists of distinct possible nearest radii, even at ties. -/
theorem projection_distances [DecidableEq X] (π : Λ → X) (d : J → X → ℚ)
    (S : Finset Λ) (j : J) : (S.image π).image (d j) = S.image (fun i => d j (π i)) := by
  rw [Finset.image_image]; rfl

def labelPrice (π : Λ → X) (d : J → X → ℚ) (j : J) (S : Finset Λ) : ℚ :=
  if h : S.Nonempty then
    ((S.image (fun i => d j (π i))).min' (h.image _))^2
  else 0

theorem projected_client [DecidableEq X] (π : Λ → X) (d : X → X → ℚ)
    (j : X) (S : Finset Λ) : clientCost d j (S.image π) = labelPrice π d j S := by
  by_cases h : S.Nonempty
  · have ne := h.image π
    simp only [clientCost,labelPrice,dif_pos h,dif_pos ne]
    simp only [Finset.image_image,Function.comp_def]
  · have e := Finset.not_nonempty_iff_eq_empty.mp h
    simp [e,clientCost,labelPrice]

def projectPlan [DecidableEq X] (π : Λ → X) (P : Plan Λ σ) : Plan X σ where
  startState := P.startState
  step := P.step
  rounds := P.rounds
  centers := fun s => (P.centers s).image π

theorem projected_eligible [DecidableEq X] (π : Λ → X) (P : Plan Λ σ)
    (G : Finset X) (k c : ℕ) (s : σ) (ne : (P.centers s).Nonempty)
    (inside : ∀ i ∈ P.centers s, π i ∈ G) (count : (P.centers s).card ≤ k+c) :
    (projectPlan π P).eligible G k c s = true := by
  apply decide_eq_true
  refine ⟨ne.image _,?_,Finset.card_image_le.trans count⟩
  intro f hf
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
  exact inside i hi

theorem projected_total [DecidableEq X] (π : Λ → X) (P : Plan Λ σ)
    (d : X → X → ℚ) (C : Finset X) (s : σ) :
    (rationalCost d C ((projectPlan π P).centers s):ℝ) =
      ∑ j ∈ C, (labelPrice π d j (P.centers s):ℝ) := by
  rw [cost_sum]
  simp [projectPlan,projected_client]

#print axioms projected_eligible
#print axioms projected_total
end KMeansHistory
