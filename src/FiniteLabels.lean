import PreparedRadius

namespace KMeansPhysicalCopies
open scoped Classical
noncomputable section

def forgetLabel (A : Finset F) (Δ : ℕ) : Copy A Δ ↪ Copy F Δ where
  toFun p := (p.1.val,p.2)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

def restrictCopies (A : Finset F) (I : Finset (Copy F Δ)) (inside : ∀ u ∈ I, u.1 ∈ A) :
    Finset (Copy A Δ) :=
  I.attach.map ⟨fun z : I => (⟨z.val.1,inside z.val z.property⟩,z.val.2),by
    intro x y eq
    apply Subtype.ext
    exact congrArg (forgetLabel A Δ) eq⟩

theorem forget_restrict (A : Finset F) (I : Finset (Copy F Δ)) (inside : ∀ u ∈ I, u.1 ∈ A) :
    (restrictCopies A I inside).map (forgetLabel A Δ)=I := by
  ext u
  constructor
  · intro hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact i.property
  · intro hu
    let u' : I := ⟨u,hu⟩
    exact Finset.mem_map.mpr ⟨(⟨u.1,inside u hu⟩,u.2),
      Finset.mem_map.mpr ⟨u',Finset.mem_attach _ _,rfl⟩,rfl⟩

theorem restrict_card (A : Finset F) (I : Finset (Copy F Δ)) (inside : ∀ u ∈ I, u.1 ∈ A) :
    (restrictCopies A I inside).card=I.card := by simp [restrictCopies]

def PreparedRun.finiteLabels (U : PreparedRun F X Δ) (A : Finset F) (fallback : A)
    (inside : ∀ u ∈ U.initial.active, u.1 ∈ A) : PreparedRun A X Δ where
  site i := U.site i.val
  fallback := fallback
  clients := U.clients
  initial := {
    active := restrictCopies A U.initial.active inside
    old := fun j => restrictCopies A (U.initial.old j) (fun u hu => inside u (U.initial.lineage j hu))
    mass := by rw [restrict_card]; exact U.initial.mass
    lineage := by
      intro j u hu
      obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hu
      let v : U.initial.active := ⟨z.val,U.initial.lineage j z.property⟩
      exact Finset.mem_map.mpr ⟨v,Finset.mem_attach _ _,rfl⟩
  }
  size j hj := (restrict_card A (U.initial.old j) (fun u hu => inside u (U.initial.lineage j hu))).trans (U.size j hj)

theorem PreparedRun.finite_cost [PseudoMetricSpace X] (U : PreparedRun F X Δ) (A : Finset F) (fallback : A)
    (inside : ∀ u ∈ U.initial.active, u.1 ∈ A) (j : X) :
    (U.finiteLabels A fallback inside).initialCost j=U.initialCost j := by
  let I := U.initial.old j
  let ok := fun u (hu : u ∈ I) => inside u (U.initial.lineage j hu)
  let c := fun u : Copy F Δ => (1/(Δ:ℝ))*dist j (U.site u.1)^2
  change (∑ u ∈ restrictCopies A I ok, c (forgetLabel A Δ u))=∑ u ∈ I,c u
  rw [← Finset.sum_map,forget_restrict]

#print axioms PreparedRun.finite_cost
end
end KMeansPhysicalCopies
