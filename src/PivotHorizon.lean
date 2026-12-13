import PivotUpdates
open KMeansHistory hiding Law
namespace KMeansPhysicalCopies
open KMeansRounding
open private KMeansPhysicalCopies.at_start from PhysicalHistories
open private KMeansPhysicalCopies.selectedActions from PivotPhysical
variable {F C : Type*} {Δ : ℕ} [DecidableEq F] [LinearOrder (Copy F Δ)]
  [LinearOrder (Copy F Δ × Copy F Δ)] [LinearOrder (Action F Δ)]

omit [LinearOrder (Copy F Δ × Copy F Δ)] [LinearOrder (Action F Δ)] in
/-- The fallback makes this routine total on arbitrary actions and graphs. -/
def applyDraw (S : State F C Δ) (B : ℚ) (z : Graph F Δ × Sample F Δ) : State F C Δ :=
  let e := effects S.active z.1 B z.2
  let V := refill S.active e.1 e.2
  if hv : Δ ≤ V.card then
    ⟨V,fun c => keep (S.old c) e.1 e.2,hv,fun c => by
      dsimp only [V]
      rw [keep_eq,refill_eq]
      exact old_in_next _ _ _ _ (S.lineage c)⟩
  else S

end KMeansPhysicalCopies
