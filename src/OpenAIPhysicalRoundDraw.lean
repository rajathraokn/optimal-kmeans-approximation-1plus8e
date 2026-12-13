import PhysicalRoundWeightMachine
import ClaudeRuntimeCompose

/-! A physical round with supplied graph and action tables followed by one
fair-bit block through the upstream inverse-CDF implementation. -/
set_option maxHeartbeats 600000
namespace KMeansRuntime.Branch

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations KMeansRuntime.Threshold

noncomputable def physicalRoundDraw (d p q : ℕ) (x : List Bool) : List Bool :=
  Ticket.withTableWord Sampler.blockRun (pairBits
    (physicalRoundStream d p q (extractPrefix x), discardPrefix x))

noncomputable def physicalRoundDraw_computes (d p q : ℕ) : PolyComputes (physicalRoundDraw d p q) := by
  unfold physicalRoundDraw
  have stream := apB (g := physicalRoundStream d p q) (f := extractPrefix)
    (physicalRoundStream_computes d p q) extractPrefix_computes
  have both := stream.pair discardPrefix_computes
  exact apB (g := Ticket.withTableWord Sampler.blockRun)
    (f := fun x => pairBits (physicalRoundStream d p q (extractPrefix x), discardPrefix x))
    Compose.ticketBlock_computes both

theorem physicalRoundDraw_spec {G : Type*} (m d p q : ℕ) (state bits : List Bool)
    (graphs : List (ℚ × G)) (gw : G → List Bool) (bal unbal : G → List (ℚ × List Bool)) :
    physicalRoundDraw d p q (pairBits (Ticket.atomsWord (graphs.map (fun a =>
      (a.1, branchInput m state (gw a.2) (bal a.2) (unbal a.2)))), bits)) =
    Sampler.encodeOutcome (Sampler.pick (Ticket.ticketTableOf (graphs.flatMap (fun a =>
      (branchAtoms m d (capWord d p q (state.take (m*d)) (gw a.2)) state
          (gw a.2) (bal a.2) (unbal a.2)).map (fun c => (a.1 * c.1, c.2))))) (Sampler.fairValue bits)) := by
  rw [physicalRoundDraw, extractPrefix_pairBits, discardPrefix_pairBits,
    physicalRoundStream_spec, Compose.ticketBlock_pack]

#print axioms physicalRoundDraw_computes
#print axioms physicalRoundDraw_spec
end KMeansRuntime.Branch
