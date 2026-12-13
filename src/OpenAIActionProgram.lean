import OpenAIActionLaw
import OpenAIAtomWordCompiler
import OAI.Combinatorics.KMedian.Probability.BernoulliRunProgram

namespace KMeansPhysicalCopies.ActionOutput
open OAI.MetricKMedian Binary SparseIntegerLaw.BinarySparse
open SparseBernoulli.Program SparseIntegerLaw.DependentProgram

/-- All moments through the fixed degree use a single polynomial-time program
in the encoded vector of candidate probabilities. -/
noncomputable def program (d : ℕ) : PolyProgram Input.encode id
    (fun x : Input => KMeansRuntime.Ticket.atomsWord
      ((integerLawAtoms (SparseBernoulli.run (d:=d) x.p x.feasible x.n)).map
        (fun a => (a.1,List.ofFn a.2)))) := by
  let get : PolyProgram SparseBernoulli.Program.State.encode (ed SparseBernoulli.Program.er)
      (fun z : SparseBernoulli.Program.State => (z.raw view).2) :=
    (PolyProgram.snd Context.encode (ed SparseBernoulli.Program.er)).recode
      (Bundle.raw view) (fun _ => rfl) (fun _ => rfl)
  exact (((runStateProgram d).comp get).comp SparseOutput.atomsProgram).congr _
    (fun x => congrArg KMeansRuntime.Ticket.atomsWord
      (SparseOutput.weightsAndWords_raw (SparseBernoulli.run (d:=d) x.p x.feasible x.n) List.ofFn))

structure Candidates (E : Type) [DecidableEq E] where
  S : Finset E
  n : ℕ
  order : Fin n ≃ ↥S
  p : E → ℚ
  range : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1

def Candidates.input {E : Type} [DecidableEq E] (c : Candidates E) : Input :=
  ⟨c.n,fun i => c.p (c.order i).val,fun i => c.range _ (c.order i).property⟩

end KMeansPhysicalCopies.ActionOutput
