import OrderedSampling
import OpenAIPhysicalTaper
import OpenAIPhysicalGraphLaw
import OAI.Combinatorics.KMedian.Process.CopyGraphProgram

/-! Polynomial-time construction of the weighted graph support from the metric,
the clock constants and active-copy mask, in the upstream binary encoding. -/
namespace KMeansPhysicalCopies.GraphFromState
open KMeansRounding Finset OAI.MetricKMedian
open RationalPhysicalKernel (copyOrder enumeration)
open Binary SparseIntegerLaw.BinarySparse
open RationalPhysicalKernel

structure State where
  m : ℕ
  Δ : ℕ
  active : Finset (Copy (Fin m) Δ)
  geom : Geometry (Fin m)
  clock : Clock Δ
  enough : Δ ≤ active.card

local instance {m Δ : ℕ} : LinearOrder (Copy (Fin m) Δ) := copyOrder

def State.input (s : State) : CopyGraphProgram.Input where
  f := s.m
  Δ := s.Δ
  d := s.geom.d
  g := 1/(s.Δ:ℚ)
  P := s.clock.τ
  positive := s.clock.taper.1
  A := s.active

theorem State.q_eq (s : State) :
    s.input.taper.qInput.q = sparseGraphInput s.active s.geom s.clock (enumeration s.active) := by
  funext h i
  let e := RationalPhysicalKernel.CopyList.ordinal s.active
  have ownEq : (s.input.taper.own i) =
      (univ.filter fun j => (e j).val.1 = (e i).val.1) := by
    change (RationalPhysicalKernel.own s.active (enumeration s.active i)).map
      (enumeration s.active).symm.toEmbedding = (univ.filter fun j : Fin s.active.card =>
        (enumeration s.active j).val.1 = (enumeration s.active i).val.1)
    ext j
    simp only [mem_map_equiv,Equiv.symm_symm,RationalPhysicalKernel.own,mem_filter,mem_univ,true_and]
  change Taper.sourceMarginals _ _ _ (s.input.taper.own i) _ h = _
  rw [ownEq]
  exact physical_sourceMarginals_eq s.active s.geom s.clock s.enough e i h

theorem order_eq (m Δ : ℕ) :
    (copyOrder (F:=Fin m) (Δ:=Δ)) = lexOrder (Fin m) (Fin Δ) :=
  LinearOrder.ext (fun _ _ => Iff.rfl)

theorem State.ordered_q (s : State) (h i : Fin s.active.card) :
    s.input.taper.qInput.q h i =
      (orderedNode s.active s.geom s.clock.τ (enumeration s.active i).val).2
        (enumeration s.active h).val := by
  rw [s.q_eq]
  unfold sparseGraphInput pivotNode orderedNode
  exact congrArg (fun o : LinearOrder (Copy (Fin s.m) s.Δ) =>
    (@clippedNode (Fin s.m) s.Δ inferInstance o s.active s.geom s.clock.τ
      (enumeration s.active i).val).2 (enumeration s.active h).val) (order_eq s.m s.Δ)

noncomputable def State.law (s : State) := SparseGraph.law
  (sparseGraphInput s.active s.geom s.clock (enumeration s.active))

noncomputable def State.table (s : State) : Data SparseGraph.ListOperation.Table :=
  ((s.law.law.denominator,List.ofFn s.law.law.numerator),
   s.law.states.toList.map SparseGraph.ListOperation.view)

theorem State.result_eq (s : State) : s.input.result = s.table := by
  rw [← CopyGraphProgram.result_eq, SparseGraph.Program.QInput.result, s.q_eq]
  rfl

/-- Input is a facility distance table, the full active-copy mask, and the
clock constants. Output gives the common denominator, ordered numerators,
and ordered graphs on the active copies. -/
noncomputable def program : PolyProgram (fun s : State => s.input.encode)
    (ed SparseGraph.ListOperation.et) State.table :=
  CopyGraphProgram.program.recode State.input (fun _ => rfl) (fun s => congrArg _ s.result_eq)

#print axioms State.ordered_q
#print axioms State.q_eq
#print axioms program
end KMeansPhysicalCopies.GraphFromState
