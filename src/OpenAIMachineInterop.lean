import OAI.Combinatorics.KMedian.Binary.BooleanPolynomial
import OAI.Combinatorics.KMedianRecovery.Recovery.StackLength

/-! The two upstream libraries use the same finite Boolean-stack instruction
set. Moving a program between their interfaces preserves its code and clock. -/
namespace KMeansPhysicalCopies.MachineInterop
open OAI.MetricKMedian OAI.MetricKMedianRecovery.BitMachine

def fromRecoveryMachine (p : Program) : Binary.Machine where
  K := p.K
  input := p.input
  output := p.output
  Label := p.Label
  main := p.main
  State := p.State
  initial := p.initial
  code := p.code

def fromRecovery {f : List Bool → List Bool} (p : PolyComputes f) : Binary.PolyProgram id id f where
  machine := fromRecoveryMachine p.program
  time := p.time
  outputs := p.outputs

def toRecoveryMachine (p : Binary.Machine) : Program where
  K := p.K
  input := p.input
  output := p.output
  Label := p.Label
  main := p.main
  State := p.State
  initial := p.initial
  code := p.code

def toRecovery {f : List Bool → List Bool} (p : Binary.PolyProgram id id f) : PolyComputes f where
  program := toRecoveryMachine p.machine
  time := p.time
  outputs := p.outputs

#print axioms fromRecovery
#print axioms toRecovery
end KMeansPhysicalCopies.MachineInterop
