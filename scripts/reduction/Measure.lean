import Lean
open Lean

/-! Declaration-level size measurement: for every constant of a project module, print its module,
kind, whether it is reachable from the three final theorems, its declaration range and a hash of
its type. Run: `lake env lean -s65536 --run scripts/reduction/Measure.lean > constants.tsv`. -/

def roots : List Name :=
  [`KMeansHistory.randomized_metric_kmeans_explicit, `KMeansHistory.randomized_metric_kmeans_legacy,
   `KMeansHistory.randomized_metric_kmeans]

def usedNames (ci : ConstantInfo) : Array Name := Id.run do
  let mut s := ci.getUsedConstantsAsSet
  match ci with
  | .inductInfo v => for n in v.all ++ v.ctors do s := s.insert n
  | .ctorInfo v => s := s.insert v.induct
  | .recInfo v => for n in v.all do s := s.insert n
  | _ => pure ()
  return s.toArray

def reachableFrom (env : Environment) (rs : List Name) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut st : Array Name := rs.toArray
  while h : st.size > 0 do
    let n := st.back
    st := st.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw (IO.userError s!"missing {n}")
    for u in usedNames ci do
      unless seen.contains u do st := st.push u
  return seen

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def toolRoots : List String :=
  ["Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible",
   "ImportGraph", "LeanSearchClient"]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `RandomizedMetricKMeansStatement }] {}
  let reached ← reachableFrom env roots
  IO.eprintln s!"reached {reached.size}"
  let ctx : Core.Context := { fileName := "<measure>", fileMap := default }
  let st : Core.State := { env }
  let out ← IO.getStdout
  for j in [0:env.header.moduleData.size] do
    let mn := env.header.moduleNames[j]!
    if toolRoots.contains mn.getRoot.toString then continue
    let md := env.header.moduleData[j]!
    for k in [0:md.constNames.size] do
      let n := md.constNames[k]!
      let ci := md.constants[k]!
      let (r, _) ← (findDeclarationRanges? n : CoreM _).toIO ctx st
      let (a, b) := match r with
        | some r => (r.range.pos.line, r.range.endPos.line)
        | none => (0, 0)
      let r := if reached.contains n then 1 else 0
      out.putStrLn s!"{mn}\t{n}\t{kind ci}\t{r}\t{a}\t{b}\t{ci.type.hash}\t{n.isInternalDetail}"
