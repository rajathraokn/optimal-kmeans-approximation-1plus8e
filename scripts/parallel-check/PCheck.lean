import Lean
import Lean.Replay
open Lean

/-!
Parallel per-module kernel check of the closure of the final k-means theorems.

* Reachable constants are computed as in `scripts/Replay.lean` (used constants, plus `all` and
  `ctors` of inductives, plus `Eq`/`Eq.refl` for `Quot`), rejecting unsafe/partial constants and
  nonstandard axioms. The roots are the three final theorems, each required to be a theorem, plus the
  constants the kernel refers to by hard-coded name (literals, `Nat` acceleration, `Quot`, ...).
* Toolchain constants (`Init`, `Std`, `Lean`, `Lake`) are replayed from an EMPTY environment, and
  every replayed constant is compared field by field with the stored one.
* Every other module M is checked on its own: all of M's constants are renamed under a fresh root
  `_kmchk` (the root is checked to be unused), M's reachable constants are replayed by
  `Lean.Kernel.Environment.replay` into the imported environment, and every replayed constant is
  compared field by field with the renamed stored one. The worker reports, as dependency edges, the
  modules owning the stored constants the batch uses. The driver (`parallel_check.py`) checks that
  these edges form an acyclic graph, so the stored constants a batch relies on are themselves checked
  (well-founded induction; the base case is the toolchain fresh replay).
* For a name declared identically in several modules (Lean 4.34 accepts such duplicates on import),
  the owner is the module whose declaration equals the stored constant. Modules whose duplicates make
  them depend on each other are checked together by `checkUnit` (worker input `i,j`); `contract.py`
  then merges them into one node and rechecks acyclicity.
-/

namespace PCheck

def roots : List Name :=
  [`KMeansHistory.randomized_metric_kmeans_explicit, `KMeansHistory.randomized_metric_kmeans_legacy,
   `KMeansHistory.randomized_metric_kmeans]

/-- Names the kernel may use without them occurring in a term (literal expansion, GMP-accelerated
`Nat` functions, `Quot`, `Eq`, `Decidable`, ...). Those that exist are added to the closure. -/
def kernelNames : List Name :=
  [`Nat, `Nat.zero, `Nat.succ, `Nat.add, `Nat.sub, `Nat.mul, `Nat.div, `Nat.mod, `Nat.gcd, `Nat.beq,
   `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight, `Nat.pow, `Nat.log2,
   `Nat.pred, `Nat.decEq, `Nat.decLe, `Nat.decLt, `instDecidableEqNat,
   `String, `String.mk, `String.ofList, `String.ofByteArray, `String.toByteArray, `ByteArray,
   `ByteArray.mk, `Char, `Char.mk, `Char.ofNat, `UInt8, `UInt32, `Fin, `Fin.mk, `BitVec,
   `List, `List.cons, `List.nil, `Array, `Array.mk, `Bool, `Bool.true, `Bool.false, `Eq, `Eq.refl,
   `HEq, `Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Decidable, `Decidable.isTrue, `Decidable.isFalse,
   `Decidable.decide, `PUnit, `PUnit.unit, `Unit, `True, `False, `And, `Or, `Not]

def pfx : Name := Name.mkSimple "_kmchk"

def prefixName : Name → Name
  | .anonymous => pfx
  | .str p s => Name.mkStr (prefixName p) s
  | .num p k => Name.mkNum (prefixName p) k

structure Ren where
  set : NameSet

def Ren.n (r : Ren) (n : Name) : Name := if r.set.contains n then prefixName n else n

partial def Ren.e (r : Ren) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => if r.set.contains n then some (.const (prefixName n) us) else none
    | .proj t i b => if r.set.contains t then some (.proj (prefixName t) i (r.e b)) else none
    | _ => none

def Ren.cv (r : Ren) (v : ConstantVal) : ConstantVal :=
  { v with name := r.n v.name, type := r.e v.type }

def Ren.ci (r : Ren) : ConstantInfo → ConstantInfo
  | .axiomInfo v => .axiomInfo { v with toConstantVal := r.cv v.toConstantVal }
  | .defnInfo v => .defnInfo { v with toConstantVal := r.cv v.toConstantVal, value := r.e v.value,
                                       all := v.all.map r.n }
  | .thmInfo v => .thmInfo { v with toConstantVal := r.cv v.toConstantVal, value := r.e v.value,
                                     all := v.all.map r.n }
  | .opaqueInfo v => .opaqueInfo { v with toConstantVal := r.cv v.toConstantVal, value := r.e v.value,
                                           all := v.all.map r.n }
  | .quotInfo v => .quotInfo { v with toConstantVal := r.cv v.toConstantVal }
  | .inductInfo v => .inductInfo { v with toConstantVal := r.cv v.toConstantVal,
                                           all := v.all.map r.n, ctors := v.ctors.map r.n }
  | .ctorInfo v => .ctorInfo { v with toConstantVal := r.cv v.toConstantVal, induct := r.n v.induct }
  | .recInfo v => .recInfo { v with toConstantVal := r.cv v.toConstantVal, all := v.all.map r.n,
                                     rules := v.rules.map fun ru =>
                                       { ru with ctor := r.n ru.ctor, rhs := r.e ru.rhs } }

def quotKindEq : QuotKind → QuotKind → Bool
  | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
  | _, _ => false

/-- Field-by-field equality of constant infos. -/
def sameCI : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b => a == b
  | .defnInfo a, .defnInfo b => a == b
  | .thmInfo a, .thmInfo b => a == b
  | .opaqueInfo a, .opaqueInfo b => a == b
  | .quotInfo a, .quotInfo b => a.toConstantVal == b.toConstantVal && quotKindEq a.kind b.kind
  | .inductInfo a, .inductInfo b =>
      a.toConstantVal == b.toConstantVal && a.numParams == b.numParams &&
      a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors &&
      a.numNested == b.numNested && a.isRec == b.isRec && a.isUnsafe == b.isUnsafe &&
      a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | _, _ => false

/-- Every constant a `ConstantInfo` mentions, including recursor rule right-hand sides. -/
def usedNames (ci : ConstantInfo) : NameSet := Id.run do
  let mut s := ci.getUsedConstantsAsSet
  if let .recInfo v := ci then
    for ru in v.rules do
      s := s.insert ru.ctor
      s := s ++ ru.rhs.getUsedConstantsAsSet
  if let .inductInfo v := ci then
    s := s ++ NameSet.ofList v.all
  if let .ctorInfo v := ci then
    s := s.insert v.induct
  return s

def reachableFrom (env : Environment) (start : List Name) : IO (Std.HashMap Name ConstantInfo) := do
  let mut pending := start
  let mut reached : Std.HashMap Name ConstantInfo := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if reached.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"missing {n}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"unexpected unsafe or partial dependency {n}")
    if let .axiomInfo _ := ci then
      if ![`propext, `Classical.choice, `Quot.sound].contains n then
        throw (IO.userError s!"unexpected axiom {n}")
    reached := reached.insert n ci
    for m in ci.getUsedConstantsAsSet do
      if !reached.contains m then pending := m :: pending
    if let .inductInfo i := ci then pending := i.all ++ i.ctors ++ pending
    if let .quotInfo _ := ci then pending := [`Eq, `Eq.refl] ++ pending
  return reached

def isToolchain (m : Name) : Bool := [`Init, `Std, `Lean, `Lake].contains m.getRoot

structure Ctx where
  env : Environment
  reached : Std.HashMap Name ConstantInfo
  /-- reachable constants by module index -/
  groups : Std.HashMap Nat (Array ConstantInfo)
  /-- all constants by module index -/
  allNames : Std.HashMap Nat NameSet
  /-- for names declared in several modules: the module whose declaration is the stored one -/
  dupOwner : Std.HashMap Name Nat
  extra : Nat

def modIdx (env : Environment) (n : Name) : Option Nat :=
  (env.getModuleIdxFor? n).map (·.toNat)

/-- Module that owns `n`: for a name declared in several modules (identical duplicate theorems are
accepted on import), the module whose declaration is the one stored in the environment. -/
def owner (env : Environment) (dup : Std.HashMap Name Nat) (n : Name) : Option Nat :=
  match dup[n]? with
  | some j => some j
  | none => modIdx env n

def load : IO Ctx := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `RandomizedMetricKMeansStatement }] {}
  for r in roots do
    match env.find? r with
    | some (.thmInfo _) => pure ()
    | _ => throw (IO.userError s!"root {r} is missing or not a theorem")
  let base ← reachableFrom env roots
  let kn := kernelNames.filter fun n => (env.find? n).isSome
  let reached ← reachableFrom env (roots ++ kn)
  -- names declared in more than one module
  let mut decls : Std.HashMap Name (Array (Nat × ConstantInfo)) := {}
  for j in [0:env.header.moduleData.size] do
    let md := env.header.moduleData[j]!
    for k in [0:md.constNames.size] do
      let n := md.constNames[k]!
      if reached.contains n then
        decls := decls.insert n ((decls.getD n #[]).push (j, md.constants[k]!))
  let mut dupOwner : Std.HashMap Name Nat := {}
  for (n, ds) in decls.toList do
    if ds.size > 1 then
      let some stored := env.find? n | throw (IO.userError s!"missing {n}")
      match ds.toList.filter (fun (_, ci) => sameCI ci stored) with
      | (j, _) :: _ => dupOwner := dupOwner.insert n j
      | [] => throw (IO.userError s!"duplicate {n}: no declaring module matches the stored constant")
  let mut groups : Std.HashMap Nat (Array ConstantInfo) := {}
  for (n, ci) in reached.toList do
    let some i := owner env dupOwner n | throw (IO.userError s!"constant without module: {n}")
    groups := groups.insert i ((groups.getD i #[]).push ci)
  let mut allNames : Std.HashMap Nat NameSet := {}
  for (n, _) in env.constants.map₁.toList do
    if n.getRoot == pfx then throw (IO.userError s!"prefix {pfx} is not fresh: {n}")
    if let some i := owner env dupOwner n then
      if groups.contains i then
        allNames := allNames.insert i ((allNames.getD i {}).insert n)
  return { env, reached, groups, allNames, dupOwner, extra := reached.size - base.size }

def modName (c : Ctx) (i : Nat) : Name := c.env.header.moduleNames[i]!

/-- Check module `i`: renamed replay against the full environment, order check, field comparison. -/
def checkModule (c : Ctx) (kenv : Kernel.Environment) (i : Nat) : IO (Nat × Array Nat) := do
  let some consts := c.groups[i]? | throw (IO.userError "no reachable constants for this module")
  if isToolchain (modName c i) then throw (IO.userError "toolchain module sent to worker")
  let mut rs := c.allNames.getD i {}
  for ci in consts do rs := rs.insert ci.name
  let r : Ren := ⟨rs⟩
  let mut m : Std.HashMap Name ConstantInfo := {}
  let mut deps : Std.HashSet Nat := {}
  for ci in consts do
    if let .axiomInfo _ := ci then throw (IO.userError s!"axiom outside the toolchain: {ci.name}")
    if let .quotInfo _ := ci then throw (IO.userError s!"quot constant outside the toolchain: {ci.name}")
    -- dependency edges: every module (outside the toolchain) whose stored constants this batch uses;
    -- the driver checks that these edges form an acyclic graph
    for u in usedNames ci do
      unless rs.contains u do
        match owner c.env c.dupOwner u with
        | some j =>
          if j == i then throw (IO.userError s!"{ci.name} uses {u} of its own module outside the rename set")
          unless isToolchain (modName c j) do deps := deps.insert j
        | none => throw (IO.userError s!"{ci.name} uses {u}, which has no module")
    let ci' := r.ci ci
    if (kenv.find? ci'.name).isSome then throw (IO.userError s!"renamed name already exists: {ci'.name}")
    m := m.insert ci'.name ci'
  let out ← kenv.replay m
  for (n, ci') in m.toList do
    match out.find? n with
    | some o => unless sameCI o ci' do throw (IO.userError s!"replayed constant differs from stored: {n}")
    | none => throw (IO.userError s!"not replayed: {n}")
  return (m.size, deps.toArray.qsort (· < ·))

/-- Check several modules as one unit (for modules whose stored duplicate declarations make them
depend on each other): every constant of every module in `is` is renamed and replayed together. -/
def checkUnit (c : Ctx) (kenv : Kernel.Environment) (is : Array Nat) : IO (Nat × Array Nat) := do
  let mut consts : Array ConstantInfo := #[]
  let mut rs : NameSet := {}
  for i in is do
    let some cs := c.groups[i]? | throw (IO.userError s!"no reachable constants for module {i}")
    if isToolchain (modName c i) then throw (IO.userError "toolchain module sent to worker")
    consts := consts ++ cs
    for n in (c.allNames.getD i {}).toList do rs := rs.insert n
  for ci in consts do rs := rs.insert ci.name
  let r : Ren := ⟨rs⟩
  let mut m : Std.HashMap Name ConstantInfo := {}
  let mut deps : Std.HashSet Nat := {}
  for ci in consts do
    if let .axiomInfo _ := ci then throw (IO.userError s!"axiom outside the toolchain: {ci.name}")
    if let .quotInfo _ := ci then throw (IO.userError s!"quot constant outside the toolchain: {ci.name}")
    for u in usedNames ci do
      unless rs.contains u do
        match owner c.env c.dupOwner u with
        | some j =>
          if is.contains j then throw (IO.userError s!"{ci.name} uses {u} of the unit outside the rename set")
          unless isToolchain (modName c j) do deps := deps.insert j
        | none => throw (IO.userError s!"{ci.name} uses {u}, which has no module")
    let ci' := r.ci ci
    if (kenv.find? ci'.name).isSome then throw (IO.userError s!"renamed name already exists: {ci'.name}")
    if m.contains ci'.name then throw (IO.userError s!"constant listed twice: {ci'.name}")
    m := m.insert ci'.name ci'
  let out ← kenv.replay m
  for (n, ci') in m.toList do
    match out.find? n with
    | some o => unless sameCI o ci' do throw (IO.userError s!"replayed constant differs from stored: {n}")
    | none => throw (IO.userError s!"not replayed: {n}")
  return (m.size, deps.toArray.qsort (· < ·))

def oneLine (s : String) : String := (s.replace "\n" " ⏎ ").take 2000 |>.toString

def planMode : IO Unit := do
  let c ← load
  IO.println s!"REACHED\t{c.reached.size}\t{c.extra}"
  for (n, j) in c.dupOwner.toList do
    IO.println s!"DUP\t{n}\t{modName c j}"
  for (i, cs) in c.groups.toList do
    let n := modName c i
    IO.println s!"MOD\t{i}\t{cs.size}\t{if isToolchain n then "toolchain" else "module"}\t{n}"

def toolchainMode : IO Unit := do
  let c ← load
  let mut tc : Std.HashMap Name ConstantInfo := {}
  for (i, cs) in c.groups.toList do
    if isToolchain (modName c i) then
      for ci in cs do tc := tc.insert ci.name ci
  let t0 ← IO.monoMsNow
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay tc
  for (n, ci) in tc.toList do
    match fresh.find? n with
    | some o => unless sameCI o ci do throw (IO.userError s!"toolchain constant differs from stored: {n}")
    | none => throw (IO.userError s!"toolchain constant not replayed: {n}")
  IO.println s!"OK\ttoolchain\t{tc.size}\t{(← IO.monoMsNow) - t0}"

def workerMode : IO Unit := do
  let c ← load
  let kenv := c.env.toKernelEnv
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut total := 0
  for (i, cs) in c.groups.toList do
    unless isToolchain (modName c i) do total := total + cs.size
  stdout.putStrLn s!"READY\t{c.reached.size}\t{total}"
  stdout.flush
  repeat
    let line := (← stdin.getLine).trimAscii.toString
    if line.isEmpty || line == "EXIT" then break
    let parts := (line.splitOn ",").map String.toNat?
    if parts.isEmpty || parts.any Option.isNone then
      stdout.putStrLn s!"FAIL\t{line}\tbad module index"; stdout.flush; continue
    let is := (parts.filterMap id).toArray
    let i := line
    let t0 ← IO.monoMsNow
    try
      let (k, deps) ← if is.size == 1 then checkModule c kenv is[0]! else checkUnit c kenv is
      stdout.putStrLn s!"OK\t{i}\t{k}\t{(← IO.monoMsNow) - t0}\t{",".intercalate (deps.toList.map toString)}"
    catch e =>
      stdout.putStrLn s!"FAIL\t{i}\t{oneLine (toString e)}"
    stdout.flush

/-- Positive control plus planted errors; each planted error must be rejected. -/
def selftestMode (modStr : String) : IO Unit := do
  let c ← load
  let kenv := c.env.toKernelEnv
  let some i := c.env.getModuleIdx? modStr.toName | throw (IO.userError s!"no module {modStr}")
  let i := i.toNat
  let (n, deps) ← checkModule c kenv i
  IO.println s!"control OK: {modStr} ({n} constants, {deps.size} dependency modules)"
  let some cs := c.groups[i]? | return
  let expectFail (label : String) (cs' : Array ConstantInfo) : IO Unit := do
    let c' := { c with groups := c.groups.insert i cs' }
    match ← (checkModule c' kenv i |>.toBaseIO) with
    | .ok (_, deps) => IO.println s!"MUTANT NOT CAUGHT: {label} (deps {deps.toList.map (modName c)})"
    | .error e => IO.println s!"caught {label}: {(oneLine (toString e)).take 160}"
  let thms := cs.filterMap fun | .thmInfo v => some v | _ => none
  if let some a := thms[0]? then
    if let some b := thms.toList.find? (fun b => b.type != a.type) then
      expectFail s!"proof swap {a.name}" (cs.map fun ci => if ci.name == a.name then .thmInfo { a with value := b.value } else ci)
    expectFail s!"proof := True.intro for {a.name}"
      (cs.map fun ci => if ci.name == a.name then .thmInfo { a with value := mkConst ``True.intro } else ci)
    -- forward reference: make a theorem use a constant from a LATER module (the final proof module)
    let later := `KMeansHistory.randomized_metric_kmeans
    expectFail s!"forward reference from {a.name} to {later}"
      (cs.map fun ci => if ci.name == a.name then
        .thmInfo { a with value := mkConst later } else ci)
  if let some v := (cs.filterMap fun | .ctorInfo v => some v | _ => none)[0]? then
    expectFail s!"constructor numFields+1 for {v.name}"
      (cs.map fun ci => if ci.name == v.name then .ctorInfo { v with numFields := v.numFields + 1 } else ci)
  if let some v := (cs.filterMap fun | .recInfo v => some v | _ => none)[0]? then
    expectFail s!"recursor k flipped for {v.name}"
      (cs.map fun ci => if ci.name == v.name then .recInfo { v with k := !v.k } else ci)
  if let some v := (cs.filterMap fun | .inductInfo v => some v | _ => none)[0]? then
    expectFail s!"inductive isReflexive flipped for {v.name}"
      (cs.map fun ci => if ci.name == v.name then .inductInfo { v with isReflexive := !v.isReflexive } else ci)
    expectFail s!"inductive numNested+1 for {v.name}"
      (cs.map fun ci => if ci.name == v.name then .inductInfo { v with numNested := v.numNested + 1 } else ci)

end PCheck

def main (args : List String) : IO Unit := do
  match args with
  | ["plan"] => PCheck.planMode
  | ["toolchain"] => PCheck.toolchainMode
  | ["worker"] => PCheck.workerMode
  | ["selftest", m] => PCheck.selftestMode m
  | _ => throw (IO.userError "usage: plan | toolchain | worker | selftest <Module>")
