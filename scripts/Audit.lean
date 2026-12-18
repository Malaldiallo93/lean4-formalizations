import Basics
import NumberTheory
import Analysis
import Tasks

/-!
# Audit script

Run from the repository root with `lake env lean scripts/Audit.lean`. The script throws
(so `lean` exits with a nonzero code) if one of these checks fails:

1. A declaration in the four libraries depends on an axiom other than `propext`,
   `Classical.choice`, `Quot.sound`, except in `Tasks.*.Statement` modules (which use `sorry`).
2. A task has no statement/solution pair, one of the two theorems is declared in the wrong
   module, or the two types differ (structural comparison of the `Expr`s and of the universe
   parameters).
3. A `.lean` file under the four directories is not among the imported modules.

It does NOT check that a Lean statement matches its informal text.
-/

open Lean

/-- The four library roots. -/
def roots : List Name := [`Basics, `NumberTheory, `Analysis, `Tasks]

/-- Axioms that are accepted everywhere. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Is `m` a module of one of our libraries (the root or a submodule)? -/
def isOurs (m : Name) : Bool := roots.any (·.isPrefixOf m)

/-- `Tasks.Task01.Statement` has the form `Tasks.<task>.Statement`. -/
def isStatementModule (m : Name) : Bool :=
  Name.isPrefixOf `Tasks m && m.getString! == "Statement"

/-- Module name for a file path such as `Tasks/Task01/Solution.lean`. -/
def moduleOfPath (p : System.FilePath) : Name :=
  (p.withExtension "").components.foldl (fun n s => Name.str n s) Name.anonymous

/-- Check 3: collect all `.lean` files under the library directories. -/
def checkFiles (imported : Array Name) : CoreM Unit := do
  for r in roots do
    let dir : System.FilePath := r.toString
    for f in ← dir.walkDir do
      if f.extension == some "lean" then
        let m := moduleOfPath f
        unless imported.contains m do
          throwError "audit: file {f} (module {m}) is not imported by any root"

/-- Check 1: axioms used by all constants of the libraries. -/
def checkAxioms (env : Environment) : CoreM Nat := do
  let mut count := 0
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if isOurs m then
      for c in env.header.moduleData[i]!.constNames do
        count := count + 1
        let axs ← collectAxioms c
        let bad := axs.filter (fun a => !allowedAxioms.contains a)
        if !bad.isEmpty && !isStatementModule m then
          throwError "audit: {c} (module {m}) uses forbidden axioms {bad}"
  return count

/-- `Tasks.Task01.Solution` has the form `Tasks.<task>.Solution`. -/
def isSolutionModule (m : Name) : Bool :=
  Name.isPrefixOf `Tasks m && m.getString! == "Solution"

/-- Check 2: every `Tasks.X.Statement` has a matching `Tasks.X.Solution` and conversely, and
the theorems `X.statement` and `X.solution` have the same type. -/
def checkTasks (env : Environment) (imported : Array Name) : CoreM Nat := do
  let stmts := imported.filter isStatementModule
  if stmts.isEmpty then throwError "audit: no task found"
  for m in imported.filter isSolutionModule do
    unless imported.contains (m.getPrefix ++ `Statement) do
      throwError "audit: {m} has no Statement module"
  for m in stmts do
    let task := m.getPrefix.getString!   -- e.g. `Task01`
    let solMod := m.getPrefix ++ `Solution
    unless imported.contains solMod do
      throwError "audit: {m} has no Solution module"
    let some s := env.find? (Name.mkStr (.mkSimple task) "statement")
      | throwError "audit: {task}.statement not found"
    let some t := env.find? (Name.mkStr (.mkSimple task) "solution")
      | throwError "audit: {task}.solution not found"
    -- each theorem must live in its own module: `Statement` modules are exempt from check 1,
    -- so a solution declared there could hide a `sorry`
    let declaredIn (c : Name) : Option Name :=
      (env.getModuleIdxFor? c).map (fun i => env.header.moduleNames[i.toNat]!)
    unless declaredIn s.name == some m do
      throwError "audit: {s.name} is not declared in {m}"
    unless declaredIn t.name == some solMod do
      throwError "audit: {t.name} is not declared in {solMod}"
    unless s.levelParams == t.levelParams do
      throwError "audit: {task}: universe parameters differ"
    unless s.type == t.type do
      throwError "audit: {task}: statement and solution types differ"
  return stmts.size

#eval show CoreM Unit from do
  let env ← getEnv
  let imported := env.header.moduleNames
  checkFiles imported
  let nConsts ← checkAxioms env
  let nTasks ← checkTasks env imported
  IO.println s!"audit OK: {nConsts} constants checked, {nTasks} tasks with matching types"
