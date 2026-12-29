import Twin
import Lean

/-!
Tooling only. Emit the dependencies of all declarations introduced by the
project, even compiler-generated ones. A separate Python pass propagates
axioms on the dependency graph, without consulting the export cache.
-/
open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def namesOf (l : Array Name) := String.intercalate "\t" (l.toList.map toString)

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut todo : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Twin).isPrefixOf mod then
      IO.println s!"M\t{mod}\t{data.constNames.size}"
      for c in data.constNames do
        let ax ← collectAxioms c
        IO.println s!"A\t{mod}\t{c}\t{namesOf ax}"
        todo := todo.push c
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some d := (env.setExporting false).find? c
      | throwError "missing declaration {c}"
    let deps := d.getUsedConstantsAsSet.toArray
    IO.println s!"D\t{c}\t{kindOf d}\t{d.isUnsafe}\t{namesOf deps}"
    todo := todo ++ deps
