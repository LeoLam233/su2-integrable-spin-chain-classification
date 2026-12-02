import AllSpin
import Lean
import Lean.Util.FoldConsts

open Lean Elab Command

private def origin (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.allImportedModuleNames[i.toNat]?.getD .anonymous
  | none => .anonymous

private def kind (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def isProject (mod : Name) : Bool := (`AllSpin).isPrefixOf mod

private def dumps (env : Environment) (roots : Array Name) (out : IO.FS.Handle) : IO Unit := do
  let mut seen : NameSet := {}
  let mut todo := roots
  out.putStrLn "KERNEL_DAG_V1"
  for r in roots do
    let some ci := env.find? r | throw <| IO.userError s!"missing root: {r}"
    let some v := ci.value? (allowOpaque := true) | throw <| IO.userError s!"missing root proof: {r}"
    if v.getUsedConstants.isEmpty then
      throw <| IO.userError s!"root proof has no constant references: {r}"
    out.putStrLn s!"ROOT\t{r}\t{origin env r}"
  out.flush
  let mut visitedCount := 0
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    visitedCount := visitedCount + 1
    if visitedCount % 50 == 0 then out.flush
    let some ci := env.find? n | throw <| IO.userError s!"unknown dependency: {n}"
    let m := origin env n
    if !isProject m then
      throw <| IO.userError s!"unexpected nonproject root: {n} from {m}"
    let body := ci.value? (allowOpaque := true)
    out.putStrLn s!"DECL\t{n}\t{m}\t{kind ci}\t{body.isSome}"
    let types := ci.type.getUsedConstants
    let bodies := (body.map Expr.getUsedConstants).getD #[]
    let aux := if body.isSome then #[] else
      (ci.getUsedConstantsAsSet.toList.filter (fun x => !types.contains x)).toArray
    for (label, ns) in #[("TYPE", types), ("BODY", bodies), ("STRUCTURE", aux)] do
      for d in ns do
        let some di := env.find? d | throw <| IO.userError s!"unknown edge: {n} -> {d}"
        let md := origin env d
        out.putStrLn s!"{label}\t{n}\t{d}\t{md}\t{kind di}"
        if isProject md then todo := todo.push d
  out.putStrLn s!"END\troot_count={roots.size}"
  out.flush

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let auditPath := (← IO.getEnv "ALLSPIN_AUDIT_FILE").getD "AllSpin/Audit.lean"
  let audit ← IO.FS.readFile auditPath
  let mut roots := #[]
  let auditMarker := "#print axioms "
  for s in audit.splitOn "\n" do
    let s := s.trimAscii.toString
    if s.startsWith auditMarker then
      roots := roots.push (((s.drop auditMarker.length).toString).toName)
  if roots.size < 26 then
    throwError "Expected at least 26 audited declarations, got {roots.size}"
  let some path ← IO.getEnv "ALLSPIN_DAG_OUTPUT"
    | throwError "Set ALLSPIN_DAG_OUTPUT to a separate output path"
  let out ← IO.FS.Handle.mk path .write
  dumps env roots out
