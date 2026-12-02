import AllSpin
import Lean
import Lean.Util.FoldConsts

open Lean Elab Command

private def declModule (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.allImportedModuleNames[i.toNat]?.getD .anonymous
  | none => .anonymous

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let auditPath := (← IO.getEnv "ALLSPIN_AUDIT_FILE").getD "AllSpin/Audit.lean"
  let some path ← IO.getEnv "ALLSPIN_DIRECT_OUTPUT"
    | throwError "Set ALLSPIN_DIRECT_OUTPUT to a separate output path"
  let audit ← IO.FS.readFile auditPath
  let out ← IO.FS.Handle.mk path .write
  out.putStrLn "DIRECT_ANCHORS_V1"
  out.flush
  let auditMarker := "#print axioms "
  let mut count : Nat := 0
  for s in audit.splitOn "\n" do
    let s := s.trimAscii.toString
    if !s.startsWith auditMarker then continue
    let n := ((s.drop auditMarker.length).toString).toName
    let some ci := env.find? n | throwError "Unknown theorem {n}"
    let some v := ci.value? (allowOpaque := true) | throwError "Audit anchor has no kernel value: {n}"
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | _ => "unexpected"
    if kind == "unexpected" then throwError "Unexpected anchor kind: {n}"
    let bs := v.getUsedConstants
    if bs.isEmpty then throwError "Audit anchor has no proof references: {n}"
    out.putStrLn s!"ROOT\t{n}\t{declModule env n}\t{kind}\t{bs.size}"
    for d in bs do
      out.putStrLn s!"BODY\t{n}\t{d}\t{declModule env d}"
    for d in ci.type.getUsedConstants do
      out.putStrLn s!"TYPE\t{n}\t{d}\t{declModule env d}"
    count := count+1
    out.flush
  if count < 26 then throwError "Only {count} anchor references"
  out.putStrLn s!"END\tanchors={count}"
  out.flush
