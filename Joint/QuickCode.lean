import SmallCore

/-! # Budgeted emission with no expansion of the general construction

On success the JSON is the exact output of ExactCompiler.compile.
A null code records an inconclusive test. See ProperInput.lean for both
parts of the statement. The command line and JSON formatting are I/O.
-/
private def reply (j t : ℕ) : String :=
  let header := "{" ++ s!"\"program\":{j},\"budget\":{t},\"code\":"
  match PathCheck.attempt j t with
  | none => header ++ "null}"
  | some (n,l) => header ++ "{" ++ s!"\"labels\":{n},\"words\":{l}" ++ "}}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["demo"] =>
    for (j,t) in [(0,0),(0,1),(11,0),(9369769,0),(9369769,4),(7,4)] do
      IO.println (reply j t)
    return 0
  | [a,b] =>
    if let (some j, some t) := (a.toNat?, b.toNat?) then
      IO.println (reply j t)
      return 0
  | _ => pure ()
  IO.eprintln "Use QuickCode.lean PROGRAM BUDGET or QuickCode.lean demo"
  return 2
