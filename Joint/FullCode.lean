import ProperInput

/-! # Complete emitter

The demo only uses proved short branches. The expand modes can request
tables well beyond the resources of ordinary machines. QuickCode.lean
provides an independent small entry point with a null result on a miss.
-/
namespace CodeIO

private def usage : String :=
  "Use demo, try PROGRAM BUDGET, expand-spectrum PROGRAM BUDGET, " ++
  "expand-strong PROGRAM BUDGET, or expand-general PROGRAM.\n" ++
  "The expand modes can require astronomical resources. Start with try."

def format (j : ℕ) (out : Option ExactCompiler.Instance) : String :=
  let header := "{" ++ s!"\"program\":{j},\"code\":"
  match out with
  | none => header ++ "null}"
  | some (n,l) => header ++ "{" ++ s!"\"labels\":{n},\"words\":{l}" ++ "}}"

@[noinline] def request (mode : String) (j t : ℕ) : Option String :=
  match mode with
  | "try" => some (format j (ExactCompiler.tryEmit j t))
  | "expand-spectrum" => some (format j (some (ExactCompiler.compile j t)))
  | "expand-strong" => some (format j (some (ExactCompiler.strong j t)))
  | "expand-general" => some (format j (some (ExactCompiler.generate j)))
  | _ => none

def parse (args : List String) : Option String := do
  match args with
  | [mode,a,b] =>
    guard (mode != "expand-general")
    request mode (← a.toNat?) (← b.toNat?)
  | ["expand-general",a] => request "expand-general" (← a.toNat?) 0
  | _ => none

end CodeIO

def main (args : List String) : IO UInt32 := do
  if args == ["demo"] then
    for (mode,j,t) in [("expand-strong",0,1),("expand-spectrum",11,0),
        ("expand-spectrum",9369769,4),("try",9369769,0)] do
      let some s := CodeIO.request mode j t | return 1
      IO.println s
    return 0
  if args == ["--help"] then
    IO.println CodeIO.usage
    return 0
  match CodeIO.parse args with
  | some s => IO.println s; return 0
  | none => IO.eprintln CodeIO.usage; return 2
