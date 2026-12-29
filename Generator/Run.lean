import RunCore

/-! # Plain argument parser and JSON output for the checked functions -/
open NC

private def usage := "graph START [ZERO,ONE ...]  |  stage PROGRAM FUEL  |  pad BASE OUTER PROGRAM  |  assemble BASE SLOT LAYER INSIDE OUTSIDE\nEach table uses / between words and , between labels. Use - for an empty table and _ for an empty word."

private def pairArg (s : String) : Option (ℕ × ℕ) := do
  let [a,b] := s.splitOn "," | none
  return (← a.toNat?, ← b.toNat?)

private def tableArg (s : String) : Option (List (List ℕ)) :=
  if s == "-" then some [] else
    (s.splitOn "/").mapM fun w => if w == "_" then some [] else
      (w.splitOn ",").mapM String.toNat?

private def codeText (p : NC.Instance) : String :=
  s!"\"labels\":{p.1},\"words\":{p.2}"

def runRequest (args : List String) : Option String := do
  match args with
  | "graph" :: start :: edges =>
    let G ← edges.mapM pairArg
    let q ← start.toNat?
    let ok := decide (q ∈ core G)
    let bits := if ok then (List.range (2*G.length+1)).map (fun i => (route G q i).toNat) else []
    return "{" ++ s!"\"mode\":\"graph\",\"nonempty\":{ok},\"viable\":{core G},\"pathPrefix\":{bits}," ++
      codeText (graphCode G q) ++ "}"
  | ["stage",a,b] =>
    let i ← a.toNat?
    let t ← b.toNat?
    let status := if survivesAt i t then "undetermined" else "empty"
    return "{" ++ s!"\"mode\":\"stage\",\"program\":{i},\"fuel\":{t},\"status\":\"{status}\"," ++
      codeText (stageCode i t) ++ "}"
  | ["pad",a,b,c] =>
    let n ← a.toNat?
    let w ← b.toNat?
    let i ← c.toNat?
    return "{" ++ s!"\"mode\":\"pad\",\"padding\":{padding n w},\"layer\":{layer n w i}" ++ "}"
  | ["assemble",a,b,c,x,y] =>
    let n ← a.toNat?
    let h ← b.toNat?
    let e ← c.toNat?
    let I ← tableArg x
    let W ← tableArg y
    guard (I.all fun l => l.all (fun i => i < n+(e+1)*h))
    guard (W.all fun l => l.all (fun i => i < n+h))
    return "{\"mode\":\"assemble\"," ++ codeText (assemble n h e I W) ++ "}"
  | _ => none

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  match runRequest args with
  | some s =>
    IO.println s
    return 0
  | none =>
    IO.eprintln usage
    return 2

