import ExecutableBoard

/-! # Bounded diagnostics on the actual stencil, alphabet and local rules -/
open RealEngine FaceProgram Stencil FiniteBoard
open GridCode.Pen

private def sample : RealEngine.Program :=
  ask (fun _ : Bool => 2) (1/10000) (normal,4) (fun _ => 1) (.live (none,.base))

private def small :=
  [lift a,lift b,lift c,lift d,last fifth,sixth,lift a + lift b,0]

def main (args : List String) : IO UInt32 := do
  if args != ["demo"] then
    IO.eprintln "Use ProbeBoard.lean demo"
    return 2
  let l := Stencil.vectors
  let bound := Radix.height l
  let v := Radix.triple bound 0
  IO.println s!"Stencil sizes before and after exact deduplication: {Stencil.raw.length}, {l.length}"
  IO.println s!"Radix height: {bound}"
  IO.println s!"First denominator exponents (floor log2): {v.1.1.1.1.den.log2}, {v.2.1.1.1.1.den.log2}, {v.2.2.1.1.1.den.log2}"
  IO.println s!"Small pivot test: {pivots small (Radix.directions small 0)}"
  IO.println s!"Active probes at (1,1,1), (0,0,0): {RealEngine.probe sample 0 (1,1,1)}, {RealEngine.probe sample 0 (0,0,0)}"
  let two := labels [lift a] 2 Catalogue.bool Catalogue.bool
  let row := two.row (fun s => match s with | .inl none => true | _ => false)
  IO.println s!"Small incidence row with {two.count} labels: {row}"
  IO.println s!"Tile count, floor log2: {PrefixMachine.tiles.count.log2}"
  IO.println s!"Label count at row 4, floor log2: {(ExactCompiler.keys l 4).count.log2}"
  IO.println s!"Local key set: {Layer.keys 73 id [1,2,3,73,73^2,73^3,73^4]}"
  let choices := assign [true] (fun _ => 2) (fun _ a b : Bool => a != b)
    Catalogue.bool 3 (fun x : Bool => if x then 10 else 20)
    (fun x : Bool => if x then 81 else 162) [false,true]
  IO.println s!"Two-probe assignments before deduplication: {choices.list.length}"
  IO.println s!"Numerical padding at B=2^1000 and j=5: {ExactCompiler.rowAt (2^1000) 5}"
  return 0
