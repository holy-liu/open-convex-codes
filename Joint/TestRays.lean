import ExecutableRay
open RealEngine

def eqn {D : Type} (c : D) : Tree D Bool := .ask c (fun s => .done (s == 0))
def sampleSquare : Program := eqn [[[[5,-1]]],[],[[[1]]]]
def triples : Spatial := eqn [[[1,0,1],[ ],[1]],[],[[1]]]

def main : IO Unit := do
  let p := collapse sampleSquare
  IO.println s!"z^2 + 5 = t, t = 0,4,5,6: {([0,4,5,6] : List Nat).map (atNat p)}"
  IO.println s!"eventual cutoff and answer: {future p}"
  IO.println s!"x^2 + 1 = 0: {decide3 (eqn [[[1,0,1]]])}"
  IO.println s!"x^2 - 2 = 0: {decide3 (eqn [[[-2,0,1]]])}"

