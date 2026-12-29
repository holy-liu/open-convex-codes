import ArithmeticTests
open RealEngine

def main : IO Unit := do
  let r := RealEngine.eq (E.z*E.z+5) E.t
  IO.println s!"z²+5=t on 0,4,5,6: {([0,4,5,6] : List Nat).map (test r)}"
  IO.println s!"cutoff and answer: {future (collapse r)}"
  IO.println s!"division at zero: {test (RealEngine.eq (3 / (0:E)) 0) 1}"
  IO.println s!"signed denominator: {test (lt ((1:E) / (-3)) (E.rat (-1/4))) 0}"
  IO.println s!"some natural t=2/3: {someNat (RealEngine.eq E.t (E.rat (2/3)))}"
  IO.println s!"some natural t=8: {someNat (RealEngine.eq E.t 8)}"
  IO.println s!"some spatial x²=2: {test (RealEngine.eq (E.x*E.x) 2) 0}"
