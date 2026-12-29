import QuietPrograms
import RunCore

/-! # Lightweight exact preview

These definitions only depend on Mathlib's partial recursive code,
the earlier runtime and QuietPrograms. The companion proof connects
the result to the full compiler, including the unknown case.
-/
namespace PathCheck
abbrev Program := Nat.Partrec.Code
abbrev Fields := Bool × Program × Program
def absent : Fields := (false,.zero,.zero)

def parts (recursion : Bool) (c : Program) : Fields :=
  c.recOn absent absent absent absent (fun _ _ _ _ => absent)
    (fun a b _ _ => (!recursion,a,b))
    (fun a b _ _ => (recursion,a,b))
    (fun _ _ => absent)

def stuck (f : Program) (n : ℕ) :=
  (decide (Encodable.encode f = Encodable.encode (Nat.Partrec.Code.rfind' .left)) &&
    decide (0 < n.unpair.1)) ||
  (decide (Encodable.encode f = Encodable.encode (Nat.Partrec.Code.rfind' .right)) &&
    decide (0 < n.unpair.2))

def blocked (c : Program) (t n : ℕ) :=
  let a := parts false c
  a.1 && stuck a.2.1 ((Nat.Partrec.Code.evaln t a.2.2 n).getD 0)

def denied (c : Program) (t n : ℕ) :=
  !(flags c).1 || stuck c n || blocked c t n

def certified (c : Program) (t : ℕ) :=
  let a := parts true c
  a.1 && denied a.2.1 t 0 && (denied a.2.1 t 1 || !(flags a.2.2).1)

def attempt (j t : ℕ) : Option NC.Instance :=
  if certified (Nat.Partrec.Code.ofNatCode j) t then some NC.yesCode
  else if silent j then some NC.yesCode
  else if NC.survivesAt j t then none else some NC.noCode

end PathCheck
#print axioms PathCheck.attempt

