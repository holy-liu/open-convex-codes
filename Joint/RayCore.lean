

/-! # Executable cutoff and sign report for projected integer polynomials

Coefficients are written in increasing degree order. Empty lists and
trailing zeroes are allowed. No real arithmetic is used at runtime.
-/
namespace RayCore

def height (p : List Int) : Nat := p.foldr (fun a b => max a.natAbs b) 0

def bound (ps : List (List Int)) : Nat :=
  (ps.foldr (fun p b => max (height p) b) 0) + 1

def horner (p : List Int) (x : Nat) : Int :=
  p.foldr (fun a b => a + (x : Int)*b) 0

def sign (z : Int) : Int := if 0 < z then 1 else if z < 0 then -1 else 0

def report (ps : List (List Int)) (x : Nat) : List (List Int × Int) :=
  ps.map (fun p => (p,sign (horner p x)))

def finalReport (ps : List (List Int)) : List (List Int × Int) := report ps (bound ps)

end RayCore

