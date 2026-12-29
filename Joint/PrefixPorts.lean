import ExactComputation
import Mathlib.Data.Fin.VecNotation

/-! # The 55 table entries inspected at a single work position

The support is explicit. The kernel checks that reading just these entries
is definitionally the same on the test as reading the entire relation.
-/
namespace PrefixMachine
abbrev Var := Fin 14
abbrev Ref := Fin 4

structure Pin where
  op : Tag
  a : Var
  b : Var
  c : Var
  d : Var
  deriving DecidableEq, Repr

def pins : List Pin :=
  [⟨.add,0,1,0,0⟩,⟨.add,0,1,2,2⟩,⟨.add,0,3,4,4⟩,⟨.mul,0,1,1,1⟩,
   ⟨.mul,0,1,2,2⟩,⟨.add,2,0,4,4⟩,⟨.mul,0,3,4,4⟩,⟨.mul,1,1,2,2⟩,
   ⟨.add,2,0,3,3⟩,⟨.pair,0,1,3,3⟩,⟨.mul,0,0,2,2⟩,⟨.add,3,1,4,4⟩,
   ⟨.pair,0,1,4,4⟩,⟨.pair,0,1,2,2⟩,⟨.add,2,2,3,3⟩,⟨.add,3,3,4,4⟩,
   ⟨.add,4,5,6,6⟩,⟨.both,0,1,6,6⟩,⟨.compose,0,1,6,6⟩,⟨.recurse,0,1,6,6⟩,
   ⟨.add,0,0,3,3⟩,⟨.search,0,0,6,6⟩,⟨.step,0,1,2,1⟩,⟨.step,0,1,2,3⟩,
   ⟨.pair,3,4,2,2⟩,⟨.step,0,1,2,4⟩,⟨.both,3,4,1,1⟩,⟨.step,0,3,2,5⟩,
   ⟨.step,0,4,2,6⟩,⟨.pair,5,6,7,7⟩,⟨.step,0,1,2,7⟩,⟨.compose,3,4,1,1⟩,
   ⟨.step,0,4,2,5⟩,⟨.step,0,3,5,7⟩,⟨.recurse,3,4,1,1⟩,⟨.pair,5,6,2,2⟩,
   ⟨.pair,5,9,11,11⟩,⟨.step,8,1,11,10⟩,⟨.pair,9,10,12,12⟩,⟨.pair,5,12,13,13⟩,
   ⟨.step,0,4,13,7⟩,⟨.search,3,3,1,1⟩,⟨.pair,4,5,2,2⟩,⟨.step,0,3,2,6⟩,
   ⟨.step,0,1,2,5⟩,⟨.pair,4,9,10,10⟩,⟨.step,8,1,10,7⟩,⟨.segment,0,1,1,1⟩,
   ⟨.segment,3,1,2,2⟩,⟨.pair,5,2,6,6⟩,⟨.bit,0,0,0,0⟩,⟨.segment,0,4,7,7⟩,
   ⟨.pair,1,2,0,0⟩,⟨.segment,3,4,5,5⟩,⟨.step,6,1,5,7⟩]

abbrev Port := Fin pins.length

def wire (p : Port) := pins.get p

def coord (p : Pin) (x : Var → ℕ) : Ref → ℕ :=
  ![x p.a,x p.b,x p.c,x p.d]

def refRead (T : Table) (z : Ref → ℕ) (op : Tag) := T op (z 0) (z 1) (z 2) (z 3)
def ports (T : Table) (x : Var → ℕ) (p : Port) := refRead T (coord (wire p) x) (wire p).op

def lookup (a : Port → Bool) (op : Tag) (i j k l : Var) : Bool :=
  let p : Pin := ⟨op,i,j,k,l⟩
  let t := pins.idxOf p
  if h : t < pins.length then a ⟨t,h⟩ else false

def bitPort : Port := ⟨50,by decide⟩

theorem bits (T : Table) (x : Var → ℕ) : ports T x bitPort = read T (x 0) := rfl

def valid (v : View Var) := v.check 0 1 2 3 4 5 6 7 8 9 10 11 12 13
def check (v : View Var) := v.test 0 1 2 3 4 5 6 7 8 9 10 11 12 13
theorem check_iff (v : View Var) : check v ↔ valid v := v.test_iff ..

def specialization (e : ℕ) (T : Table) (x : Var → ℕ) : View Var :=
  { (book e T).pull x with rel := lookup (ports T x) }

set_option maxHeartbeats 1200000 in
theorem supported (e : ℕ) (T : Table) (x : Var → ℕ) :
    valid (specialization e T x) ↔
      (book e T).check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
        (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) := Iff.rfl

theorem universal (e : ℕ) (T : Table) :
    (∀ x, check (specialization e T x)) ↔ (book e T).Sound := by
  constructor
  · intro w a b c d f g h i j k l m n p
    exact (supported e T ![a,b,c,d,f,g,h,i,j,k,l,m,n,p]).mp ((check_iff _).mp (w _))
  exact fun h x => (check_iff _).mpr ((supported e T x).mpr (h ..))

end PrefixMachine
#print axioms PrefixMachine.supported
#print axioms PrefixMachine.universal
