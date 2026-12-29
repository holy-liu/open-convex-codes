import CoordinateRegister
import Mathlib.Tactic.FinCases

/-! # The finite tile alphabet and executable nearest-neighbour checks -/
namespace PrefixMachine

def valuesAt (x : Pos) (j : Var) := x (work j)
def references (x : Pos) (j : Ref) := x (aux j)

def vector (e l : ℕ) (x : Var → ℕ) (z : Ref → ℕ) : Pos
  | .inl false => e
  | .inl true => l
  | .inr (.inl i) => x i
  | .inr (.inr i) => z i

def pinVar (p : Pin) (a : Ref) : Var := ![p.a,p.b,p.c,p.d] a

theorem pin_index (p : Pin) (x : Var → ℕ) (a : Ref) :
    x (pinVar p a) = coord p x a := by fin_cases a <;> rfl

structure Tile where
  v : Gauge
  armed : Bool
  localBits : Port → Bool
  reference : Tag → Bool

namespace Tile

def view (t : Tile) : View Var where
  tiny i b := decide ((t.v.low (work i)).val = b ∧ b < 8)
  lt i j := t.v.lt (work i) (work j)
  succ i j := t.v.succ (work i) (work j)
  row i := t.v.eq (work i) row
  rel := lookup t.localBits

def gate (t : Tile) := t.armed && t.v.eq row lock

def aligned (t : Tile) (p : Port) : Prop :=
  ∀ i : Ref, t.v.eq (work (pinVar (wire p) i)) (aux i)

def OK (t : Tile) : Prop :=
  t.gate → check t.view ∧ ∀ p : Port, t.aligned p → t.localBits p = t.reference (wire p).op

def First (t : Tile) := t.v.First
def Goal (t : Tile) := t.armed = true

def Holds (j : Ax) (t u : Tile) : Prop :=
  match j with
  | .inl _ => True
  | .inr (.inl _) => ∀ op, u.reference op = t.reference op
  | .inr (.inr _) => ∀ p, u.localBits p = t.localBits p

def Next (j : Ax) (t u : Tile) :=
  Gauge.Next j t.v u.v ∧ t.OK ∧ (j ≠ row → u.armed = t.armed) ∧ Holds j t u

instance (t : Tile) (p : Port) : Decidable (t.aligned p) := by unfold aligned; infer_instance
instance (t : Tile) : Decidable t.OK := by unfold OK; infer_instance
instance (t : Tile) : Decidable t.First := by unfold First; infer_instance
instance (t : Tile) : Decidable t.Goal := by unfold Goal; infer_instance
instance (j : Ax) (t u : Tile) : Decidable (Holds j t u) := by
  rcases j with a|a|a <;> unfold Holds <;> infer_instance
instance (j : Ax) (t u : Tile) : Decidable (Next j t u) := by unfold Next; infer_instance

def start (t : Tile) := decide t.First
def accepted (t : Tile) := decide t.Goal
def neighbor (j : Ax) (t u : Tile) := decide (Next j t u)

theorem view_eq {t : Tile} {x : Pos} {T : Table}
    (h : t.v = Gauge.real x) (k : t.localBits = ports T (valuesAt x)) :
    t.view = specialization (x row) T (valuesAt x) := by
  have q (i : Var) (b : ℕ) :
      decide (((Gauge.real x).low (work i)).val = b ∧ b < 8) =
      decide (valuesAt x i = b ∧ b < 8) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,decide_eq_true_iff]
    simp only [Gauge.real,cap,valuesAt]
    omega
  simp only [view,h,k,q,Gauge.same]
  rfl

theorem aligned_iff {t : Tile} {x : Pos} (h : t.v = Gauge.real x) (p : Port) :
    t.aligned p ↔ coord (wire p) (valuesAt x) = references x := by
  unfold aligned
  rw [funext_iff]
  simp only [h,Gauge.same,decide_eq_true_eq,← pin_index,valuesAt,references]

end Tile

def tile (armed : Bool) (T : Table) (x : Pos) : Tile :=
  ⟨Gauge.real x,armed,ports T (valuesAt x),refRead T (references x)⟩

theorem tile_ok (a : Bool) (T : Table) (x : Pos)
    (h : a → x row = x lock → (book (x row) T).Sound) : (tile a T x).OK := by
  intro m
  have g : a ∧ x row = x lock := by simpa [tile,Tile.gate,Gauge.same] using m
  constructor
  · rw [Tile.view_eq (T := T) (x := x) rfl rfl]
    exact (universal _ _).mpr (h g.1 g.2) _
  intro p u
  change ports T (valuesAt x) p = refRead T (references x) _
  rw [ports,(Tile.aligned_iff (x := x) rfl p).mp u]

end PrefixMachine
#print axioms PrefixMachine.tile_ok
