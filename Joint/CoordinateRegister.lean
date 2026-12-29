import PrefixPorts
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi

/-! # A finite coordinate register forced by nearest-neighbour transitions -/
namespace PrefixMachine
abbrev Ax := Bool ⊕ (Var ⊕ Ref)
def row : Ax := .inl false
def lock : Ax := .inl true
def work (a : Var) : Ax := .inr (.inl a)
def aux (a : Ref) : Ax := .inr (.inr a)
abbrev Pos := Ax → ℕ

def bump (i : Ax) (x : Pos) (j : Ax) := if j = i then x j + 1 else x j
@[simp] theorem same_axis (i : Ax) (x : Pos) : bump i x i = x i+1 := by simp [bump]
theorem other_axis {i j : Ax} (x : Pos) (h : j ≠ i) : bump i x j = x j := if_neg h

def cap (n : ℕ) : Fin 9 := ⟨min n 8,by omega⟩

structure Gauge where
  low : Ax → Fin 9
  lt : Ax → Ax → Bool
  succ : Ax → Ax → Bool

namespace Gauge

def real (x : Pos) : Gauge where
  low i := cap (x i)
  lt i j := decide (x i < x j)
  succ i j := decide (x i+1 = x j)

def eq (v : Gauge) (i j : Ax) := !(v.lt i j || v.lt j i)

theorem same (x : Pos) (i j : Ax) : (real x).eq i j = decide (x i = x j) := by
  apply Bool.eq_iff_iff.mpr
  simp [eq,real]
  omega

def First (v : Gauge) := ∀ i, v.low i = 0
def Next (i : Ax) (v w : Gauge) :=
  (∀ j, w.low j = if j = i then cap ((v.low j).val+1) else v.low j) ∧
  (∀ j, v.lt j j = false ∧ v.succ j j = false) ∧
  (∀ j l, v.low l = 0 → v.lt j l = false ∧ v.succ j l = false) ∧
  (∀ j, j ≠ i → w.lt j i = !v.lt i j ∧ w.succ j i = v.eq j i)

instance (v : Gauge) : Decidable v.First := by unfold First; infer_instance
instance (i : Ax) (v w : Gauge) : Decidable (Next i v w) := by unfold Next; infer_instance

theorem first : (real 0).First := fun _ => rfl

theorem step (x : Pos) (i : Ax) : Next i (real x) (real (bump i x)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    by_cases e : j = i
    · subst j
      simp [real,cap,Fin.ext_iff]
      omega
    simp [real,bump,e]
  · simp [real]
  · intro j l z
    have p : x l = 0 := by
      simp [real,cap,Fin.ext_iff] at z
      omega
    simp [real,p]
  intro j ne
  rw [same]
  constructor <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [real,same_axis,other_axis _ ne,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] <;>
    omega

end Gauge

end PrefixMachine
#print axioms PrefixMachine.Gauge.step
