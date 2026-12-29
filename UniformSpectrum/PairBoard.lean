import EffectiveBoard

/-! # Finite sensors for an arbitrary binary constraint system

The first coordinate chooses a size. The next two are independently
addressed records. Each forbidden pair is detected by one finite track.
-/
open GridCode GridCode.Board GridCode.Tape GridCode.Tape.Effective
open Filter
open scoped Classical
noncomputable section
namespace PairBoard

structure Checks (L : Type) where
  ok : ℕ → ℕ → ℕ → L → L → Prop
  pr : ∀ a b, PrimrecPred (fun z : (ℕ × ℕ) × ℕ => ok z.1.1 z.1.2 z.2 a b)
  eq : ∀ e n a b, ok e n n a b → a = b

variable {L : Type} (C : Checks L)

def Checks.Valid (e : ℕ) (v : ℕ → L) := ∀ n m, C.ok e n m (v n) (v m)

def conflict (a b : L) (x : Point) := ¬C.ok (x 0) (x 1) (x 2) a b

structure Probe (v : L × L) where
  A : Type
  fin : Finite A
  scan : Point → A
  on : A → Prop
  small : Small scan
  fast : Fast scan
  exactBit : ∀ x, on (scan x) ↔ conflict C v.1 v.2 x
  force : ∀ q, Copy scan q → ∀ x, conflict C v.1 v.2 x → on (q x)

instance {C : Checks L} {v : L × L} (q : Probe C v) : Finite q.A := q.fin

theorem probe (v : L × L) : Nonempty (Probe C v) := by
  obtain ⟨A,f,r,o,s,t,h,u⟩ := EffectiveBoard.three_axes _ (C.pr v.1 v.2).not
  exact ⟨⟨A,f,r,o,s,t,h,u⟩⟩

structure Device where
  p : ∀ v, Probe C v
  d : ℕ
  sm : ∀ i ≥ d, ∀ v x, (p v).scan (bump i x) = (p v).scan x

theorem device [Finite L] : Nonempty (Device C) := by
  let p := fun v => (probe C v).some
  have v : ∀ᶠ i in atTop, ∀ v x, (p v).scan (bump i x) = (p v).scan x :=
    eventually_all.mpr (fun v => (p v).small)
  obtain ⟨d,h⟩ := eventually_atTop.mp v
  exact ⟨⟨p,d,h⟩⟩

namespace Device
variable {C} (u : Device C)

abbrev J := Fin (u.d+3)
abbrev T := ((v : L × L) → (u.p v).A) × Prop × Prop × Prop × L × L
abbrev k := Tape.scale (u.d+2)
def col : u.J := ⟨1,by omega⟩
def tick : u.J := ⟨2,by omega⟩

def seed (t : u.T) := t.2.1
def live (t : u.T) := t.2.2.1
def mark (t : u.T) := t.2.2.2.1
def left (t : u.T) := t.2.2.2.2.1
def right (t : u.T) := t.2.2.2.2.2
def bad (t : u.T) := u.seed t ∧ ¬u.live t

def law : Rules u.J u.T where
  start t := (∀ v, t.1 v = (u.p v).scan 0) ∧ u.seed t ∧ u.mark t
  goal _ := True
  edge i t z :=
    (∀ v, ∃ x, t.1 v = (u.p v).scan x ∧ z.1 v = (u.p v).scan (bump i.val x)) ∧
    (i = 0 → u.bad t → u.seed z) ∧
    (i = 0 → ¬u.mark z) ∧
    (i = u.tick → (u.mark t ↔ u.mark z)) ∧
    (i = u.col → u.live t → u.live z ∧ u.right t = u.right z) ∧
    (i = u.tick → u.live t → u.live z ∧ u.left t = u.left z) ∧
    (u.live t → ¬(u.p (u.left t,u.right t)).on (t.1 (u.left t,u.right t)))

def cells (e : ℕ) (v : ℕ → L) (m : ℕ) : u.T :=
  let x := Tape.point m
  (fun z => (u.p z).scan x,
    m = factor 0 ^ (x 0) ∧ x 0 ≤ e,x 0 = e,x 0 = 0,v (x 1),v (x 2))

def run (e : ℕ) {v : ℕ → L} (h : C.Valid e v) : Run u.k u.law where
  val := u.cells e v
  init := by simp [law,cells,seed,mark]
  next i m hm := by
    have s : Tape.point (u.k i * m) = bump i.val (Tape.point m) := point_mul _ _ hm
    refine ⟨fun z => ⟨_,rfl,congrArg (u.p z).scan s⟩,?_,?_,?_,?_,?_,?_⟩
    · rintro rfl
      simp only [bad,seed,live,cells,s,Fin.val_zero,here]
      rintro ⟨⟨g,b⟩,a⟩
      exact ⟨by rw [pow_succ',← g]; rfl,by omega⟩
    · rintro rfl
      simp [mark,cells,s]
    · rintro rfl
      unfold tick at s
      simp [mark,cells,s,tick,away (by decide : (0:ℕ) ≠ 2)]
    · rintro rfl
      unfold col at s
      simp only [live,right,cells,s,col,away (by decide : (0:ℕ) ≠ 1),away (by decide : (2:ℕ) ≠ 1)]
      exact fun h => ⟨h,trivial⟩
    · rintro rfl
      unfold tick at s
      simp [live,left,cells,s,tick,away (by decide : (0:ℕ) ≠ 2),away (by decide : (1:ℕ) ≠ 2)]
    · intro g
      simp only [left,right,cells,Probe.exactBit,conflict,not_not]
      change Tape.point m 0 = e at g
      rw [g]
      exact h _ _

def cutoff (e : ℕ) := factor 0 ^ e + 1

theorem quiet (e : ℕ) (v : ℕ → L) : ∀ m ≥ cutoff e, ¬u.bad (u.cells e v m) := by
  rintro m h ⟨⟨f,q⟩,_⟩
  have t := Nat.pow_le_pow_right (prime 0).pos q
  exact (Nat.not_lt.mpr (f.le.trans t)) h

#print axioms device
#print axioms run
#print axioms quiet
end Device
end PairBoard
end
