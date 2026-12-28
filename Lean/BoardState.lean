import WidePanel
/-!
# Finite types of labels for arithmetic on a fixed list of dilations
-/
namespace GridCode.Board
open Pen Model Set
open scoped Classical

variable {J T : Type} {k : J → ℕ}

structure Rules (J T : Type) where
  start : T → Prop
  edge : J → T → T → Prop
  goal : T → Prop

inductive Reach (k : J → ℕ) : ℕ → Prop where
  | start : Reach k 1
  | step (i : J) {n : ℕ} : Reach k n → Reach k (k i * n)

theorem Reach.pos (s : Size k) {n : ℕ} (h : Reach k n) : 0 < n := by
  induction h with
  | start => exact Nat.one_pos
  | step i _ a =>
    have kp : 0 < k i := by exact_mod_cast s.pos i
    exact Nat.mul_pos kp a

theorem Reach.pow (i : J) (e : ℕ) : Reach k (k i ^ e) := by
  induction e with
  | zero => simp [Reach.start]
  | succ n ih => rw [pow_succ']; exact .step i ih

structure Run (k : J → ℕ) (r : Rules J T) where
  val : ℕ → T
  init : r.start (val 1)
  next : ∀ i n, 1 ≤ n → r.edge i (val n) (val (k i*n))

structure PartialRun (k : J → ℕ) (r : Rules J T) where
  val : ℕ → T
  init : r.start (val 1)
  next : ∀ i n, Reach k n → r.edge i (val n) (val (k i*n))

def Good (k : J → ℕ) (r : Rules J T) (i : J) (e : ℕ) : Prop :=
  ∃ a : Run k r, r.goal (a.val (k i ^ e))
def Weak (k : J → ℕ) (r : Rules J T) (i : J) (e : ℕ) : Prop :=
  ∃ a : PartialRun k r, r.goal (a.val (k i ^ e))

/-- Carrier, its translate, exceptional set, inverse intermediates,
    colors and their two transport steps. -/
abbrev Name (J T : Type) := (Bool ⊕ Option J) ⊕ (T × Option (J × Bool))

def carrier : Name J T := .inl (.inl false)
def plusMid : Name J T := .inl (.inl true)
def exceptional : Name J T := .inl (.inr none)
def invMid (j : J) : Name J T := .inl (.inr (some j))
def color (t : T) : Name J T := .inr (t,none)
def colorMid (t : T) (j : J) : Name J T := .inr (t,some (j,false))
def incoming (t : T) (j : J) : Name J T := .inr (t,some (j,true))

variable {r : Rules J T}

def mainField (s : Size k) (a : Run k r) : Name J T → Field
  | .inl (.inl false) => Thin s.d
  | .inl (.inl true) => Tmid s.d
  | .inl (.inr none) => Exceptional
  | .inl (.inr (some j)) => Emid (k j)
  | .inr (t,none) => Hue s.d a.val t
  | .inr (t,some (j,false)) => rise (k j) (Hue s.d a.val t)
  | .inr (t,some (j,true)) => arrive (k j) (Hue s.d a.val t)

theorem main_geom (s : Size k) (a : Run k r) : ∀ l, Two (mainField s a l)
  | .inl (.inl false) => twoThin _
  | .inl (.inl true) => twoT _
  | .inl (.inr none) => twoExc
  | .inl (.inr (some _)) => twoE _
  | .inr (_,none) => twoHue _ _ _
  | .inr (_,some (_,false)) => twoRise (twoHue _ _ _) _
  | .inr (_,some (_,true)) => twoArrive (twoHue _ _ _) _

namespace Size
variable (s : Size k)
theorem mpos : 1/2 < (s.m:ℝ) := by linarith [s.floor]
theorem npos : (s.m:ℝ)^2+1 < s.n := by linarith [s.floor,s.base]
theorem points (a : Run k r) : ∀ b, mainField s a b s.m s.n
  | .inl (.inl false) => thin_above _ s.mpos s.npos
  | .inl (.inl true) => thin_above _ s.mpos (by linarith [s.base])
  | .inl (.inr none) => ⟨by linarith [s.mpos],by linarith [s.npos]⟩
  | .inl (.inr (some j)) => by
    have e := pow_le_pow_left₀ (show 0 ≤ (s.m:ℝ)/k j by positivity) (s.short j) 2
    exact ⟨by linarith [s.left j],by linarith [s.npos]⟩
  | .inr (_,none) => hue_above _ _ _ s.mpos s.npos
  | .inr (_,some (j,false)) => hue_above _ _ _ s.mpos (s.high j)
  | .inr (_,some (j,true)) =>
    s.commonX (Q := Hue s.d a.val _) (fun _ _ => hue_above _ _ _) j
end Size

def flag (k : J → ℕ) (i : J) (e n : ℕ) : Bool := decide (n = k i ^ e)

def slotField (s : Size k) (i : J) (e : ℕ) : Option Bool → Field
  | none => Hue s.d (flag k i e) true
  | some false => rise (k i) (Hue s.d (flag k i e) true)
  | some true => arrive (k i) (Hue s.d (flag k i e) true)

theorem slot_geom (s : Size k) (i : J) (e : ℕ) : ∀ l, Two (slotField s i e l)
  | none => twoHue _ _ _
  | some false => twoRise (twoHue _ _ _) _
  | some true => twoArrive (twoHue _ _ _) _

theorem slot_points (s : Size k) (i : J) (e : ℕ) : ∀ b, slotField s i e b s.m s.n
  | none => hue_above _ _ _ s.mpos s.npos
  | some false => hue_above _ _ _ s.mpos (s.high i)
  | some true => s.commonX (Q := Hue s.d (flag k i e) true) (fun _ _ => hue_above _ _ _) i

end GridCode.Board
