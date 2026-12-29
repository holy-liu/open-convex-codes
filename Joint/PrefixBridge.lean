import RawSpectrum
import ThresholdLock

/-! # An explicit board for the same program indices as the spectrum theorem -/
open GridCode GridCode.Board NeuralCode
namespace PrefixMachine

instance : Finite Gauge :=
  Finite.of_injective (fun v : Gauge => (v.low,v.lt,v.succ)) (by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩
    simp only [Prod.mk.injEq,Gauge.mk.injEq,imp_self])

instance : Finite Tile :=
  Finite.of_injective (fun v : Tile => (v.v,v.armed,v.localBits,v.reference)) (by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
    simp only [Prod.mk.injEq,Tile.mk.injEq,imp_self])

theorem word_eq (g : ℕ → Bool) (j n : ℕ) :
    word g j n = List.ofFn (fun a : Fin n => g (j+a.val)) := by
  induction n generalizing j with
  | zero => simp [word]
  | succ n ih =>
    rw [word,ih,List.ofFn_succ]
    congr 2
    funext i
    simp only [Fin.val_succ]
    congr 1
    omega

theorem avoids_iff (i : ℕ) (g : ℕ → Bool) :
    Avoids i g ↔ Branch (allowedAt i) g := by
  unfold Avoids Branch allowedAt
  simp only [value,word_eq,zero_add]
  rfl

def law : Rules Ax Tile := ⟨Tile.First,Tile.Next,Tile.Goal⟩

theorem reaches (x : Pos) : Reach scale (address x) := by
  refine coords (fun t => Reach scale (address t)) ?_ ?_ x
  · rw [addr_zero]
    exact .start
  intro i y h
  rw [addr_succ]
  exact .step i h

def toRun (u : Pos → Tile) (h : Tiling u) : Run scale law where
  val m := u (locate m)
  init := by rw [start_loc]; exact h.first
  next i m h' := by rw [bump_loc _ _ h']; exact h.next i _

def toGrid (a : PartialRun scale law) (x : Pos) := a.val (address x)

theorem legal (a : PartialRun scale law) : Tiling (toGrid a) := by
  constructor
  · rw [toGrid,addr_zero]
    exact a.init
  intro i x
  rw [toGrid,toGrid,addr_succ]
  exact a.next i _ (reaches x)

def readPath (a : PartialRun scale law) (e j : ℕ) :=
  (a.val (track e j e)).localBits bitPort

theorem necessary (a : PartialRun scale law) {e : ℕ} (goal : law.goal (a.val (scale row ^ e))) :
    Branch (allowedAt e.unpair.1) (readPath a e) := by
  have v : (toGrid a (root e)).Goal := by
    rw [toGrid,root_address]
    exact goal
  have s := (legal a).extracts v
  have w : Tiling.path (toGrid a) e = readPath a e := by
    funext j
    rw [readPath,← track_address]
    rfl
  rw [w] at s
  exact (avoids_iff _ _).mp s

def solved {e : ℕ} {g : ℕ → Bool} (v : Branch (allowedAt e.unpair.1) g) :=
  toRun _ (draw_tiling (Exact.sound e g ((avoids_iff _ _).mpr v)))

theorem goal {e : ℕ} {g : ℕ → Bool} (v : Branch (allowedAt e.unpair.1) g) :
    law.goal ((solved (e := e) v).val (scale row ^ e)) := by
  change (write e g (scale row ^ e)).Goal
  rw [row_scale,← root_address,write,located]
  exact reached _ _

theorem marks (a : PartialRun scale law) (l : ℕ) :
    (a.val (track 0 0 l)).v.low row = 0 ∧ (a.val (track 1 0 l)).v.low row ≠ 0 := by
  have eq (t : ℕ) :
      (a.val (track t 0 l)).v.low row = cap t := by
    rw [← track_address]
    exact congrArg (fun y => y.low row) ((legal a).gauge (anchor t 0 l))
  rw [eq,eq]
  decide

theorem span_le (e : ℕ) : CrossReadout.span (scale row) e ≤ radius e := by
  rw [row_scale,CrossReadout.span,radius,show 4^e = (2^e:ℕ)^2 by rw [← pow_mul,mul_comm,pow_mul]; rfl]
  have z : 1 ≤ (2:ℕ)^e := Nat.one_le_pow _ _ (by decide)
  nlinarith

def rest : Run scale law := toRun idle idle_tiling
theorem mock_segment (e : ℕ) (h : 4 ≤ e) :
    LocalGuard.Segment scale law row e (LocalReadout.budget (radius e)) (mock e) :=
  ⟨mock_start e,mock_goal e,mock_next h⟩

end PrefixMachine
#print axioms PrefixMachine.necessary
#print axioms PrefixMachine.goal
#print axioms PrefixMachine.mock_segment
