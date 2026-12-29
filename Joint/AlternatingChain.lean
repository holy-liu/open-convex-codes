import RecognitionMode
import CodeCanonical

/-! # Expanding injections between recognition questions -/
open RealDec NeuralCode Incidence CodeCanonical RecognitionMode
noncomputable section
namespace ModeChange

structure Setting where
  convention : Convention
  mode : ℕ

abbrev Setting.write (a : Setting) := a.convention.form
def Valid (a : Setting) (x : Instance) := a.write x = x

variable {F : ℕ → Instance}

theorem valid (a : Setting) (x : Instance) : Valid a (a.write x) :=
  a.convention.stable x

def push (F : ℕ → Instance) (a b : Setting) (x : Instance) :=
  b.write (convert F a.mode x)

def pull (F : ℕ → Instance) (a : Setting) (x : Instance) :=
  a.write (restore F x).2

theorem push_ok (F) (a b : Setting) (x : Instance) : Valid b (push F a b x) := valid _ _
theorem pull_ok (F) (a : Setting) (x : Instance) : Valid a (pull F a x) := valid _ _

theorem read_push (w : Source F) (a b : Setting) (x : Instance) :
    pull F a (push F a b x) = a.write x := by
  have e : Similar (push F a b x) (convert F a.mode x) :=
    (b.convention.agrees _).symm
  rw [pull,RecognitionMode.decode w e]

theorem upward (w : Source F) (a b : Setting) (x : Instance) :
    packN x < packN (push F a b x) := by
  have s : Similar (convert F a.mode x) (push F a b x) := b.convention.agrees _
  have t := grows w a.mode x
  rw [s.width,← minimal] at t
  exact t.trans_le ((JoinedFamily.reduced_le _).trans (size_le _))

theorem pushes (w : Source F) (a b : Setting) (hb : high b.mode) (x : Instance) :
    Matches a.mode b.mode x (push F a b x) :=
  mode_of_spectrum (models w (s := a.mode) (p := x) (b.convention.agrees _).symm) hb

end ModeChange
end
#print axioms ModeChange.upward
#print axioms ModeChange.pushes

/-! # Looking two links back along an alternating chain -/
open RealDec NeuralCode Incidence CodeCanonical RecognitionMode
noncomputable section
namespace ModeChange
variable {F : ℕ → Instance} {a b : Setting} {x : Instance}

abbrev incoming (F : ℕ → Instance) (a b : Setting) (x : Instance) :=
  push F b a (pull F b x) = x

def retreat (F : ℕ → Instance) (a b : Setting) (x : Instance) :=
  if incoming F a b x ∧ incoming F b a (pull F b x)
  then pull F a (pull F b x) else x

theorem drop (w : Source F) (e : incoming F a b x) :
    packN (pull F b x) < packN x :=
  (upward w b a (pull F b x)).trans_eq (congrArg packN e)

theorem step_size (w : Source F) (a b x) :
    retreat F a b x = x ∨ packN (retreat F a b x) < packN x := by
  unfold retreat
  split
  next e => exact .inr ((drop w e.2).trans (drop w e.1))
  exact .inl rfl

def root (F : ℕ → Instance) (a b : Setting) (x : Instance) :=
  (retreat F a b)^[packN x] x

theorem fixed_after (w : Source F) (a b) (n : ℕ) :
    ∀ x, packN x ≤ n → ∀ m, n ≤ m →
      (retreat F a b)^[m] x = (retreat F a b)^[n] x := by
  induction n with
  | zero =>
    intro x h m _
    obtain t|t := step_size w a b x
    · exact Function.iterate_fixed t m
    omega
  | succ n ih =>
    intro x h m le
    obtain t|t := step_size w a b x
    · rw [Function.iterate_fixed t,Function.iterate_fixed t]
    cases m with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
      exact ih _ (by omega) _ (by omega)

theorem root_step (w : Source F) (a b x) :
    root F a b (retreat F a b x) = root F a b x := by
  have le : packN (retreat F a b x) ≤ packN x := by
    rcases step_size w a b x with t|t
    · rw [t]
    exact t.le
  unfold root
  rw [← fixed_after w a b _ _ le_rfl (packN x) le,
    ← Function.iterate_succ_apply]
  exact fixed_after w a b _ _ le_rfl _ (Nat.le_succ _)

end ModeChange
end
#print axioms ModeChange.fixed_after
#print axioms ModeChange.root_step

/-! # The direction changes across every edge -/
open RealDec NeuralCode Incidence CodeCanonical RecognitionMode
noncomputable section
namespace ModeChange
variable {F : ℕ → Instance} {a b : Setting} {x : Instance}

abbrev reverseAt (F : ℕ → Instance) (a b : Setting) (x : Instance) :=
  incoming F a b (root F a b x)

theorem terminal (e : ¬ (incoming F a b x ∧ incoming F b a (pull F b x))) :
    root F a b x = x :=
  Function.iterate_fixed (show retreat F a b x = x by rw [retreat,if_neg e]) _

theorem has_edge (e : reverseAt F a b x) : incoming F a b x := by
  by_contra f
  have t : root F a b x = x := terminal (fun z => f z.1)
  unfold reverseAt at e
  rw [t] at e
  exact f e

theorem back_push (w : Source F) (u : Valid a x) (b) :
    pull F a (push F a b x) = x :=
  (read_push w a b x).trans u

theorem incoming_push (w : Source F) (u : Valid a x) (b) :
    incoming F b a (push F a b x) :=
  congrArg (push F a b) (back_push w u b)

theorem push_twice (w : Source F) (u : Valid a x) (b) :
    root F a b (push F b a (push F a b x)) = root F a b x := by
  let y := push F a b x
  have v := push_ok F a b x
  have s : retreat F a b (push F b a y) = x := by
    rw [retreat,if_pos]
    · rw [back_push w v,back_push w u]
    refine ⟨incoming_push w v a,?_⟩
    rw [back_push w v]
    exact incoming_push w u b
  exact (root_step w a b (push F b a y)).symm.trans (congrArg (root F a b) s)

theorem toggle (w : Source F) {a b : Setting} {x} (v : Valid a x) :
    reverseAt F b a (push F a b x) ↔ ¬ reverseAt F a b x := by
  suffices aux : ∀ n a b x, packN x = n → Valid a x →
      (reverseAt F b a (push F a b x) ↔ ¬ reverseAt F a b x) from
    aux _ a b x rfl v
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b x r u
    by_cases e : incoming F a b x
    · have k := ih _ ((drop w e).trans_eq r) b a (pull F b x) rfl (pull_ok F b x)
      rw [show push F b a (pull F b x) = x from e] at k
      rw [k,not_not]
      conv_lhs => rw [← show push F b a (pull F b x) = x from e]
      unfold reverseAt
      rw [push_twice w (pull_ok F b x)]
    have p : root F b a (push F a b x) = push F a b x := by
      apply terminal
      rintro ⟨_,y⟩
      rw [back_push w u] at y
      exact e y
    exact iff_of_true (show reverseAt F b a (push F a b x) by
      unfold reverseAt; rw [p]; exact incoming_push w u b) (fun z => e (has_edge z))

end ModeChange
end
#print axioms ModeChange.toggle

