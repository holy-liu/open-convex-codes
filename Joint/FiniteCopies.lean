import EvenMarks
import VisibleEvaluation
import QuietInsertions

/-! # Limiting the multiplicity of a coordinate vector -/
open Filter GridCode GridCode.Board NeuralCode
namespace PrefixMachine
namespace EvenTail

def retain (B n : ℕ) := n ≤ (B+1) * address (locate n)

instance (B n : ℕ) : Decidable (retain B n) := by unfold retain; infer_instance

theorem early_retain {B n : ℕ} (h : n ≤ B+1) : retain B n :=
  h.trans (Nat.le_mul_of_pos_right _ (addr_pos _))

theorem retain_step (B : ℕ) (i : Ax) (n : ℕ) (hn : 0 < n) :
    retain B (scale i * n) ↔ retain B n := by
  rw [retain,bump_loc i n hn,addr_succ,mul_left_comm (B+1),Nat.mul_le_mul_left_iff (prime i).pos]
  rfl

def restrictTo (B : ℕ) (a : Run scale law) : Run scale law where
  val n := if retain B n then a.val n else rest.val n
  init := by rw [if_pos (early_retain (by omega))]; exact a.init
  next i n hn := by
    simp only [retain_step B i n hn]
    split
    · exact a.next i n hn
    exact rest.next i n hn

variable {e : ℕ} {g : ℕ → Bool}

theorem unchanged (v : Branch (allowedAt e.unpair.1) g) (p : 4 ≤ e) {n : ℕ}
    (b : n ≤ limit e) :
    (restrictTo (limit e) (solved (e := e) v)).val n = mock e n := by
  simp only [restrictTo,if_pos (early_retain (b.trans (Nat.le_succ _)))]
  exact conceal p b g

theorem finite_marks (B : ℕ) (v : Branch (allowedAt e.unpair.1) g) (h : Quiet g) :
    ∀ᶠ m in atTop, ¬Flag ((restrictTo B (solved (e := e) v)).val m) := by
  obtain ⟨N,r⟩ := eventually_atTop.mp h
  let c (n) := (B+1) * address (pos e n)
  filter_upwards [eventually_gt_atTop ((Finset.range N).sup c)] with m hm
  intro a
  change Flag (if retain B m then write e g m else idle (locate m)) at a
  split at a
  next z =>
    obtain ⟨n,y,b⟩ := flag_only a
    have small : n < N := by
      by_contra! l
      exact Bool.false_ne_true ((r n l).symm.trans b)
    unfold retain at z
    rw [y] at z
    exact hm.not_ge (z.trans (Finset.le_sup (f := c) (Finset.mem_range.mpr small)))
  exact spare _ a

end EvenTail
end PrefixMachine
#print axioms PrefixMachine.EvenTail.retain_step
#print axioms PrefixMachine.EvenTail.unchanged
#print axioms PrefixMachine.EvenTail.finite_marks

/-! # The multiplicity restriction preserves relative computability -/
open PositiveInfo RealizationDegrees GridCode.Tape.Effective
open Filter GridCode GridCode.Board NeuralCode
namespace PrefixMachine
namespace EvenTail

theorem address_pr : Primrec fun n => address (locate n) := by
  suffices h : ∀ s : Finset Ax, Primrec fun n => ∏ i ∈ s, scale i ^ locate n i from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Primrec.const (α := ℕ) (1 : ℕ))
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact Primrec.nat_mul.comp (power.comp (Primrec.const _) (Visible.valuation i)) ih

theorem retain_pr (B : ℕ) : PrimrecPred (retain B) :=
  Primrec.nat_le.comp Primrec.id (Primrec.nat_mul.comp (Primrec.const _) address_pr)

theorem visible {A : ℕ → Prop} {g : ℕ → Bool} {e : ℕ} (h : Palette A g) (B : ℕ)
    (v : Branch (allowedAt e.unpair.1) g) :
    Palette A (restrictTo B (solved (e := e) v)).val := by
  have w : Palette A rest.val :=
    Visible.tile_visible (u := locate) Visible.valuation (Palette.const _ false) off
      (fun _ _ _ => Palette.const _ _)
  exact Palette.select (retain_pr B) (Visible.forward h e) w

theorem rest_safe : RelayBoard.Quiet.CleanFrom Flag 0 (RelayBoard.main q rest) := by
  intro n _ a h
  have m : some (idle (locate n)) = some a := h
  exact Option.some.inj m ▸ spare _

theorem clean {e : ℕ} {g : ℕ → Bool} (v : Branch (allowedAt e.unpair.1) g) (h : Quiet g) :
    ∃ M, RelayBoard.Quiet.CleanFrom Flag M
      (RelayBoard.main q (restrictTo (limit e) (solved (e := e) v))) := by
  obtain ⟨M,m⟩ := eventually_atTop.mp (finite_marks (limit e) (e := e) v h)
  refine ⟨M,fun n b a w => ?_⟩
  have t : some ((restrictTo (limit e) (solved (e := e) v)).val n) = some a := w
  exact Option.some.inj t ▸ m n b

end EvenTail
end PrefixMachine
#print axioms PrefixMachine.EvenTail.visible
#print axioms PrefixMachine.EvenTail.clean

