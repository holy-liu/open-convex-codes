import PenRank

namespace GridCode.Pen
open Set

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The ordered pencil with rows H, H+K, K, K-H, K-2H, K-3H. -/
noncomputable def row (h k : A →ₗ[ℝ] ℝ) (i : I) : A →ₗ[ℝ] ℝ :=
  if i = 0 then h else k + (2-(i.val:ℝ)) • h

def Pair (h k : A →ₗ[ℝ] ℝ) : Prop := ∀ x y : ℝ, ∃ v, h v = x ∧ k v = y

theorem row_at (h k : A →ₗ[ℝ] ℝ) (i : I) (p : A) :
    row h k i p = if i = 0 then h p else k p + (2-(i.val:ℝ))*h p := by
  unfold row
  split <;> simp

@[simp] theorem row0 (h k : A →ₗ[ℝ] ℝ) : row h k 0 = h := by simp [row]
@[simp] theorem row1 (h k : A →ₗ[ℝ] ℝ) : row h k 1 = h+k := by
  norm_num [row,show (1 : I).val = 1 by rfl,add_comm]
@[simp] theorem row2 (h k : A →ₗ[ℝ] ℝ) : row h k 2 = k := by
  norm_num [row,show (2 : I).val = 2 by rfl,show (2:I) ≠ 0 by decide]

theorem only_dark (x : ℝ) (hp : ¬ Sign true x) (hn : ¬ Sign false x) : x = 0 := by
  simp [Sign] at *
  linarith

theorem radial {h k : A →ₗ[ℝ] ℝ} {v : A} {i : I} (e : row h k i v = 0) :
    (∀ j, row h k j v = 0) ∨ ∃ b, ∀ j, i ≠ j → Sign (mark i j b) (row h k j v) := by
  rw [row_at] at e
  by_cases s : h v = 0
  · by_cases z : k v = 0
    · left; intro j; simp [row_at,s,z]
    have hz : i = 0 := by split at e <;> simp_all
    subst i
    right
    refine ⟨decide (0 < k v),?_⟩
    intro j hj
    have hj' : (0:I) < j := Fin.pos_of_ne_zero hj.symm
    simp only [row_at,if_neg hj.symm,s,mul_zero,add_zero,mark,if_pos hj',Sign,decide_eq_true_eq]
    split <;> rcases lt_or_gt_of_ne z with h|h <;> linarith
  have ni : i ≠ 0 := by rintro rfl; simp [s] at e
  rw [if_neg ni] at e
  right
  refine ⟨decide (h v < 0),?_⟩
  intro j ij
  by_cases z : j = 0
  · subst j
    simp [mark,Sign]
    split <;> rcases lt_or_gt_of_ne s with h|h <;> linarith
  rw [row_at,if_neg z]
  have r : k v + (2-(j.val:ℝ))*h v = ((i.val:ℝ)-j.val)*h v := by linarith
  rw [r]
  rcases lt_or_gt_of_ne ij with lt|lt
  · have a : (i.val:ℝ) < j.val := by exact_mod_cast lt
    simp [mark,lt,Sign]
    split
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr a) (by assumption)
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr a) (by rcases lt_or_gt_of_ne s with h|h <;> linarith)
  · have a : (j.val:ℝ) < i.val := by exact_mod_cast lt
    simp [mark,lt.not_gt,Sign]
    split
    · exact mul_pos (sub_pos.mpr a) (by rcases lt_or_gt_of_ne s with h|h <;> linarith)
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr a) (by linarith)

noncomputable def cx (v : V) : ℝ := if v = 1 then -1 else 1
noncomputable def cy (v : V) : ℝ := if v = 0 then 4 else if v = 1 then -3/2 else -1/2

theorem samples {h k : A →ₗ[ℝ] ℝ} {p : A} {v : V} (a : h p = cx v) (b : k p = cy v) :
    ∀ i, Sign (corner v i) (row h k i p) := by
  intro i
  rw [row_at,a,b]
  fin_cases v <;> fin_cases i <;> norm_num [cx,cy,Sign,corner,I,V]

theorem row_ne {h k : A →ₗ[ℝ] ℝ} (g : Pair h k) (i : I) : row h k i ≠ 0 := by
  obtain ⟨p,hp,kp⟩ := g (cx 0) (cy 0)
  have z := samples hp kp i
  intro e
  rw [e] at z
  simp [Sign,corner] at z

end GridCode.Pen
