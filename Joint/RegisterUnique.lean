import CoordinateRegister
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Uniqueness of the comparisons in all reachable tiles -/
namespace PrefixMachine

theorem pred_axis {x : Pos} {i : Ax} (p : 0 < x i) :
    ∃ y, x = bump i y := by
  refine ⟨(fun j => if j = i then x j - 1 else x j),?_⟩
  funext j
  by_cases a : j = i
  · subst j
    simp [Nat.sub_add_cancel p]
  simp [bump,a]

theorem coords (P : Pos → Prop) (z : P 0) (s : ∀ i x, P x → P (bump i x)) (x : Pos) : P x := by
  suffices ∀ n, ∀ y : Pos, (∑ j, y j) = n → P y from this _ x rfl
  intro n
  induction n with
  | zero =>
    intro y h
    have t : y = 0 := funext fun j => Nat.eq_zero_of_le_zero
      (h ▸ Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    exact t.symm ▸ z
  | succ n ih =>
    intro y h
    obtain ⟨j,hj⟩ : ∃ j, 0 < y j := by
      by_contra! g
      simp [fun j => Nat.eq_zero_of_le_zero (g j)] at h
    obtain ⟨w,rfl⟩ := pred_axis hj
    have q : ∑ i, bump j w i = (∑ i, w i) + 1 := by
      have eq (i) : bump j w i = w i + (if i = j then 1 else 0) := by
        by_cases e : i = j <;> simp [bump,e]
      simp [eq,Finset.sum_add_distrib]
    exact s j w (ih w (Nat.succ.inj (q.symm.trans h)))

namespace Gauge
variable (v : Pos → Gauge) (start : (v 0).First)
  (step : ∀ i x, Next i (v x) (v (bump i x)))

include start step
theorem low_eq (x : Pos) (j : Ax) : (v x).low j = (real x).low j := by
  apply coords (fun y => (v y).low j = (real y).low j) _ _ x
  · exact (start j).trans (first j).symm
  intro i y t
  rw [(step i y).1,(Gauge.step y i).1,t]

theorem lt_eq (x : Pos) (i j : Ax) : (v x).lt i j = (real x).lt i j := by
  suffices ∀ n, ∀ (y : Pos) a b, y a + y b = n → (v y).lt a b = (real y).lt a b from
    this _ x i j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y a b h
    by_cases ne : a = b
    · subst a
      exact ((step b y).2.1 b).1.trans ((Gauge.step y b).2.1 b).1.symm
    rcases Nat.eq_zero_or_pos (y b) with z|p
    · have l : (real y).low b = 0 := by rw [real]; simp [z]; rfl
      exact ((step b y).2.2.1 a b ((low_eq v start step _ _).trans l)).1.trans
        ((Gauge.step y b).2.2.1 a b l).1.symm
    obtain ⟨w,rfl⟩ := pred_axis p
    rw [same_axis,other_axis _ ne] at h
    rw [((step b w).2.2.2 a ne).1,((Gauge.step w b).2.2.2 a ne).1,ih _ (by
      exact show w b + w a < n by omega) w b a rfl]

theorem succ_eq (x : Pos) (i j : Ax) : (v x).succ i j = (real x).succ i j := by
  by_cases ne : i = j
  · subst i
    exact ((step j x).2.1 j).2.trans ((Gauge.step x j).2.1 j).2.symm
  rcases Nat.eq_zero_or_pos (x j) with z|p
  · have l : (real x).low j = 0 := by simp [real,z]; rfl
    exact ((step j x).2.2.1 i j ((low_eq v start step _ _).trans l)).2.trans
      ((Gauge.step x j).2.2.1 i j l).2.symm
  obtain ⟨w,rfl⟩ := pred_axis p
  rw [((step j w).2.2.2 i ne).2,((Gauge.step w j).2.2.2 i ne).2]
  simp only [eq,lt_eq v start step]

theorem unique (x : Pos) : v x = real x := by
  have a := funext (low_eq v start step x)
  have b := funext fun i => funext (lt_eq v start step x i)
  have c := funext fun i => funext (succ_eq v start step x i)
  generalize v x = z at *
  cases z with
  | mk m n p =>
    change m = _ at a
    change n = _ at b
    change p = _ at c
    rw [a,b,c]

end Gauge
end PrefixMachine
#print axioms PrefixMachine.Gauge.unique
