import GridCone
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Convex interpolation on normalized coordinates

The linear function 'chord n' joins consecutive integer points on y=x^2.
The other cuts are raised tangent lines. The open conditions include all
boundary cases required by the exact-word test.
-/
namespace GridCode.Model
open Set Filter Topology

noncomputable def chord (n : ℕ) (x : ℝ) := (2*(n:ℝ)+1)*x-(n:ℝ)*(n+1)-1/100
noncomputable def tangent (n : ℕ) (x : ℝ) := 2*(n:ℝ)*x-(n:ℝ)^2+1/10
def Carrier (x y : ℝ) : Prop := 1/2 < x ∧ ∀ n : ℕ, chord n x < y
def Exceptional (x y : ℝ) : Prop := 0 < x ∧ x^2 < y

variable {T : Type*}
def Color (a : ℕ → T) (s : T) (x y : ℝ) : Prop :=
  Carrier x y ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ s → tangent n x < y

theorem seed : Carrier 1 1 := by
  refine ⟨by norm_num,?_⟩
  rintro (_|n) <;> simp only [chord,Nat.cast_succ,Nat.cast_zero] <;> nlinarith

theorem pos {x y} (h : Carrier x y) : 0 < x ∧ 0 < y := by
  have hp := h.2 0
  simp [chord] at hp
  constructor <;> linarith [h.1]

theorem translate {x y} (h : Carrier x y) : Carrier (x+1) (y+2*x+1) := by
  refine ⟨by linarith [h.1],?_⟩
  rintro (_|n)
  · have := (pos h).2
    simp [chord]
    linarith [h.1]
  · have t := h.2 n
    simp only [chord,Nat.cast_succ] at *
    linarith

theorem reroute {x y k : ℝ} (hx : Exceptional x y) (hk : 0 < k) :
    Exceptional (x/k) (y/k^2) :=
  ⟨div_pos hx.1 hk, by rw [div_pow]; exact div_lt_div_of_pos_right hx.2 (sq_pos_of_pos hk)⟩

theorem exclude {x y} (h : Exceptional x y) : 0 < y + 1 - 2*x := by
  nlinarith [sq_nonneg (x-1),h.2]

theorem bow {x y : ℝ} (h : Carrier x y) (e : ¬ Exceptional x y) :
    ∃ n : ℕ, 1 ≤ n ∧ |x-(n:ℝ)| < 1/50 ∧ x^2-1/100 < y ∧ y ≤ x^2 := by
  have hx := (pos h).1
  have hy : y ≤ x^2 := le_of_not_gt (fun u => e ⟨hx,u⟩)
  let n := ⌊x⌋₊
  have hn : (n:ℝ) ≤ x := Nat.floor_le hx.le
  have hj : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have hp := h.2 n
  rw [chord] at hp
  have lo : x^2-1/100 < y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hj.le)]
  by_cases mid : x ≤ (n:ℝ)+1/2
  · have near : x-(n:ℝ) < 1/50 := by
      by_contra! ht
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr mid),ht]
    refine ⟨n,?_,by rw [abs_of_nonneg (sub_nonneg.mpr hn)];exact near,lo,hy⟩
    by_contra! h0
    rw [show n = 0 by omega,Nat.cast_zero] at mid
    linarith [h.1]
  · have near : (n:ℝ)+1-x < 1/50 := by
      by_contra! ht
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (le_of_not_ge mid)),ht]
    refine ⟨n+1,by omega,?_,lo,hy⟩
    rw [Nat.cast_succ,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hj.le)]
    exact near

theorem gap {x y : ℝ} {m n : ℕ}
    (near : |x-(n:ℝ)| < 1/50) (lo : x^2-1/100 < y) (hi : y ≤ x^2) :
    tangent m x < y ↔ m ≠ n := by
  rcases abs_lt.mp near with ⟨ha,hb⟩
  unfold tangent
  constructor
  · rintro h rfl
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]
  · intro h
    rcases lt_or_gt_of_ne h with hm | hm
    · have q : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hm
      have p : 49/50 < x - (m:ℝ) := by linarith
      nlinarith [mul_pos (sub_pos.mpr p) (show 0 < x-(m:ℝ)+49/50 by linarith)]
    · have q : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hm
      have p : 49/50 < (m:ℝ) - x := by linarith
      nlinarith [mul_pos (sub_pos.mpr p) (show 0 < (m:ℝ)-x+49/50 by linarith)]

theorem one_color (a : ℕ → T) {x y : ℝ}
    (h : Carrier x y) (e : ¬ Exceptional x y) :
    ∃ n : ℕ, 1 ≤ n ∧ |x-(n:ℝ)| < 1/50 ∧
      ∀ s : T, Color a s x y ↔ s = a n := by
  obtain ⟨n,hn,b,l,t⟩ := bow h e
  refine ⟨n,hn,b,fun s => ⟨?_,?_⟩⟩
  · intro u
    by_contra c
    exact ((gap b l t).mp (u.2 n hn (Ne.symm c))) rfl
  · rintro rfl
    exact ⟨h,fun _ _ q => (gap b l t).mpr (fun hmn => q (congrArg a hmn))⟩

theorem relay {a : ℕ → T} {R : T → T → Prop} {x y : ℝ} {k : ℕ}
    (hk : k = 2 ∨ k = 3) (edge : ∀ n, 1 ≤ n → R (a n) (a (k*n)))
    {b c : T} (h : Color a c x y) (e : ¬ Exceptional x y)
    (v : Color a b (x/k) (y/(k:ℝ)^2)) : R b c := by
  have kp : (0 : ℝ) < k := by rcases hk with rfl|rfl <;> norm_num
  obtain ⟨n,_,hn,Hn⟩ := one_color a h.1 e
  have eb : ¬ Exceptional (x/k) (y/(k:ℝ)^2) := by
    intro p
    have hl := p.2
    rw [div_pow,div_lt_div_iff_of_pos_right (sq_pos_of_pos kp)] at hl
    exact e ⟨(pos h.1).1,hl⟩
  obtain ⟨m,hm,near,Hm⟩ := one_color a v.1 eb
  have key : n = k*m := by
    rcases abs_lt.mp hn with ⟨u,l⟩
    rcases abs_lt.mp near with ⟨q,t⟩
    rw [lt_sub_iff_add_lt, lt_div_iff₀ kp] at q
    rw [sub_lt_iff_lt_add, div_lt_iff₀ kp] at t
    have kl : (k:ℝ) ≤ 3 := by rcases hk with rfl|rfl <;> norm_num
    by_contra ne
    rcases lt_or_gt_of_ne ne with hlt|hlt
    · have p : (n:ℝ)+1 ≤ ↑(k*m) := by exact_mod_cast hlt
      rw [Nat.cast_mul] at p
      nlinarith
    · have p : (↑(k*m):ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hlt
      rw [Nat.cast_mul] at p
      nlinarith
  rw [(Hm b).mp v,(Hn c).mp h,key]
  exact edge m hm

#print axioms one_color
#print axioms relay
end GridCode.Model
