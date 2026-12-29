import Three

/-! # Only finitely many colours are visible in the calibrated window -/
namespace LocalReadout
open GridCode GridCode.Model GridCode.Pen GridCode.Board
variable {T J : Type} {a b : ℕ → T} {N : ℕ} {x y : ℝ}

def budget (N : ℕ) := 4*(N+2)+3

theorem truncate (a : ℕ → T) (t : T) (bound : x ≤ 2*((N:ℝ)+2)) :
    Color a t x y ↔ 1/2 < x ∧ (∀ n ≤ budget N, chord n x < y) ∧
      (∀ n ≤ budget N, 1 ≤ n → a n ≠ t → tangent n x < y) := by
  constructor
  · exact fun h => ⟨h.1.1,fun n _ => h.1.2 n,fun n _ => h.2 n⟩
  rintro ⟨hx,g,h⟩
  have posy := g 0 (Nat.zero_le _)
  simp [chord] at posy
  have large (n : ℕ) (l : budget N < n) :
      chord n x < y ∧ tangent n x < y := by
    unfold budget at l
    have z : 4*((N:ℝ)+2)+3 < n := by exact_mod_cast l
    have t1 : 0 < (n:ℝ)-(2*x+3) := by linarith
    have t2 : 0 < (n:ℝ) := by linarith
    unfold chord tangent
    constructor <;> nlinarith [mul_pos t2 t1]
  refine ⟨⟨hx,fun n => ?_⟩,fun n => ?_⟩
  · exact (le_or_gt n (budget N)).elim (g n) (fun e => (large n e).1)
  · exact (le_or_gt n (budget N)).elim (h n) (fun e _ _ => (large n e).2)

theorem same_colour (t : T) (bound : x ≤ 2*((N:ℝ)+2))
    (eq : ∀ n ≤ budget N, a n = b n) :
    Color a t x y ↔ Color b t x y := by
  rw [truncate a t bound,truncate b t bound]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun n => forall_congr' fun l => by rw [eq n l]

def Window (N : ℕ) (p : Space) : Prop :=
  0 < W p ∧ 0 < X p ∧ 0 < Y p ∧ -(W p)/2 < Z p ∧ Z p < W p/2 ∧
  X p + Y p < ((N:ℝ)+1)*W p

theorem shift_bound {p : Space} (h : Window N p) (u : Shift) :
    u.xx p / u.ww p ≤ 2*((N:ℝ)+2) := by
  obtain ⟨w,xp,yp,l,r,bnd⟩ := h
  have lo : W p / 2 ≤ u.ww p := by
    cases u <;> simp only [Shift.ww,LinearMap.add_apply] <;> linarith
  have hi : u.xx p ≤ X p + W p/2 := by
    cases u <;> simp only [Shift.xx,LinearMap.add_apply] <;> linarith
  apply (div_le_iff₀ (by linarith : 0 < u.ww p)).mpr
  nlinarith [mul_le_mul_of_nonneg_left lo (show 0 ≤ 2*((N:ℝ)+2) by positivity)]

theorem divided_bound {p : Space} (h : Window N p) (u : Shift) {k : ℕ} (g : 1 ≤ k) :
    u.xx p / u.ww p / k ≤ 2*((N:ℝ)+2) := by
  have r : (1:ℝ) ≤ k := by exact_mod_cast g
  apply (div_le_iff₀ (show 0 < (k:ℝ) by linarith)).mpr
  exact (shift_bound h u).trans (le_mul_of_one_le_right (by positivity) r)

/-- Equality for the full original panel, including all incoming colours. -/
theorem panel {k : J → ℕ} {r : Rules J T} (scale : ∀ j, 1 ≤ k j) (s : Size k)
    (a b : Run k r) (eq : ∀ n ≤ budget N, a.val n = b.val n)
    {p : Space} (h : Window N p) (u : Shift) :
    ∀ l, shade (mainField s a l) u p ↔ shade (mainField s b l) u p
  | .inl (.inl false) => Iff.rfl
  | .inl (.inl true) => Iff.rfl
  | .inl (.inr none) => Iff.rfl
  | .inl (.inr (some _)) => Iff.rfl
  | .inr (t,none) => and_congr_right fun _ => same_colour t (shift_bound h u) eq
  | .inr (t,some (_,false)) => and_congr_right fun _ => same_colour t (shift_bound h u) eq
  | .inr (t,some (j,true)) => and_congr_right fun _ => same_colour t (divided_bound h u (scale j)) eq

#print axioms truncate
#print axioms panel
end LocalReadout
