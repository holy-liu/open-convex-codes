import PairedCones

/-! # Excluding entire levels of the continuous coordinate -/
open GridCode GridCode.Board.Drawing QuantCover.Lattice Set Filter
open scoped Classical
noncomputable section
namespace CurveSplit
variable {F : Frame (H 3)} {A A' B B' G : Set (H 3)}
  (s : Seed F G)

/-- A point to the right of the target and below it would contradict
absence there. Join to an earlier point and move upwards. -/
theorem chord (ha : OpenCone A) (v : F.vy ∈ closure A)
    {k n : ℕ} (kn : k ≤ n) (hk : s.X k ∈ A)
    {p : H 3} (m : p ∈ A) (x : (n:ℝ) ≤ F.x p) (y : F.y p ≤ (n:ℝ)^2)
    (w : F.w p = 1) (z : F.z p = 0) : s.X n ∈ A := by
  have le : (k:ℝ) ≤ n := by exact_mod_cast kn
  obtain ⟨u,hu,eq⟩ := (convex_segment (𝕜 := ℝ) (s.X k) p).isPreconnected.intermediate_value
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    F.x.continuous_of_finiteDimensional.continuousOn
    (show (n:ℝ) ∈ Set.Icc (F.x (s.X k)) (F.x p) from ⟨by simpa using le,x⟩)
  have mem := (Pen.open_convex ha).segment_subset hk m hu
  have vals : F.y u ≤ (n:ℝ)^2 ∧ F.w u = 1 ∧ F.z u = 0 := by
    obtain ⟨a,b,an,bn,t,rfl⟩ := hu
    simp only [map_add,map_smul,smul_eq_mul,s.yX,s.wX,s.zX,w,z,mul_one,mul_zero,
      t,zero_add,and_true]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 2) an
    exact (add_le_add h (mul_le_mul_of_nonneg_left y bn)).trans_eq (by rw [← add_mul,t,one_mul])
  have e : s.X n = u + ((n:ℝ)^2 - F.y u) • F.vy := by
    apply injective F
    simp [coords,eq,vals.2.1,vals.2.2]
  exact e.symm ▸ ha.inc mem v (sub_nonneg.mpr vals.1)

theorem crossing_forbidden (a : Pair F A A') (b : Pair F B B')
    (la : F.vy ∈ closure A) (lb : F.vy ∈ closure B) {k n : ℕ} (kn : k ≤ n)
    (hk : s.X k ∈ A) (hn : s.X n ∈ B \ A)
    {q : H 3} (h : q ∈ A) (h' : q ∈ A') (l : q ∉ B) (l' : q ∉ B')
    (w : F.w q = 1) (x : F.x q + min (F.z q) 0 = (n:ℝ)) : False := by
  have y : F.y q < (n:ℝ)^2 :=
    not_le.mp fun t => (b.enter s lb w _ x hn.1 t).elim l l'
  obtain ⟨p,hp,px,py,pw,pz⟩ := a.exit h h' w _ x
  exact hn.2 (chord s a.main la kn hk hp px (py.trans_le y.le) pw pz)

theorem excluded (a : Pair F A A') (b : Pair F B B')
    (la : F.vy ∈ closure A) (lb : F.vy ∈ closure B) {k n : ℕ} (kn : k ≤ n)
    (hk : s.X k ∈ A) (hn : s.X n ∈ B \ A)
    {u : Space 3} (h : (u,1) ∈ A) (h' : (u,1) ∈ A')
    (l : (u,1) ∉ B) (l' : (u,1) ∉ B') (w : 0 < F.w (u,1)) :
    cut F u ≠ (n:ℝ) := by
  intro e
  let r := (F.w (u,1))⁻¹
  have pos : 0 < r := inv_pos.mpr w
  have miss {D : Set (H 3)} (d : OpenCone D) (m : (u,1) ∉ D) : r • (u,(1:ℝ)) ∉ D := by
    intro y
    have t := d.mul y (inv_pos.mpr pos)
    rw [inv_smul_smul₀ pos.ne'] at t
    exact m t
  refine crossing_forbidden s a b la lb kn hk hn (a.main.mul h pos) (a.copy.mul h' pos)
    (miss b.main l) (miss b.copy l') ?_ ?_
  · rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ w.ne'
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← e,cut,div_eq_inv_mul]
  rcases le_total 0 (F.z (u,1)) with z|z
  · rw [min_eq_right z,min_eq_right (mul_nonneg pos.le z),add_zero,add_zero]

  rw [min_eq_left z,min_eq_left (mul_nonpos_of_nonneg_of_nonpos pos.le z),mul_add]


#print axioms excluded
end CurveSplit
end
