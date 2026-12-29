import FramePlane

/-! # A continuous coordinate across two translated copies of a colour -/
open GridCode GridCode.Board.Drawing QuantCover.Lattice Set Filter
open scoped Classical
noncomputable section
namespace CurveSplit

/-- The two cones may disagree off the central hyperplane. The first
persists in the positive z direction, the second in the direction that
raises x and lowers z. -/
structure Pair (F : Frame (H 3)) (A A' : Set (H 3)) : Prop where
  main : OpenCone A
  copy : OpenCone A'
  first : F.a ∈ closure A
  second : F.bx ∈ closure A'
  same : ∀ q, F.z q = 0 → (q ∈ A ↔ q ∈ A')

variable {F : Frame (H 3)} {A A' B B' G : Set (H 3)} {q : H 3}

def cut (F : Frame (H 3)) (u : Space 3) :=
  (F.x (u,1) + min (F.z (u,1)) 0) / F.w (u,1)

theorem cut_continuous {C : Set (Space 3)} (h : ∀ u ∈ C, 0 < F.w (u,1)) :
    ContinuousOn (cut F) C := by
  have f : Continuous (fun u : Space 3 => (u, (1:ℝ))) := continuous_id.prodMk continuous_const
  have cx := F.x.continuous_of_finiteDimensional.comp f
  have cw := F.w.continuous_of_finiteDimensional.comp f
  have cz := F.z.continuous_of_finiteDimensional.comp f
  exact (cx.add (cz.min continuous_const)).continuousOn.div cw.continuousOn
    (fun u m => (h u m).ne')

theorem cut_site (s : Seed F G) (n : ℝ) (p : 0 < (s.X n).2) :
    cut F (down (s.X n)) = n := by
  have eq := (site s n p).2.2
  have h : F.z (down (s.X n),1) = 0 := by rw [down_eq p]; simp
  simpa only [cut,h,min_self,add_zero] using (show F.x (down (s.X n),1) /
    F.w (down (s.X n),1) = n from eq)

theorem Pair.exit (a : Pair F A A') (ha : q ∈ A) (ha' : q ∈ A') (w : F.w q = 1)
    (n : ℝ) (x : F.x q + min (F.z q) 0 = n) :
    ∃ p ∈ A, n ≤ F.x p ∧ F.y p = F.y q ∧ F.w p = 1 ∧ F.z p = 0 := by
  rcases le_total 0 (F.z q) with z|z
  · rw [min_eq_right z,add_zero] at x
    let p := q + F.z q • F.bx
    have hz : F.z p = 0 := by simp [p,F.zbx]
    refine ⟨p,(a.same _ hz).mpr (a.copy.inc ha' a.second z),?_,?_,?_,hz⟩
    · simpa [p,F.xbx,x] using show n ≤ n + F.z q from le_add_of_nonneg_right z
    · simp [p,F.ybx]
    simp [p,F.wbx,w]
  rw [min_eq_left z] at x
  refine ⟨_,a.main.inc ha a.first (neg_nonneg.mpr z),?_,?_,?_,?_⟩
  · simp [F.xa]
    linarith
  · simp [F.ya]
  · simp [F.wa,w]
  simp [F.za]

theorem Pair.enter (b : Pair F B B') (s : Seed F G) (lim : F.vy ∈ closure B)
    (w : F.w q = 1) (n : ℝ) (x : F.x q + min (F.z q) 0 = n)
    (v : s.X n ∈ B) (y : n^2 ≤ F.y q) : q ∈ B ∨ q ∈ B' := by
  let p := s.X n + (F.y q-n^2) • F.vy
  have h : p ∈ B := b.main.inc v lim (sub_nonneg.mpr y)
  have z0 : F.z p = 0 := by simp [p]
  rcases le_total 0 (F.z q) with z|z
  · rw [min_eq_right z,add_zero] at x
    have e : q = p + F.z q • F.a := by
      apply injective F
      simp [coords,p,F.xa,F.ya,F.wa,F.za,w,x]
    exact Or.inl (e.symm ▸ b.main.inc h b.first z)
  rw [min_eq_left z] at x
  have e : q = p + (-F.z q) • F.bx := by
    apply injective F
    simp [coords,p,F.xbx,F.ybx,F.wbx,F.zbx,w]
    linarith
  exact Or.inr (e.symm ▸ b.copy.inc ((b.same _ z0).mp h) b.second (neg_nonneg.mpr z))

#print axioms Pair.exit
#print axioms Pair.enter
end CurveSplit
end
