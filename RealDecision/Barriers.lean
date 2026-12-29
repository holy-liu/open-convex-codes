import ComponentGaps
import FramePlane
import ConicLimit

/-! # Vertical barriers for differences of convex labels -/
open GridCode GridCode.Board.Drawing QuantCover.Lattice Set Filter Topology
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d : ℕ} {F : Frame (H d)} {G : Set (H d)} (s : Seed F G)
    {A B C : Set (Space d)}

def visits (s : Seed F G) (A : Set (Space d)) :=
  ∃ᶠ n : ℕ in atTop, s.X n ∈ hom A

/-- The limit of the sample points supplies a recession direction in
the open homogeneous cone for every label hit cofinally. -/
theorem visits.limit (v : visits s A) (hy : 0 < F.vy.2) (a : OpenCone (hom A)) :
    F.vy ∈ closure (hom A) := by
  have t : Tendsto (fun n : ℕ => down (s.X n)) atTop (𝓝 (down F.vy)) :=
    convergence s.p F.vx F.vy hy
  have l : Tendsto (fun n : ℕ => F.vy.2 • (down (s.X n),(1:ℝ))) atTop (𝓝 F.vy) := by
    have m := (t.prodMk_nhds (tendsto_const_nhds (x := (1:ℝ)))).const_smul F.vy.2
    rw [down_eq hy,smul_smul,mul_inv_cancel₀ hy.ne',one_smul] at m
    exact m
  apply mem_closure_iff_frequently.mpr
  intro e
  obtain ⟨n,w,r⟩ := (Frequently.and_eventually v (l.eventually e)).exists
  exact r (a.mul ((mk_hom _).mpr w.2) hy)

/-- If the parabolic point belongs to B but not A, then the entire
positive-weight vertical line misses A minus B. -/
theorem barrier (a : OpenCone (hom A)) (b : OpenCone (hom B))
    (la : F.vy ∈ closure (hom A)) (lb : F.vy ∈ closure (hom B))
    (n : ℕ) (hit : s.X n ∈ hom (B \ A)) {u : Space d} (m : u ∈ A \ B)
    (p : u ∈ plane s) (pw : 0 < F.w (u,1)) : abscissa F u ≠ n := by
  intro eq
  obtain ⟨r,e⟩ := fiber s p pw
  rw [eq] at e
  rcases le_total 0 r with lo|hi
  · have k := b.inc (x := s.X n) ⟨hit.1,hit.2.1⟩ lb lo
    rw [← e] at k
    have h := b.mul k pw
    rw [smul_smul,mul_inv_cancel₀ pw.ne',one_smul,mk_hom] at h
    exact m.2 h
  have k := a.mul ((mk_hom u).mpr m.1) (inv_pos.mpr pw)
  rw [e] at k
  have h := a.inc k la (neg_nonneg.mpr hi)
  rw [add_assoc,← add_smul,add_neg_cancel,zero_smul,add_zero] at h
  exact hit.2.2 h.2

theorem many_parts (hy : 0 < F.vy.2)
    (a : OpenCone (hom A)) (b : OpenCone (hom B))
    (sub : C ⊆ A \ B)
    (v : visits s C) (w : visits s (B \ A)) :
    Fragmented (C ∩ plane s ∩ {u | 0 < F.w (u,1)}) := by
  have la := visits.limit s (A := A) (Frequently.mono v fun _ h => ⟨h.1,(sub h.2).1⟩) hy a
  have lb := visits.limit s (A := B) (Frequently.mono w fun _ h => ⟨h.1,h.2.1⟩) hy b
  have f : Continuous (fun u : Space d => (u, (1:ℝ))) := continuous_id.prodMk continuous_const
  have cf := F.x.continuous_of_finiteDimensional.comp f
  have cw := F.w.continuous_of_finiteDimensional.comp f
  refine gaps (f := abscissa F) (cf.continuousOn.div cw.continuousOn
    (fun u m => (show 0 < F.w (u,1) from m.2).ne')) ?_ ?_
  · apply Frequently.mono v
    intro n h
    obtain ⟨p,x,t⟩ := site s n h.1
    exact ⟨_,⟨⟨h.2,p⟩,x⟩,t⟩
  apply Frequently.mono w
  rintro n h ⟨u,⟨⟨m,p⟩,pw⟩,eq⟩
  exact barrier s a b la lb n h (sub m) p pw eq

#print axioms barrier
#print axioms many_parts
end CurveSplit
end
