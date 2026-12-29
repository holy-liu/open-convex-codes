import FramePlane

/-! # Identifying the sampled section with an actual affine two-plane -/
open GridCode GridCode.Board.Drawing QuantCover.Lattice Set
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d : ℕ} {F : Frame (H d)} {G : Set (H d)} (s : Seed F G)

def AffinePlane (P : Set (Space d)) : Prop :=
  ∃ p u v : Space d, Function.Injective (fun t : ℝ × ℝ => p + t.1 • u + t.2 • v) ∧
    P = Set.range (fun t : ℝ × ℝ => p + t.1 • u + t.2 • v)

theorem plane_affine (hy : 0 < F.vy.2) : AffinePlane (plane s) := by
  let p := down F.vy
  let u := s.p.1 - s.p.2 • p
  let v := F.vx.1 - F.vx.2 • p
  let f := fun t : ℝ × ℝ => p + t.1 • u + t.2 • v
  let c := fun t : ℝ × ℝ => (1 - t.1*s.p.2 - t.2*F.vx.2) / F.vy.2
  have iden (t : ℝ × ℝ) :
      (f t,(1:ℝ)) = t.1 • s.p + t.2 • F.vx + c t • F.vy := by
    apply Prod.ext
    · change p + t.1 • u + t.2 • v = t.1 • s.p.1 + t.2 • F.vx.1 + c t • F.vy.1
      unfold u v p c down
      rw [div_eq_mul_inv]
      module
    change (1:ℝ) = t.1*s.p.2 + t.2*F.vx.2 + c t * F.vy.2
    unfold c
    rw [div_mul_cancel₀ _ hy.ne']
    ring
  refine ⟨p,u,v,?_,?_⟩
  · change Function.Injective f
    intro t r eq
    have e : (f t,(1:ℝ)) = (f r,(1:ℝ)) := by rw [eq]
    rw [iden,iden] at e
    have w := congrArg F.w e
    have x := congrArg F.x e
    simp [s.w,s.x] at w x
    exact Prod.ext w (by linarith)
  change plane s = range f
  ext z
  constructor
  · rintro ⟨a,b,k,h⟩
    have t : k = c (a,b) := by
      have eq := congrArg Prod.snd h
      change (1:ℝ) = a*s.p.2 + b*F.vx.2 + k*F.vy.2 at eq
      apply (eq_div_iff hy.ne').mpr
      dsimp only
      linarith
    refine ⟨(a,b),?_⟩
    have e : (f (a,b), (1:ℝ)) = (z,1) := by rw [iden,h,t]
    exact congrArg Prod.fst e
  rintro ⟨t,rfl⟩
  exact ⟨_,_,_,iden t⟩

#print axioms plane_affine
end CurveSplit
end
