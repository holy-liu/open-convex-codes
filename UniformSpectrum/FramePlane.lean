import OrbitRead

/-! # Coordinates and an affine section through the sampled conic -/
open GridCode GridCode.Board.Drawing QuantCover.Lattice Set
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d : ℕ}
abbrev H (d : ℕ) := Space d × ℝ
variable {F : Frame (H d)} {G : Set (H d)} (s : Seed F G)

def coords (F : Frame (H d)) : H d →ₗ[ℝ] ℝ × ℝ × ℝ × ℝ :=
  F.x.prod (F.y.prod (F.w.prod F.z))

theorem onto (F : Frame (H d)) : Function.Surjective (coords F) := by
  rintro ⟨x,y,w,z⟩
  refine ⟨x • F.vx + y • F.vy + w • F.vw + z • F.a,?_⟩
  simp [coords,F.za,F.xa,F.ya,F.wa]

theorem injective (F : Frame (H 3)) : Function.Injective (coords F) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mpr (onto F)
  simp [H,QuantCover.Lattice.Space,Module.finrank_prod]

def plane (s : Seed F G) : Set (Space d) :=
  {u | ∃ a b c : ℝ, (u, (1:ℝ)) = a • s.p + b • F.vx + c • F.vy}

def abscissa (F : Frame (H d)) (u : Space d) := F.x (u,1) / F.w (u,1)

theorem plane_three {F : Frame (H 3)} {G : Set (H 3)} (s : Seed F G)
    (u : Space 3) (z : F.z (u,1) = 0) : u ∈ plane s := by
  refine ⟨F.w (u,1),F.x (u,1) - F.w (u,1),F.y (u,1) - F.w (u,1),?_⟩
  apply injective F
  simp [coords,s.x,s.y,s.w,s.z,z]

theorem down_eq {p : H d} (hp : 0 < p.2) :
    (down p,(1:ℝ)) = p.2⁻¹ • p := by
  apply Prod.ext
  · rfl
  exact (inv_mul_cancel₀ hp.ne').symm

theorem site (n : ℝ) (hp : 0 < (s.X n).2) :
    down (s.X n) ∈ plane s ∧ 0 < F.w (down (s.X n),1) ∧ abscissa F (down (s.X n)) = n := by
  unfold plane abscissa
  simp only [Set.mem_ofPred_eq,down_eq hp,map_smul,s.xX,s.wX,smul_eq_mul,mul_one]
  refine ⟨⟨(s.X n).2⁻¹,(s.X n).2⁻¹*(n-1),(s.X n).2⁻¹*(n^2-1),?_⟩,inv_pos.mpr hp,?_⟩
  · rw [Seed.X,smul_add,smul_add,smul_smul,smul_smul]
  exact mul_div_cancel_left₀ _ (inv_pos.mpr hp).ne'

theorem fiber {u : Space d} (a : u ∈ plane s) (pw : 0 < F.w (u,1)) :
    ∃ r : ℝ, (F.w (u,1))⁻¹ • (u,(1:ℝ)) = s.X (abscissa F u) + r • F.vy := by
  obtain ⟨j,k,l,e⟩ := a
  have w : F.w (u,1) = j := by rw [e]; simp [s.w]
  have x : F.x (u,1) = j + k := by rw [e]; simp [s.x]
  have nz : j ≠ 0 := (w ▸ pw : 0 < j).ne'
  refine ⟨j⁻¹*l - ((abscissa F u)^2-1),?_⟩
  have t : abscissa F u - 1 = j⁻¹*k := by
    rw [abscissa,x,w]; field_simp; ring
  rw [w,e,smul_add,smul_add,smul_smul,smul_smul,smul_smul,inv_mul_cancel₀ nz,one_smul,
    Seed.X,t,add_assoc _ _ ((_ - _) • _),← add_smul,add_sub_cancel]

#print axioms plane_three
#print axioms fiber
end CurveSplit
end
