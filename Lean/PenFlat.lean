import PenExtrema

namespace GridCode.Pen
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flat (x y z : E) : Submodule ℝ E := Submodule.span ℝ ({x-z,y-z} : Set E)

theorem small (x y z : E) : Module.finrank ℝ (flat x y z) ≤ 2 := by
  classical
  refine (finrank_span_le_card (R := ℝ) ({x-z,y-z} : Set E)).trans ?_
  simp only [Set.toFinset_insert,Set.toFinset_singleton]
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem span2 {S : Submodule ℝ E}
    {a b : E →ₗ[ℝ] ℝ}
    (u : ∃ x ∈ S, a x = 0 ∧ b x ≠ 0) (v : ∃ x ∈ S, b x = 0 ∧ a x ≠ 0) :
    Function.Surjective ((a.prod b).domRestrict S) := by
  obtain ⟨x,hx,ax,bx⟩ := u
  obtain ⟨y,hy,byy,ay⟩ := v
  rintro ⟨p,q⟩
  refine ⟨⟨(p/a y) • y + (q/b x) • x, S.add_mem (S.smul_mem _ hy) (S.smul_mem _ hx)⟩,?_⟩
  apply Prod.ext
  · change a (_ + _) = p
    simp [ax,ay]
  · change b (_ + _) = q
    simp [byy,bx]

theorem plane_ker [FiniteDimensional ℝ E] {S : Submodule ℝ E}
    (dim : Module.finrank ℝ S ≤ 2) {a b : E →ₗ[ℝ] ℝ}
    (u : ∃ x ∈ S, a x = 0 ∧ b x ≠ 0) (v : ∃ x ∈ S, b x = 0 ∧ a x ≠ 0)
    (x : E) (hx : x ∈ S) (ha : a x = 0) (hb : b x = 0) : x = 0 := by
  let f := (a.prod b).domRestrict S
  have surj : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (span2 u v)
  have eq := f.finrank_range_add_finrank_ker
  rw [surj] at eq
  simp [Module.finrank_prod] at eq
  have t : Module.finrank ℝ (LinearMap.ker f) = 0 := by omega
  have hh := LinearMap.ker_eq_bot'.mp (Submodule.finrank_eq_zero.mp t)
    ⟨x,hx⟩ (show (a x,b x) = (0,0) by simp [ha,hb])
  exact congrArg Subtype.val hh

/-- A two-dimensional patch with four or more transversals. -/
structure Patch (P : Set E) (S : Submodule ℝ E) (f : I → E →ₗ[ℝ] ℝ) : Prop where
  small : Module.finrank ℝ S ≤ 2
  diff : ∀ {x y}, x ∈ P → y ∈ P → x-y ∈ S
  axes : ∀ {i j}, i ≠ j → ∃ x ∈ S, f i x = 0 ∧ f j x ≠ 0

namespace Patch
variable [FiniteDimensional ℝ E] {P : Set E} {S : Submodule ℝ E}
  {f : I → E →ₗ[ℝ] ℝ} (H : Patch P S f)
include H

theorem ker {i j : I} (ij : i ≠ j) {x : E} (hx : x ∈ S)
    (hi : f i x = 0) (hj : f j x = 0) : x = 0 :=
  plane_ker H.small (H.axes ij) (H.axes ij.symm) x hx hi hj

theorem pin {i j : I} {x y : E} (ij : i ≠ j) (hx : x ∈ P) (hy : y ∈ P)
    (hi : f i x = f i y) (hj : f j x = f j y) : x = y :=
  sub_eq_zero.mp (H.ker ij (H.diff hx hy) (by simp [hi]) (by simp [hj]))

theorem col {i : I} {x y z : E} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (xi : f i x = 0) (yi : f i y = 0) (zi : f i z = 0) (ne : x ≠ y) :
    ∃ t : ℝ, z = (1-t) • x + t • y := by
  obtain ⟨j,ij⟩ : ∃ j : I, i ≠ j := by
    by_cases e : i = 0
    · exact ⟨1,by rw [e]; decide⟩
    exact ⟨0,e⟩
  have nj : f j y - f j x ≠ 0 :=
    sub_ne_zero.mpr (fun e => ne (H.pin ij hx hy (xi.trans yi.symm) e.symm))
  let t := (f j z - f j x) / (f j y - f j x)
  have e : z-x-t • (y-x) = 0 := by
    apply H.ker ij (S.sub_mem (H.diff hz hx) (S.smul_mem _ (H.diff hy hx)))
    · simp [xi,yi,zi]
    · simp only [map_sub,map_smul,smul_eq_mul,t,div_mul_cancel₀ _ nj,sub_self]
  exact ⟨t,by rw [show z = t • (y-x)+x by rw [← sub_eq_zero.mp e]; abel]; module⟩
end Patch

end GridCode.Pen
