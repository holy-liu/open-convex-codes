import PenTriangle

namespace GridCode.Pen
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Set E} {U : I → Bool → Set E} {f : I → E →ₗ[ℝ] ℝ} {q : V → E}

namespace Signs
variable (l : Signs D U f)
include l

/-- Translate the three chosen points by a small multiple of an arbitrary
    vector in the common kernel. The translated flat has the same directions. -/
theorem rank (op : IsOpen D) (w : Witness D U q) {i j : I} (ij : i ≠ j)
    {v : E} (hi : f i v = 0) (hj : f j v = 0) : ∀ k, f k v = 0 := by
  have ev : ∀ᶠ t : ℝ in 𝓝 0, Witness D U (fun r => q r + t • v) := by
    unfold Witness
    apply eventually_all.mpr
    intro r
    have ct : Continuous (fun t : ℝ => q r + t • v) := by fun_prop
    apply Eventually.and
    · exact (ct.continuousAt (x := 0)).eventually (op.eventually_mem (by simpa using (w r).1))
    apply eventually_all.mpr
    intro k
    exact (ct.continuousAt (x := 0)).eventually ((l.opens _ _).eventually_mem (by simpa using (w r).2 k))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hp,wt⟩ := (pos.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨x,hx,fx,_⟩ := l.triangle w
  obtain ⟨y,hy,fy,_⟩ := l.triangle wt
  have sub : y - x - t • v ∈ flat (q 0) (q 1) (q 2) := by
    have ht := hy.2
    simp only [flat,add_sub_add_right_eq_sub] at ht
    rw [show y - x - t • v = (y - (q 2 + t • v)) - (x-q 2) by abel]
    exact (flat (q 0) (q 1) (q 2)).sub_mem ht hx.2
  have ze := (l.patch w).ker ij sub (by simp [fx,fy,hi]) (by simp [fx,fy,hj])
  intro k
  have r := congrArg (f k) (sub_eq_zero.mp ze)
  simp only [map_sub,fx,fy,sub_self,map_smul,smul_eq_mul] at r
  exact (mul_eq_zero.mp r.symm).resolve_left hp.ne'

/-- The oriented triple consisting of X, Y and Y-X. -/
theorem relation (op : IsOpen D) (w : Witness D U q) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ f 1 = a • f 0 + b • f 2 := by
  obtain ⟨x,hx⟩ := l.point l.cv (Subset.refl D) w 0 true
  obtain ⟨y,hy⟩ := l.point l.cv (Subset.refl D) w 2 true
  have x1 : 0 < f 1 x := l.strict (hx.2.2 1 (by decide))
  have x2 : 0 < f 2 x := l.strict (hx.2.2 2 (by decide))
  have y0 : f 0 y < 0 := l.strict (hy.2.2 0 (by decide))
  have y1 : f 1 y < 0 := l.strict (hy.2.2 1 (by decide))
  refine ⟨f 1 y / f 0 y,f 1 x / f 2 x,div_pos_of_neg_of_neg y1 y0,div_pos x1 x2,?_⟩
  apply LinearMap.ext
  intro p
  have h := l.rank op w (by decide : (0:I) ≠ 2)
    (v := p - (f 0 p / f 0 y) • y - (f 2 p / f 2 x) • x)
    (by simp [hx.2.1,y0.ne]) (by simp [hy.2.1,x2.ne']) 1
  simp only [map_sub,map_smul,smul_eq_mul] at h
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [show f 1 y / f 0 y * f 0 p = f 0 p / f 0 y * f 1 y by ring,
    show f 1 x / f 2 x * f 2 p = f 2 p / f 2 x * f 1 x by ring]
  linarith

end Signs

#print axioms Signs.rank
#print axioms Signs.relation

end GridCode.Pen
