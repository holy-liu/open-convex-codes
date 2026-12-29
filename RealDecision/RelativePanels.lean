import PanelBalls

/-! # Relative ball enumeration for all the labels of a programmed chart -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice
open LocalReadout LastTest FullImage RationalSetup EffectiveBoard TransferCE
open FieldProgram PositiveInfo Filter Set Topology
open scoped Classical
noncomputable section
namespace RealizationDegrees
variable {A : ℕ → Prop} {J T : Type} {k : J → ℕ} {r : Rules J T} {s : Size k} {S : TestSet}
  {D : Dirs} {R : ℝ}


theorem panels [Finite T] (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (a : Run k r) (ce : Palette A a.val) (l : Name J T) (j : Shift) :
    LocalBalls A (fun y => shade (mainField s a l) j (proj D R y)) := by
  have flat (i : Option J) : LocalBalls A (fun y =>
      shade (mainField s a (.inl (.inr i))) j (proj D R y)) := by
    let b : Name J T := .inl (.inr i)
    have eq n : mainField s a b = baseCheck s n a.val b := by cases i <;> rfl
    refine ⟨_,panel_proofs q hd hr j b false ce,?_,?_⟩
    · intro n y h
      change shade (mainField s a b) _ _
      rw [eq n]
      exact h.2
    intro x hx
    have v : ∀ᶠ y in 𝓝 x, shade (mainField s a b) j (proj D R y) :=
      (openShade (main_geom s a b)).mem_nhds hx
    refine ⟨0,v.mono ?_⟩
    intro y hy n _
    rw [eq n] at hy
    exact ⟨(fun z => by cases z),hy⟩
  have reg (b : Name J T) (half : ∀ x y, mainField s a b x y → 1/2 < x) :
      LocalBalls A (fun y => shade (mainField s a b) j (proj D R y)) := by
    refine ⟨_,panel_proofs q hd hr j b true ce,
      fun _ _ v => (check_main s (v.1 rfl) j a b).mpr v.2,?_⟩
    intro x hx
    obtain ⟨m,ea⟩ := belowEventually x hx.1 j.xx
    obtain ⟨l,eb⟩ := belowEventually x hx.1 j.yy
    have ev : ∀ᶠ y in 𝓝 x, shade (mainField s a b) j (proj D R y) :=
      (openShade (main_geom s a b)).mem_nhds hx
    refine ⟨max m l,?_⟩
    filter_upwards [ea,eb,ev] with y ha hb h
    intro n hn
    have w := h.1
    have c := (lt_div_iff₀ w).mp (half _ _ h.2)
    have v : CrossReadout.Box n (proj D R y) := by
      refine ⟨j,w,by linarith,ha.le.trans ?_,hb.le.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_left _ _).trans hn) w.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_right _ _).trans hn) w.le
    exact ⟨fun _ => v,(check_main s v j a b).mp h⟩
  rcases l with (((_|_) | (_|i)) | ⟨t,_ | ⟨i,(_|_)⟩⟩)
  · exact reg _ (fun _ _ h => h.1)
  · exact reg _ (fun _ _ h => h.1)
  · exact flat _
  · exact flat _
  · exact reg _ (fun _ _ h => h.1.1)
  · exact reg _ (fun _ _ h => h.1.1)
  exact reg _ (fun _ _ h => larger (s.lo i) h.1.1)

theorem all_base [Finite T] (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (a : Run k r) (ce : Palette A a.val) (N : ℕ) (l : B J T S) :
    LocalBalls A (fun y => raised s S a N (clip D R y) l) := by
  rcases l with _|⟨h,b⟩|⟨t,j⟩
  · have u := Term.two.mul (reading (α := ℕ) hd hr pinY.testQ)
    have v := reading (α := ℕ) hd hr pinZ.testQ
    have w := reading (α := ℕ) hd hr pinW.testQ
    have z := (Term.nat (α := ℕ) (Computable.const N)).add Term.one
    exact of_patch <| Patch.simple (Slice.region (region_sign (test (roof N)) true)
      (by simp [Sign]) D R).1 (Term.zero.lt ((u.add v).sub ((Term.two.mul z.sq).mul w)))
  · exact of_patch <| Patch.simple (Slice.region (region_sign h.val b)
      (by cases b <;> simp [Sign]) D R).1 (sign hd hr (q.tests _ h.property) b)
  exact panels q hd hr a ce t j

#print axioms all_base
end RealizationDegrees
end
