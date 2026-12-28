import PenCalibrate

namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

abbrev Space := ℝ × ℝ × ℝ × ℝ
abbrev Coord := Dual Space
abbrev Large := Source Space
abbrev TestSet := Tests Space
abbrev Instrument (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Device Large E

noncomputable def X : Coord := LinearMap.fst _ _ _
noncomputable def Y : Coord := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
noncomputable def W : Coord := (LinearMap.fst _ _ _).comp
  ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
noncomputable def Z : Coord := (LinearMap.snd _ _ _).comp
  ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))

@[simp] theorem Xat (p : Space) : X p = p.1 := rfl
@[simp] theorem Yat (p : Space) : Y p = p.2.1 := rfl
@[simp] theorem Wat (p : Space) : W p = p.2.2.1 := rfl
@[simp] theorem Zat (p : Space) : Z p = p.2.2.2 := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def project (d : Instrument E) (x : E) : Space :=
  (d.read X x,d.read Y x,d.read W x,d.read Z x)

def Cal (S : TestSet) (h : Coord) : Prop :=
  test h ∈ S ∧ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Instrument E), d.Profiles S → ∀ x, d.read h x = h (project d x)

def Exact (h : Coord) : Prop := ∀ᶠ S in atTop, Cal S h

theorem exactX : Exact X := (listed (test X)).mono fun _ hs => ⟨hs,fun _ _ _ _ _ _ _ => rfl⟩
theorem exactY : Exact Y := (listed (test Y)).mono fun _ hs => ⟨hs,fun _ _ _ _ _ _ _ => rfl⟩
theorem exactW : Exact W := (listed (test W)).mono fun _ hs => ⟨hs,fun _ _ _ _ _ _ _ => rfl⟩
theorem exactZ : Exact Z := (listed (test Z)).mono fun _ hs => ⟨hs,fun _ _ _ _ _ _ _ => rfl⟩

theorem exactZero : Exact 0 := by
  unfold Exact
  filter_upwards [listed (test (0 : Coord))] with S hs
  exact ⟨hs,fun _ _ _ _ _ _ _ => by simp⟩

theorem Exact.add {h k : Coord} (hh : Exact h) (hk : Exact k) : Exact (h+k) := by
  unfold Exact at *
  filter_upwards [hh,hk,calibrate h k,listed (test (h+k))] with S ah ak c l
  refine ⟨l,?_⟩
  intro E _ _ _ d pr x
  have t : d.read (h+k) = d.read h + d.read k := c E d pr
  rw [t,LinearMap.add_apply,ah.2 E d pr,ak.2 E d pr]
  rfl

theorem Exact.neg {h : Coord} (hh : Exact h) : Exact (-h) := by
  unfold Exact at *
  filter_upwards [hh,calibrateNeg h,listed (test (-h))] with S a c l
  refine ⟨l,?_⟩
  intro E _ _ _ d pr x
  rw [c E d pr,LinearMap.neg_apply,a.2 E d pr]
  rfl

theorem Exact.sub {h k : Coord} (hh : Exact h) (hk : Exact k) : Exact (h-k) := by
  rw [sub_eq_add_neg]
  exact hh.add hk.neg

theorem Exact.times {h : Coord} (hh : Exact h) (n : ℕ) : Exact ((n : ℝ) • h) := by
  induction n with
  | zero => simpa using exactZero
  | succ n ih => simpa [Nat.cast_succ,add_smul] using ih.add hh

variable [FiniteDimensional ℝ E]
theorem Cal.zero {S : TestSet} {h : Coord} (c : Cal S h) {d : Instrument E}
    (pr : d.Profiles S) {p : Large} {x : E} (m : d.Matches S x p)
    (z : h (project d x) = 0) : h p.1.1 = 0 :=
  d.calc_zero m c.1 ((c.2 E d pr x).trans z)

theorem Cal.positive {S : TestSet} {h : Coord} (c : Cal S h) {d : Instrument E}
    (pr : d.Profiles S) {p : Large} {x : E} (m : d.Matches S x p)
    (hpos : 0 < h p.1.1) : 0 < h (project d x) := by
  have hn : h ≠ 0 := by rintro rfl; simp at hpos
  rw [← c.2 E d pr x]
  exact d.sign_read hn ((m _ c.1 true).mpr hpos)

omit [FiniteDimensional ℝ E] in
theorem Cal.strict {S : TestSet} {h : Coord} (c : Cal S h) {d : Instrument E}
    {p : Large} {x : E} (m : d.Matches S x p)
    {b : Bool} (hpos : Sign b (h p.1.1)) : Sign b (d.read h x) := by
  have hn : h ≠ 0 := by rintro rfl; cases b <;> simp [Sign] at hpos
  exact d.sign_read hn ((m _ c.1 b).mpr hpos)

end GridCode.Pen
