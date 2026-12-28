import PenAdd

namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Source (A : Type) := (A × ℝ) × ℝ
abbrev Tests (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] := Finset (Dual (Source A))

noncomputable def test (h : Dual A) : Dual (Source A) := up (up h)

@[simp] theorem test_at (h : Dual A) (p : Source A) : test h p = h p.1.1 := rfl

namespace Device
variable (d : Device (Source A) E)

noncomputable def read (h : Dual A) : Dual E := d.image (up h)

theorem parallel_read {h : Dual A} (n : h ≠ 0) : Parallel (d.read h) (d.f (test h)) :=
  d.image_pos (pair_axis n).left

@[simp] theorem read_zero : d.read (0 : Dual A) = 0 := d.image_zero

theorem sign_read {h : Dual A} (n : h ≠ 0) {x : E} {b : Bool} (p : x ∈ d.U (test h) b) :
    Sign b (d.read h x) :=
  (d.parallel_read n).sign _ (d.sign p)

theorem calc_zero {h : Dual A} {x : E} {p : Source A} {S : Tests A}
    (m : d.Matches S x p) (hs : test h ∈ S) (hx : d.read h x = 0) : h p.1.1 = 0 := by
  by_cases n : h = 0
  · simp [n]
  exact Matches.zero d m hs ((d.parallel_read n).zeros.mp hx)

end Device

/-- Every prescribed addition is respected once finitely many tests are included.
    A spare coordinate lets us handle dependent pairs without division. -/
theorem calibrate (h k : Dual A) : ∀ᶠ S : Tests A in atTop, Addition S (up h) (up k) := by
  by_cases gh : h = 0
  · subst h
    filter_upwards with S
    intro E _ _ _ d pr
    change d.image (0+up k) = d.image 0 + d.image (up k)
    simp
  by_cases gk : k = 0
  · subst k
    filter_upwards with S
    intro E _ _ _ d pr
    change d.image (up h+0) = d.image (up h) + d.image 0
    simp
  have comp : Pair (up h) (up k + axis A) := by
    intro x y
    obtain ⟨u,hx⟩ := probe gh x
    exact ⟨(u,y-k u),hx,by simp⟩
  have rest : ∀ᶠ S : Tests A in atTop, Addition S (up (h+k)) (axis A) := by
    by_cases g : h+k = 0
    · rw [g]
      filter_upwards with S
      intro E _ _ _ d pr
      change d.image (0+axis A) = d.image 0 + d.image (axis A)
      simp
    exact calibratePair (pair_axis g)
  filter_upwards [calibratePair comp,calibratePair (pair_axis gk),rest] with S s t r
  intro E _ _ _ d pr
  have e := s E d pr
  rw [t E d pr,← add_assoc,← up_add,r E d pr,up_add,← add_assoc] at e
  exact add_right_cancel e

theorem calibrateNeg (h : Dual A) : ∀ᶠ S : Tests A in atTop,
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (d : Device (Source A) E), d.Profiles S → d.read (-h) = -d.read h := by
  filter_upwards [calibrate (-h) h] with S p
  intro E _ _ _ d pr
  have e : d.read (-h+h) = d.read (-h) + d.read h := p E d pr
  rw [neg_add_cancel,Device.read_zero] at e
  exact eq_neg_of_add_eq_zero_left e.symm

#print axioms calibrate
end GridCode.Pen
