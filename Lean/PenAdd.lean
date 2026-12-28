import PenScale

namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def unitSide (a : ℝ) : ℝ := if a < 0 then -1 else 1

theorem testSide (a : ℝ) : Sign (decide (0 ≤ a)) (unitSide a) := by
  rcases lt_or_ge a 0 with h|h
  · simp [Sign,unitSide,h,h.not_ge]
  simp [Sign,unitSide,h,h.not_gt]

theorem nonnegative {a x : ℝ} (h : Sign (decide (0 ≤ a)) x) : 0 ≤ a*x := by
  rcases lt_or_ge a 0 with g|g
  · simp [Sign,g.not_ge] at h
    exact mul_nonneg_of_nonpos_of_nonpos g.le h.le
  simp [Sign,g] at h
  exact mul_nonneg g h.le

theorem vanish {a x : ℝ} (h : Sign (decide (0 ≤ a)) x) (le : a*x ≤ 0) : a = 0 := by
  have nz : x ≠ 0 := by
    by_cases s : 0 ≤ a <;> simp [Sign,s] at h <;> linarith
  exact (mul_eq_zero.mp (le.antisymm (nonnegative h))).resolve_right nz

namespace Device
variable (d : Device (A × ℝ) E)

theorem unitCoeff {h k : Dual A} (hk : Pair h k)
    {S : Finset (Dual (A × ℝ))} (pr : d.Profiles S)
    (ls : axis A ∈ S) (lh : up h ∈ S) (lk : up k ∈ S)
    {x y a b : ℝ}
    (eq : (x • d.image h + y • d.image k) + d.f (axis A) =
      a • (d.image h + d.f (axis A)) + b • d.image k) : x = 1 := by
  obtain ⟨p,hp,kp⟩ := hk (unitSide (x-a)) (unitSide (y-b))
  obtain ⟨v,_,m⟩ := pr.forth (p,unitSide (1-a))
  have sh := (d.image_pos hk.left).sign _ (d.sign
    ((m _ lh _).mpr (show Sign (decide (0 ≤ x-a)) _ from by simpa [hp] using testSide (x-a))))
  have sk := (d.image_pos hk.symm.left).sign _ (d.sign
    ((m _ lk _).mpr (show Sign (decide (0 ≤ y-b)) _ from by simpa [kp] using testSide (y-b))))
  have ss := d.sign ((m _ ls _).mpr (testSide (1-a)))
  have w := DFunLike.congr_fun eq v
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at w
  have u := nonnegative sh
  have v := nonnegative sk
  have s := nonnegative ss
  have ex := vanish sh (by linarith only [w,v,s])
  have ea := vanish ss (by linarith only [w,u,v])
  linarith

variable [FiniteDimensional ℝ E]

theorem compare_left {h k : Dual A} (hk : Pair h k)
    {S : Finset (Dual (A × ℝ))} (pr : d.Profiles S)
    (a1 : ∀ i, row (up h) (axis A) i ∈ S)
    (a2 : ∀ i, row (up (h+k)) (axis A) i ∈ S)
    (a3 : ∀ i, row (up h + axis A) (up k) i ∈ S)
    {x y : ℝ} (e : d.image (h+k) = x • d.image h + y • d.image k) :
    x = 1 := by
  have p := d.image_plus hk.plus pr a2
  rw [up_add,add_right_comm (up h) (up k)] at p
  obtain ⟨a,b,t⟩ := d.add_shape hk.shift pr a3 (d.image_plus hk.left pr a1)
    (d.image_pos hk.symm.left) p
  rw [e] at t
  exact d.unitCoeff hk pr (by simpa using a1 2) (by simpa using a1 0)
    (by simpa using a3 2) t

end Device

def Addition (S : Finset (Dual (A × ℝ))) (h k : Dual A) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Device (A × ℝ) E), d.Profiles S → d.image (h+k) = d.image h + d.image k

theorem calibratePair {h k : Dual A} (hk : Pair h k) :
    ∀ᶠ S in atTop, Addition S h k := by
  filter_upwards [listedFamily (row (up h) (axis A)),listedFamily (row (up k) (axis A)),
    listedFamily (row (up (h+k)) (axis A)),listedFamily (row (up h + axis A) (up k)),
    listedFamily (row (up k + axis A) (up h)),listedFamily (row (up h) (up k))]
    with S a1 b1 a2 a3 b3 c
  intro E _ _ _ d pr
  obtain ⟨x,y,e⟩ := d.add_shape hk.lift pr c (d.image_pos hk.left) (d.image_pos hk.symm.left)
    (show Parallel (d.image (h+k)) (d.f (up h + up k)) from d.image_pos hk.plus)
  have hx := d.compare_left hk pr a1 a2 a3 e
  have hy := d.compare_left hk.symm pr b1 (by rw [add_comm]; exact a2) b3
    (show d.image (k+h) = y • d.image k + x • d.image h by rw [add_comm k h,e,add_comm])
  simpa [hx,hy] using e

#print axioms calibratePair

end GridCode.Pen
