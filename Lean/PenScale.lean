import PenProfiles

/-!
# An auxiliary coordinate for calibrating addition

Given a form h on A, take the two oriented points h and h+s, where s
is the last coordinate on A × ℝ. The image of h is scaled to add
to the image of s. This eliminates projective rational constructions.
-/

namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def up (h : Dual A) : Dual (A × ℝ) :=
  h.comp (LinearMap.fst ℝ A ℝ)

noncomputable def axis (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] : Dual (A × ℝ) :=
  LinearMap.snd ℝ A ℝ

@[simp] theorem up_at (h : Dual A) (p : A × ℝ) : up h p = h p.1 := rfl
@[simp] theorem axis_at (p : A × ℝ) : axis A p = p.2 := rfl
@[simp] theorem up_add (h k : Dual A) : up (h+k) = up h + up k := rfl

theorem Pair.left {h k : Dual A} (hk : Pair h k) : h ≠ 0 := by
  obtain ⟨x,hx,_⟩ := hk 1 0
  rintro rfl
  simp at hx

theorem Pair.symm {h k : Dual A} (hk : Pair h k) : Pair k h := by
  intro x y
  obtain ⟨v,e,d⟩ := hk y x
  exact ⟨v,d,e⟩

theorem Pair.plus {h k : Dual A} (hk : Pair h k) : h+k ≠ 0 := by
  obtain ⟨x,hx,kx⟩ := hk 1 0
  intro e
  have := DFunLike.congr_fun e x
  simp [hx,kx] at this

theorem Pair.lift {h k : Dual A} (hk : Pair h k) : Pair (up h) (up k) := by
  intro x y
  obtain ⟨v,e,d⟩ := hk x y
  exact ⟨(v,0),e,d⟩

theorem Pair.shift {h k : Dual A} (hk : Pair h k) : Pair (up h + axis A) (up k) := by
  intro x y
  obtain ⟨v,e,d⟩ := hk x y
  exact ⟨(v,0),by simp [e],d⟩

theorem probe {h : Dual A} (ne : h ≠ 0) (x : ℝ) : ∃ u, h u = x := by
  have h0 : ∃ v, h v ≠ 0 := by
    by_contra! no
    exact ne (LinearMap.ext no)
  obtain ⟨v,hv⟩ := h0
  exact ⟨(x/h v) • v,by simp [hv]⟩

theorem pair_axis {h : Dual A} (ne : h ≠ 0) : Pair (up h) (axis A) := by
  intro x y
  obtain ⟨v,hv⟩ := probe ne x
  exact ⟨(v,y),hv,rfl⟩

def Parallel (g h : Dual E) : Prop := ∃ a : ℝ, 0 < a ∧ g = a • h

theorem Parallel.self (g : Dual E) : Parallel g g := ⟨1,one_pos,by simp⟩

theorem Parallel.symm {g h : Dual E} (p : Parallel g h) : Parallel h g := by
  obtain ⟨a,ha,rfl⟩ := p
  exact ⟨a⁻¹,inv_pos.mpr ha,(inv_smul_smul₀ ha.ne' _).symm⟩

theorem Parallel.sign {g h : Dual E} (p : Parallel g h) (b : Bool) {x : E}
    (s : Sign b (h x)) : Sign b (g x) := by
  obtain ⟨a,ha,rfl⟩ := p
  cases b
  · exact mul_neg_of_pos_of_neg ha s
  · exact mul_pos ha s

theorem Parallel.zeros {g h : Dual E} (p : Parallel g h) {x : E} :
    g x = 0 ↔ h x = 0 := by
  obtain ⟨a,ha,rfl⟩ := p
  simp [ha.ne']

namespace Device
variable (d : Device (A × ℝ) E)

def NormedImage (h : Dual A) (u : Dual E) : Prop :=
  Parallel u (d.f (up h)) ∧ Parallel (u+d.f (axis A)) (d.f (up h + axis A))

noncomputable def image (h : Dual A) : Dual E :=
  if h = 0 then 0 else if e : ∃ u, d.NormedImage h u then e.choose else d.f (up h)

@[simp] theorem image_zero : d.image 0 = 0 := by simp [image]

theorem image_pos {h : Dual A} (n : h ≠ 0) : Parallel (d.image h) (d.f (up h)) := by
  rw [image,if_neg n]
  split
  · next p => exact p.choose_spec.1
  exact Parallel.self _

variable [FiniteDimensional ℝ E]

theorem image_plus {h : Dual A} (n : h ≠ 0)
    {S : Finset (Dual (A × ℝ))} (pr : d.Profiles S)
    (got : ∀ i, row (up h) (axis A) i ∈ S) :
    Parallel (d.image h + d.f (axis A)) (d.f (up h + axis A)) := by
  obtain ⟨a,b,ha,hb,e⟩ := d.combine pr got (pair_axis n)
  have g : ∃ u, d.NormedImage h u := by
    refine ⟨(a/b) • d.f (up h),⟨_,div_pos ha hb,rfl⟩,?_⟩
    apply Parallel.symm
    exact ⟨b,hb,by rw [e,smul_add,smul_smul,mul_div_cancel₀ _ hb.ne']⟩
  rw [image,if_neg n,dif_pos g]
  exact g.choose_spec.2

theorem add_shape {h k : Dual (A × ℝ)} {a b c : Dual E} (hk : Pair h k)
    {S : Finset (Dual (A × ℝ))} (pr : d.Profiles S) (got : ∀ i, row h k i ∈ S)
    (pa : Parallel a (d.f h)) (pb : Parallel b (d.f k)) (pc : Parallel c (d.f (h+k))) :
    ∃ x y : ℝ, c = x • a + y • b := by
  obtain ⟨u,v,_,_,e⟩ := d.combine pr got hk
  obtain ⟨i,hi,rfl⟩ := pa
  obtain ⟨j,hj,rfl⟩ := pb
  obtain ⟨l,_,rfl⟩ := pc
  exact ⟨l*u/i,l*v/j,by rw [e,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    div_mul_cancel₀ _ hi.ne',div_mul_cancel₀ _ hj.ne']⟩

end Device
end GridCode.Pen
