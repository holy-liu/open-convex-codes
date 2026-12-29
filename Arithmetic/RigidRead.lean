import Three

/-! # Identification of normalized separators by repeated addition -/
open Filter GridCode GridCode.Pen Set
open scoped Classical
noncomputable section
namespace RigidRead
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def Strict (d : Device A E) (h : Dual A) (g : Dual E) :=
  ∀ b, ∀ x ∈ d.U h b, Sign b (g x)

def swap (d : Device A E) {h : Dual A} {g : Dual E} (m : Strict d h g) : Device A E where
  D := d.D
  dom := d.dom
  cd := d.cd
  U := d.U
  opens := d.opens
  sides := d.sides
  f := fun k => if k = h then g else d.f k
  sign := by
    intro j b x hx
    split
    · next e => subst j; exact m _ _ hx
    exact d.sign hx

theorem image_eq {d d' : Device (A × ℝ) E} {h : Dual A}
    (u : d.f (up h) = d'.f (up h)) (v : d.f (axis A) = d'.f (axis A))
    (w : d.f (up h + axis A) = d'.f (up h + axis A)) : d.image h = d'.image h := by
  have eq : d.NormedImage h = d'.NormedImage h := by
    funext t
    unfold Device.NormedImage
    rw [u,v,w]
  unfold Device.image
  rw [eq,u]

theorem change {d : Instrument E} {h : Coord} {g : Dual E} (m : Strict d (test h) g)
    {k : Coord} (ne : k ≠ h) : (swap d m).read k = d.read k := by
  have one : up (up k) ≠ test h := by
    intro t
    apply ne
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun t ((x,0),0)
  have two : axis (Space × ℝ) ≠ test h := by
    intro e
    have t := DFunLike.congr_fun e ((0,0),1)
    simp at t
  have three : up (up k) + axis (Space × ℝ) ≠ test h := by
    intro e
    have t := DFunLike.congr_fun e ((0,0),1)
    simp at t
  apply image_eq
  · exact if_neg one
  · exact if_neg two
  · exact if_neg three

variable [FiniteDimensional ℝ E]

/-- The test for h+h pins down the normalized reading of h even
when its own separating hyperplane is replaced independently. -/
theorem double {S : TestSet} {d : Instrument E} (pr : d.Profiles S)
    {h : Coord} (nh : h ≠ 0) (ad : Addition S (up h) (up h))
    {g : Dual E} (m : Strict d (test h) g) : Parallel (d.read h) g := by
  let v := swap d m
  have pv : v.Profiles S := ⟨pr.back,pr.forth⟩
  have a : d.read (h+h) = d.read h + d.read h := ad E d pr
  have b : v.read (h+h) = v.read h + v.read h := ad E v pv
  have ne : h+h ≠ h := by simpa using nh
  have t := change m ne
  have e : d.read h = v.read h := by
    change v.read (h+h) = d.read (h+h) at t
    rw [a,b] at t
    ext x
    have w := DFunLike.congr_fun t x
    simp only [LinearMap.add_apply] at w
    linarith
  rw [e]
  have z := v.parallel_read nh
  rw [show v.f (test h) = g from if_pos rfl] at z
  exact z

def Weak (d : Device A E) (h : Dual A) (g : Dual E) :=
  ∀ b, ∀ x ∈ d.U h b, if b then 0 ≤ g x else g x ≤ 0

/-- Normalization at one positive witness turns the closed inequalities
into a linear system with precisely one solution. -/
theorem pin {S : TestSet} {d : Instrument E} (pr : d.Profiles S)
    {h : Coord} (nh : h ≠ 0) (ad : Addition S (up h) (up h))
    {p : E}
    {g : Dual E} (m : Weak d (test h) g) (one : g p = 1) :
    d.read h = d.read h p • g := by
  have strict : Strict d (test h) (d.read h + g) := by
    intro b x hx
    have a := d.sign_read nh hx
    have z := m b x hx
    cases b <;> simp only [Sign,LinearMap.add_apply,Bool.false_eq_true,if_false,if_true] at a z ⊢ <;> linarith
  obtain ⟨c,_,e⟩ := double pr nh ad strict
  have eq (x) : d.read h x = c * (d.read h x + g x) := DFunLike.congr_fun e x
  apply LinearMap.ext
  intro x
  have v := eq p
  rw [one] at v
  simp only [LinearMap.smul_apply,smul_eq_mul]
  linear_combination (d.read h p + 1) * eq x - (d.read h x + g x) * v

theorem unique {S : TestSet} {d : Instrument E} (pr : d.Profiles S)
    {h : Coord} (nh : h ≠ 0) (ad : Addition S (up h) (up h))
    {p : E} (hp : p ∈ d.U (test h) true) :
    ∃! g : Dual E, Weak d (test h) g ∧ g p = 1 := by
  have pos : 0 < d.read h p := d.sign_read nh hp
  refine ⟨(d.read h p)⁻¹ • d.read h,⟨?_,inv_mul_cancel₀ pos.ne'⟩,?_⟩
  · intro b x hx
    have t := d.sign_read nh hx
    cases b
    · exact (mul_neg_of_pos_of_neg (inv_pos.mpr pos) t).le
    exact (mul_pos (inv_pos.mpr pos) t).le
  rintro g ⟨m,one⟩
  exact (congrArg (fun u : Dual E => (d.read h p)⁻¹ • u)
    (pin pr nh ad m one) |>.trans (inv_smul_smul₀ pos.ne' g)).symm

def pass (b : Bool) (t : ℝ) : Prop := if b then 0 ≤ t else t ≤ 0

omit [FiniteDimensional ℝ E] in
theorem closed {K : Type} [TopologicalSpace K] {f : K → ℝ}
    (hf : Continuous f) (b : Bool) : IsClosed {x | pass b (f x)} := by
  cases b
  · exact isClosed_le hf continuous_const
  exact isClosed_le continuous_const hf

def Sample (d : Instrument E) (h : Coord) (Q : Set E) :=
  {v : Bool × E // v.2 ∈ d.U (test h) v.1 ∩ Q}

/-- Every compact search region is forced into any prescribed open
neighborhood by finitely many observations from a dense sample set. -/
theorem finite_pin {S : TestSet} {d : Instrument E} (pr : d.Profiles S)
    {h : Coord} (nh : h ≠ 0) (ad : Addition S (up h) (up h))
    {p : E} {Q : Set E} (dense : Dense Q)
    {K : Type} [TopologicalSpace K] {L : Set K} (compact : IsCompact L)
    (a : K → Dual E) (cont : ∀ x, Continuous (fun c => a c x))
    (norm : ∀ c ∈ L, a c p = 1) {V : Set K} (op : IsOpen V)
    (inc : ∀ c ∈ L, d.read h = d.read h p • a c → c ∈ V) :
    ∃ F : Finset (Sample d h Q), ∀ c ∈ L,
      (∀ z ∈ F, pass z.val.1 (a c z.val.2)) → c ∈ V := by
  let U := fun z : Sample d h Q => {c | pass z.val.1 (a c z.val.2)}ᶜ
  have openU (z : Sample d h Q) : IsOpen (U z) :=
    (closed (cont _) _).isOpen_compl
  have cover : L \ V ⊆ ⋃ z, U z := by
    rintro c ⟨l,bad⟩
    by_contra hc
    apply bad
    apply inc c l
    apply pin pr nh ad _ (norm c l)
    intro b x hx
    have cl : x ∈ closure (d.U (test h) b ∩ Q) := by
      rw [mem_closure_iff]
      intro O oo ox
      obtain ⟨y,⟨yo,yu⟩,yq⟩ := dense.inter_open_nonempty _ (oo.inter (d.opens _ _)) ⟨x,ox,hx⟩
      exact ⟨y,yo,yu,yq⟩
    have sub : d.U (test h) b ∩ Q ⊆ {y | pass b (a c y)} := by
      intro y hy
      by_contra no
      exact hc (mem_iUnion.mpr ⟨⟨(b,y),hy⟩,no⟩)
    exact closure_minimal sub (closed ((a c).continuous_of_finiteDimensional) b) cl
  obtain ⟨F,m⟩ := (compact.diff op).elim_finite_subcover U openU cover
  refine ⟨F,fun c l yes => ?_⟩
  by_contra n
  obtain ⟨z,mz⟩ := mem_iUnion.mp (m ⟨l,n⟩)
  obtain ⟨hz,no⟩ := mem_iUnion.mp mz
  exact no (yes z hz)

#print axioms double
#print axioms unique
#print axioms finite_pin
end RigidRead
end

