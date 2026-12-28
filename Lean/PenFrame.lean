import PenLift
import GridTrace

namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : TestSet} {m n : ℕ} {d : Instrument E}

structure Lifts (d : Instrument E) (S : TestSet) (m n : ℕ) where
  site : Shift → E
  exact_site : ∀ i, project d (site i) = i.point
  near : ∀ i, Near d S (i.Beam m n) (site i)

theorem common (m n : ℕ) : ∀ᶠ S : TestSet in atTop,
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (d : Instrument E), d.Profiles S → Nonempty (Lifts d S m n) := by
  filter_upwards [eventually_all.mpr (fun i => Shift.focusList i m n)] with S h
  intro E _ _ _ d pr
  choose p k c using fun i => Shift.lift (h i) pr
  exact ⟨⟨p,k,c⟩⟩

noncomputable def Lifts.frame (p : Lifts d S m n) : Frame E where
  x := d.read X
  y := d.read Y
  w := d.read W
  z := d.read Z
  a := p.site .base
  bx := p.site .sx
  byy := p.site .sy
  bw := p.site .sw
  za := congrArg Z (p.exact_site .base)
  xa := congrArg X (p.exact_site .base)
  ya := congrArg Y (p.exact_site .base)
  wa := congrArg W (p.exact_site .base)
  zbx := congrArg Z (p.exact_site .sx)
  xbx := congrArg X (p.exact_site .sx)
  ybx := congrArg Y (p.exact_site .sx)
  wbx := congrArg W (p.exact_site .sx)
  zby := congrArg Z (p.exact_site .sy)
  xby := congrArg X (p.exact_site .sy)
  yby := congrArg Y (p.exact_site .sy)
  wby := congrArg W (p.exact_site .sy)
  zbw := congrArg Z (p.exact_site .sw)
  xbw := congrArg X (p.exact_site .sw)
  ybw := congrArg Y (p.exact_site .sw)
  wbw := congrArg W (p.exact_site .sw)

/-- A prescribed seed is obtained by successively crossing three separators,
    retaining every common active label along each joining segment. -/
theorem trim {A : Set E} {h : Dual Large} (cv : Convex ℝ A)
    (pos : ∀ b, ∃ x ∈ A, x ∈ d.U h b) : ∃ x ∈ A, d.f h x = 0 := by
  obtain ⟨x,hx,fx⟩ := pos false
  obtain ⟨y,hy,fy⟩ := pos true
  obtain ⟨p,k,e⟩ := step_cross (d.f h) (d.sign fx) (d.sign fy)
  exact ⟨p,cv.segment_subset hx hy k,e⟩

theorem three {A : Set E} {r s u : Dual Large} (cv : Convex ℝ A)
    (pos : ∀ a b c, ∃ x ∈ A, x ∈ d.U r a ∧ x ∈ d.U s b ∧ x ∈ d.U u c) :
    ∃ x ∈ A, d.f r x = 0 ∧ d.f s x = 0 ∧ d.f u x = 0 := by
  have first (a b : Bool) : ∃ x ∈ A ∩ d.U r a ∩ d.U s b, d.f u x = 0 := by
    apply trim ((cv.inter (d.sides _ _)).inter (d.sides _ _))
    intro c
    obtain ⟨x,h,ha,hb,hc⟩ := pos a b c
    exact ⟨x,⟨⟨h,ha⟩,hb⟩,hc⟩
  have second (a : Bool) : ∃ x ∈ A ∩ d.U r a ∩ {x | d.f u x = 0}, d.f s x = 0 := by
    apply trim ((cv.inter (d.sides _ _)).inter (stay_zero _))
    intro b
    obtain ⟨x,⟨h,hb⟩,z⟩ := first a b
    exact ⟨x,⟨h,z⟩,hb⟩
  have last : ∃ x ∈ A ∩ {x | d.f u x = 0} ∩ {x | d.f s x = 0}, d.f r x = 0 := by
    apply trim ((cv.inter (stay_zero _)).inter (stay_zero _))
    intro a
    obtain ⟨x,⟨⟨h,ha⟩,z⟩,e⟩ := second a
    exact ⟨x,⟨⟨h,z⟩,e⟩,ha⟩
  obtain ⟨x,⟨⟨h,z⟩,s⟩,r⟩ := last
  exact ⟨x,h,r,s,z⟩

def SeedSigns (d : Instrument E) (G : Set E) : Prop :=
  ∀ a b c, ∃ x ∈ G ∩ d.U (test W) true,
    x ∈ d.U (test (X-W)) a ∧ x ∈ d.U (test (Y-W)) b ∧ x ∈ d.U (test Z) c

theorem open_convex {A : Set E} (h : OpenCone A) : Convex ℝ A := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with az|ap
  · subst a; simp at hab; simpa [hab] using hy
  rcases hb.eq_or_lt with bz|bp
  · subst b; simp at hab; simpa [hab] using hx
  exact h.add (h.mul hx ap) (h.mul hy bp)

variable [FiniteDimensional ℝ E]

theorem seed (pr : d.Profiles S) (sx : Cal S (X-W)) (sy : Cal S (Y-W))
    (sz : Cal S Z) (p : Lifts d S m n) {G : Set E} (cone : OpenCone G)
    (pos : SeedSigns d G) : Nonempty (GridCode.Seed p.frame G) := by
  obtain ⟨x,⟨g,w⟩,a,b,c⟩ := three ((open_convex cone).inter (d.sides _ _)) pos
  have wn : W ≠ 0 := by
    intro e
    have := DFunLike.congr_fun e (0,0,1,0)
    simp at this
  have wp : 0 < d.read W x := d.sign_read wn w
  have lin {h : Coord} (c : Cal S h) (z : d.f (test h) x = 0) : h (project d x) = 0 := by
    by_cases hn : h = 0
    · simp [hn]
    rw [← c.2 E d pr x]
    exact (d.parallel_read hn).zeros.mpr z
  have ex : d.read X x = d.read W x := sub_eq_zero.mp (lin sx a)
  have ey : d.read Y x = d.read W x := sub_eq_zero.mp (lin sy b)
  have ez : d.read Z x = 0 := lin sz c
  exact ⟨⟨(d.read W x)⁻¹ • x,cone.mul g (inv_pos.mpr wp),
    by simp [Lifts.frame,ex,wp.ne'],by simp [Lifts.frame,ey,wp.ne'],
    by simp [Lifts.frame,wp.ne'],by simp [Lifts.frame,ez]⟩⟩

#print axioms common
#print axioms seed
end GridCode.Pen
