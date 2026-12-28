import PenCoordinates

/-! # Recovering many closure conditions from a single calibrated ray. -/
namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Capture (d : Instrument E) (S : TestSet) (P : Space → Prop) : Set E :=
  {x | x ∈ d.D ∧ ∀ v, d.Matches S x v → P v.1.1}

def Near (d : Instrument E) (S : TestSet) (P : Space → Prop) (x : E) : Prop :=
  ∀ A : Set E, OpenCone A → Capture d S P ⊆ A → x ∈ closure A

theorem Near.scale {d : Instrument E} {S : TestSet} {P : Space → Prop} {x : E}
    (h : Near d S P x) {t : ℝ} (ht : 0 < t) : Near d S P (t • x) := by
  intro A op incl
  have m : MapsTo (fun p => t • p) A A := fun _ p => op.mul p ht
  exact m.closure (by fun_prop) (h A op incl)

theorem step_cross (f : E →ₗ[ℝ] ℝ) {x y : E} (l : Sign false (f x))
    (r : Sign true (f y)) : ∃ p ∈ segment ℝ x y, f p = 0 :=
  crossing f (oppose (by decide : false ≠ true) l r)

theorem stay_zero (f : E →ₗ[ℝ] ℝ) : Convex ℝ {p | f p = 0} :=
  fun _ hx _ hy _ _ ha hb e => on_segment hx hy ⟨_,_,ha,hb,e,rfl⟩

def Focused (S : TestSet) (t s r q : Coord) : Prop :=
  Cal S t ∧ Cal S s ∧ Cal S r ∧ Cal S q ∧
    ∀ i, row (test r) (test s) i ∈ S

theorem focus_tests {s t r q : Coord} (et : Exact t)
    (es : Exact s) (er : Exact r) (eq : Exact q) :
    ∀ᶠ S in atTop, Focused S t s r q := by
  unfold Exact at *
  filter_upwards [et,es,er,eq,listedFamily (row (test r) (test s))] with S at' as' ar aq hs
  exact ⟨at',as',ar,aq,hs⟩

variable [FiniteDimensional ℝ E]

theorem focus {S : TestSet} {t s r q : Coord} (tests : Focused S t s r q)
    (onto : ∀ a b c : ℝ, ∃ p, t p = 1 ∧ r p = a ∧ s p = b ∧ q p = c)
    {d : Instrument E} (pr : d.Profiles S) :
    ∃ x, 0 < t (project d x) ∧ r (project d x) = 0 ∧ s (project d x) = 0 ∧
      q (project d x) = 0 ∧ Near d S (fun p => r p = 0 ∧ q p = 0 ∧ 0 < s p) x := by
  obtain ⟨ct,cs,cr,cq,hs⟩ := tests
  let rows := row (test r) (test s)
  have pen := d.pencil pr hs
  let T := d.D ∩ d.U (test t) true
  let B := T ∩ {x | d.f (test q) x = 0}
  have sub : B ⊆ d.D := fun _ h => h.1.1
  have cvT : Convex ℝ T := d.cd.inter (d.sides _ _)
  have slice : Signs B (d.U ∘ rows) (d.f ∘ rows) :=
    ⟨cvT.inter (stay_zero _),pen.opens,pen.sides,pen.strict,fun x hx => pen.law x (sub hx)⟩
  have both (v : V) (b : Bool) : ∃ x ∈ T, Sign b (d.f (test q) x) ∧
      ∀ j, x ∈ d.U (rows j) (corner v j) := by
    obtain ⟨p,tp,rp,sp,qp⟩ := onto (cx v) (cy v) (if b then 1 else -1)
    obtain ⟨x,dx,m⟩ := pr.forth ((p,0),0)
    refine ⟨x,⟨dx,(m _ ct.1 _).mpr (show Sign true (t p) from by simp [Sign,tp])⟩,
      d.sign ((m _ cq.1 _).mpr ?_),?_⟩
    · cases b <;> simp [Sign,qp]
    · have a : test r ((p,0),0) = cx v := rp
      have z : test s ((p,0),0) = cy v := sp
      exact fun j => (m _ (hs j) _).mpr (samples a z j)
  have obtainW (v : V) : ∃ x ∈ B, ∀ j, x ∈ d.U (rows j) (corner v j) := by
    obtain ⟨x,tx,qx,hx⟩ := both v false
    obtain ⟨y,ty,qy,hy⟩ := both v true
    obtain ⟨p,g,z⟩ := step_cross _ qx qy
    exact ⟨p,⟨cvT.segment_subset tx ty g,z⟩,fun j =>
      (d.sides _ _).segment_subset (hx j) (hy j) g⟩
  choose pt pm pc using obtainW
  obtain ⟨x,hx,zero,cl⟩ := slice.triangle (q := pt) (fun v => ⟨pm v,pc v⟩)
  have bx := hx.1
  have rn : r ≠ 0 := by
    obtain ⟨u,_,iu,_⟩ := onto 1 1 1
    intro e
    simp [e] at iu
  have sn : s ≠ 0 := by
    obtain ⟨u,_,_,iu,_⟩ := onto 1 1 1
    intro e
    simp [e] at iu
  have qn : q ≠ 0 := by
    obtain ⟨u,_,_,_,iu⟩ := onto 1 1 1
    intro e
    simp [e] at iu
  obtain ⟨p,m⟩ := pr.back x (sub bx)
  refine ⟨x,ct.positive pr m ((m _ ct.1 true).mp bx.1.2),?_,?_,?_,?_⟩
  · rw [← cr.2 E d pr,(d.parallel_read rn).zeros]
    simpa [rows] using zero 0
  · rw [← cs.2 E d pr,(d.parallel_read sn).zeros]
    simpa [rows] using zero 2
  · rw [← cq.2 E d pr,(d.parallel_read qn).zeros]
    exact bx.2
  intro A _ inc
  apply closure_mono _ (cl 0 true)
  intro y ry
  have by' := ry.1.1
  apply inc
  refine ⟨sub by',?_⟩
  intro v mv
  have zr : d.f (test r) y = 0 := by simpa [rows] using ry.2.1
  have sy : y ∈ d.U (test s) true := by
    simpa [rows,mark] using ry.2.2 2 (by decide)
  exact ⟨Device.Matches.zero d mv cr.1 zr, Device.Matches.zero d mv cq.1 by'.2,
    (mv _ cs.1 true).mp sy⟩

#print axioms focus

end GridCode.Pen
