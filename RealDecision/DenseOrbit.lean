import TransferCE

/-! # Anchored lifts in slices of a dense coordinate set
This refines the focus argument in Hierarchy. The computability
closure hypotheses in Atlas remain explicit. -/
namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def DenseOn (Q : Set E) (f : E → ℝ) :=
  ∀ O : Set E, IsOpen O → (∃ x ∈ O, f x = 0) → ∃ x ∈ O, x ∈ Q ∧ f x = 0

/-- The witness is specified by an affine flat through three points
of Q and two homogeneous equations involving only the projection. -/
def Intersection (Q : Set E) (d : Instrument E) (r s : Coord) (x : E) :=
  ∃ z : V → E, (∀ v, z v ∈ Q) ∧ x-z 2 ∈ flat (z 0) (z 1) (z 2) ∧
    ∀ y ∈ flat (z 0) (z 1) (z 2), r (project d y) = 0 → s (project d y) = 0 → y = 0

theorem focus_dense {Q : Set E} {S : TestSet} {t s r q : Coord} {d : Instrument E} (dense : DenseOn Q (fun y => q (project d y)))
    (tests : Focused S t s r q)
    (onto : ∀ a b c : ℝ, ∃ p, t p = 1 ∧ r p = a ∧ s p = b ∧ q p = c)
    (centre : ∃ w, t w = 1 ∧ r w = 0 ∧ s w = 0 ∧ q w = 0 ∧ light w = 1)
    (pr : d.Profiles S) (br : d.Bright S) :
    ∃ x, 0 < t (project d x) ∧ r (project d x) = 0 ∧ s (project d x) = 0 ∧
      q (project d x) = 0 ∧
      Intersection Q d r s x ∧
      x ∈ Capture d S (fun p => 0 < t p ∧ r p = 0 ∧ s p = 0 ∧ q p = 0) ∧
      Near d S (fun p => r p = 0 ∧ q p = 0 ∧ 0 < s p) x := by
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
    obtain ⟨w,wt,wr,ws,wq,wl⟩ := centre
    let u := p + (|light p|+1) • w
    obtain ⟨x,dx,m⟩ := br u (by
      simp only [u,map_add,map_smul,smul_eq_mul,wl,mul_one]
      linarith [neg_le_abs (light p)])
    refine ⟨x,⟨dx,m _ ct.1 true ?_⟩,d.sign (m _ cq.1 _ ?_),?_⟩
    · change 0 < t u
      simp only [u,map_add,map_smul,smul_eq_mul,wt,tp]
      positivity
    · change Sign b (q u)
      cases b <;> simp [u,Sign,qp,wq]
    · have a : test r ((u,0),0) = cx v := by simp [u,wr,rp]
      have z : test s ((u,0),0) = cy v := by simp [u,ws,sp]
      exact fun j => m _ (hs j) _ (samples a z j)
  have obtainW (v : V) : ∃ x ∈ B, ∀ j, x ∈ d.U (rows j) (corner v j) := by
    obtain ⟨x,tx,qx,hx⟩ := both v false
    obtain ⟨y,ty,qy,hy⟩ := both v true
    obtain ⟨p,g,z⟩ := step_cross _ qx qy
    exact ⟨p,⟨cvT.segment_subset tx ty g,z⟩,fun j =>
      (d.sides _ _).segment_subset (hx j) (hy j) g⟩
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
  have zeroQ (x : E) : q (project d x) = 0 ↔ d.f (test q) x = 0 := by
    rw [← cq.2 E d pr,(d.parallel_read qn).zeros]
  have obtainD (v : V) : ∃ x ∈ B, x ∈ Q ∧ ∀ j, x ∈ d.U (rows j) (corner v j) := by
    let O := T ∩ ⋂ j, d.U (rows j) (corner v j)
    have op : IsOpen O :=
      (d.dom.inter (d.opens _ _)).inter (isOpen_iInter_of_finite fun j => d.opens _ _)
    obtain ⟨x,⟨tx,z⟩,w⟩ := obtainW v
    obtain ⟨y,⟨ty,g⟩,m,fy⟩ := dense O op ⟨x,⟨tx,mem_iInter.mpr w⟩,(zeroQ x).mpr z⟩
    exact ⟨y,⟨ty,(zeroQ y).mp fy⟩,m,mem_iInter.mp g⟩
  choose pt pm good pc using obtainD
  obtain ⟨x,hx,zero,cl⟩ := slice.triangle (q := pt) (fun v => ⟨pm v,pc v⟩)
  have bx := hx.1
  obtain ⟨p,m⟩ := pr.back x (sub bx)
  refine ⟨x,ct.positive pr m ((m _ ct.1 true).mp bx.1.2),?_,?_,?_,?_,?_,?_⟩
  · rw [← cr.2 E d pr,(d.parallel_read rn).zeros]
    simpa [rows] using zero 0
  · rw [← cs.2 E d pr,(d.parallel_read sn).zeros]
    simpa [rows] using zero 2
  · rw [← cq.2 E d pr,(d.parallel_read qn).zeros]
    exact bx.2
  · refine ⟨pt,good,hx.2,?_⟩
    intro y hy ry sy
    have patch := slice.patch (q := pt) (fun v => ⟨pm v,pc v⟩)
    apply patch.ker (by decide : (0 : I) ≠ 2) hy
    · rw [← cr.2 E d pr,(d.parallel_read rn).zeros] at ry
      simpa [rows] using ry
    · rw [← cs.2 E d pr,(d.parallel_read sn).zeros] at sy
      simpa [rows] using sy
  · refine ⟨sub bx,?_⟩
    intro v mv
    exact ⟨(mv _ ct.1 true).mp bx.1.2,Device.Matches.zero d mv cr.1 (by simpa [rows] using zero 0),
      Device.Matches.zero d mv cs.1 (by simpa [rows] using zero 2),Device.Matches.zero d mv cq.1 bx.2⟩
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

def ClosedPair (Q : Set E) (d : Instrument E) (r s : Coord) :=
  ∀ x, Intersection Q d r s x → r (project d x) = 0 → s (project d x) = 0 → x ∈ Q

namespace Shift

theorem lift_dense {Q : Set E} {i : Shift} {m n : ℕ} {S : TestSet} (g : Focused S i.tt i.ww (i.rr m) (i.qq n))
    {d : Instrument E} (dense : DenseOn Q (fun y => i.qq n (project d y)))
    (closed : ClosedPair Q d (i.rr m) i.ww) (pr : d.Profiles S) (br : d.Bright S) :
    ∃ x, (∃ a : ℝ, 0 < a ∧ a • x ∈ Q) ∧ project d x = i.point ∧ Anchored d S i x ∧ Near d S (i.Beam m n) x := by
  have center : ∃ w, i.tt w = 1 ∧ i.rr m w = 0 ∧ i.ww w = 0 ∧ i.qq n w = 0 ∧ light w = 1 := by
    refine ⟨i.point,?_⟩
    cases i <;> norm_num [tt,rr,qq,ww,yy,xx,point,light]
  obtain ⟨x,hx,hr,hs,hq,pair,active,cap⟩ := focus_dense dense g (i.onto m n) center pr br
  refine ⟨(i.tt (project d x))⁻¹ • x,?_,?_,?_,?_⟩
  · exact ⟨_,hx,by rw [smul_inv_smul₀ hx.ne']; exact closed x pair hr hs⟩
  · rw [show project d ((i.tt (project d x))⁻¹ • x) =
        (i.tt (project d x))⁻¹ • project d x by simp [project]]
    exact (congrArg (fun u : Space => (i.tt (project d x))⁻¹ • u)
      (focused_point hr hs hq)).trans (inv_smul_smul₀ hx.ne' _)
  · refine ⟨x,_,inv_pos.mpr hx,rfl,active.1,?_⟩
    intro v mv
    obtain ⟨ht,rr,ww,qq⟩ := active.2 v mv
    exact ⟨_,ht,focused_point rr ww qq⟩
  intro A ca inc
  apply cap.scale (inv_pos.mpr hx) A ca
  intro y hy
  apply inc
  refine ⟨hy.1,?_⟩
  intro p match'
  obtain ⟨r,s,w⟩ := hy.2 p match'
  simp only [rr,qq,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_eq_zero] at r s
  exact ⟨w,r,s⟩


end Shift

theorem dense_lifts {Q : Set E} {m n : ℕ} {S : TestSet} {d : Instrument E}
    (f : ∀ i : Shift, Focused S i.tt i.ww (i.rr m) (i.qq n))
    (dense : ∀ i : Shift, DenseOn Q (fun y => i.qq n (project d y)))
    (closed : ∀ i : Shift, ClosedPair Q d (i.rr m) i.ww)
    (pr : d.Profiles S) (br : d.Bright S) :
    ∃ l : Lifts d S m n, (∀ i, Anchored d S i (l.site i)) ∧
      ∀ i, ∃ a : ℝ, 0 < a ∧ a • l.site i ∈ Q := by
  choose p z k c r using fun i => Shift.lift_dense (f i) (dense i) (closed i) pr br
  exact ⟨⟨p,k,r⟩,c,z⟩
#print axioms focus_dense
#print axioms dense_lifts
end GridCode.Pen

open GridCode GridCode.Pen GridCode.Board OrbitRead EffectiveBoard QuantCover.Lattice
namespace DenseOrbit
variable {d e : ℕ} {S : TestSet} (u : Kit) {s : Size u.k}

abbrev Vect (d : ℕ) := QuantCover.Lattice.Space d × ℝ
variable (b : Drawing (tailSpec s S u.law 0 u.bad) e (QuantCover.Lattice.Space d))

/-- The coordinate set may incorporate an unknown common scaling factor.
Only ratios of the output coordinates are ever used. -/
structure Atlas (Q : Set (Vect d)) : Prop where
  dense : ∀ i : Shift, DenseOn Q (fun y => i.qq s.n (project b.plain.dev y))
  closed : ∀ i : Shift, ClosedPair Q b.plain.dev (i.rr s.m) i.ww
  unit : ∀ i : Shift, ∀ x ∈ Q, 0 < i.tt (project b.plain.dev x) →
    (i.tt (project b.plain.dev x))⁻¹ • x ∈ Q
  seed : ∀ O : Set (Vect d), IsOpen O → ∀ x ∈ O, project b.plain.dev x = (1,1,1,0) →
    ∃ y ∈ O, y ∈ Q ∧ project b.plain.dev y = (1,1,1,0)
  evaluate : ∀ p ∈ Q, ∀ a ∈ Q, ∀ x ∈ Q, ∀ y ∈ Q, ∀ t : ℕ,
    let v := fun j => let m := (Kit.index e j t : ℝ)
                      p + (m-1) • (a+x) + (m^2-1) • (a+y)
    (∀ j, 0 < (v j).2) → computablePoints (fun j => Drawing.down (v j))

theorem accessible (R : Ready s S)
    (focus : ∀ i : Shift, Focused S i.tt i.ww (i.rr s.m) (i.qq s.n))
    {Q : Set (Vect d)} (a : Atlas u b Q) :
    ∃ w : World s S u.law b.plain.dev b.plain.pane, w.l.frame.vy ∈ b.zone ∧
      ∀ t, computablePoints (fun j => Drawing.down (w.a.X (Kit.index e j t))) := by
  obtain ⟨l,anch,v⟩ := dense_lifts focus a.dense a.closed b.plain.profiles b.plain.bright
  have mem (i : Shift) : l.site i ∈ Q := by
    obtain ⟨z,hz,p⟩ := v i
    have val : i.tt (project b.plain.dev (z • l.site i)) = z := by
      rw [show project b.plain.dev (z • l.site i) = z • project b.plain.dev (l.site i)
        by simp [project],l.exact_site,map_smul,smul_eq_mul]
      cases i <;> simp [Shift.tt,Shift.point]
    have h := a.unit i _ p (val.symm ▸ hz)
    rwa [val,inv_smul_smul₀ hz.ne'] at h
  have op := b.plain.present.cone carrier .base
  obtain ⟨x⟩ := Pen.seed b.plain.profiles R.xw R.yw R.z l op (b.plain.signs R)
  obtain ⟨y,hy,qy,z⟩ := a.seed _ op.op x.p x.start
    (show project b.plain.dev x.p = (1,1,1,0) from
      Prod.ext x.x (Prod.ext x.y (Prod.ext x.w x.z)))
  let start : GridCode.Seed l.frame (b.plain.pane carrier .base) :=
    ⟨y,hy,congrArg X z,congrArg Y z,congrArg W z,congrArg Z z⟩
  let w : World s S u.law b.plain.dev b.plain.pane := ⟨R,b.plain.present,l,start⟩
  have center : w.l.frame.vy ∈ b.zone := b.openZone.add
    (b.center_in (anch .base) (Or.inl rfl)) (b.center_in (anch .sy) (Or.inr rfl))
  refine ⟨w,center,fun t => a.evaluate y qy _ (mem .base) _ (mem .sx) _ (mem .sy) t ?_⟩
  intro j
  have reach : Reach u.k (Kit.index e j t) := by
    rw [← u.coordinate]
    exact Tape.addr_reach _ _
  exact (b.plain.present.inside _ _ (w.inside reach)).1

#print axioms accessible

open TransferCE

theorem conditional [Fintype u.T] (R : Ready s S)
    (focus : ∀ i : Shift, Focused S i.tt i.ww (i.rr s.m) (i.qq s.n))
    {D : Slice.Dirs} {r : ℝ} (chart : Chart u.law s S 0 u.bad D r)
    (lists : listable u s S D r) (ce : enumerable u s S D r)
    (points : ∀ d e, ∀ v : Drawing (TransferCE.spec u s S) e (RSpace d),
      baseCE v → ∃ Q, Atlas u v Q) :
    (∀ d ≥ 3, Many (CEBalls.effective d)) ∧ Many (fun z => ∃ d, CEBalls.effective d z) := by
  apply classification u s S chart lists ce
  intro d e v cv
  obtain ⟨Q,hQ⟩ := points d e v cv
  exact accessible u v R focus hQ

#print axioms conditional
end DenseOrbit

