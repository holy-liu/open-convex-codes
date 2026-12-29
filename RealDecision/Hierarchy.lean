import Three

/-! ## Anchor -/
section
/-! # Recovering exact active rays at the two centres of the limiting direction -/
namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem focus_at {S : TestSet} {t s r q : Coord} (tests : Focused S t s r q)
    (onto : ∀ a b c : ℝ, ∃ p, t p = 1 ∧ r p = a ∧ s p = b ∧ q p = c)
    (centre : ∃ w, t w = 1 ∧ r w = 0 ∧ s w = 0 ∧ q w = 0 ∧ light w = 1)
    {d : Instrument E} (pr : d.Profiles S) (br : d.Bright S) :
    ∃ x, 0 < t (project d x) ∧ r (project d x) = 0 ∧ s (project d x) = 0 ∧
      q (project d x) = 0 ∧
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
  refine ⟨x,ct.positive pr m ((m _ ct.1 true).mp bx.1.2),?_,?_,?_,?_,?_⟩
  · rw [← cr.2 E d pr,(d.parallel_read rn).zeros]
    simpa [rows] using zero 0
  · rw [← cs.2 E d pr,(d.parallel_read sn).zeros]
    simpa [rows] using zero 2
  · rw [← cq.2 E d pr,(d.parallel_read qn).zeros]
    exact bx.2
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

omit [FiniteDimensional ℝ E] in
def Anchored (d : Instrument E) (S : TestSet) (i : Shift) (x : E) : Prop :=
  ∃ y, ∃ t : ℝ, 0 < t ∧ x = t • y ∧ y ∈ d.D ∧
    ∀ v, d.Matches S y v → ∃ a : ℝ, 0 < a ∧ v.1.1 = a • i.point

namespace Shift
theorem lift_at {i : Shift} {m n : ℕ} {S : TestSet} (g : Focused S i.tt i.ww (i.rr m) (i.qq n))
    {d : Instrument E} (pr : d.Profiles S) (br : d.Bright S) :
    ∃ x, project d x = i.point ∧ Anchored d S i x ∧ Near d S (i.Beam m n) x := by
  have center : ∃ w, i.tt w = 1 ∧ i.rr m w = 0 ∧ i.ww w = 0 ∧ i.qq n w = 0 ∧ light w = 1 := by
    refine ⟨i.point,?_⟩
    cases i <;> norm_num [tt,rr,qq,ww,yy,xx,point,light]
  obtain ⟨x,hx,hr,hs,hq,active,cap⟩ := focus_at g (i.onto m n) center pr br
  refine ⟨(i.tt (project d x))⁻¹ • x,?_,?_,?_⟩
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

def Anchors (S : TestSet) (m n : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Instrument E), d.Profiles S → d.Bright S →
    ∃ l : Lifts d S m n, ∀ i, Anchored d S i (l.site i)

theorem anchors (m n : ℕ) : ∀ᶠ S : TestSet in atTop, Anchors S m n := by
  filter_upwards [eventually_all.mpr (fun i => Shift.focusList i m n)] with S h
  intro E _ _ _ d pr br
  choose p k c r using fun i => Shift.lift_at (h i) pr br
  exact ⟨⟨p,k,r⟩,c⟩

#print axioms anchors
end GridCode.Pen
end
/-! ## Ceiling -/
section
/-! # An open half-space that tests the tail of a distinguished row -/
namespace GridCode.Board
open Pen Model Set Filter Topology
open scoped Classical
variable {J T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : J → ℕ} {s : Size k} {r : Rules J T} {S : TestSet}
    {i : J} {e : ℕ} {bad : T → Prop}

def GoodTail (k : J → ℕ) (r : Rules J T) (i : J) (bad : T → Prop) (e : ℕ) : Prop :=
  ∃ a : Run k r, r.goal (a.val (k i ^ e)) ∧ ∀ᶠ n in atTop, ¬bad (a.val n)

def WeakTail (k : J → ℕ) (r : Rules J T) (i : J) (bad : T → Prop) (e : ℕ) : Prop :=
  ∃ a : PartialRun k r, r.goal (a.val (k i ^ e)) ∧ ∀ᶠ n in atTop, Reach k n → ¬bad (a.val n)

noncomputable def roof (N : ℕ) : Coord := (2:ℝ) • Y + Z - (2*((N:ℝ)+1)^2) • W

def raised (s : Size k) (S : TestSet) (a : Run k r) (N : ℕ) (p : Large) :
    Word (Option (Base J T S))
  | none => 0 < roof N p.1.1
  | some b => mainWord s S a p b

def strip {B : Type} (b : Word (Option B)) : Word B := fun j => b (some j)

def tailSpec (s : Size k) (S : TestSet) (r : Rules J T) (i : J) (bad : T → Prop) :
    Template (Option (Base J T S)) Slot where
  first b u := ∃ (p : Large) (a : Run k r) (N : ℕ),
    b = raised s S a N p ∧ u = slotWord s i 0 p ∧ ∀ n ≥ N, ¬bad (a.val n)
  follows b := (spec s S r i).follows (strip b)
  last b := (spec s S r i).last (strip b)
  cover bs := covers s S (strip '' bs)

theorem high {a : Run k r} {N : ℕ} {p : Space} {b : T}
    (c : Clean s p) (z : Z p = 0) (hot : 0 < roof N p)
    (atP : shade (mainField s a (color b)) .base p)
    (few : ∀ n ≥ N, ¬bad (a.val n)) : ¬bad b := by
  obtain ⟨n,_,near,eq⟩ := thin_color s.d a.val c.active.2 c.safe
  rw [(eq b).mp atP.2]
  apply few
  by_contra! l
  have lt : (n:ℝ) < N := by exact_mod_cast l
  have hw : 0 < W p := c.active.1
  have hy : ((N:ℝ)+1)^2 < Y p/W p := by
    rw [lt_div_iff₀ hw]
    change 0 < 2 * Y p + Z p - 2*((N:ℝ)+1)^2 * W p at hot
    rw [z] at hot
    linarith
  have po : 0 < X p / W p := (Model.pos c.active.2).1
  have low : X p/W p < (N:ℝ)+1 := by
    change |X p / W p - (n:ℝ)| < _ at near
    linarith [(abs_lt.mp near).2,s.d.small]
  exact c.safe ⟨po,(pow_lt_pow_left₀ low po.le (by decide : 2 ≠ 0)).trans hy⟩

namespace Drawing
variable (u : Drawing (tailSpec s S r i bad) e E)

def plain : Drawing (spec s S r i) e E where
  b x := strip (u.b x)
  g := u.g
  reg t := u.reg (some t)
  reg' := u.reg'
  outside := by
    obtain ⟨x,h,t⟩ := u.outside
    exact ⟨x,by rw [h]; rfl,t⟩
  legal x := by
    obtain ⟨⟨p,a,N,h,g,_⟩,m⟩ := u.legal x
    exact ⟨⟨p,a,by rw [h]; rfl,g⟩,m⟩
  all := by
    have a : covers s S (strip '' range u.b) := u.all
    rw [← range_comp] at a
    exact a

def zone : Set (E × ℝ) := hom {x | u.b x none}

theorem openZone : OpenCone u.zone := cone_hom (u.reg none).1 (u.reg none).2

theorem center_in {j : Shift} {x : E × ℝ} (h : Anchored u.plain.dev S j x)
    (ok : j = .base ∨ j = .sy) : x ∈ u.zone := by
  obtain ⟨y,t,ht,rfl,hy,w⟩ := h
  apply u.openZone.mul _ ht
  obtain ⟨p,a,N,hb,_,_⟩ := (u.legal (down y)).1
  have g : u.plain.b (down y) = mainWord s S a p := by
    change strip (u.b _) = _
    rw [hb]
    rfl
  obtain ⟨b,hb',eq⟩ := w p (u.plain.matchWord hy g)
  change 0 < y.2 ∧ u.b (down y) none
  refine ⟨hy.1,?_⟩
  rw [hb]
  change 0 < roof N p.1.1
  rw [eq,map_smul]
  rcases ok with rfl|rfl <;> norm_num [roof,Shift.point] <;> linarith

variable [FiniteDimensional ℝ E]

theorem extract_tail (R : Ready s S) (A : Anchors S s.m s.n)
    (u : Drawing (tailSpec s S r i bad) e E) : WeakTail k r i bad e := by
  obtain ⟨l,hl⟩ := A _ _ u.plain.profiles u.plain.bright
  obtain ⟨a⟩ := Pen.seed u.plain.profiles R.xw R.yw R.z l
    (u.plain.present.cone carrier .base) (u.plain.signs R)
  let w : World s S r u.plain.dev u.plain.pane := ⟨R,u.plain.present,l,a⟩
  refine ⟨w.partialRun,?_,?_⟩
  · have n := Reach.pow (k := k) i e
    have hx := u.plain.present.inside _ _ (w.inside n)
    obtain ⟨p,b,j,h,g,g'⟩ := (u.plain.legal (down (w.a.X (↑(k i ^ e : ℕ))))).2.2
    have t := u.plain.reads hx h
    exact (w.clean n t).last i j b g' (w.tile _)
      ((u.plain.flags hx g none .base).mp (u.plain.hit w (Fin.last e))) ((t _ _).mp (w.carries n))
  · have m : l.frame.vy ∈ u.zone := u.openZone.add
      (u.center_in (hl .base) (Or.inl rfl)) (u.center_in (hl .sy) (Or.inr rfl))
    filter_upwards [w.a.tail u.openZone m] with n hn
    intro reach
    have hx := u.plain.present.inside _ _ (w.inside reach)
    obtain ⟨p,b,N,h,_,few⟩ := (u.legal (down (w.a.X n))).1
    have g : u.plain.b (down (w.a.X n)) = mainWord s S b p := by
      change strip (u.b _) = _
      rw [h]
      rfl
    have z := R.z.zero u.plain.profiles (u.plain.matchWord hx g) (w.a.zX n)
    have hot : u.b (down (w.a.X n)) none := hn.2
    rw [h] at hot
    have t := u.plain.reads hx g
    exact high (w.clean reach t) z hot ((t _ _).mp (w.carries reach)) few

end Drawing
#print axioms Drawing.extract_tail
end GridCode.Board
end
/-! ## Tail -/
section
namespace GridCode.Board
open Pen Model Set Filter Topology Slice
open scoped Classical

variable {J T : Type} {k : J → ℕ} {r : Rules J T} {e : ℕ} {bad : T → Prop}
theorem draw_tail {i : J} (h : GoodTail k r i bad e) (s : Size k) (S : TestSet) :
    Nonempty (Drawing (tailSpec s S r i bad) e Tri) := by
  obtain ⟨a,ok,tail⟩ := h
  obtain ⟨N,few⟩ := eventually_atTop.mp tail
  obtain ⟨D,st,rich⟩ := generic S (stable s S)
  obtain ⟨R,j⟩ := cutoff (fun x => Active s S (plane D x))
  let f := clip D R
  refine ⟨⟨fun t => raised s S a N (f t),fun t l => slotWord s i l.val (f t),?_,?_,?_,?_,?_⟩⟩
  · rintro (_|⟨h,b⟩|⟨t,u⟩)
    · exact region (region_sign (test (roof N)) true) (by simp [Sign]) D R
    · exact region (region_sign h.val b) (by cases b <;> simp [Sign]) D R
    · exact region ((shade_geom (main_geom s a t) u).pull root)
        (show ¬shade _ _ (root 0) by rw [map_zero]; exact shade_zero _ _) D R
  · rintro l ⟨b,t⟩
    exact region ((shade_geom (slot_geom s i l b) t).pull root)
      (show ¬shade _ _ (root 0) by rw [map_zero]; exact shade_zero _ _) D R
  · refine ⟨(R,0,0),?_,?_⟩
    · rw [show f (R,0,0) = 0 by simp [f,clip]]
      funext t
      apply eq_false
      rcases t with _|⟨h,b⟩|⟨l,u⟩
      · simp [raised]
      · cases b <;> simp [raised,mainWord,Sign]
      · exact shade_zero _ _
    · rw [show f (R,0,0) = 0 by simp [f,clip]]
      funext t l
      exact eq_false (shade_zero _ _)
  · intro t
    exact ⟨⟨f t,a,N,rfl,rfl,few⟩,fun l => ⟨f t,a,l.val,rfl,rfl,rfl⟩,⟨f t,a,e,rfl,rfl,ok⟩⟩
  · change covers s S (strip '' range (fun t => raised s S a N (f t)))
    rw [← range_comp]
    have cov (x : Tri) : coverPoint s S (range (fun t => mainWord s S a (f t))) (plane D x) := by
      obtain ⟨y,hy,m⟩ := j x
      refine ⟨mainWord s S a (f y),⟨y,rfl⟩,?_,?_⟩
      · rw [show f y = plane D y by simp [f,clip,hy]]
        exact fun h u => Iff.of_eq (congrFun m (some (h,u)))
      · rw [show f y = plane D y by simp [f,clip,hy]]
        exact Iff.of_eq (congrFun m none)
    constructor
    · intro h hh k hk l hl v
      obtain ⟨t,b⟩ := rich h hh k hk l hl v
      exact ⟨_,cov t,b⟩
    · intro v hv
      obtain ⟨t,b⟩ := st v hv
      exact ⟨_,cov t,b⟩

#print axioms draw_tail
end GridCode.Board
end
/-! ## Positive -/
section
/-! # Coding the failures of all candidates up to a varying bound -/
namespace GridCode.Tape
open Board Filter
open scoped Classical

def SigmaTwo (P : ℕ → Prop) : Prop :=
  ∃ R : (ℕ × ℕ) × ℕ → Prop, ComputablePred R ∧ ∀ e, P e ↔ ∃ a, ∀ b, R ((e,a),b)

def Exhaust (p : ℕ × ℕ → Prop) (x : ℕ × ℕ) := ∀ a < x.2+1, p (x.1,a)

theorem exhaust_re {p : ℕ × ℕ → Prop} (hp : REPred p) : REPred (Exhaust p) := by
  obtain ⟨q,r,g⟩ := Check.approx hp
  let t (x : ℕ × ℕ) (m : ℕ) := ∀ a < x.2+1, ∃ n < m, q (x.1,a) n
  have h : PrimrecRel t := by
    apply Check.below (fun a x => ∃ n < x.2, q (x.1.1,a) n)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
    have u : PrimrecRel (fun (n : ℕ) (z : ℕ × (ℕ × ℕ) × ℕ) => q (z.2.1.1,z.1) n) := by
      have s := Primrec.snd (α := ℕ) (β := ℕ × (ℕ × ℕ) × ℕ)
      exact r.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp s))).pair
        (Primrec.fst.comp s)) Primrec.fst
    show PrimrecPred _
    exact (u.exists_mem_list.comp (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
      Primrec.id).of_eq (by simp)
  apply (Check.enumerate h).of_eq
  intro x
  constructor
  · rintro ⟨m,c⟩ a ha
    obtain ⟨n,_,v⟩ := c a ha
    exact (g _).mpr ⟨n,v⟩
  · intro c
    obtain ⟨m,z⟩ := Check.cap (fun a n => q (x.1,a) n) (List.range (x.2+1))
      (fun a ha => (g _).mp (c _ (List.mem_range.mp ha)))
    exact ⟨m,fun a ha => z _ (List.mem_range.mpr ha)⟩

theorem normal {P : ℕ → Prop} (h : SigmaTwo P) :
    ∃ p : ℕ × ℕ → Prop, REPred p ∧ ∀ e, P e ↔ ∃ a, ¬p (e,a) := by
  obtain ⟨R,hR,r⟩ := h
  obtain ⟨q,hq,g⟩ := Check.approx hR.not.to_re
  let t := fun (x : ℕ × ℕ) (m : ℕ) => q (x,m.unpair.1) m.unpair.2
  have ht : PrimrecRel t := hq.comp
    (Primrec.fst.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  refine ⟨fun x => ∃ b, ¬ R (x,b),?_,by simpa using r⟩
  apply (Check.enumerate ht).of_eq
  intro x
  constructor
  · rintro ⟨m,u⟩
    exact ⟨_,(g _).mpr ⟨_,u⟩⟩
  · rintro ⟨b,v⟩
    obtain ⟨n,hn⟩ := (g _).mp v
    exact ⟨Nat.pair b n,by simpa [t] using hn⟩

theorem on_plane {p : ℕ × ℕ → Prop} (h : REPred p) :
    Force (fun x => p (x 0,x 1)) := by
  have e : REPred (fun m : ℕ => p m.unpair) := by
    unfold REPred at *
    exact h.comp Primrec.unpair.to_comp
  have t : Force (fun x => p (x 2).unpair) := by
    apply ((on_axis e).subst (show 2 ≠ (0:ℕ) by decide)).of_iff
    intro x
    simp
  have j : Primrec₂ Nat.pair := Primrec₂.mk Primrec.encode
  apply (((graph_pair j).and t).proj 2).of_iff
  intro x
  simp [Finsupp.update_apply]

#print axioms on_plane
#print axioms exhaust_re
#print axioms normal

end GridCode.Tape
end
/-! ## Hard -/
section
/-! # A single propagated bit selects the input row and no unrelated integers -/
namespace GridCode.Tape
open Board Filter
open scoped Classical
variable {A : Type}

namespace Row

def col (d : ℕ) : Fin (d+1+1) := ⟨1,by omega⟩

noncomputable def pos (e b : ℕ) := factor 1 ^ b * factor 0 ^ e

theorem next (e b : ℕ) : pos e (b+1) = factor 1 * pos e b := by
  simp only [pos,pow_succ',mul_assoc]

theorem growth (e b : ℕ) : b < pos e b :=
  (Nat.lt_pow_self (prime 1).one_lt).trans_le
    (Nat.le_mul_of_pos_right _ (pow_pos (prime 0).pos e))

theorem pt (e b : ℕ) : point (pos e b) = Finsupp.single 0 e + Finsupp.single 1 b := by
  induction b with
  | zero => simp [pos,point_pow]
  | succ b ih =>
    rw [next,point_mul 1 _ (Nat.zero_lt_of_lt (growth e b)),ih,bump,Finsupp.single_add,add_assoc]

def rules (d : ℕ) (r : Point → A) : Rules (Fin (d+1+1)) (A × Prop) where
  start a := a.1 = r 0
  edge i a b := (∃ y, a.1 = r y ∧ b.1 = r (bump i.val y)) ∧
    (i = col d → a.2 → b.2)
  goal a := a.2

def marked (o : A → Prop) (a : A × Prop) := a.2 ∧ o a.1

noncomputable def full (d e : ℕ) (r : Point → A) :
    Run (scale (d+1)) (rules d r) where
  val m := (r (point m),∃ b, m = pos e b)
  init := congrArg r point_one
  next i m h := by
    refine ⟨⟨_,rfl,congrArg r (point_mul i m h)⟩,?_⟩
    rintro rfl ⟨b,rfl⟩
    exact ⟨b+1,(next e b).symm⟩

variable {d e : ℕ} {r : Point → A} {o : A → Prop} {p : ℕ × ℕ → Prop}

theorem forward (hv : ∀ x, o (r x) ↔ Exhaust p (x 0,x 1)) (h : ∃ a, ¬p (e,a)) :
    GoodTail (scale (d+1)) (rules d r) 0 (marked o) e := by
  obtain ⟨a,u⟩ := h
  refine ⟨full d e r,⟨0,?_⟩,?_⟩
  · change factor 0 ^ e = pos e 0
    simp [pos]
  filter_upwards [eventually_gt_atTop (pos e a)] with m hm
  rintro ⟨⟨b,rfl⟩,bad⟩
  change o (r (point (pos e b))) at bad
  rw [pt,hv] at bad
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne
    (show (0:ℕ) ≠ 1 by decide),Finsupp.single_eq_of_ne (show (1:ℕ) ≠ 0 by decide),
    add_zero,zero_add] at bad
  have le : a ≤ b := by
    by_contra! lt
    exact hm.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (prime 1).pos lt.le))
  exact u (bad a (Nat.lt_succ_of_le le))

theorem backward (sm : ∀ i ≥ d, ∀ x, r (bump i x) = r x)
    (forced : ∀ a, Copy r a → ∀ x, Exhaust p (x 0,x 1) → o (a x))
    (h : WeakTail (scale (d+1)) (rules d r) 0 (marked o) e) : ∃ a, ¬p (e,a) := by
  obtain ⟨a,g,tail⟩ := h
  let k := scale (d+1)
  let b := fun x => (a.val (addr k x)).1
  have c : Copy r b := by
    constructor
    · unfold b
      rw [addr_zero]
      exact a.init
    intro i x
    by_cases t : i < d+1+1
    · let l : Fin (d+1+1) := ⟨i,t⟩
      unfold b
      rw [addr_step k x l]
      exact (a.next l _ (addr_reach k x)).1
    · obtain ⟨y,z,_⟩ := (a.next 0 _ (addr_reach k x)).1
      refine ⟨y,z,?_⟩
      unfold b
      rw [addr_skip k x (le_of_not_gt t),sm i (by omega)]
      exact z
  have light (n : ℕ) : Reach k (pos e n) ∧ (a.val (pos e n)).2 := by
    induction n with
    | zero =>
      rw [show pos e 0 = k 0 ^ e by simp [pos]; rfl]
      exact ⟨Reach.pow 0 e,g⟩
    | succ n ih =>
      rw [next]
      exact ⟨Reach.step (col d) ih.1,(a.next (col d) _ ih.1).2 rfl ih.2⟩
  obtain ⟨N,H⟩ := eventually_atTop.mp tail
  by_contra! all
  apply H (pos e N) (growth e N).le (light N).1
  refine ⟨(light N).2,?_⟩
  have eval (n : ℕ) : addr k (Finsupp.single 0 e + Finsupp.single 1 n) = pos e n := by
    induction n with
    | zero =>
      rw [Finsupp.single_zero,add_zero]
      erw [addr_pow k 0 e]
      simp [pos]; rfl
    | succ n ih =>
      rw [Finsupp.single_add,← add_assoc,← bump]
      erw [addr_step k _ (col d),ih,next]
      rfl
  have v := forced _ c (Finsupp.single 0 e + Finsupp.single 1 N)
  unfold b at v
  rw [eval] at v
  apply v
  simpa [Exhaust,Finsupp.single_apply] using (show ∀ j < N+1, p (e,j) from fun j _ => all j)

end Row

#print axioms Row.forward
#print axioms Row.backward

end GridCode.Tape
end
/-! ## Oracle -/
section
/-! # Primitive recursive disjunctive reductions on exact word lists -/
namespace GridCode.Board
open OMA.S_neural_code_convexity_decidable
open Set Filter Topology
open scoped Classical
open Pen Tape

abbrev Input := ℕ × Lists

def DHard (Q : Input → Prop) : Prop :=
  ∀ P : ℕ → Prop, SigmaTwo P → ∃ f : ℕ → List Input, Primrec f ∧
    ∀ e, P e ↔ ∃ x ∈ f e, Q x

variable {B H : Type} [Fintype B] [Fintype H]

namespace Check

noncomputable def batch (A : Template B H) (e : ℕ) : List Input :=
  ((allCodes (width B H e)).map (fun L => if A.Valid e L then [(width B H e,L)] else [])).flatten

theorem batch_pr (A : Template B H) : Primrec (batch A) := by
  let select := fun (e : ℕ) (L : Lists) => if A.Valid e L then [(width B H e,L)] else []
  have p : Primrec₂ select := Primrec₂.mk (Primrec.ite (valid A)
    (Primrec.list_cons.comp (((width_pr B H).comp Primrec.fst).pair Primrec.snd) (Primrec.const []))
    (Primrec.const []))
  exact Primrec.list_flatten.comp (Primrec.list_map (codes.comp (width_pr B H)) p)

theorem batch_iff (A : Template B H) (Q : Input → Prop) (e : ℕ) :
    (∃ x ∈ batch A e, Q x) ↔
    ∃ L ∈ allCodes (width B H e), A.Valid e L ∧ Q (width B H e,L) := by
  unfold batch
  constructor
  · rintro ⟨x,m,q⟩
    obtain ⟨L,h,a⟩ := List.mem_flatten.mp m
    obtain ⟨l,u,rfl⟩ := List.mem_map.mp h
    split at a
    · next v =>
      rw [List.mem_singleton.mp a] at q
      exact ⟨l,u,v,q⟩
    contradiction
  · rintro ⟨l,u,v,q⟩
    exact ⟨_,List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨l,u,rfl⟩,by simp [v]⟩,q⟩

theorem finite_query {m : ℕ} (hm : 3 ≤ m) (A : Template B H) {Q : Input → Prop}
    (yes : ∀ x, fixed m x → Q x) (no : ∀ x, Q x → target x) (e : ℕ) :
    (Nonempty (Drawing A e Slice.Tri) → ∃ x ∈ batch A e, Q x) ∧
    ((∃ x ∈ batch A e, Q x) → compliant A e) := by
  constructor
  · rintro ⟨u⟩
    obtain ⟨L,g,t⟩ := u.fixedOutput hm
    obtain ⟨K,m,eq⟩ := representative (width B H e) L
    apply (batch_iff _ _ _).mpr
    refine ⟨K,m,valid_congr eq g,yes _ ?_⟩
    unfold fixed at *
    dsimp only at t ⊢
    rwa [← eq]
  intro h
  obtain ⟨L,_,a,q⟩ := (batch_iff _ _ _).mp h
  exact ⟨L,a,no _ q⟩

end Check

theorem universal {m : ℕ} (hm : 3 ≤ m) {P : ℕ → Prop} (h : SigmaTwo P) :
    ∃ f : ℕ → List Input, Primrec f ∧
      ∀ e, (P e → ∃ x ∈ f e, fixed m x) ∧ ((∃ x ∈ f e, target x) → P e) := by
  obtain ⟨p,hp,matchP⟩ := normal h
  obtain ⟨A,fa,r,o,small,hv,force⟩ := on_plane (exhaust_re hp)
  let _ := Fintype.ofFinite A
  obtain ⟨d,sm⟩ := eventually_atTop.mp small
  obtain ⟨s⟩ := size_exists (Tape.scale (d+1)) (fun j => (prime j.val).one_le)
  obtain ⟨S,R,anc⟩ := ((ready s).and (anchors s.m s.n)).exists
  let L := tailSpec s S (Row.rules d r) 0 (Row.marked o)
  have incl : ∀ x, fixed m x → target x := fun _ ⟨U,h⟩ => ⟨m,U,h⟩
  refine ⟨Check.batch L,Check.batch_pr L,?_⟩
  intro e
  constructor
  · intro a
    apply (Check.finite_query hm L (fun _ v => v) incl e).1
    exact draw_tail (Row.forward hv ((matchP e).mp a)) s S
  · intro a
    obtain ⟨_,⟨u⟩⟩ := ((Check.finite_query hm L incl (fun _ v => v) e).2 a).model
    exact (matchP e).mpr (Row.backward sm force (u.extract_tail R anc))

theorem sandwich {m : ℕ} (hm : 3 ≤ m) {Q : Input → Prop} (yes : ∀ x, fixed m x → Q x)
    (no : ∀ x, Q x → target x) : DHard Q := by
  intro P h
  obtain ⟨f,p,k⟩ := universal hm h
  refine ⟨f,p,?_⟩
  intro e
  constructor
  · intro a
    obtain ⟨x,m,t⟩ := (k e).1 a
    exact ⟨x,m,yes _ t⟩
  · rintro ⟨x,m,t⟩
    exact (k e).2 ⟨x,m,no _ t⟩

#print axioms universal
end GridCode.Board
end
/-! ## Extra -/
section
namespace GridCode.Board
open Filter Tape
open scoped Classical

theorem hard_fixed {d : ℕ} (h : 3 ≤ d) : DHard (fixed d) :=
  sandwich h (fun _ t => t) (fun _ ⟨U,g⟩ => ⟨d,U,g⟩)

theorem hard_unrestricted : DHard target :=
  sandwich (by decide : 3 ≤ 3) (fun _ ⟨U,g⟩ => ⟨3,U,g⟩) (fun _ t => t)

theorem sigma_halts : SigmaTwo Tape.halts := by
  obtain ⟨q,hq,g⟩ := Check.approx Tape.halts_re
  let R := fun x : (ℕ × ℕ) × ℕ => q x.1.1 x.1.2
  have h : PrimrecPred R := hq.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  refine ⟨R,computablePred_iff_computable_decide.mpr (h.decide.to_comp),?_⟩
  intro e
  simp [R,g]

theorem DHard.not_coRE {Q : Input → Prop} (h : DHard Q) :
    ¬REPred (fun x => ¬Q x) := by
  intro co
  obtain ⟨f,hf,g⟩ := h _ sigma_halts
  obtain ⟨q,hq,t⟩ := Check.approx co
  let a := fun (e b : ℕ) => ∀ x ∈ f e, ∃ n < b, q x n
  have p : PrimrecRel a := by
    apply Check.over (fun x p => ∃ n < p.2, q x n) (hf.comp Primrec.fst)
    have z : PrimrecRel (fun (n : ℕ) (u : Input × ℕ × ℕ) => q u.1 n) :=
      hq.comp (Primrec.fst.comp Primrec.snd) Primrec.fst
    show PrimrecPred _
    exact (z.exists_mem_list.comp (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
      Primrec.id).of_eq (by simp)
  apply Tape.not_re
  apply (Check.enumerate p).of_eq
  intro e
  rw [g]
  constructor
  · rintro ⟨b,u⟩ ⟨x,m,v⟩
    obtain ⟨n,_,r⟩ := u x m
    exact (t x).mpr ⟨n,r⟩ v
  · intro k
    exact Check.cap q (f e) (fun x m => (t x).mp fun v => k ⟨x,m,v⟩)

end GridCode.Board

namespace OMA.S_neural_code_convexity_decidable
open GridCode.Board

theorem fixed_sigma_two_hard {d : ℕ} (hd : 3 ≤ d) : DHard (fixed d) := hard_fixed hd

theorem unrestricted_sigma_two_hard : DHard target := hard_unrestricted

theorem fixed_complement_not_RE {d : ℕ} (hd : 3 ≤ d) :
    ¬REPred (fun x => ¬ fixed d x) := (hard_fixed hd).not_coRE

theorem unrestricted_complement_not_RE : ¬REPred (fun x => ¬ target x) :=
  hard_unrestricted.not_coRE

#print axioms fixed_sigma_two_hard
#print axioms unrestricted_sigma_two_hard
#print axioms fixed_complement_not_RE
#print axioms unrestricted_complement_not_RE
end OMA.S_neural_code_convexity_decidable
end

