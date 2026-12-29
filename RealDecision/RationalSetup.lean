import Seven
import TransferCE

/-! # Simultaneous finite calibration using rational tests -/
open GridCode GridCode.Pen GridCode.Board Filter Set Topology
open scoped Classical
noncomputable section
namespace RationalSetup

class Grid (A : Type) where
  pts : Set A
export Grid (pts)

instance : Grid ℝ := ⟨range Rat.cast⟩
instance {A B : Type} [Grid A] [Grid B] : Grid (A × B) := ⟨pts ×ˢ pts⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Grid A]
def form (h : Dual A) := ∀ x ∈ pts, h x ∈ pts

theorem form.add {h k : Dual A} (ah : form h) (ak : form k) : form (h+k) := by
  intro x hx
  obtain ⟨p,hp⟩ := ah x hx
  obtain ⟨q,hq⟩ := ak x hx
  exact ⟨p+q,by rw [Rat.cast_add,hp,hq]; rfl⟩

theorem form.neg {h : Dual A} (ah : form h) : form (-h) := by
  intro x hx
  obtain ⟨p,hp⟩ := ah x hx
  exact ⟨-p,by rw [Rat.cast_neg,hp]; rfl⟩

theorem form.upQ {h : Dual A} (ah : form h) : form (up h) :=
  fun x hx => ah x.1 hx.1

theorem form.testQ {h : Dual A} (ah : form h) : form (test h) :=
  ah.upQ.upQ

theorem axisQ : form (axis A) := fun _ hx => hx.2

def pool (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [Grid A] :
    Filter (Finset (Dual A)) :=
  Filter.map (fun s : Finset (Dual A) => s.filter form) atTop

instance : (pool A).NeBot := by unfold pool; infer_instance

theorem rational : ∀ᶠ S in pool A, ∀ h ∈ S, form h :=
  eventually_map.mpr <| Eventually.of_forall fun _ _ h => (Finset.mem_filter.mp h).2

theorem form.mem {h : Dual A} (ah : form h) : ∀ᶠ S in pool A, h ∈ S :=
  eventually_map.mpr <| (listed h).mono fun _ hs => Finset.mem_filter.mpr ⟨hs,ah⟩

theorem rows {h k : Dual A} (ah : form h) (ak : form k) :
    ∀ᶠ S in pool A, ∀ i, row h k i ∈ S := by
  refine eventually_all.mpr fun i => form.mem ?_
  intro x hx
  rw [row_at]
  split
  · exact ah x hx
  obtain ⟨p,hp⟩ := ah x hx
  obtain ⟨q,hq⟩ := ak x hx
  exact ⟨q + (2 - i.val) * p, by push_cast; rw [hp,hq]⟩

theorem pairQ {h k : Dual A} (hk : Pair h k) (a : form h) (b : form k) :
    ∀ᶠ S in pool (A × ℝ), Addition S h k := by
  filter_upwards [rows a.upQ axisQ,rows b.upQ axisQ,rows (a.add b).upQ axisQ,
    rows (a.upQ.add axisQ) b.upQ,rows (b.upQ.add axisQ) a.upQ,rows a.upQ b.upQ]
    with S a1 b1 a2 a3 b3 c
  intro E _ _ _ d pr
  obtain ⟨x,y,e⟩ := d.add_shape hk.lift pr c (d.image_pos hk.left) (d.image_pos hk.symm.left)
    (show Parallel (d.image (h+k)) (d.f (up h + up k)) from d.image_pos hk.plus)
  have hx := d.compare_left hk pr a1 a2 a3 e
  have hy := d.compare_left hk.symm pr b1 (by rw [add_comm]; exact a2) b3
    (show d.image (k+h) = y • d.image k + x • d.image h by rw [add_comm k h,e,add_comm])
  simpa [hx,hy] using e

theorem sumQ {h k : Dual A} (a : form h) (b : form k) : ∀ᶠ S : Tests A in pool (Source A), Addition S (up h) (up k) := by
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
  have rest : ∀ᶠ S : Tests A in pool (Source A), Addition S (up (h+k)) (axis A) := by
    by_cases g : h+k = 0
    · rw [g]
      filter_upwards with S
      intro E _ _ _ d pr
      change d.image (0+axis A) = d.image 0 + d.image (axis A)
      simp
    exact pairQ (pair_axis g) (a.add b).upQ axisQ
  filter_upwards [pairQ comp a.upQ (b.upQ.add axisQ),pairQ (pair_axis gk) b.upQ axisQ,rest] with S s t r
  intro E _ _ _ d pr
  have e := s E d pr
  rw [t E d pr,← add_assoc,← up_add,r E d pr,up_add,← add_assoc] at e
  exact add_right_cancel e

theorem negQ {h : Dual A} (a : form h) : ∀ᶠ S : Tests A in pool (Source A),
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (d : Device (Source A) E), d.Profiles S → d.read (-h) = -d.read h := by
  filter_upwards [sumQ a.neg a] with S p
  intro E _ _ _ d pr
  have e : d.read (-h+h) = d.read (-h) + d.read h := p E d pr
  rw [neg_add_cancel,Device.read_zero] at e
  exact eq_neg_of_add_eq_zero_left e.symm

def FixedQ (h : Coord) := form h ∧ ∀ᶠ S in pool Large, Cal S h

theorem pinX : form X := fun _ hx => hx.1
theorem pinY : form Y := fun _ hx => hx.2.1
theorem pinW : form W := fun _ hx => hx.2.2.1
theorem pinZ : form Z := fun _ hx => hx.2.2.2

theorem fixedX : FixedQ X :=
  ⟨pinX,pinX.testQ.mem.mono fun _ hs => ⟨hs,fun _ _ _ _ _ _ _ => rfl⟩⟩
theorem fixedY : FixedQ Y :=
  ⟨pinY,pinY.testQ.mem.mono fun _ hs => ⟨hs,fun _ _ _ _ _ _ _ => rfl⟩⟩
theorem fixedW : FixedQ W :=
  ⟨pinW,pinW.testQ.mem.mono fun _ hs => ⟨hs,fun _ _ _ _ _ _ _ => rfl⟩⟩
theorem fixedZ : FixedQ Z :=
  ⟨pinZ,pinZ.testQ.mem.mono fun _ hs => ⟨hs,fun _ _ _ _ _ _ _ => rfl⟩⟩

theorem fixedZero : FixedQ 0 := by
  have q : form (0 : Coord) := fun _ _ => ⟨0, by simp⟩
  refine ⟨q,?_⟩
  filter_upwards [q.testQ.mem] with S hs
  exact ⟨hs,fun _ _ _ _ _ _ _ => by simp⟩

theorem FixedQ.add {h k : Coord} (hh : FixedQ h) (hk : FixedQ k) : FixedQ (h+k) := by
  have q := hh.1.add hk.1
  refine ⟨q,?_⟩
  filter_upwards [hh.2,hk.2,sumQ hh.1 hk.1,q.testQ.mem] with S ah ak c l
  refine ⟨l,?_⟩
  intro E _ _ _ d pr x
  have t : d.read (h+k) = d.read h + d.read k := c E d pr
  rw [t,LinearMap.add_apply,ah.2 E d pr,ak.2 E d pr]
  rfl

theorem FixedQ.neg {h : Coord} (hh : FixedQ h) : FixedQ (-h) := by
  refine ⟨hh.1.neg,?_⟩
  filter_upwards [hh.2,negQ hh.1,hh.1.neg.testQ.mem] with S a c l
  refine ⟨l,?_⟩
  intro E _ _ _ d pr x
  rw [c E d pr,LinearMap.neg_apply,a.2 E d pr]
  rfl

theorem FixedQ.sub {h k : Coord} (hh : FixedQ h) (hk : FixedQ k) : FixedQ (h-k) := by
  rw [sub_eq_add_neg]
  exact hh.add hk.neg

theorem FixedQ.times {h : Coord} (hh : FixedQ h) (n : ℕ) : FixedQ ((n : ℝ) • h) := by
  induction n with
  | zero => simpa using fixedZero
  | succ n ih => simpa [Nat.cast_succ,add_smul] using ih.add hh


theorem focusTests {s t r q : Coord} (et : FixedQ t)
    (es : FixedQ s) (er : FixedQ r) (eq : FixedQ q) :
    ∀ᶠ S in pool Large, Focused S t s r q := by
  filter_upwards [et.2,es.2,er.2,eq.2,rows er.1.testQ es.1.testQ] with S at' as' ar aq hs
  exact ⟨at',as',ar,aq,hs⟩


theorem focusQ (i : Shift) (m n : ℕ) :
    ∀ᶠ S in pool Large, Focused S i.tt i.ww (i.rr m) (i.qq n) := by
  have ht : FixedQ i.tt := by cases i <;> first | exact fixedZ | exact fixedZ.neg
  have hx : FixedQ i.xx := by cases i <;> first | exact fixedX | exact fixedX.add fixedZ
  have hy : FixedQ i.yy := by cases i <;> first | exact fixedY | exact fixedY.add fixedZ
  have hw : FixedQ i.ww := by cases i <;> first | exact fixedW | exact fixedW.add fixedZ
  exact focusTests ht hw (hx.sub (hw.times m)) (hy.sub (hw.times n))

def AllFocus (S : TestSet) (m n : ℕ) :=
  ∀ i : Shift, Focused S i.tt i.ww (i.rr m) (i.qq n)

theorem anchorsQ {S : TestSet} {m n : ℕ} (h : AllFocus S m n) : Anchors S m n := by
  intro E _ _ _ d pr br
  choose p k c r using fun i => Shift.lift_at (h i) pr br
  exact ⟨⟨p,k,r⟩,c⟩

theorem fixedPlus : FixedQ plus := by
  have h := (fixedX.times 2).add fixedW
  norm_num at h
  exact h

theorem fixedBound : FixedQ bound := by
  have h := (fixedY.add fixedW).sub (fixedX.times 2)
  norm_num at h
  exact h

theorem fixedTimes {u : Coord} (h : FixedQ u) (k : ℕ) : FixedQ (((k:ℝ)^2-1) • u) := by
  rw [sub_smul ((k:ℝ)^2) 1 u,one_smul,← Nat.cast_pow]
  exact (h.times (k^2)).sub h
theorem fixedMoveX (k : ℕ) : FixedQ (moveX k) := by
  rw [moveX,sub_smul (k:ℝ) 1 X,one_smul]
  exact (fixedX.times k).sub fixedX

variable {J : Type} {k : J → ℕ}

theorem readyQ [Finite J] (s : Size k) : ∀ᶠ S in pool Large, Ready s S := by
  have rx : ∀ᶠ S in pool Large, ∀ i, Cal S (Z-moveX (k i)) :=
    eventually_all.mpr fun i => (fixedZ.sub (fixedMoveX (k i))).2
  have ry : ∀ᶠ S in pool Large, ∀ i, Cal S (Z-moveY (k i)) :=
    eventually_all.mpr fun i => (fixedZ.sub (fixedTimes fixedY (k i))).2
  have rw : ∀ᶠ S in pool Large, ∀ i, Cal S (Z-moveW (k i)) :=
    eventually_all.mpr fun i => (fixedZ.sub (fixedTimes fixedW (k i))).2
  have a := fixedZ
  have b := fixedX.sub fixedW
  have c := fixedY.sub fixedW
  have e := fixedW
  have f := fixedBound
  have g := fixedZ.sub fixedPlus
  have h := fixedZ.sub fixedW
  have focus : ∀ᶠ S in pool Large, AllFocus S s.m s.n :=
    eventually_all.mpr fun i => focusQ i s.m s.n
  filter_upwards [focus,a.2,b.2,c.2,e.2,f.2,g.2,h.2,rx,ry,rw] with S l a b c e f g h i j r
  refine ⟨?_,a,b,c,e,f,g,h,i,j,r⟩
  intro E _ _ _ d pr br
  exact ⟨(anchorsQ l E d pr br).choose⟩

theorem layoutQ : ∀ᶠ S in pool Large, Seven.Layout S := by
  have p {g : Coord} (a : form g) : ∀ᶠ S in pool Large, Seven.Pins S g :=
    a.testQ.mem.and (sumQ a a)
  have l {g : Coord} (a : form g) : ∀ᶠ S in pool Large, Seven.Link S g :=
    (p a).and ((p (a.add pinW)).and (sumQ a pinW))
  exact (p pinW).and ((l pinX).and ((l pinY).and (l pinZ)))

structure Prepared (s : Size k) (S : TestSet) : Prop where
  width : s.d.e ∈ pts
  tests : ∀ h ∈ S, form h
  ready : Ready s S
  focus : AllFocus S s.m s.n
  layout : Seven.Layout S

theorem Prepared.anchors {s : Size k} {S : TestSet} (h : Prepared s S) :
    Anchors S s.m s.n := anchorsQ h.focus

open GridCode.Model

theorem widthQ [Finite J] (k : J → ℕ) (hk : ∀ j, 1 ≤ k j) :
    ∃ s : Size k, s.d.e ∈ pts := by
  let _ := Fintype.ofFinite J
  let m := Finset.univ.sup k + 1
  have h (j : J) : (k j:ℝ) ≤ (m:ℝ) := by
    have v : k j ≤ m := (Finset.le_sup (f := k) (Finset.mem_univ j)).trans (Nat.le_succ _)
    exact_mod_cast v
  have kl (j : J) : (1:ℝ) ≤ k j := by exact_mod_cast hk j
  have km : (1:ℝ) ≤ m := by exact_mod_cast (Nat.succ_pos (Finset.univ.sup k))
  obtain ⟨n,hn⟩ := exists_nat_gt (((m:ℝ)^2+1)*(m:ℝ)^2 + ((m:ℝ)^2 +2*m + 2))
  let d : Width := ⟨1/(100*(1+(m:ℝ))),by positivity,
    (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))⟩
  refine ⟨⟨d,m,n,km,?_,?_,?_,?_,kl⟩,1/(100*(1+(m:ℚ))),?_⟩
  · linarith [show 0 ≤ ((m:ℝ)^2+1)*(m:ℝ)^2 by positivity]
  · intro j
    change (1+(k j:ℝ))*(2*(1/(100*(1+(m:ℝ))))) < 1
    rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith [h j]
  · intro j
    rw [lt_div_iff₀ (by linarith [kl j])]
    linarith [h j]
  · intro j
    rw [lt_div_iff₀ (sq_pos_of_pos (by linarith [kl j]))]
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (h j) 2)
      (show 0 ≤ (m:ℝ)^2 + 1 by positivity)
    linarith [sq_nonneg (m:ℝ)]
  · change ((1/(100*(1+(m:ℚ))) : ℚ) : ℝ) = 1/(100*(1+(m:ℝ)))
    push_cast
    rfl

theorem prepare [Finite J] (k : J → ℕ) (hk : ∀ j, 1 ≤ k j) :
    ∃ (s : Size k) (S : TestSet), Prepared s S := by
  obtain ⟨s,h⟩ := widthQ k hk
  have focus : ∀ᶠ S in pool Large, AllFocus S s.m s.n :=
    eventually_all.mpr fun i => focusQ i s.m s.n
  obtain ⟨S,q,r,f,l⟩ := (rational.and ((readyQ s).and (focus.and layoutQ))).exists
  exact ⟨s,S,h,q,r,f,l⟩

#print axioms prepare
end RationalSetup
end
/-! # Rational charts and a prescribed output for every input -/
open Filter GridCode GridCode.Board GridCode.Pen LocalReadout Set Topology
open MultipleRows MultipleRows.Plan FullImage Slice
open scoped Classical
noncomputable section
namespace RationalSetup

theorem dense : Dense (pts : Set Large) := by
  have q : Dense (pts : Set ℝ) := Rat.denseRange_cast
  exact ((q.prod (q.prod (q.prod q))).prod q).prod q

theorem pivotQ (S : TestSet) {A : Set Large} (ha : IsOpen A) (h : A.Nonempty) :
    ∃ u ∈ A, Pivot S u ∧ u ∈ pts := by
  obtain ⟨x,hx,p⟩ := Slice.avoid S ha h
  have ok : ∀ᶠ y in 𝓝 x, Pivot S y := by
    suffices a : ∀ᶠ y in 𝓝 x, ∀ f : S, f.val ≠ 0 → f.val y ≠ 0 from
      a.mono fun _ b f hf => b ⟨f,hf⟩
    refine eventually_all.mpr ?_
    rintro ⟨f,hf⟩
    by_cases z : f = 0
    · exact Eventually.of_forall fun _ g => (g z).elim
    have c : IsOpen {u | f u ≠ 0} :=
      isOpen_ne_fun f.continuous_of_finiteDimensional continuous_const
    exact (show ∀ᶠ y in 𝓝 x, f y ≠ 0 from c.mem_nhds (p f hf z)).mono fun _ a _ => a
  obtain ⟨u,qu,hu⟩ := dense.exists_mem_open (ha.inter isOpen_interior)
    ⟨x,hx,mem_interior_iff_mem_nhds.mpr ok⟩
  exact ⟨u,hu.1,interior_subset hu.2,qu⟩

theorem genericQ (S : TestSet) {D : Dirs} {P : Dirs → Prop} (op : ∀ᶠ v in 𝓝 D, P v) :
    ∃ v, P v ∧ Rich S v ∧ v ∈ pts := by
  rcases D with ⟨a,b,c⟩
  rw [Filter.Eventually,nhds_prod_eq] at op
  obtain ⟨A,ha,U,hu,m⟩ := mem_prod_iff.mp op
  rw [nhds_prod_eq] at hu
  obtain ⟨B,hb,C,hc,n⟩ := mem_prod_iff.mp hu
  obtain ⟨u,hu,pu,qu⟩ := pivotQ S isOpen_interior ⟨a,mem_interior_iff_mem_nhds.mpr ha⟩
  obtain ⟨v,hv,pv,qv⟩ := pivotQ (next S u) isOpen_interior ⟨b,mem_interior_iff_mem_nhds.mpr hb⟩
  obtain ⟨w,hw,pw,qw⟩ := pivotQ (next (next S u) v) isOpen_interior ⟨c,mem_interior_iff_mem_nhds.mpr hc⟩
  refine ⟨(u,v,w),m ⟨interior_subset hu,n ⟨interior_subset hv,interior_subset hw⟩⟩,?_,qu,qv,qw⟩
  intro h ah k ak l al x
  by_cases z : h = 0
  · obtain ⟨s,t,d,e⟩ := two pu pv ak al x origin
    exact ⟨(t,s,0),by simp [z],by simpa [plane] using d,by simpa [plane] using e⟩
  obtain ⟨r,s,d,e⟩ := two pv pw (side ah ak u) (side ah al u) x origin
  obtain ⟨t,g⟩ := one pu ah x (origin + r • w + s • v)
  exact ⟨(t,s,r),g,correct (pu _ ah z) d g,correct (pu _ ah z) e g⟩

theorem cutoffQ {B : Type} [Finite B] (f : Tri → B) :
    ∃ R ∈ (pts : Set ℝ), ∀ x, ∃ y : Tri, y.1 < R ∧ f y = f x := by
  obtain ⟨R,h⟩ := cutoff f
  obtain ⟨m,hm⟩ := exists_nat_gt R
  refine ⟨m,⟨(m:ℚ),by simp⟩,fun x => ?_⟩
  obtain ⟨y,a,b⟩ := h x
  exact ⟨y,a.trans hm,b⟩

theorem chart {J T : Type} [Finite J] {k : J → ℕ} {r : Rules J T}
    (s : Size k) (S : TestSet) (i : J) (bad : T → Prop) :
    ∃ (D : Dirs) (R : ℝ), D ∈ pts ∧ R ∈ pts ∧ TransferCE.Chart r s S i bad D R := by
  obtain ⟨D,st,rich,qD⟩ := genericQ S (stable s S)
  obtain ⟨R,qR,j⟩ := cutoffQ (fun x => Active s S (Slice.plane D x))
  let f := clip D R
  refine ⟨D,R,qD,qR,fun e a N ok few => ⟨⟨fun t => raised s S a N (f t),fun t l => slotWord s i l.val (f t),?_,?_,?_,?_,?_⟩,rfl,rfl⟩⟩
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
    have cov (x : Tri) : coverPoint s S (range (fun t => mainWord s S a (f t))) (Slice.plane D x) := by
      obtain ⟨y,hy,m⟩ := j x
      refine ⟨mainWord s S a (f y),⟨y,rfl⟩,?_,?_⟩
      · rw [show f y = Slice.plane D y by simp [f,clip,hy]]
        exact fun h u => Iff.of_eq (congrFun m (some (h,u)))
      · rw [show f y = Slice.plane D y by simp [f,clip,hy]]
        exact Iff.of_eq (congrFun m none)
    constructor
    · intro h hh k hk l hl v
      obtain ⟨t,b⟩ := rich h hh k hk l hl v
      exact ⟨_,cov t,b⟩
    · intro v hv
      obtain ⟨t,b⟩ := st v hv
      exact ⟨_,cov t,b⟩

open ExactRequest GridCode.Tape GridCode.Tape.Effective
variable {P : ℕ → Prop} (u : Plan P) (s : Size u.k) (S : TestSet)
variable {D : Dirs} {R : ℝ}

theorem confirmedQ (draw : TransferCE.Chart u.law s S 0 u.mark D R) :
    ∃ p N A, ∀ x, P x → ∃ b : Drawing (u.fixedSpec s S) (request p x) Slice.Tri,
      range (fun y => (b.b y,b.g y)) = code u s S D R p N A x := by
  let a := fun h : Hist P => u.runs h.rows
  have lock : ∀ h n, ∃ q, h ≤ q ∧ ∀ l, q ≤ l → ∀ m ≤ n, (a l).val m = (a h).val m := by
    intro h n
    let q : Hist P := ⟨max h.cut n,h.rows,h.valid⟩
    exact ⟨q,⟨le_max_left _ _,fun _ _ => Iff.rfl⟩,fun l hl =>
      u.initial (fun z hz => (hl.2 z (hz.trans (le_max_right _ _))).symm)⟩
  have sc := fun j : J' u => (prime j.val).one_le
  let g := clip D R
  obtain ⟨p,N,A,pick⟩ := FullImage.select s S 0 g sc a lock
  refine ⟨p,N,A,fun x hx => ?_⟩
  let j := request p x
  let n := radius u p N x
  obtain ⟨q,pq,big,rows⟩ := MultipleRows.extend p x (max (budget n) j) hx
  have ok (v : Hist P) (hv : q ≤ v) : u.law.goal ((a v).val (u.k 0 ^ j)) ∧
      ∀ m ≤ budget n, (a v).val m = (guess u p x).val m := by
    constructor
    · refine ⟨j,(hv.2 j ((le_max_right _ _).trans big)).mp ?_,0,?_⟩
      · simp [rows,j]
      simp [Row.pos,Plan.k,Tape.scale]
    apply u.initial
    intro z hz
    rw [← hv.2 z ((hz.trans (le_max_left _ _)).trans big),rows]
  have bn : CrossReadout.span (u.k 0) j ≤ n := Nat.le_add_left _ _
  obtain ⟨v,hv,ext⟩ := pick q pq n (Nat.le_add_right _ _)
  obtain ⟨goal,eq⟩ := ok v hv
  obtain ⟨M,last⟩ := eventually_atTop.mp (u.quiet v)
  obtain ⟨t,ht,mt⟩ := ((realize s S 0 g sc bn eq ext).and (eventually_ge_atTop M)).exists
  obtain ⟨b,hb,hg⟩ := draw j (a v) t goal (fun z hz => last z (mt.trans hz))
  have same : (fun y => (b.b y,b.g y)) = whole s S 0 g j (a v) t := by rw [hb,hg]; rfl
  exact ⟨b,by rw [same]; exact ht⟩

variable [Fintype u.A]

theorem singleQ :
    ∃ (s : Size u.k) (S : TestSet) (D : Dirs) (R : ℝ),
    Prepared s S ∧ D ∈ pts ∧ R ∈ pts ∧
    ∃ p N A, let C := code u s S D R p N A
    let F := fun x => emit (u.fixedSpec s S) (request p x) (C x)
    (∀ x, (P x ↔ target (F x)) ∧ ∀ d ≥ 3, P x ↔ fixed d (F x)) ∧
    (ComputablePred (fun z : ℕ × List ℕ =>
      parse (FullImage.B (J' u) (T' u) S) Slot (request p z.1) z.2 ∈ C z.1) →
        Computable F) := by
  obtain ⟨s,S,h⟩ := prepare u.k (fun j => (prime j.val).one_le)
  obtain ⟨D,R,hD,hR,draw⟩ := chart (r := u.law) s S 0 u.mark
  obtain ⟨p,N,A,yes⟩ := confirmedQ u s S draw
  refine ⟨s,S,D,R,h,hD,hR,p,N,A,?_,fun h => machine (req_pr p).to_comp h⟩
  apply dichotomy P _ _ yes
  intro x hx
  simpa [request] using (u.models s S h.ready h.anchors (request p x)).2.mpr hx

#print axioms chart
#print axioms singleQ
end RationalSetup
end

