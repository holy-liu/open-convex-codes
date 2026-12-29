import BallPrefixes
import SupportTest

/-! # Enumerating verified inner balls

A closed rational ball is contained in an enumerated open set exactly
when a finite sublist of the enumeration covers it. This step uses real
quantifier elimination only with the dimension held fixed.
-/
open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}
open PositiveInfo RealDec
variable {A : ℕ → Prop} {V' : Set (Space d)}
variable {X D Ω : Type} [Primcodable X] [Primcodable D]

abbrev Ball := NeuralCode.Ball

theorem test_points {P : X → Space d → Prop}
    (test : ∀ {D Ω : Type} [Primcodable D] (M : RingData D Ω) (z : Fin d → D),
      Q M (fun x w => P x (SampleAccess.vec (fun i => M.ev w (z i))))) :
    PrimrecPred fun x => ∀ y, P x y := by
  have t : PrimrecPred fun x => ∀ y : Fin d → ℝ, P x (SampleAccess.vec y) := by
    apply finite_test
    exact test
  exact t.of_eq fun _ => ⟨fun h y => h (fun i => y i),fun h y => h (SampleAccess.vec y)⟩

theorem point_dist (M : RingData D Ω) (z : Fin d → D) {b : X → Ball} (p : Primrec b) :
    V M (fun a w => dist (SampleAccess.vec (fun i => M.ev w (z i))) (NeuralCode.center d (b a)) ^ 2) := by
  let f := fun i : Fin d => (RealDec.V.var M (z i)).sub (SampleAccess.axis_val M
    ((Primrec.fst.comp p).pair (Primrec.fst.comp (Primrec.snd.comp p))) i)
  apply (RealDec.V.sum (fun i => (f i).mul (f i))).congr
  intro a w
  simp [EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs,← sq,SampleAccess.vec]
  rfl

theorem within_closed (M : RingData D Ω) (z : Fin d → D) {b : X → Ball} (p : Primrec b) :
    Q M (fun a w => dist (SampleAccess.vec (fun i => M.ev w (z i))) (NeuralCode.center d (b a)) ≤
      rad (b a).2.2) := by
  have r := RealDec.V.rad M (Primrec.snd.comp (Primrec.snd.comp p))
  apply ((point_dist M z p).le (r.mul r)).congr
  intro a w
  rw [← sq,sq_le_sq₀ dist_nonneg (by unfold rad; positivity)]

theorem within_open (M : RingData D Ω) (z : Fin d → D) {b : X → Ball} (p : Primrec b) :
    Q M (fun a w => dist (SampleAccess.vec (fun i => M.ev w (z i))) (NeuralCode.center d (b a)) <
      rad (b a).2.2) := by
  have r := RealDec.V.rad M (Primrec.snd.comp (Primrec.snd.comp p))
  apply ((point_dist M z p).lt (r.mul r)).congr
  intro a w
  rw [← sq,sq_lt_sq₀ dist_nonneg (by unfold rad; positivity)]

def Covers (d : ℕ) (t : Ball × List Ball) : Prop :=
  ∀ x : Space d, dist x (NeuralCode.center d t.1) ≤ rad t.1.2.2 →
    ∃ b ∈ t.2, dist x (NeuralCode.center d b) < rad b.2.2

theorem covers_pr (d : ℕ) : PrimrecPred (Covers d) := by
  unfold Covers
  apply test_points
  intro D Ω inst M z
  exact (within_closed M z .fst).imp (Q.anyList .snd (within_open M z .snd))

end BallNet
end
#print axioms BallNet.covers_pr

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}
open PositiveInfo RealDec
variable {A : ℕ → Prop} {V' : Set (Space d)}
variable {X D Ω : Type} [Primcodable X] [Primcodable D]

theorem safe_pos (h : OpenIn A V') : Pos A (Safe V') := by
  obtain ⟨P,t,e⟩ := h
  apply ((t.every (Primrec.snd (α := Ball) (β := List Ball))).and (Pos.prim (covers_pr d))).ex.congr
  intro b
  constructor
  · rintro ⟨L,hL,g⟩ x hx
    obtain ⟨c,hc,m⟩ := g x (mem_closedBall.mp hx)
    exact (e x).mpr ⟨c,hL c hc,m⟩
  intro hb
  let S := {c | P c}
  let B := fun c : Ball => Metric.ball (NeuralCode.center d c) (rad c.2.2)
  let D := closedBall (NeuralCode.center d b) (rad b.2.2)
  have cov : D ⊆ ⋃ c ∈ S, B c := by
    intro x hx
    obtain ⟨c,hc,m⟩ := (e x).mp (hb hx)
    exact mem_iUnion₂.mpr ⟨c,hc,m⟩
  have compact : IsCompact D := isCompact_closedBall _ _
  obtain ⟨s,ss,fs,t⟩ := compact.elim_finite_subcover_image (fun _ _ => isOpen_ball) cov
  refine ⟨fs.toFinset.toList,fun c hc => ss (by simpa using hc),?_⟩
  intro x hx
  obtain ⟨c,hc,m⟩ := mem_iUnion₂.mp (t (mem_closedBall.mpr hx))
  exact ⟨c,by simpa using hc,m⟩

theorem open_of_safe (op : IsOpen V') (s : Pos A (Safe V')) : OpenIn A V' := by
  refine ⟨_,s,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨ε,a,b⟩ := isOpen_iff.mp op x hx
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos a)
    have r : 0 < rad k := by unfold rad; positivity
    obtain ⟨n,v,t⟩ := SampleAccess.rational_near x r
    let c : Ball := (n,v,k)
    change dist (NeuralCode.center d c) x < rad k at t
    change rad k < ε / 2 at hk
    refine ⟨c,?_,(dist_comm _ _).trans_lt t⟩
    intro y hy
    have z : dist y (NeuralCode.center d c) ≤ rad k := mem_closedBall.mp hy
    exact b (mem_ball.mpr ((dist_triangle _ (NeuralCode.center d c) _).trans_lt (by linarith)))
  · rintro ⟨c,hc,m⟩
    exact hc (mem_closedBall.mpr m.le)

theorem open_iff_safe (op : IsOpen V') : OpenIn A V' ↔ Pos A (Safe V') :=
  ⟨safe_pos,open_of_safe op⟩

def LabelSafe (U : Fin l → Set (Space d)) (x : ℕ × Ball) :=
  ∃ i : Fin l, i.val = x.1 ∧ Safe (U i) x.2

theorem labels_pos (h : ∀ i, OpenIn A (U i)) : Pos A (LabelSafe U) := by
  unfold LabelSafe
  exact Pos.some fun i => (Pos.prim (Primrec.eq.comp (.const i.val) .fst)).and
    ((safe_pos (h i)).pre .snd)

end BallNet
end
#print axioms BallNet.open_iff_safe
#print axioms BallNet.labels_pos

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}
open PositiveInfo RealDec
variable {A : ℕ → Prop} {V' : Set (Space d)}
variable {X D Ω : Type} [Primcodable X] [Primcodable D]

variable {z : Fin d → D}

theorem within_cell (M : RingData D Ω) (z : Fin d → D) {N : X → ℕ}
    (nn : Primrec N) {w : X → Mask} (v : MaskPR w) (R s i : ℕ) :
    Q M (fun a k => cell R s (N a) (w a) i (SampleAccess.vec (fun j => M.ev k (z j)))) := by
  have q : Q M (fun _ : X => fun k => ‖SampleAccess.vec (fun j => M.ev k (z j))‖ < (R:ℝ)+1) := by
    simpa only [show NeuralCode.center d (0,[],0) = 0 from pt0 d 0,dist_zero_right] using
      (point_dist M z (Primrec.const (α := X) (0,[],0))).lt
        (((RealDec.V.nat M (.const R)).add (.one M)).mul ((RealDec.V.nat M (.const R)).add (.one M))) |>.congr
        (T := fun _ k => dist (SampleAccess.vec (fun j => M.ev k (z j)))
          (NeuralCode.center d (0,[],0)) < (R:ℝ)+1) (by
            intro a k
            rw [← sq,sq_lt_sq₀ dist_nonneg (by positivity)])
  refine q.and (Q.anyList (nodes_pr (.const d) (.const R) (.const s) nn)
    (P := fun a k => w a.1 i a.2 = true ∧ dist (SampleAccess.vec (fun j => M.ev k (z j)))
      (ptAt d s (N a.1) a.2) < gap s (N a.1)) ?_)
  refine (Q.discrete M ((v.pre .fst).read (.const i) .snd)).and ?_
  have p := probe_pr (.const d) (.const s) (nn.comp (Primrec.fst (β := Vertex))) .snd
  have h := (RealDec.V.rad M (level_pr (.const s) (nn.comp (Primrec.fst (β := Vertex))))).div
    (RealDec.V.nat M (.const 4))
  apply ((point_dist M z p).lt (h.mul h)).congr
  intro a k
  rw [← sq,sq_lt_sq₀ dist_nonneg (by unfold rad; positivity)]
  norm_num
  rfl

abbrev Test := Ball × ℕ × List Bool

def Contained (d l R s i : ℕ) (a : Test) :=
  ∀ x : Space d, dist x (NeuralCode.center d a.1) ≤ rad a.1.2.2 →
    cell R s a.2.1 (decode d l R s (slice a.2.2) a.2.1) i x

theorem contained_pr (d l R s i : ℕ) : PrimrecPred (Contained d l R s i) := by
  unfold Contained
  have n := Primrec.fst.comp (Primrec.snd (α := Ball) (β := ℕ × List Bool))
  have f := Primrec.snd.comp (Primrec.snd (α := Ball) (β := ℕ × List Bool))
  have h := decode_pr (.const d) (.const l) (.const R) (.const s) n f
  apply test_points
  intro D Ω inst M z
  exact (within_closed M z .fst).imp (within_cell M z n h R s i)

end BallNet
end
#print axioms BallNet.contained_pr

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}
open PositiveInfo RealDec
variable {A : ℕ → Prop} {V' : Set (Space d)}
variable {X D Ω : Type} [Primcodable X] [Primcodable D]

open RealizationDegrees NeuralCode
variable {g : ℕ → Bool}

theorem Valid.caught (h : Valid d l R s L p) (i : Fin l) {b : Ball}
    (hb : Safe (d := d) (BallNet.region R s p i.val) b) :
    ∃ n, ∀ x : Space d, dist x (NeuralCode.center d b) ≤ rad b.2.2 → cell R s n (p n) i.val x := by
  let J (n : ℕ) := {x : Space d | cell R s n (p n) i.val x}
  have t := isCompact_closedBall (NeuralCode.center d b) (rad b.2.2)
  obtain ⟨n,hn⟩ := t.elim_directed_cover J (fun n => cell_open d R s n _ _)
    (fun _ hx => mem_iUnion.mpr (hb hx)) (h.mono i).directed_le
  exact ⟨n,fun _ hx => hn (mem_closedBall.mpr hx)⟩

theorem named_region (h : Pass d l R s L (decode d l R s g)) (a : Palette A g) (i : Fin l) :
    OpenIn A (BallNet.region (d := d) R s (decode d l R s g) i.val) := by
  apply open_of_safe (region_open ..)
  have n := Primrec.fst.comp (Primrec.snd (α := Ball) (β := ℕ × List Bool))
  have f := Primrec.snd.comp (Primrec.snd (α := Ball) (β := ℕ × List Bool))
  have en := enough_pr (.const d) (.const l) (.const R) (.const s) n (listP f)
  have t := ((PathCodes.follows_pos a).1.pre f).and ((PositiveInfo.Pos.prim en).and
    (PositiveInfo.Pos.prim (contained_pr d l R s i.val)))
  apply t.ex.congr
  intro b
  constructor
  · rintro ⟨⟨m,H⟩,hf,e,q⟩ x hx
    have b' := q x (mem_closedBall.mp hx)
    change cell R s m (decode d l R s (slice H) m) i.val x at b'
    rw [Enough.agree e hf] at b'
    exact ⟨m,b'⟩
  intro hb
  obtain ⟨m,q⟩ := h.valid.caught i hb
  obtain ⟨k,e⟩ := (eventually_enough d l R s m).exists
  have e' : Enough d l R s m (PathCodes.initial g k).length := by simpa using e
  refine ⟨(m,PathCodes.initial g k),initial g k,e',?_⟩
  intro x hx
  change cell R s m (decode d l R s (slice (PathCodes.initial g k)) m) i.val x
  rw [e'.agree (initial g k)]
  exact q x hx

theorem model_of_branch (h : NeuralCode.Branch (Accept d l R s L) g) (a : Palette A g) :
    ModelIn A d (l,L) :=
  ⟨_,(accept_iff.mp h).valid.realizes,named_region (accept_iff.mp h) a⟩

end BallNet
end
#print axioms BallNet.named_region
#print axioms BallNet.model_of_branch

