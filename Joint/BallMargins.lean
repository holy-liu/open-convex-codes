import BallNets

/-! # From geometric margins to finite, one-sided observations

Each test accepts just a closed rational ball contained in a label.
At any stage a subset of the true answers suffices on the left of a step.
On the right, the full finite set of true answers always suffices.
-/
open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}

def Safe (V : Set (Space d)) (b : NeuralCode.Ball) : Prop :=
  closedBall (NeuralCode.center d b) (rad b.2.2) ⊆ V

def probe (d s n : ℕ) (a : Vertex) : NeuralCode.Ball :=
  (resolution d s n,a,level s n)

def Honest (U : Fin l → Set (Space d)) (R s n : ℕ) (u : Mask) :=
  ∀ i : Fin l, ∀ a ∈ nodes d R s n, u i.val a = true → Safe (U i) (probe d s n a)

def Full (U : Fin l → Set (Space d)) (R s n : ℕ) (u : Mask) :=
  ∀ i : Fin l, ∀ a ∈ nodes d R s n, Safe (U i) (probe d s n a) → u i.val a = true

theorem clearance {V : Set (Space d)} (h : Vᶜ.Nonempty) {a : Vertex}
    (q : Safe V (probe d s n a)) : 4 * gap s n ≤ Margin.val V (ptAt d s n a) := by
  rw [gap,show 4 * (rad (level s n) / 4) = rad (level s n) by ring]
  refine le_min ?_ ((le_infDist h).mpr ?_)
  · unfold rad
    exact div_le_self zero_le_one (by simp)
  intro y hy
  by_contra! t
  exact hy (q (mem_closedBall.mpr (by rw [dist_comm]; exact t.le)))

theorem Honest.deep (q : Honest U R s n u) (pr : ∀ i, (U i)ᶜ.Nonempty)
    {i : Fin l} {x : Space d} (hx : cell R s n u i.val x) :
    3 * gap s n < Margin.val (U i) x := by
  obtain ⟨_,a,ha,t,b⟩ := hx
  have y := clearance (pr i) (q i a ha t)
  have lip : |Margin.val (U i) x - Margin.val (U i) (ptAt d s n a)| ≤ dist x (ptAt d s n a) := by
    simpa [Real.dist_eq] using (Margin.lip (U i)).dist_le_mul x (ptAt d s n a)
  linarith [(abs_le.mp lip).1]

theorem Full.near (q : Full U R s n u) {i : Fin l} {x : Space d}
    (hx : ‖x‖ ≤ (R:ℝ)+1) (v : 6 * gap s n ≤ Margin.val (U i) x) :
    ∃ a ∈ nodes d R s n, u i.val a = true ∧ dist x (ptAt d s n a) < gap s n / 2 := by
  obtain ⟨a,ha,b⟩ := dense hx s n
  refine ⟨a,ha,q i a ha ?_,b⟩
  intro y hy
  have t : dist (ptAt d s n a) y ≤ 4 * gap s n := by
    rw [dist_comm,gap,show 4 * (rad (level s n) / 4) = rad (level s n) by ring]
    exact mem_closedBall.mp hy
  apply Margin.within (x := x)
  exact (dist_triangle x (ptAt d s n a) y).trans_lt (by linarith [gap_pos s n])

theorem Full.inside (q : Full U R s n u) {i : Fin l} {x : Space d}
    (hx : ‖x‖ < (R:ℝ)+1) (v : 6 * gap s n ≤ Margin.val (U i) x) : cell R s n u i.val x := by
  obtain ⟨a,ha,b,t⟩ := q.near hx.le v
  exact ⟨hx,a,ha,b,by linarith [gap_pos s n]⟩

end BallNet
end
#print axioms BallNet.Honest.deep
#print axioms BallNet.Full.inside

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}

theorem data (h : NeuralCode.Realizes (l,L) U) :
    (∀ i, (U i)ᶜ.Nonempty) ∧ ∃ R K, Data (fun i => Margin.val (U i)) (code l L) R R K := by
  obtain ⟨op,cv,e⟩ := h
  have eqv (w : Set (Fin l)) : w ∈ code l L ↔ ∃ x, ∀ i, i ∈ w ↔ x ∈ U i := e w
  obtain ⟨x,hx⟩ := (eqv _).mp (empty l L)
  have pr (i : Fin l) : (U i)ᶜ.Nonempty := ⟨x,fun h => (hx i).mpr h⟩
  let F := fun i => Margin.val (U i)
  have eq (i : Fin l) (p : Space d) : 0 < F i p ↔ p ∈ U i := Margin.pos (op i) (pr i) p
  have ev : ∀ᶠ M : ℕ in atTop, ∀ w ∈ code l L, ∃ p : Space d, ‖p‖ ≤ (M:ℝ) ∧
      (∀ i ∈ w, 1/(M:ℝ) ≤ F i p) ∧ ∀ i ∉ w, F i p ≤ 0 := by
    apply eventually_all.mpr
    intro w
    by_cases hw : w ∈ code l L
    · obtain ⟨p,hp⟩ := (eqv w).mp hw
      have a : ∀ᶠ M : ℕ in atTop, ∀ i ∈ w, 1/(M:ℝ) ≤ F i p := by
        apply eventually_all.mpr
        intro i
        by_cases g : i ∈ w
        · filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
            (gt_mem_nhds ((eq i p).mpr ((hp i).mp g)))] with N t _
          exact le_of_lt t
        exact Eventually.of_forall fun _ hi => (g hi).elim
      filter_upwards [a,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop ‖p‖)] with M hm m _
      exact ⟨p,m,hm,fun i hi => le_of_not_gt fun l => hi ((hp i).mpr ((eq i p).mp l))⟩
    exact Eventually.of_forall fun _ hw' => (hw hw').elim
  obtain ⟨M,hM,w⟩ := ((eventually_gt_atTop (0:ℕ)).and ev).exists
  obtain ⟨K,hk,o⟩ := Margin.forbid simplex_fixed op cv pr (M+1)
  refine ⟨pr,M,K,⟨hM,hk⟩,fun _ => Margin.bounds _,fun _ => Margin.lip _,
    fun i x y _ _ => Margin.quasiconcave (cv i) (pr i) x y,w,?_⟩
  intro v hv
  exact o v (nonempty_iff_ne_empty.mpr (fun z => hv (z.symm ▸ empty l L)))
    (fun p e => hv ((eqv _).mpr ⟨p,fun i => (Set.ext_iff.mp e i).symm⟩))

theorem val_gap (s n : ℕ) : 4 * gap s n = 1 / ((s:ℝ) + 2)^(n+1) := by
  have h : 0 < scale s n := by unfold scale; positivity
  have e : (level s n:ℝ) + 1 = scale s n := by
    exact_mod_cast (show level s n + 1 = scale s n by unfold level; omega)
  rw [gap,rad,e,scale]
  push_cast
  ring

theorem next_gap (s n : ℕ) : ((s:ℝ)+2) * gap s (n+1) = gap s n := by
  apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
  rw [mul_left_comm,val_gap,val_gap,pow_succ _ (n+1)]
  field_simp

theorem start_gap {R s : ℕ} (a : 0 < R) (b : 2 * R ≤ s) : 6 * gap s 0 ≤ 1 / (R:ℝ) := by
  have u := val_gap s 0
  rw [Nat.zero_add,pow_one] at u
  have v : 2 * (R:ℝ) ≤ s := by exact_mod_cast b
  rw [show 6 * gap s 0 = 3/2 * (4 * gap s 0) by ring,u]
  field_simp
  linarith

end BallNet
end
#print axioms BallNet.data
#print axioms BallNet.next_gap

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}

variable {K : ℕ}

theorem fill (a : Data (fun i => Margin.val (U i)) (code l L) R R K)
    (pr : ∀ i, (U i)ᶜ.Nonempty) (b : Honest U R s n u) (c : Full U R s (n+1) v) :
    Fill d l R s n u v := by
  intro i x y hx hy
  have t : 6 * gap s (n+1) ≤ 3 * gap s n := by
    nlinarith [next_gap s n, mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (gap_pos s (n+1)).le]
  apply c.inside
  · have m := (convex_ball (0:Space d) ((R:ℝ)+1)).midpoint_mem
      (show x ∈ ball (0:Space d) ((R:ℝ)+1) by simpa using hx.1)
      (show y ∈ ball (0:Space d) ((R:ℝ)+1) by simpa using hy.1)
    simpa using m
  · rw [midpoint_eq_smul_add,invOf_eq_inv,smul_add]
    exact (t.trans (le_min (b.deep pr hx).le (b.deep pr hy).le)).trans
      (a.shape i x y (2:ℝ)⁻¹ (2:ℝ)⁻¹ (by norm_num) (by norm_num) (by norm_num))

theorem omit_word (a : Data (fun i => Margin.val (U i)) (code l L) R R K)
    (pr : ∀ i, (U i)ᶜ.Nonempty) (k : 3 * K ≤ s)
    (b : Honest U R s n u) (c : Full U R s (n+1) v) : Omit d l R s n L u v := by
  intro w hw x hx g
  obtain ⟨i,hi,m⟩ := a.absent w hw x hx.le (2*gap s n) (by have := gap_pos s n; positivity)
    (fun j hj => lt_trans (by linarith [gap_pos s n] : 2 * gap s n < 3 * gap s n)
      (b.deep pr (g j hj)))
  refine ⟨i,hi,c.inside hx ?_⟩
  have k' : 3 * (K:ℝ) ≤ s := by exact_mod_cast k
  have k0 : (0:ℝ) < K := by exact_mod_cast a.positive.2
  apply le_of_mul_le_mul_left _ k0
  refine le_trans ?_ m
  nlinarith [next_gap s n, mul_le_mul_of_nonneg_right k' (gap_pos s (n+1)).le, gap_pos s (n+1)]

theorem keep (a : Data (fun i => Margin.val (U i)) (code l L) R R K)
    (pr : ∀ i, (U i)ᶜ.Nonempty) (r : 2 * R ≤ s)
    (b : Full U R s 0 u) (c : Honest U R s n v) : Keep d l R s n L u v := by
  intro w hw
  obtain ⟨x,hx,m,z⟩ := a.present w hw
  refine ⟨x,hx,?_,?_⟩
  · intro i hi
    obtain ⟨p,hp,e,t⟩ := b.near (hx.trans (lt_add_one _).le) ((start_gap a.positive.1 r).trans (m i hi))
    exact ⟨p,hp,e,t.le⟩
  · intro i hi f
    exact (z i hi).not_gt ((show 0 < 3 * gap s n by have := gap_pos s n; positivity).trans (c.deep pr f))

def Sufficient (U : Fin l → Set (Space d)) (R s : ℕ) (L : Words) :=
  (∀ n u v, Honest U R s n u → Full U R s (n+1) v → Step d l R s n L u v) ∧
  (∀ n u v, Full U R s 0 u → Honest U R s n v → Keep d l R s n L u v)

theorem sufficient (h : NeuralCode.Realizes (l,L) U) : ∃ R s, Sufficient U R s L := by
  obtain ⟨pr,R,K,a⟩ := data h
  exact ⟨R,2*R+3*K,fun _ _ _ b c => ⟨fill a pr b c,omit_word a pr (by omega) b c⟩,
    fun _ _ _ => keep a pr (by omega)⟩

end BallNet
end
#print axioms BallNet.fill
#print axioms BallNet.omit_word
#print axioms BallNet.keep
#print axioms BallNet.sufficient

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}

def completePlan (U : Fin l → Set (Space d)) (s : ℕ) : Plan :=
  fun n i a => decide (∃ j : Fin l, j.val = i ∧ Safe (U j) (probe d s n a))

theorem completePlan_honest (U : Fin l → Set (Space d)) (R s n : ℕ) :
    Honest U R s n (completePlan U s n) := by
  intro i a _ h
  obtain ⟨j,e,b⟩ := of_decide_eq_true h
  exact Fin.ext e ▸ b

theorem completePlan_full (U : Fin l → Set (Space d)) (R s n : ℕ) :
    Full U R s n (completePlan U s n) :=
  fun i _ _ h => decide_eq_true ⟨i,rfl,h⟩

theorem Sufficient.valid (h : Sufficient U R s L) : Valid d l R s L (completePlan U s) :=
  fun n => ⟨h.1 n _ _ (completePlan_honest U R s n) (completePlan_full U R s (n+1)),
    h.2 n _ _ (completePlan_full U R s 0) (completePlan_honest U R s n)⟩

theorem ordinary (d l : ℕ) (L : Words) :
    NeuralCode.Ordinary d (l,L) ↔ ∃ R s p, Valid d l R s L p := by
  constructor
  · rintro ⟨U,h⟩
    obtain ⟨R,s,q⟩ := sufficient h
    exact ⟨R,s,_,q.valid⟩
  · rintro ⟨R,s,p,h⟩
    exact ⟨_,h.realizes⟩

end BallNet
end
#print axioms BallNet.ordinary

