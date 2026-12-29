import BallMargins

/-! # Checking consecutive rounds using only rational grid points

Inside a closed ball we move slightly toward the origin before rounding.
This keeps even the witnesses on its boundary within the cutoff.
-/
open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}

theorem tiny (s n : ℕ) : gap s n ≤ 1 := by
  have t : rad (level s n) ≤ 1 := div_le_self zero_le_one (by simp)
  rw [gap]
  linarith

theorem halves (s n : ℕ) : 2 * gap s (n+1) ≤ gap s n := by
  nlinarith [next_gap s n, mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (gap_pos s (n+1)).le]

theorem shrinks (s : ℕ) : Antitone (gap s) :=
  antitone_nat_of_succ_le fun n => by linarith [halves s n,gap_pos s (n+1)]

theorem quarter_fine (d s n : ℕ) : eps d (resolution d s n) < gap s n / 4 := by
  have h : 0 < scale s n := by unfold scale; positivity
  have e : (level s n:ℝ) + 1 = scale s n := by
    exact_mod_cast (show level s n + 1 = scale s n by unfold level; omega)
  rw [eps,size,gap,rad,e,resolution]
  push_cast
  have t : (0:ℝ) < scale s n := by exact_mod_cast h
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

theorem quarter {x : Space d} (b : ‖x‖ ≤ (R:ℝ)+1) (s n : ℕ) :
    ∃ a ∈ nodes d R s n, dist x (ptAt d s n a) < gap s n / 4 := by
  let m := resolution d s n
  have h : ‖x‖ ≤ ((R+1 : ℕ):ℝ)+m := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨a,y,z⟩ := grid_pt.mp ((mesh d (R+1)).member m x)
  refine ⟨a,y,?_⟩
  change dist x (RatTest.point d m a) < _
  rw [z,dist_comm]
  exact (near _ _ _ _ h).trans_lt (quarter_fine d s n)


theorem inside_net {x : Space d} {T : ℝ} (a : 1 ≤ T) (b : T ≤ (R:ℝ)+1)
    (hx : ‖x‖ ≤ T) (s n : ℕ) :
    ∃ c ∈ nodes d R s n, ‖ptAt d s n c‖ ≤ T ∧ dist x (ptAt d s n c) < gap s n / 2 := by
  let r := gap s n / 4
  have hr : 0 < r := by unfold r; have := gap_pos s n; positivity
  have hT : 0 < T := by linarith
  have rt : r ≤ T := by unfold r; linarith [tiny s n]
  let u := r / T
  have hu : 0 ≤ u := by unfold u; positivity
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr ((div_le_one hT).mpr rt)
  have e : u * T = r := div_mul_cancel₀ _ hT.ne'
  let y := (1-u) • x
  have hy : ‖y‖ ≤ T - r := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg h1]
    exact (mul_le_mul_of_nonneg_left hx h1).trans (by linarith)
  have hxy : dist x y ≤ r := by
    have m : x-y = u • x := by unfold y; module
    rw [dist_eq_norm,m,norm_smul,Real.norm_of_nonneg hu]
    exact (mul_le_mul_of_nonneg_left hx hu).trans_eq e
  obtain ⟨c,hc,q⟩ := quarter (hy.trans (by linarith : T - r ≤ (R:ℝ)+1)) s n
  change dist y (ptAt d s n c) < r at q
  refine ⟨c,hc,?_,?_⟩
  · have k := norm_sub_norm_le (ptAt d s n c) y
    rw [dist_comm,dist_eq_norm] at q
    linarith
  · exact (dist_triangle x y _).trans_lt (by unfold r at *; linarith)

end BallNet
end
#print axioms BallNet.inside_net

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}

def Glue (d R s n : ℕ) (u v : Mask) (i : ℕ) : Prop :=
  ∀ a ∈ nodes d R s n, u i a = true →
  ∀ b ∈ nodes d R s n, u i b = true →
  ∀ c ∈ nodes d R s (n+1),
    dist (ptAt d s (n+1) c) (midpoint ℝ (ptAt d s n a) (ptAt d s n b)) < 2 * gap s n →
    v i c = true

def Near (d R s n : ℕ) (u : Mask) (i : ℕ) (c : Vertex) : Prop :=
  ∃ a ∈ nodes d R s n, u i a = true ∧ dist (ptAt d s (n+1) c) (ptAt d s n a) < 2 * gap s n

def Extra (d R s n : ℕ) (u v : Mask) (w : Set (Fin l)) : Prop :=
  ∀ c ∈ nodes d R s (n+1), ‖ptAt d s (n+1) c‖ ≤ (R:ℝ)+1 →
    (∀ i ∈ w, Near d R s n u i.val c) → ∃ i ∉ w, v i.val c = true

def Seen (d R s n : ℕ) (u v : Mask) (w : Set (Fin l)) : Prop :=
  ∃ c ∈ nodes d R s (n+1), ‖ptAt d s (n+1) c‖ ≤ (R:ℝ) ∧
    (∀ i ∈ w, core R s u i.val (ptAt d s (n+1) c)) ∧
    (∀ i ∉ w, ¬cell R s n v i.val (ptAt d s (n+1) c))

def Forward (d l R s n : ℕ) (L : Words) (u v : Mask) :=
  (∀ i : Fin l, Glue d R s n u v i.val) ∧
  (∀ w ∉ code l L, Extra d R s n u v w)

def Retain (d l R s n : ℕ) (L : Words) (u v : Mask) :=
  ∀ w ∈ code l L, Seen d R s n u v w

def Pass (d l R s : ℕ) (L : Words) (p : Plan) : Prop :=
  ∀ n, Forward d l R s n L (p n) (p (n+1)) ∧ Retain d l R s n L (p 0) (p n)

theorem Forward.step (h : Forward d l R s n L u v) : Step d l R s n L u v := by
  have sm := halves s n
  have q := gap_pos s (n+1)
  constructor
  · rintro i x y ⟨hx,a,ha,ua,xa⟩ ⟨hy,b,hb,ub,yb⟩
    have m : ‖midpoint ℝ x y‖ < (R:ℝ)+1 := by
      have f := (convex_ball (0:Space d) ((R:ℝ)+1)).midpoint_mem
        (show x ∈ ball (0:Space d) ((R:ℝ)+1) by simpa using hx)
        (show y ∈ ball (0:Space d) ((R:ℝ)+1) by simpa using hy)
      simpa using f
    obtain ⟨c,hc,t⟩ := dense m.le s (n+1)
    refine ⟨m,c,hc,h.1 i a ha ua b hb ub c hc ?_,by linarith⟩
    apply (dist_triangle _ (midpoint ℝ x y) _).trans_lt
    rw [dist_comm] at t
    linarith [dist_midpoint_midpoint_le x y (ptAt d s n a) (ptAt d s n b)]
  · intro w hw x hx b
    obtain ⟨c,hc,e,t⟩ := inside_net (by simp : 1 ≤ (R:ℝ)+1) le_rfl hx.le s (n+1)
    have z (i) (hi : i ∈ w) : Near d R s n u i.val c := by
      obtain ⟨_,a,ha,b',t'⟩ := b i hi
      refine ⟨a,ha,b',?_⟩
      rw [dist_comm] at t
      exact (dist_triangle _ x _).trans_lt (by linarith)
    obtain ⟨i,hi,r⟩ := h.2 w hw c hc e z
    exact ⟨i,hi,hx,c,hc,r,by linarith⟩

theorem Retain.keep (h : Retain d l R s n L u v) : Keep d l R s n L u v := by
  intro w hw
  obtain ⟨c,_,e⟩ := h w hw
  exact ⟨_,e⟩

theorem Pass.valid (h : Pass d l R s L p) : Valid d l R s L p :=
  fun n => ⟨(h n).1.step,(h n).2.keep⟩

end BallNet
end
#print axioms BallNet.Pass.valid

