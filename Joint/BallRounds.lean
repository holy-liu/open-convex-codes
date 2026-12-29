import BallGrid

/-! # Why rational rounds always suffice

There is numerical slack on every positive test. We may use all true
answers at the next level, without ever deciding when they have arrived.
-/
open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}

variable {K : ℕ}

theorem changes (V : Set (Space d)) (x y : Space d) :
    Margin.val V x ≤ Margin.val V y + dist y x := by
  have m : |Margin.val V y - Margin.val V x| ≤ dist y x := by
    simpa [Real.dist_eq] using (Margin.lip V).dist_le_mul y x
  linarith [(abs_le.mp m).1]

theorem Full.mark (f : Full U R s n v) (i : Fin l) {c : Vertex} (hc : c ∈ nodes d R s n)
    (q : 4 * gap s n < Margin.val (U i) (ptAt d s n c)) : v i.val c = true := by
  apply f i c hc
  intro x hx
  apply Margin.within (x := ptAt d s n c)
  refine lt_of_le_of_lt ?_ q
  rw [dist_comm,gap,show 4 * (rad (level s n) / 4) = rad (level s n) by ring]
  exact mem_closedBall.mp hx

theorem glue (a : Data (fun i => Margin.val (U i)) (code l L) R R K)
    (pr : ∀ i, (U i)ᶜ.Nonempty) (h : Honest U R s n u) (f : Full U R s (n+1) v)
    (i : Fin l) : Glue d R s n u v i.val := by
  intro x hx ux y hy uy c hc m
  have b : 4 * gap s n ≤ Margin.val (U i) (midpoint ℝ (ptAt d s n x) (ptAt d s n y)) := by
    rw [midpoint_eq_smul_add,invOf_eq_inv,smul_add]
    exact (le_min (clearance (pr i) (h i x hx ux)) (clearance (pr i) (h i y hy uy))).trans
      (a.shape i _ _ (2:ℝ)⁻¹ (2:ℝ)⁻¹ (by norm_num) (by norm_num) (by norm_num))
  apply f.mark i hc
  have m' := b.trans (changes _ _ (ptAt d s (n+1) c))
  linarith [halves s n]

theorem extra (a : Data (fun i => Margin.val (U i)) (code l L) R R K)
    (pr : ∀ i, (U i)ᶜ.Nonempty) (k : 3*K ≤ s) (h : Honest U R s n u)
    (f : Full U R s (n+1) v) : ∀ w ∉ code l L, Extra d R s n u v w := by
  intro w hw c hc e g
  let y := ptAt d s (n+1) c
  have near (i) (hi : i ∈ w) : 2 * gap s n < Margin.val (U i) y := by
    obtain ⟨x,hx,ux,b⟩ := g i hi
    have q := (clearance (pr i) (h i x hx ux)).trans (changes _ _ y)
    change dist y _ < _ at b
    linarith
  obtain ⟨i,hi,m⟩ := a.absent w hw y e (2*gap s n) (by have := gap_pos s n; positivity) near
  refine ⟨i,hi,f.mark i hc ?_⟩
  have k' : 3 * (K:ℝ) ≤ s := by exact_mod_cast k
  have k0 : (0:ℝ) < K := by exact_mod_cast a.positive.2
  apply lt_of_mul_lt_mul_left _ k0.le
  refine lt_of_lt_of_le ?_ m
  have g0 := gap_pos s (n+1)
  nlinarith [next_gap s n, mul_le_mul_of_nonneg_right k' g0.le]

end BallNet
end
#print axioms BallNet.glue
#print axioms BallNet.extra

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {U : Fin l → Set (Space d)} {u v : Mask}

variable {K : ℕ}

theorem initial_space {R s : ℕ} (a : 0 < R) (b : 2 * R ≤ s) : 8 * gap s 0 ≤ 1 / (R:ℝ) := by
  have u := val_gap s 0
  rw [Nat.zero_add,pow_one] at u
  have v : 2 * (R:ℝ) ≤ s := by exact_mod_cast b
  rw [show 8 * gap s 0 = 2 * (4 * gap s 0) by ring,u]
  field_simp
  linarith

theorem retain (a : Data (fun i => Margin.val (U i)) (code l L) R R K)
    (pr : ∀ i, (U i)ᶜ.Nonempty) (r : 2*R ≤ s)
    (f : Full U R s 0 u) (h : Honest U R s n v) : Retain d l R s n L u v := by
  intro w hw
  obtain ⟨x,hx,m,z⟩ := a.present w hw
  have t : (1:ℝ) ≤ R := by exact_mod_cast a.positive.1
  obtain ⟨c,hc,e,q⟩ := inside_net t (lt_add_one (R:ℝ)).le hx s (n+1)
  let y := ptAt d s (n+1) c
  change dist x y < _ at q
  have b := shrinks s (Nat.zero_le (n+1))
  have d' := initial_space a.positive.1 r
  refine ⟨c,hc,e,?_,?_⟩
  · intro i hi
    have v0 := (d'.trans (m i hi)).trans (changes _ _ y)
    have v1 : 6 * gap s 0 ≤ Margin.val (U i) y := by
      rw [dist_comm] at q
      linarith [gap_pos s 0]
    obtain ⟨j,hj,u',q'⟩ := f.near (e.trans (lt_add_one _).le) v1
    exact ⟨j,hj,u',q'.le⟩
  · intro i hi hy
    have a' := (h.deep pr hy).trans_le (changes _ _ x)
    have z' := z i hi
    change 3 * gap s n < Margin.val (U i) x + dist x y at a'
    linarith [halves s n,gap_pos s n]

def Adequate (U : Fin l → Set (Space d)) (R s : ℕ) (L : Words) :=
  (∀ n u v, Honest U R s n u → Full U R s (n+1) v → Forward d l R s n L u v) ∧
  (∀ n u v, Full U R s 0 u → Honest U R s n v → Retain d l R s n L u v)

theorem adequate (h : NeuralCode.Realizes (l,L) U) : ∃ R s, Adequate U R s L := by
  obtain ⟨pr,R,K,a⟩ := data h
  exact ⟨R,2*R+3*K,fun _ _ _ b c => ⟨glue a pr b c,extra a pr (by omega) b c⟩,
    fun _ _ _ => retain a pr (by omega)⟩

theorem Adequate.pass (h : Adequate U R s L) : Pass d l R s L (completePlan U s) :=
  fun n => ⟨h.1 n _ _ (completePlan_honest U R s n) (completePlan_full U R s (n+1)),
    h.2 n _ _ (completePlan_full U R s 0) (completePlan_honest U R s n)⟩

theorem ordinary_grid (d l : ℕ) (L : Words) :
    NeuralCode.Ordinary d (l,L) ↔ ∃ R s p, Pass d l R s L p := by
  constructor
  · rintro ⟨U,h⟩
    obtain ⟨R,s,q⟩ := adequate h
    exact ⟨R,s,_,q.pass⟩
  · rintro ⟨R,s,p,h⟩
    exact ⟨_,h.valid.realizes⟩

end BallNet
end
#print axioms BallNet.adequate
#print axioms BallNet.ordinary_grid

