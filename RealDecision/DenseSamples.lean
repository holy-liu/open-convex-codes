import VectorNames
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Inner certificates for an open convex set from dense samples -/
open RealInnerProductSpace Set Metric QuantCover.Lattice
open scoped Classical
noncomputable section
namespace SampleAccess

variable {d : ℕ} {U : Set (Space d)} {c : Space d} {r : ℝ}

/-- The active points need only be dense in the open set. They are not
required to be rational, or to enumerate all rational members. -/
def Samples (U : Set (Space d)) : Prop :=
  ∃ x : ℕ → Space d, OrbitRead.computablePoints x ∧
    ∃ A : ℕ → Prop, REPred A ∧ (∀ j, A j → x j ∈ U) ∧ U ⊆ closure (x '' {j | A j})

/-- Strict support in every unit direction puts the ball inside the set.
Nonemptiness handles the zero-dimensional case. -/
theorem inside (op : IsOpen U) (cv : Convex ℝ U) (ne : U.Nonempty)
    (h : ∀ u : Space d, ‖u‖ = 1 → ∃ z ∈ U, r < ⟪u,z-c⟫) :
    ball c r ⊆ U := by
  intro y hy
  by_contra bad
  obtain ⟨f,w⟩ := geometric_hahn_banach_open_point cv op bad
  obtain ⟨a,rfl⟩ := (InnerProductSpace.toDual ℝ (Space d)).surjective f
  have k (z) (v : z ∈ U) : ⟪a,z⟫ < ⟪a,y⟫ := w z v
  have nz : a ≠ 0 := by
    intro e
    obtain ⟨z,v⟩ := ne
    simpa [e] using k z v
  have pos := norm_pos_iff.mpr nz
  let u := ‖a‖⁻¹ • a
  have nu : ‖u‖ = 1 := by
    rw [show u = _ from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),
      inv_mul_cancel₀ pos.ne']
  obtain ⟨z,v,e⟩ := h u nu
  have s : ⟪u,z-c⟫ < ⟪u,y-c⟫ := by
    unfold u
    rw [real_inner_smul_left,real_inner_smul_left,inner_sub_right,inner_sub_right]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (k z v) _) (inv_pos.mpr pos)
  have b := real_inner_le_norm u (y-c)
  rw [nu,one_mul,← dist_eq_norm] at b
  exact (e.trans_le (s.le.trans b)).not_ge (mem_ball.mp hy).le

theorem perturb {u x y : Space d} (hu : ‖u‖ = 1) (b : Space d) {ε t : ℝ}
    (a : dist x y ≤ ε) (v : t + ε < ⟪u,x-b⟫) : t < ⟪u,y-b⟫ := by
  have h := real_inner_le_norm u (x-y)
  rw [hu,one_mul,← dist_eq_norm,inner_sub_right] at h
  rw [inner_sub_right] at v ⊢
  linarith

/-- Each ball with a larger concentric ball still inside U admits a finite
support certificate with positive margin. Compactness is used in the
space of directions, never for the possibly unbounded set U. -/
theorem supports {x : ℕ → Space d} {A : ℕ → Prop} (m : 0 < r)
    (rich : ball c (3*r) ⊆ U) (den : U ⊆ closure (x '' {j | A j})) :
    ∃ L : List ℕ, L ≠ [] ∧ (∀ j ∈ L, A j) ∧
      ∀ u : Space d, ‖u‖ = 1 → ∃ j ∈ L, r + r/2 < ⟪u,x j-c⟫ := by
  let H := fun j : {j // A j} => {u : Space d | r + r/2 < ⟪u,x j-c⟫}
  have op (j) : IsOpen (H j) :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have cover : sphere (0 : Space d) 1 ⊆ ⋃ j, H j := by
    intro u hu
    have a : ‖u‖ = 1 := by simpa [mem_sphere] using hu
    let y := c + (2*r) • u
    have ny : y ∈ U := by
      apply rich
      rw [mem_ball,dist_eq_norm,show y-c = (2*r) • u by simp [y],norm_smul,a,
        Real.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨_,⟨j,b,rfl⟩,near⟩ := Metric.mem_closure_iff.mp (den ny) (r/4) (by positivity)
    apply mem_iUnion.mpr
    refine ⟨⟨j,b⟩,?_⟩
    apply perturb a c near.le
    rw [show y-c = (2*r) • u by simp [y],real_inner_smul_right,real_inner_self_eq_norm_sq,a]
    linarith
  obtain ⟨J,h⟩ := (isCompact_sphere (0 : Space d) 1).elim_finite_subcover H op cover
  have hc := den (rich (mem_ball_self (by positivity)))
  obtain ⟨_,⟨j,b,_⟩,_⟩ := Metric.mem_closure_iff.mp hc r m
  refine ⟨j::J.toList.map Subtype.val,List.cons_ne_nil _ _,?_,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | t
    · exact b
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp t
    exact z.property
  intro u nu
  obtain ⟨z,hz,hv⟩ := mem_iUnion₂.mp (h (by simpa [mem_sphere] using nu))
  exact ⟨z.val,List.mem_cons_of_mem _ (List.mem_map_of_mem (by simpa using hz)),hv⟩

open RealDec RatTest CEBalls

theorem rational_near (x : Space d) {ε : ℝ} (h : 0 < ε) :
    ∃ k v, dist (point d k v) x < ε := by
  obtain ⟨k,e⟩ := exists_nat_one_div_lt (show 0 < ε / ((d:ℝ)+1) by positivity)
  change rad k < _ at e
  obtain ⟨v,a⟩ := approximate (fun i : Fin d => x i) k
  refine ⟨k,v,(sum_error _ _ _ (fun i => (a i).le)).trans_lt ?_⟩
  have t := (lt_div_iff₀ (show (0:ℝ)<d+1 by positivity)).mp e
  nlinarith [rad_pos k]

theorem small_ball (op : IsOpen U) {y : Space d} (hy : y ∈ U) :
    ∃ n v k, dist y (point d n v) < rad k ∧ ball (point d n v) (3*rad k) ⊆ U := by
  obtain ⟨ε,p,q⟩ := Metric.isOpen_iff.mp op y hy
  obtain ⟨k,t⟩ := exists_nat_one_div_lt (show 0 < ε/4 by positivity)
  change rad k < ε/4 at t
  obtain ⟨n,v,b⟩ := rational_near y (rad_pos k)
  refine ⟨n,v,k,by rwa [dist_comm],?_⟩
  intro z hz
  apply q
  rw [mem_ball] at hz ⊢
  exact (dist_triangle _ (point d n v) _).trans_lt (by linarith)

#print axioms inside
#print axioms supports
end SampleAccess
end
