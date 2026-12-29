import BallGrid

/-! # Uniform rational calculations for the grid tests

Both the dimension and the number of labels are inputs. All lengths,
including distances to midpoints, can be compared after squaring.
-/
open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {X Y : Type} [Primcodable X] [Primcodable Y]
variable {D J A S N I : X → ℕ} {W : X → Words} {Z B C : X → Vertex} {u v : X → Mask}

theorem pow_pr (a : Primrec S) (b : Primrec N) : Primrec fun x => S x ^ N x := by
  have h : Primrec₂ (fun (x : X) (p : ℕ × ℕ) => p.2 * S x) :=
    Primrec₂.mk (Primrec.nat_mul.comp (Primrec.snd.comp .snd) (a.comp .fst))
  apply (Primrec.nat_rec' b (Primrec.const 1) h).of_eq
  intro x
  generalize N x = n
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ]; exact congrArg (· * S x) ih

theorem scale_pr (a : Primrec S) (b : Primrec N) : Primrec (fun x => scale (S x) (N x)) :=
  pow_pr (twice a) (Primrec.succ.comp b)

theorem level_pr (a : Primrec S) (b : Primrec N) : Primrec (fun x => level (S x) (N x)) :=
  Primrec.nat_sub.comp (scale_pr a b) (.const 1)

theorem resolution_pr (d : Primrec D) (s : Primrec S) (n : Primrec N) :
    Primrec fun x => resolution (D x) (S x) (N x) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 16) (Primrec.succ.comp d)) (scale_pr s n)

theorem nodes_pr (d : Primrec D) (r : Primrec A) (s : Primrec S) (n : Primrec N) :
    Primrec fun x => nodes (D x) (A x) (S x) (N x) :=
  sites_pr d (Primrec.succ.comp r) (resolution_pr d s n)

theorem probe_pr (d : Primrec D) (s : Primrec S) (n : Primrec N) (z : Primrec Z) :
    Primrec fun x => probe (D x) (S x) (N x) (Z x) :=
  (resolution_pr d s n).pair (z.pair (level_pr s n))

theorem gap_rc (a : Primrec S) (b : Primrec N) : RC fun x => gap (S x) (N x) := by
  have r : RC (fun _ : X => (1:ℝ) / 4) := by
    have h := rcInv (A := X) (Primrec.const 3)
    norm_num at h ⊢
    exact h
  simpa only [gap,rad,div_eq_mul_inv,one_mul] using (rcInv (level_pr a b)).mul r

theorem half_rc {f : X → ℝ} (h : RC f) : RC (fun x => f x / 2) := by
  have r : RC (fun _ : X => (1:ℝ) / 2) := by
    have k := rcInv (A := X) (Primrec.const 1)
    norm_num at k ⊢
    exact k
  simpa only [div_eq_mul_inv,one_mul] using h.mul r

theorem size_rc (d : Primrec D) (s : Primrec S) (n : Primrec N) (z : Primrec Z) :
    RC (fun x => ‖ptAt (D x) (S x) (N x) (Z x)‖ ^ 2) := by
  simpa only [ptAt,sqD,pt0,dist_zero_right] using
    sqDist_pr d (resolution_pr d s n) z (.const [])

theorem across_rc (d : Primrec D) (s : Primrec S) (n : Primrec N) (j : Primrec J)
    (z : Primrec Z) (b : Primrec B) :
    RC fun x => dist (ptAt (D x) (S x) (N x) (Z x)) (ptAt (D x) (S x) (J x) (B x)) ^ 2 := by
  have t := sumRange d (F := fun x i => (axisQ (resolution (D x) (S x) (N x)) (Z x) i -
    axisQ (resolution (D x) (S x) (J x)) (B x) i)^2)
    (((axisQ_pr (takeF (resolution_pr d s n)) (takeF z) .snd).sub
      (axisQ_pr (takeF (resolution_pr d s j)) (takeF b) .snd)).sq)
  obtain ⟨v,p,h⟩ := t
  refine ⟨v,p,fun x => (h x).trans ?_⟩
  dsimp only
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Finset.sum_range]
  simp [ptAt,point,Real.norm_eq_abs]

end BallNet
end
#print axioms BallNet.probe_pr
#print axioms BallNet.across_rc

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {X Y : Type} [Primcodable X] [Primcodable Y]
variable {D J A S N I : X → ℕ} {W : X → Words} {Z B C : X → Vertex} {u v : X → Mask}

theorem mix_rc (d : Primrec D) (s : Primrec S) (n : Primrec N)
    (z : Primrec Z) (b : Primrec B) (c : Primrec C) :
    RC fun x => dist (ptAt (D x) (S x) (N x+1) (C x))
      (midpoint ℝ (ptAt (D x) (S x) (N x) (Z x)) (ptAt (D x) (S x) (N x) (B x))) ^ 2 := by
  let m := fun x => resolution (D x) (S x) (N x)
  let k := fun x => resolution (D x) (S x) (N x+1)
  have p : Primrec m := resolution_pr d s n
  have r : Primrec k := resolution_pr d s (Primrec.succ.comp n)
  have t := sumRange d (F := fun x i => (axisQ (k x) (C x) i -
    (axisQ (m x) (Z x) i + axisQ (m x) (B x) i)/2)^2)
    (((axisQ_pr (takeF r) (takeF c) .snd).sub
      (half_rc ((axisQ_pr (takeF p) (takeF z) .snd).add (axisQ_pr (takeF p) (takeF b) .snd)))).sq)
  obtain ⟨v,pr,h⟩ := t
  refine ⟨v,pr,fun x => (h x).trans ?_⟩
  dsimp only
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Finset.sum_range]
  simp [ptAt,point,Real.norm_eq_abs,midpoint_eq_smul_add,div_eq_mul_inv,invOf_eq_inv,k,m,mul_comm,mul_add]

theorem distance_lt {F G : X → ℝ} (a : RC fun x => (F x)^2) (b : RC G)
    (c : ∀ x, 0 ≤ F x) (e : ∀ x, 0 ≤ G x) : PrimrecPred (fun x => F x < G x) :=
  (a.lt b.sq).of_eq fun x => sq_lt_sq₀ (c x) (e x)

theorem distance_le {F G : X → ℝ} (a : RC fun x => (F x)^2) (b : RC G)
    (c : ∀ x, 0 ≤ F x) (e : ∀ x, 0 ≤ G x) : PrimrecPred (fun x => F x ≤ G x) :=
  (a.le b.sq).of_eq fun x => sq_le_sq₀ (c x) (e x)

def MaskPR (u : X → Mask) : Prop := Primrec fun a : X × ℕ × Vertex => u a.1 a.2.1 a.2.2

theorem MaskPR.pre (h : MaskPR u) {f : Y → X} (a : Primrec f) : MaskPR (fun y => u (f y)) :=
  Primrec.comp h ((a.comp .fst).pair .snd)

theorem MaskPR.read (h : MaskPR u) (i : Primrec I) (z : Primrec Z) :
    PrimrecPred fun x => u x (I x) (Z x) = true :=
  Primrec.eq.comp (Primrec.comp h (Primrec.id.pair (i.pair z))) (.const true)

end BallNet
end
#print axioms BallNet.mix_rc
#print axioms BallNet.MaskPR.read

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {X Y : Type} [Primcodable X] [Primcodable Y]
variable {D J A S N I : X → ℕ} {W : X → Words} {Z B C : X → Vertex} {u v : X → Mask}

theorem glue_pr (d : Primrec D) (r : Primrec A) (s : Primrec S) (n : Primrec N)
    (i : Primrec I) (h : MaskPR u) (f : MaskPR v) :
    PrimrecPred fun x => Glue (D x) (A x) (S x) (N x) (u x) (v x) (I x) := by
  have m := nodes_pr d r s n
  unfold Glue
  refine RatTest.ball m ?_
  refine imp ((h.pre .fst).read (takeF i) .snd) ?_
  refine RatTest.ball (takeF m) ?_
  refine imp (((h.pre .fst).pre .fst).read (takeF (takeF i)) .snd) ?_
  refine RatTest.ball (takeF (takeF (nodes_pr d r s (Primrec.succ.comp n)))) ?_
  have p := Primrec.fst (α := (X × Vertex) × Vertex) (β := Vertex)
  have q := Primrec.fst.comp p
  have e := Primrec.fst.comp q
  refine imp ?_ ((f.pre e).read (i.comp e) .snd)
  apply distance_lt (mix_rc (d.comp e) (s.comp e) (n.comp e) (Primrec.snd.comp q)
    (Primrec.snd.comp p) .snd) (rcTwo.mul ((gap_rc s n).comp e)) (fun _ => dist_nonneg)
  intro x
  exact mul_nonneg (by norm_num) (gap_pos _ _).le

theorem near_pr (d : Primrec D) (r : Primrec A) (s : Primrec S) (n : Primrec N)
    (i : Primrec I) (c : Primrec C) (h : MaskPR u) :
    PrimrecPred fun x => Near (D x) (A x) (S x) (N x) (u x) (I x) (C x) := by
  unfold Near
  refine bex (nodes_pr d r s n) ?_
  refine ((h.pre .fst).read (takeF i) .snd).and ?_
  apply distance_lt (across_rc (takeF d) (takeF s) (takeF (Primrec.succ.comp n))
    (takeF n) (takeF c) .snd) (rcTwo.mul ((gap_rc s n).comp .fst)) (fun _ => dist_nonneg)
  intro x
  exact mul_nonneg (by norm_num) (gap_pos _ _).le

end BallNet
end
#print axioms BallNet.glue_pr
#print axioms BallNet.near_pr

open Filter Set Metric QuantCover QuantCover.Lattice RatTest CEBalls
open scoped Classical
noncomputable section
namespace BallNet
variable {d l R s n : ℕ} {L : Words} {p : Plan}
variable {X Y : Type} [Primcodable X] [Primcodable Y]
variable {D J A S N I : X → ℕ} {W : X → Words} {Z B C : X → Vertex} {u v : X → Mask}

theorem bounded_pr (d : Primrec D) (r : Primrec A) (s : Primrec S) (n : Primrec N)
    (c : Primrec C) :
    PrimrecPred fun x => ‖ptAt (D x) (S x) (N x) (C x)‖ ≤ (A x:ℝ)+1 :=
  distance_le (size_rc d s n c) ((rcCast r).add rcOne) (fun _ => norm_nonneg _) (fun _ => by positivity)

theorem core_pr (d : Primrec D) (r : Primrec A) (s : Primrec S) (n : Primrec N)
    (i : Primrec I) (c : Primrec C) (h : MaskPR u) :
    PrimrecPred fun x => core (A x) (S x) (u x) (I x) (ptAt (D x) (S x) (N x) (C x)) := by
  unfold core
  refine bex (nodes_pr d r s (.const 0)) ?_
  refine ((h.pre .fst).read (takeF i) .snd).and ?_
  exact distance_le (across_rc (takeF d) (takeF s) (takeF n) (.const 0) (takeF c) .snd)
    (half_rc (gap_rc (takeF s) (.const 0))) (fun _ => dist_nonneg)
    (fun _ => div_nonneg (gap_pos _ _).le (by norm_num))

theorem cell_pr (d : Primrec D) (r : Primrec A) (s : Primrec S) (n : Primrec N) (j : Primrec J)
    (i : Primrec I) (c : Primrec C) (h : MaskPR u) :
    PrimrecPred fun x => cell (A x) (S x) (N x) (u x) (I x) (ptAt (D x) (S x) (J x) (C x)) := by
  unfold cell
  refine (distance_lt (size_rc d s j c) ((rcCast r).add rcOne)
    (fun _ => norm_nonneg _) (fun _ => by positivity)).and ?_
  refine bex (nodes_pr d r s n) ?_
  refine ((h.pre .fst).read (takeF i) .snd).and ?_
  exact distance_lt (across_rc (takeF d) (takeF s) (takeF j) (takeF n) (takeF c) .snd)
    ((gap_rc s n).comp .fst) (fun _ => dist_nonneg) (fun _ => (gap_pos _ _).le)

end BallNet
end
#print axioms BallNet.core_pr
#print axioms BallNet.cell_pr

