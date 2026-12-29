import Tables

/-! # Keeping the approximants and the pointwise limits

These are strengthened versions of `finite_stage` and `limit_data` in
Tables.lean. Their proofs follow the original argument, with the table
and the limiting values kept visible. This is crucial when membership
of a computably specified finite sequence of tests is prescribed.
-/
namespace QuantCover
open Filter Topology Set Metric
open scoped Classical
noncomputable section
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Finite I] {C : Set (Set I)} {R M K : ℕ}
variable (G : Mesh E R)

omit [Finite I] in
theorem round_stage {F : I → E → ℝ} (h : Data F C R M K) (n : ℕ) :
    Stage G C M K n (fun i x => G.round n (F i x)) := by
  let v := fun i x => G.round n (F i x)
  have a (i : I) (x : E) : |v i x - F i x| ≤ G.ε n := G.approx n _ (h.bounded i x)
  have b (i : I) (x y : E) : |F i x - F i y| ≤ dist x y := by
    simpa [Real.dist_eq] using (h.lipschitz i).dist_le_mul x y
  refine ⟨fun i x _ => G.inside n _ (h.bounded i x),?_,?_,?_,?_⟩
  · intro i x _ y _
    rw [Real.dist_eq]
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp (a i x)).1,(abs_le.mp (a i x)).2,
      (abs_le.mp (a i y)).1,(abs_le.mp (a i y)).2,(abs_le.mp (b i x y)).1,(abs_le.mp (b i x y)).2]
  · intro i x _ y _ z _ t ht
    obtain ⟨l,u⟩ := G.range n _ ht
    have sh := h.shape i x y t (1-t) l (by linarith) (by ring)
    have low := (abs_le.mp (b i z (t • x + (1-t) • y))).1
    have zlo := (abs_le.mp (a i z)).1
    rcases min_choice (F i x) (F i y) with m|m
    · linarith [min_le_left (v i x) (v i y),(abs_le.mp (a i x)).2]
    linarith [min_le_right (v i x) (v i y),(abs_le.mp (a i y)).2]
  · intro w hw
    obtain ⟨x,hx,p,q⟩ := h.present w hw
    have d := G.close n x hx
    refine ⟨_,G.member n x,(G.shorter n x).trans hx,?_,?_⟩
    · intro i hi
      linarith [(abs_le.mp (a i (G.snap n x))).1,(abs_le.mp (b i (G.snap n x) x)).1,p i hi]
    intro i hi
    linarith [(abs_le.mp (a i (G.snap n x))).2,(abs_le.mp (b i (G.snap n x) x)).2,q i hi]
  · intro w hw x _ hx t _ ht p
    obtain ⟨i,hi,u⟩ := h.absent w hw x hx t ht
      (fun j hj => by linarith [p j hj,(abs_le.mp (a j x)).2])
    exact ⟨i,hi,u.trans (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (a i x)).1]) (by positivity))⟩

variable [FiniteDimensional ℝ E]

theorem limit_with_values (emp : ∅ ∈ C) (hm : 0 < M) (hk : 0 < K)
    {v : ℕ → I → E → ℝ} (hv : ∀ n, Stage G C M K n (v n)) :
    ∃ F : I → E → ℝ, (∀ i x, Tendsto (fun n => v n i (G.snap n x)) seqF (𝓝 (F i x))) ∧
      Data F C R M K := by
  choose F b l using fun i x => compact_limit isCompact_Icc
    (fun n => G.range n _ ((hv n).finite i _ (G.member n x)))
  have eps := van G
  have tiny : Tendsto (fun n => 2 * G.ε n) seqF (𝓝 0) := by
    simpa using eps.const_mul 2
  refine ⟨F,l,⟨hm,hk⟩,b,?_,?_,?_,?_⟩
  · intro i
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have a := le_of_tendsto_of_tendsto ((l i x).dist (l i y))
      (((snap G x).dist (snap G y)).add tiny)
      (Eventually.of_forall fun n => (hv n).lip i _ (G.member n _) _ (G.member n _))
    simpa using a
  · intro i x y a b' ha hb he
    let z := a • x + b' • y
    have m : a ∈ Icc (0:ℝ) 1 := ⟨ha,by linarith⟩
    have t := rnd G a m
    have d := (snap G z).dist ((t.smul (snap G x)).add ((tendsto_const_nhds (x := (1:ℝ)) |>.sub t).smul (snap G y)))
    have r := le_of_tendsto_of_tendsto ((l i x).min (l i y))
      (((l i z).add d).add tiny)
      (Eventually.of_forall fun n => (hv n).shape i _ (G.member n _) _ (G.member n _)
        _ (G.member n _) _ (G.inside n _ m))
    simpa [show 1-a=b' by linarith,z] using r
  · intro w hw
    choose p mem bound inc exc using fun n => (hv n).present w hw
    obtain ⟨x,hx,tx⟩ := compact_limit (isCompact_closedBall (0:E) R)
      (fun n => mem_closedBall_zero_iff.mpr (bound n))
    have u (i : I) : Tendsto (fun n => v n i (p n)) seqF (𝓝 (F i x)) := by
      have d := ((tx.dist (snap G x)).add tiny).add (tendsto_iff_dist_tendsto_zero.mp (l i x))
      rw [dist_self,add_zero,add_zero] at d
      apply tendsto_iff_dist_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ d
      exact Eventually.of_forall fun n => (dist_triangle _ _ _).trans
        (add_le_add_left ((hv n).lip i _ (mem n) _ (G.member n x)) _)
    refine ⟨x,mem_closedBall_zero_iff.mp hx,?_,?_⟩
    · intro i hi
      simpa using le_of_tendsto_of_tendsto tendsto_const_nhds ((u i).add tiny)
        (Eventually.of_forall fun n => inc n i hi)
    exact fun i hi => le_of_tendsto_of_tendsto (u i) tiny (Eventually.of_forall fun n => exc n i hi)
  intro w hw x hx t ht a
  have ne : w.Nonempty := nonempty_iff_ne_empty.mpr fun e => hw (e.symm ▸ emp)
  obtain ⟨j,hj⟩ := ne
  have tm : t ∈ Icc (0:ℝ) 1 := ⟨ht.le,(a j hj).le.trans (b _ _).2⟩
  have tr := rnd G t tm
  have z : ∀ᶠ n in seqF, 0 < G.round n t :=
    tendsto_const_nhds.eventually_lt tr ht
  have inside : ∀ᶠ n in seqF, ∀ i ∈ w, G.round n t + G.ε n < v n i (G.snap n x) := by
    apply eventually_all.mpr
    intro i
    by_cases m : i ∈ w
    · exact ((tr.add eps).eventually_lt (l i x) (by simpa using a i m)).mono fun _ p _ => p
    exact Eventually.of_forall fun _ k => (m k).elim
  by_contra! no
  have outside : ∀ᶠ n in seqF, ∀ i ∉ w, (K:ℝ) * (v n i (G.snap n x) + G.ε n) < G.round n t := by
    apply eventually_all.mpr
    intro i
    by_cases m : i ∉ w
    · exact ((((l i x).add eps).const_mul (K:ℝ)).eventually_lt tr (by simpa using no i m)).mono fun _ p _ => p
    exact Eventually.of_forall fun _ k => (m k).elim
  obtain ⟨n,pos,vi,vo⟩ := (z.and (inside.and outside)).exists
  obtain ⟨i,m,p⟩ := (hv n).absent w hw _ (G.member n _) ((G.shorter n x).trans hx)
    _ (G.inside n t tm) pos vi
  exact (vo i m).not_ge p

#print axioms round_stage
#print axioms limit_with_values
end
end QuantCover
