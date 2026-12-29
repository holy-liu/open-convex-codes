import Cover

/-! # Compactness of rounded finite tables -/
namespace QuantCover
open Filter Topology Set Metric
open scoped Classical
noncomputable section

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Finite I] {C : Set (Set I)} {R M K : ℕ}

structure Mesh (E : Type) [NormedAddCommGroup E] (R : ℕ) where
  grid : ℕ → Finset E
  unit : ℕ → Finset ℝ
  ε : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ ε n
  vanish : Tendsto ε atTop (𝓝 0)
  snap : ℕ → E → E
  member : ∀ n x, snap n x ∈ grid n
  shorter : ∀ n x, ‖snap n x‖ ≤ ‖x‖
  close : ∀ n x, ‖x‖ ≤ R → dist (snap n x) x ≤ ε n
  converges : ∀ x, Tendsto (fun n => snap n x) atTop (𝓝 x)
  round : ℕ → ℝ → ℝ
  inside : ∀ n t, t ∈ Icc (0:ℝ) 1 → round n t ∈ unit n
  approx : ∀ n t, t ∈ Icc (0:ℝ) 1 → |round n t - t| ≤ ε n
  range : ∀ n t, t ∈ unit n → t ∈ Icc (0:ℝ) 1

structure Stage (G : Mesh E R) (C : Set (Set I)) (M K n : ℕ) (v : I → E → ℝ) : Prop where
  finite : ∀ i, ∀ x ∈ G.grid n, v i x ∈ G.unit n
  lip : ∀ i, ∀ x ∈ G.grid n, ∀ y ∈ G.grid n,
    dist (v i x) (v i y) ≤ dist x y + 2 * G.ε n
  shape : ∀ i, ∀ x ∈ G.grid n, ∀ y ∈ G.grid n, ∀ z ∈ G.grid n, ∀ a ∈ G.unit n,
    min (v i x) (v i y) ≤ v i z + dist z (a • x + (1-a) • y) + 2 * G.ε n
  present : ∀ w ∈ C, ∃ x ∈ G.grid n, ‖x‖ ≤ R ∧
    (∀ i ∈ w, 1/(M:ℝ) ≤ v i x + 2 * G.ε n) ∧ ∀ i ∉ w, v i x ≤ 2 * G.ε n
  absent : ∀ w ∉ C, ∀ x ∈ G.grid n, ‖x‖ ≤ (R:ℝ)+1 → ∀ t ∈ G.unit n, 0 < t →
    (∀ i ∈ w, t + G.ε n < v i x) → ∃ i ∉ w, t ≤ K * (v i x + G.ε n)

def Feasible (G : Mesh E R) (C : Set (Set I)) (M K n : ℕ) :=
  ∃ v : I → E → ℝ, Stage G C M K n v

variable (G : Mesh E R)

omit [Finite I] in
theorem finite_stage {F : I → E → ℝ} (h : Data F C R M K) (n : ℕ) :
    Feasible G C M K n := by
  let v := fun i x => G.round n (F i x)
  have a (i : I) (x : E) : |v i x - F i x| ≤ G.ε n := G.approx n _ (h.bounded i x)
  have b (i : I) (x y : E) : |F i x - F i y| ≤ dist x y := by
    simpa [Real.dist_eq] using (h.lipschitz i).dist_le_mul x y
  refine ⟨v,fun i x _ => G.inside n _ (h.bounded i x),?_,?_,?_,?_⟩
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

abbrev seqU := Ultrafilter.of (atTop : Filter ℕ)
abbrev seqF : Filter ℕ := seqU

theorem compact_limit {A : Type} [TopologicalSpace A] {S : Set A} (h : IsCompact S)
    {v : ℕ → A} (m : ∀ n, v n ∈ S) : ∃ x ∈ S, Tendsto v seqF (𝓝 x) := by
  apply h.ultrafilter_le_nhds (seqU.map v)
  rw [Ultrafilter.coe_map,le_principal_iff]
  change ∀ᶠ n in seqF, v n ∈ S
  exact Eventually.of_forall m

omit [InnerProductSpace ℝ E] in
theorem van : Tendsto G.ε seqF (𝓝 0) := G.vanish.mono_left (Ultrafilter.of_le _)
omit [InnerProductSpace ℝ E] in
theorem snap (x : E) : Tendsto (fun n => G.snap n x) seqF (𝓝 x) :=
  (G.converges x).mono_left (Ultrafilter.of_le _)
omit [InnerProductSpace ℝ E] in
theorem rnd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : Tendsto (fun n => G.round n x) seqF (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (Eventually.of_forall fun n => by rw [Real.dist_eq]; exact G.approx n x hx) (van G)

variable [FiniteDimensional ℝ E]

theorem limit_data (emp : ∅ ∈ C) (hm : 0 < M) (hk : 0 < K)
    (h : ∀ n, Feasible G C M K n) : ∃ F : I → E → ℝ, Data F C R M K := by
  choose v hv using h
  choose F b l using fun i x => compact_limit isCompact_Icc
    (fun n => G.range n _ ((hv n).finite i _ (G.member n x)))
  have eps := van G
  have tiny : Tendsto (fun n => 2 * G.ε n) seqF (𝓝 0) := by
    simpa using eps.const_mul 2
  refine ⟨F,⟨hm,hk⟩,b,?_,?_,?_,?_⟩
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

end
end QuantCover
#print axioms QuantCover.limit_data


namespace QuantCover.Lattice
open Filter Topology Set
open scoped Classical
noncomputable section
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
def size (n : ℕ) : ℝ := (n:ℝ)+1
theorem positive (n : ℕ) : 0 < size n := by unfold size; positivity

def floorQ (n : ℕ) (t : ℝ) := (⌊t * size n⌋₊ : ℝ) / size n

def coord (n : ℕ) (t : ℝ) := floorQ n t - floorQ n (-t)

theorem base (n : ℕ) (t : ℝ) (h : 0 ≤ t) :
    0 ≤ floorQ n t ∧ floorQ n t ≤ t ∧ t - floorQ n t ≤ 1 / size n := by
  have p := positive n
  unfold floorQ
  refine ⟨by positivity,(div_le_iff₀ p).mpr (Nat.floor_le (mul_nonneg h p.le)),?_⟩
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ p]
  linarith [Nat.lt_floor_add_one (t * size n)]

theorem neg (n : ℕ) (t : ℝ) (h : t ≤ 0) : floorQ n t = 0 := by
  simp [floorQ,Nat.floor_eq_zero.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonpos_of_nonneg h (positive n).le) zero_lt_one)]

theorem error (n : ℕ) (x : ℝ) : |coord n x| ≤ |x| ∧ |coord n x - x| ≤ 1 / size n := by
  unfold coord
  rcases le_total 0 x with h|h
  · obtain ⟨a,b,c⟩ := base n x h
    rw [neg n _ (neg_nonpos.mpr h),sub_zero,abs_of_nonneg a,abs_of_nonneg h,
      abs_of_nonpos (sub_nonpos.mpr b),neg_sub]
    exact ⟨b,c⟩
  obtain ⟨a,b,c⟩ := base n (-x) (neg_nonneg.mpr h)
  rw [neg n _ h,zero_sub,abs_neg,abs_of_nonneg a,abs_of_nonpos h,abs_of_nonneg (by linarith)]
  exact ⟨b,by linarith⟩

def bound (R n : ℕ) := (R+n)*(n+1)
abbrev Index (d R n : ℕ) := Fin d → Fin (bound R n + 1) × Fin (bound R n + 1)
def pt {d R n : ℕ} (u : Index d R n) : Space d :=
  WithLp.toLp 2 fun i => ((u i).1.val:ℝ)/size n - ((u i).2.val:ℝ)/size n

def grid (d R n : ℕ) := Finset.univ.image (@pt d R n)
def unit (n : ℕ) := (Finset.range (n+2)).image fun j : ℕ => (j:ℝ)/size n
def shift (d R n : ℕ) (x : Space d) : Space d :=
  if ‖x‖ ≤ (R:ℝ)+n then WithLp.toLp 2 (fun i => coord n (x i)) else 0

def eps (d n : ℕ) := ((d:ℝ)+1)/size n
theorem tiny (d : ℕ) : Tendsto (eps d) atTop (𝓝 0) := by
  unfold eps size
  simpa [Function.comp_def] using
    (tendsto_const_div_atTop_nhds_zero_nat ((d:ℝ)+1)).comp (tendsto_add_atTop_nat 1)

theorem member (d R n : ℕ) (x : Space d) : shift d R n x ∈ grid d R n := by
  unfold shift
  apply Finset.mem_image.mpr
  split
  · next h =>
    have b (t : ℝ) (ht : t ≤ (R:ℝ)+n) : ⌊t * size n⌋₊ < bound R n+1 := by
      apply Nat.lt_succ_of_le
      apply Nat.floor_le_of_le
      simpa [size,bound] using mul_le_mul_of_nonneg_right ht (positive n).le
    have u (i : Fin d) : |x i| ≤ (R:ℝ)+n := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans h
    exact ⟨fun i => (⟨_,b _ ((le_abs_self _).trans (u i))⟩,
      ⟨_,b _ ((neg_le_abs _).trans (u i))⟩),Finset.mem_univ _,rfl⟩
  refine ⟨fun _ => (0,0),Finset.mem_univ _,?_⟩
  ext i
  simp [pt]

theorem shorter (d R n : ℕ) (x : Space d) : ‖shift d R n x‖ ≤ ‖x‖ := by
  unfold shift
  split
  · rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [Real.norm_eq_abs] using (error n (x i)).1
  simp

theorem near (d R n : ℕ) (x : Space d) (h : ‖x‖ ≤ (R:ℝ)+n) :
    dist (shift d R n x) x ≤ eps d n := by
  have p := positive n
  rw [dist_eq_norm,EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨by unfold eps; positivity,?_⟩
  have v (i : Fin d) : ‖(shift d R n x-x) i‖^2 ≤ (1/size n)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [shift,h,Real.norm_eq_abs] using (error n (x i)).2
  apply (Finset.sum_le_card_nsmul _ _ _ (fun i _ => v i)).trans
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,eps,div_pow,div_pow,one_pow,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

def mesh (d R : ℕ) : Mesh (Space d) R where
  grid := grid d R
  unit := unit
  ε := eps d
  nonneg n := by unfold eps size; positivity
  vanish := tiny d
  snap := shift d R
  member := member d R
  shorter := shorter d R
  close n x h := near d R n x (by linarith [Nat.cast_nonneg (α := ℝ) n])
  converges x := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (tiny d)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ‖x‖)] with n hn
    exact near d R n x (by linarith [Nat.cast_nonneg (α := ℝ) R])
  round := floorQ
  inside n t h := by
    unfold unit
    refine Finset.mem_image.mpr ⟨⌊t*size n⌋₊,Finset.mem_range.mpr ?_,rfl⟩
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    simpa [size] using mul_le_mul_of_nonneg_right h.2 (positive n).le
  approx n t h := by
    obtain ⟨_,a,b⟩ := base n t h.1
    rw [abs_of_nonpos (sub_nonpos.mpr a),neg_sub]
    exact b.trans (div_le_div_of_nonneg_right (by simp) (positive n).le)
  range n t m := by
    unfold unit at m
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m
    have h := positive n
    refine ⟨by positivity,(div_le_iff₀ h).mpr ?_⟩
    rw [one_mul,size]
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)

end
end QuantCover.Lattice
#print axioms QuantCover.Lattice.mesh
namespace QuantCover.Lattice
open scoped Classical
variable {I : Type} [Finite I]

theorem tests (d : ℕ) (C : Set (Set I)) (empty : ∅ ∈ C) :
    ExactOpen (Space d) C ↔ ∃ R M K : ℕ, 0 < M ∧ 0 < K ∧
      ∀ n, Feasible (mesh d R) C M K n := by
  rw [exact_criterion C empty]
  constructor
  · rintro ⟨R,M,K,F,h⟩
    exact ⟨R,M,K,h.positive.1,h.positive.2,finite_stage _ h⟩
  · rintro ⟨R,M,K,hM,hK,h⟩
    obtain ⟨F,t⟩ := limit_data _ empty hM hK h
    exact ⟨R,M,K,F,t⟩

#print axioms tests
end QuantCover.Lattice

