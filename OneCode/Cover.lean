import SimplexFixedPoint

/-! # Ball cover estimates by a fixed point on the simplex of label weights -/
namespace QuantCover
open Set Metric
open scoped RealInnerProductSpace BigOperators
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem upper (p q : E) : ⟪p,q⟫ ≤ ‖p‖ * ‖q‖ :=
  (le_abs_self _).trans (by simpa using (norm_inner_le_norm (𝕜 := ℝ) p q))

theorem normalAt {U : Set E} (op : IsOpen U) (cv : Convex ℝ U) {x : E} {δ : ℝ}
    (fail : ¬ closedBall x δ ⊆ U) :
    ∃ v : E, ‖v‖ ≤ 1 ∧ ∀ y ∈ U, ‖v‖ = 1 ∧ -δ < ⟪v,y-x⟫ := by
  by_cases h : U.Nonempty
  · obtain ⟨z,hz,nz⟩ := not_subset.mp fail
    obtain ⟨f,t⟩ := geometric_hahn_banach_point_open cv op nz
    obtain ⟨u,rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
    have m (p : E) (hp : p ∈ U) : ⟪u,z⟫ < ⟪u,p⟫ := t p hp
    have un : u ≠ 0 := by
      rintro rfl
      obtain ⟨p,hp⟩ := h
      simpa using m p hp
    have up : 0 < ‖u‖ := norm_pos_iff.mpr un
    let v := ‖u‖⁻¹ • u
    have a : ‖v‖ = 1 := by simp [v,norm_smul,up.ne']
    refine ⟨v,a.le,?_⟩
    intro p hp
    refine ⟨a,?_⟩
    have i : ⟪v,z⟫ < ⟪v,p⟫ := by
      simp only [v,real_inner_smul_left]
      exact mul_lt_mul_of_pos_left (m p hp) (inv_pos.mpr up)
    have b := upper v (x-z)
    rw [a,one_mul,inner_sub_right,← dist_eq_norm,dist_comm] at b
    rw [inner_sub_right]
    linarith [mem_closedBall.mp hz]
  refine ⟨0,by simp,?_⟩
  exact fun y hy => (h ⟨y,hy⟩).elim

abbrev simplex (n : ℕ) := {w : Fin n → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

def Fix (n : ℕ) := ∀ f : simplex n → simplex n, Continuous f → ∃ w, f w = w

variable {n : ℕ}

def mix (v : Fin n → E) (w : simplex n) := ∑ i, w.val i • v i

omit [FiniteDimensional ℝ E] in
theorem mix_bound {v : Fin n → E} (h : ∀ i, ‖v i‖ ≤ 1) (w : simplex n) :
    ‖mix v w‖ ≤ 1 := by
  calc
    _ ≤ ∑ i, ‖w.val i • v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, w.val i := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.property.1 i)]
      exact mul_le_of_le_one_right (w.property.1 i) (h i)
    _ = 1 := w.property.2

omit [FiniteDimensional ℝ E] in
theorem average (v : Fin n → E) (w : simplex n) (p : E) (c : ℝ)
    (h : ∀ i, 0 < w.val i → c ≤ ⟪v i,p⟫) : c ≤ ⟪mix v w,p⟫ := by
  rw [mix,sum_inner]
  calc
    c = ∑ i, w.val i * c := by rw [← Finset.sum_mul,w.property.2,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [real_inner_smul_left]
      rcases (w.property.1 i).eq_or_lt with z|a
      · simp [← z]
      exact mul_le_mul_of_nonneg_left (h i a) a.le

omit [FiniteDimensional ℝ E] in
theorem feedback (fp : Fix n) {U : Fin n → Set E}
    (op : ∀ i, IsOpen (U i)) (proper : ∀ i, (U i)ᶜ.Nonempty)
    {x : E} {ρ : ℝ} (hr : 0 < ρ) (cov : ∀ p ∈ closedBall x ρ, ∃ i, p ∈ U i)
    {v : Fin n → E} (b : ∀ i, ‖v i‖ ≤ 1) :
    ∃ w : simplex n, ∀ i, 0 < w.val i → x - ρ • mix v w ∈ U i := by
  let pt := fun w : simplex n => x - ρ • mix v w
  have near (w : simplex n) : pt w ∈ closedBall x ρ := by
    rw [mem_closedBall,dist_eq_norm,show pt w - x = -(ρ • mix v w) by unfold pt; abel,
      norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mix_bound b w)
  have ct : Continuous pt := by
    have co (i : Fin n) : Continuous (fun w : simplex n => w.val i • v i) :=
      ((continuous_apply _).comp continuous_subtype_val).smul continuous_const
    exact continuous_const.sub (continuous_const.smul (continuous_finsetSum _ fun i _ => co i))
  let g (w : simplex n) (i : Fin n) := infDist (pt w) (U i)ᶜ
  let total := fun w => ∑ i, g w i
  have pos (w : simplex n) (i : Fin n) : 0 < g w i ↔ pt w ∈ U i := by
    rw [show g w i = infDist (pt w) (U i)ᶜ from rfl,
      ← (op i).isClosed_compl.notMem_iff_infDist_pos (proper i)]
    simp
  have hp (w : simplex n) : 0 < total w := by
    obtain ⟨i,hi⟩ := cov _ (near w)
    exact Finset.sum_pos' (fun _ _ => infDist_nonneg) ⟨i,Finset.mem_univ _,(pos w i).mpr hi⟩
  let f : simplex n → simplex n := fun w => ⟨fun i => g w i / total w,
    fun _ => div_nonneg infDist_nonneg (hp w).le,by
      rw [← Finset.sum_div]
      exact div_self (hp w).ne'⟩
  have cg (i : Fin n) : Continuous (fun w => g w i) := (continuous_infDist_pt _).comp ct
  have cs : Continuous total := continuous_finsetSum _ fun i _ => cg i
  have cf : Continuous f := (continuous_pi (fun i => (cg i).div cs (fun w => (hp w).ne'))).subtype_mk _
  obtain ⟨w,t⟩ := fp f cf
  refine ⟨w,?_⟩
  intro i a
  rw [← t] at a
  exact (pos w i).mp ((div_pos_iff_of_pos_right (hp w)).mp a)

/-- A quantitative form with no choice of continuous normal vectors.
All the normals are fixed at x before the simplex map is formed. -/
theorem core (fp : Fix n) {U : Fin n → Set E} {x : E} {ρ δ r D : ℝ}
    (hr : 0 < ρ) (hd : 0 < D) (deep : 0 < r) (small : δ ≤ r/2)
    (thin : δ < ρ * (r / 2 / D)^2)
    (op : ∀ i, IsOpen (U i)) (cv : ∀ i, Convex ℝ (U i))
    (cov : ∀ p ∈ closedBall x ρ, ∃ i, p ∈ U i)
    (witness : ∀ p : E, ∃ z, ‖z-x‖ ≤ D ∧ ∀ i, p ∈ U i → closedBall z r ⊆ U i) :
    ∃ i, closedBall x δ ⊆ U i := by
  by_contra! fail
  have proper (i : Fin n) : (U i)ᶜ.Nonempty := by
    obtain ⟨z,_,a⟩ := not_subset.mp (fail i)
    exact ⟨z,a⟩
  choose v le ok using fun i => normalAt (op i) (cv i) (fail i)
  obtain ⟨w,hw⟩ := feedback fp op proper hr cov le
  let y := x - ρ • mix v w
  obtain ⟨p,hp,g⟩ := witness y
  have a : r/2 ≤ ⟪mix v w,p-x⟫ := by
    apply average
    intro i hi
    have eq := (ok i _ (hw i hi)).1
    have mem : p - r • v i ∈ closedBall p r := by
      rw [mem_closedBall,dist_eq_norm,show p - r • v i - p = -(r • v i) by abel,
        norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos deep,eq,mul_one]
    have t := (ok i _ (g i (hw i hi) mem)).2
    rw [sub_right_comm,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,eq] at t
    linarith
  have b : r/2/D ≤ ‖mix v w‖ :=
    (div_le_iff₀ hd).mpr (a.trans ((upper _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))))
  have m : -δ ≤ ⟪mix v w,y-x⟫ := average v w (y-x) _ (fun i h => (ok i _ (hw i h)).2.le)
  rw [show y-x = -(ρ • mix v w) by unfold y; abel,inner_neg_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at m
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 2) hr.le
  linarith

open Filter Topology

variable {I : Type} [Finite I]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem deep {U : I → Set E} (op : ∀ i, IsOpen (U i)) (R : ℝ) :
    ∃ N : ℕ, 0 < N ∧ R ≤ N ∧ ∀ p : E, ∃ z, ‖z‖ ≤ N ∧
      ∀ i, p ∈ U i → closedBall z (1/(N:ℝ)) ⊆ U i := by
  have ev : ∀ᶠ N : ℕ in atTop, ∀ w : Set I, (∃ p, ∀ i ∈ w, p ∈ U i) →
      ∃ z, ‖z‖ ≤ (N:ℝ) ∧ ∀ i ∈ w, closedBall z (1/(N:ℝ)) ⊆ U i := by
    apply eventually_all.mpr
    intro w
    by_cases e : ∃ p, ∀ i ∈ w, p ∈ U i
    · obtain ⟨p,h⟩ := e
      have t : ∀ᶠ N : ℕ in atTop, ∀ i ∈ w, closedBall p (1/(N:ℝ)) ⊆ U i := by
        apply eventually_all.mpr
        intro i
        by_cases a : i ∈ w
        · obtain ⟨r,hr,s⟩ := nhds_basis_closedBall.mem_iff.mp ((op i).mem_nhds (h _ a))
          filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
            (gt_mem_nhds hr)] with N hn _
          exact (closedBall_subset_closedBall (le_of_lt hn)).trans s
        exact Eventually.of_forall (fun _ m => (a m).elim)
      filter_upwards [t,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop ‖p‖)] with N a b _
      exact ⟨p,b,a⟩
    exact Eventually.of_forall (fun _ m => (e m).elim)
  obtain ⟨N,hN,hR,z⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop R)).and ev)).exists
  exact ⟨N,hN,hR,fun p => z {i | p ∈ U i} ⟨p,fun _ m => m⟩⟩

def AllFix := ∀ n : ℕ, 0 < n → Fix n

/-- The same integer works for all centers, radii and subfamilies. -/
theorem uniform (bro : AllFix) {U : I → Set E} (op : ∀ i, IsOpen (U i))
    (cv : ∀ i, Convex ℝ (U i)) (R : ℝ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (J : Set I) (x : E) (ρ : ℝ), ‖x‖ ≤ R → 0 < ρ → ρ ≤ 1 →
      (∀ y ∈ closedBall x ρ, ∃ i ∈ J, y ∈ U i) →
      ∃ i ∈ J, closedBall x (ρ / K) ⊆ U i := by
  obtain ⟨N,hn,r,w⟩ := deep op R
  have h : 0 < (N:ℝ) := by exact_mod_cast hn
  let a := (1/(N:ℝ)/2/(N+N:ℝ))^2
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨K,hu⟩ := exists_nat_gt (max (2*(N:ℝ)) (1/a))
  obtain ⟨b,c⟩ := max_lt_iff.mp hu
  have hk : 0 < (K:ℝ) := by linarith
  refine ⟨K,by exact_mod_cast hk,?_⟩
  intro J x ρ hx hρ h1 cov
  have sm : ρ / K ≤ 1/(N:ℝ)/2 := by
    rw [div_div,div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have low : ρ / K < ρ * a := by
    rw [div_lt_iff₀ hk,mul_assoc]
    apply lt_mul_of_one_lt_right hρ
    rw [mul_comm]
    exact (div_lt_iff₀ pa).mp c
  let _ := Fintype.ofFinite J
  obtain ⟨j,hj,_⟩ := cov x (mem_closedBall_self hρ.le)
  have ne : Nonempty J := ⟨⟨j,hj⟩⟩
  let f := (Fintype.equivFin J).symm
  let V := fun i => U (f i).val
  have cover : ∀ y ∈ closedBall x ρ, ∃ i, y ∈ V i := by
    intro y hy
    obtain ⟨i,hi,p⟩ := cov y hy
    obtain ⟨l,e⟩ := f.surjective ⟨i,hi⟩
    exact ⟨l,by unfold V; rw [e]; exact p⟩
  have deep' : ∀ p : E, ∃ z, ‖z-x‖ ≤ (N:ℝ)+N ∧ ∀ i, p ∈ V i → closedBall z (1/(N:ℝ)) ⊆ V i := by
    intro p
    obtain ⟨z,hz,sub⟩ := w p
    exact ⟨z,(norm_sub_le z x).trans (add_le_add hz (hx.trans r)),fun i => sub _⟩
  obtain ⟨i,t⟩ := core (bro _ Fintype.card_pos) hρ (by positivity) (by positivity) sm low
    (fun i => op _) (fun i => cv _) cover deep'
  exact ⟨_,(f i).property,t⟩

namespace Margin

def val (U : Set E) (x : E) : ℝ := min 1 (infDist x Uᶜ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pos {U : Set E} (op : IsOpen U) (proper : Uᶜ.Nonempty) (x : E) :
    0 < val U x ↔ x ∈ U := by
  simp [val,← op.isClosed_compl.notMem_iff_infDist_pos proper]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem bounds (U : Set E) (x : E) : val U x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one infDist_nonneg,min_le_left ..⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem lip (U : Set E) : LipschitzWith 1 (val U) :=
  (lipschitz_infDist_pt _).const_min _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem within {U : Set E} {x y : E} (h : dist x y < val U x) : y ∈ U := by
  by_contra a
  exact h.not_ge ((min_le_right ..).trans (infDist_le_dist_of_mem (show y ∈ Uᶜ from a)))

omit [FiniteDimensional ℝ E] in
theorem quasiconcave {U : Set E} (cv : Convex ℝ U) (proper : Uᶜ.Nonempty)
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    min (val U x) (val U y) ≤ val U (a • x + b • y) := by
  apply le_min ((min_le_left ..).trans (bounds U x).2)
  apply (le_infDist proper).mpr
  intro z hz
  by_contra! h
  let v := z - (a • x + b • y)
  have t : ‖v‖ < min (val U x) (val U y) := by rwa [dist_comm,dist_eq_norm] at h
  have m (p : E) : dist p (p+v) = ‖v‖ := by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
  have f := cv (within (by rw [m]; exact (lt_min_iff.mp t).1 : dist x (x+v) < val U x))
    (within (by rw [m]; exact (lt_min_iff.mp t).2 : dist y (y+v) < val U y)) ha hb hab
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul,show a • x + b • y + v = z by
    unfold v; abel] at f
  exact hz f

def Missing (F : I → E → ℝ) (w : Set I) (x : E) (K : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → (∀ i ∈ w, t < F i x) → ∃ i ∉ w, t ≤ K * F i x

theorem forbid (bro : AllFix) {U : I → Set E} (op : ∀ i, IsOpen (U i))
    (cv : ∀ i, Convex ℝ (U i)) (proper : ∀ i, (U i)ᶜ.Nonempty) (R : ℝ) :
    ∃ K : ℕ, 0 < K ∧ ∀ w : Set I, w.Nonempty → (∀ y, {i | y ∈ U i} ≠ w) →
      ∀ x, ‖x‖ ≤ R → Missing (fun i => val (U i)) w x K := by
  obtain ⟨K,hK,f⟩ := uniform bro op cv R
  have k : (1:ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨K,hK,?_⟩
  intro w nw bad x hx t ht q
  obtain ⟨j,hj⟩ := nw
  have small : t ≤ 1 := (q j hj).le.trans (bounds _ _).2
  have c : ∀ p ∈ closedBall x t, ∃ i ∈ wᶜ, p ∈ U i := by
    intro p hp
    have incl : w ⊆ {i | p ∈ U i} := by
      intro i hi
      exact within (U := U i) (x := x) (y := p) (lt_of_le_of_lt (by rw [dist_comm]; exact mem_closedBall.mp hp) (q i hi))
    obtain ⟨i,hi,m⟩ := Set.exists_of_ssubset (show w ⊂ {i | p ∈ U i} from
      ⟨incl,fun z => bad p (Subset.antisymm z incl)⟩)
    exact ⟨i,m,hi⟩
  obtain ⟨i,hi,a⟩ := f wᶜ x t hx ht small c
  refine ⟨i,hi,?_⟩
  rw [mul_comm,← div_le_iff₀ (show (0:ℝ) < K by positivity)]
  apply le_min (div_le_self ht.le k |>.trans small)
  apply (le_infDist (proper i)).mpr
  intro y hy
  by_contra! p
  exact hy (a (mem_closedBall.mpr (by rw [dist_comm]; exact p.le)))

end Margin

/-- Exact words on a finite label type. -/
def ExactOpen (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set (Set I)) :=
  ∃ U : I → Set E, (∀ i, IsOpen (U i)) ∧ (∀ i, Convex ℝ (U i)) ∧
    ∀ w, w ∈ C ↔ ∃ x : E, {i | x ∈ U i} = w

structure Data (F : I → E → ℝ) (C : Set (Set I)) (R M K : ℕ) : Prop where
  positive : 0 < M ∧ 0 < K
  bounded : ∀ i x, F i x ∈ Icc (0:ℝ) 1
  lipschitz : ∀ i, LipschitzWith 1 (F i)
  shape : ∀ i (x y : E) (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b=1 →
    min (F i x) (F i y) ≤ F i (a • x + b • y)
  present : ∀ w ∈ C, ∃ x : E, ‖x‖ ≤ R ∧ (∀ i ∈ w, 1/(M:ℝ) ≤ F i x) ∧ ∀ i ∉ w, F i x ≤ 0
  absent : ∀ w ∉ C, ∀ x : E, ‖x‖ ≤ (R:ℝ)+1 → Margin.Missing F w x K

theorem certificate (bro : AllFix) {C : Set (Set I)} (empty : ∅ ∈ C) (h : ExactOpen E C) :
    ∃ (R M K : ℕ) (F : I → E → ℝ), Data F C R M K := by
  obtain ⟨U,op,cv,e⟩ := h
  obtain ⟨x,hx⟩ := (e _).mp empty
  have proper (i : I) : (U i)ᶜ.Nonempty := by
    refine ⟨x,?_⟩
    have a : i ∉ {j | x ∈ U j} := by rw [hx]; simp
    exact a
  let F := fun i => Margin.val (U i)
  have eq (i : I) (p : E) : 0 < F i p ↔ p ∈ U i := Margin.pos (op i) (proper i) p
  have ev : ∀ᶠ M : ℕ in atTop, ∀ w ∈ C, ∃ p : E, ‖p‖ ≤ (M:ℝ) ∧
      (∀ i ∈ w, 1/(M:ℝ) ≤ F i p) ∧ ∀ i ∉ w, F i p ≤ 0 := by
    apply eventually_all.mpr
    intro w
    by_cases u : w ∈ C
    · obtain ⟨p,rfl⟩ := (e _).mp u
      have a : ∀ᶠ M : ℕ in atTop, ∀ i, p ∈ U i → 1/(M:ℝ) ≤ F i p := by
        apply eventually_all.mpr
        intro i
        by_cases g : p ∈ U i
        · filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
            (gt_mem_nhds ((eq i p).mpr g))] with N t _
          exact le_of_lt t
        exact Eventually.of_forall fun _ hp => (g hp).elim
      filter_upwards [a,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop ‖p‖)] with M hm m _
      exact ⟨p,m,hm,fun i hi => le_of_not_gt fun l => hi ((eq i p).mp l)⟩
    exact Eventually.of_forall fun _ g => (u g).elim
  obtain ⟨M,hM,w⟩ := ((eventually_gt_atTop (0:ℕ)).and ev).exists
  obtain ⟨K,hk,o⟩ := Margin.forbid bro op cv proper (M+1)
  refine ⟨M,M,K,F,⟨hM,hk⟩,fun _ => Margin.bounds _,fun _ => Margin.lip _,
    fun i x y _ _ => Margin.quasiconcave (cv i) (proper i) x y,w,?_⟩
  intro v hv
  exact o v (nonempty_iff_ne_empty.mpr (fun z => hv (z.symm ▸ empty)))
    (fun p h => hv ((e _).mpr ⟨p,h⟩))

omit [FiniteDimensional ℝ E] in
theorem realization {C : Set (Set I)} (empty : ∅ ∈ C) {R M K : ℕ} {F : I → E → ℝ}
    (h : Data F C R M K) : ExactOpen E C := by
  let U := fun i => ball (0:E) ((R:ℝ)+1) ∩ {x | 0 < F i x}
  refine ⟨U,fun i => isOpen_ball.inter (isOpen_lt continuous_const (h.lipschitz i).continuous),
    fun i => (convex_ball _ _).inter ?_,?_⟩
  · intro p hp q hq a b ha hb e
    exact lt_of_lt_of_le (lt_min hp hq) (h.shape _ _ _ _ _ ha hb e)
  intro w
  constructor
  · intro hw
    obtain ⟨x,n,p,z⟩ := h.present w hw
    refine ⟨x,?_⟩
    ext i
    constructor
    · intro a
      exact Classical.byContradiction fun b => (not_lt_of_ge (z i b)) a.2
    intro m
    have hm := h.positive.1
    exact ⟨mem_ball_zero_iff.mpr (by linarith),lt_of_lt_of_le (by positivity) (p _ m)⟩
  rintro ⟨x,rfl⟩
  by_contra bad
  have ne : {i | x ∈ U i}.Nonempty := nonempty_iff_ne_empty.mpr (fun q => bad (q.symm ▸ empty))
  obtain ⟨j,hj⟩ := ne
  have hx := hj.1
  have t : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, x ∈ U i → r < F i x := by
    apply eventually_all.mpr
    intro i
    by_cases g : x ∈ U i
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < F i x from g.2))] with v a _
      exact a
    exact Eventually.of_forall fun _ e => (g e).elim
  obtain ⟨r,hr,b⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and t).exists
  obtain ⟨i,hi,a⟩ := h.absent _ bad x (mem_ball_zero_iff.mp hx).le r hr b
  exact hi ⟨hx,pos_of_mul_pos_right (hr.trans_le a) (by positivity)⟩

theorem characterization (bro : AllFix) (C : Set (Set I)) (empty : ∅ ∈ C) :
    ExactOpen E C ↔ ∃ (R M K : ℕ) (F : I → E → ℝ), Data F C R M K := by
  refine ⟨certificate bro empty,?_⟩
  rintro ⟨_,_,_,_,d⟩
  exact realization empty d

end
end QuantCover


namespace QuantCover

theorem simplex_fixed : AllFix := by
  intro n hn f hf
  exact @Brouwer ⟨n,hn⟩ f hf

theorem exact_criterion {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (C : Set (Set I)) (empty : ∅ ∈ C) :
    ExactOpen E C ↔ ∃ (R M K : ℕ) (F : I → E → ℝ), Data F C R M K :=
  characterization simplex_fixed C empty

#print axioms simplex_fixed
#print axioms exact_criterion
end QuantCover

