import WidthGrid

/-! # Both planar models at bounded overlap and the sublinear exponent -/

open Set Filter Topology SweepAxis ExpSweep Four NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Width

variable {n d : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance} {q : Bool}

def restrictStrip (S : Strip) (l r : ℝ) (sub : Icc l r ⊆ Icc S.l S.r) : Strip :=
  ⟨l,r,S.f,S.g,S.fg.subset sub (convex_Icc _ _),S.gg.subset sub (convex_Icc _ _),
    S.fc.mono sub,S.gc.mono sub⟩

theorem bounds {K : Set Pt} (c : IsCompact K) (d : Convex ℝ K) (ne : K.Nonempty) :
    ∃ l r, l ≤ r ∧ X '' K = Icc l r := by
  obtain ⟨a,ha,minx⟩ := c.exists_isMinOn ne X.continuous.continuousOn
  obtain ⟨b,hb,maxx⟩ := c.exists_isMaxOn ne X.continuous.continuousOn
  refine ⟨X a,X b,minx hb,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p,i,rfl⟩
    exact ⟨minx i,maxx i⟩
  exact (d.linear_image X.toLinearMap).ordConnected.out ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩

theorem open_strip {U : Set Pt} (o : IsOpen U) (c : IsCompact (closure U)) (h : Convex ℝ U) :
    ∃ S : Strip, (∀ z, z ∈ U ↔ S.inside (X z) (Y z)) ∧
      ∀ x, S.active x → S.f x + S.g x < 0 := by
  rcases U.eq_empty_or_nonempty with e|ne
  · refine ⟨⟨0,0,fun _ => 0,fun _ => 0,convexOn_const _ (convex_Icc _ _),
      convexOn_const _ (convex_Icc _ _),continuousOn_const,continuousOn_const⟩,?_,?_⟩
    · intro z
      simp [e,Strip.inside,Strip.active]
      grind
    exact fun _ a => (a.1.not_ge a.2.le).elim
  obtain ⟨S,t⟩ := describe o c h
  obtain ⟨l,r,lr,b⟩ := bounds c h.closure ne.closure
  have m : closure (X '' U) = Icc l r := by
    refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) ?_
    · rw [←b]
      exact image_mono subset_closure
    rw [←b]
    exact image_closure_subset_closure_image X.continuous
  have sub : Icc l r ⊆ Icc S.l S.r := by
    rw [←m]
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨z,u,rfl⟩
    exact ⟨((t z).mp u).1.1.le,((t z).mp u).1.2.le⟩
  have im : X '' U = Ioo l r := by
    have op : IsOpen (X '' U) := X.isOpenMap (fun x => ⟨pt x 0,rfl⟩) _ o
    have cv : Convex ℝ (X '' U) := h.linear_image X.toLinearMap
    have v := cv.interior_closure_eq_interior_of_nonempty_interior
      (by rw [op.interior_eq]; exact ne.image _)
    rw [op.interior_eq,m,interior_Icc] at v
    exact v.symm
  refine ⟨restrictStrip S l r sub,?_,?_⟩
  · intro z
    constructor
    · intro u
      exact ⟨show X z ∈ Ioo l r by rw [←im]; exact ⟨z,u,rfl⟩,((t z).mp u).2⟩
    rintro ⟨⟨a,b⟩,z'⟩
    have el : l ∈ Icc S.l S.r := sub ⟨le_rfl,lr⟩
    have er : r ∈ Icc S.l S.r := sub ⟨lr,le_rfl⟩
    exact (t z).mpr ⟨⟨el.1.trans_lt a,b.trans_le er.2⟩,z'⟩
  intro x a
  obtain ⟨z,u,rfl⟩ := im.symm.subset (show x ∈ Ioo l r from a)
  have k := ((t z).mp u).2.1.trans ((t z).mp u).2.2
  change S.f (X z) + S.g (X z) < 0
  linarith only [k]
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Width

variable {n d : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance} {q : Bool}

theorem closed_strip {U : Set Pt} (c : IsCompact U) (h : Convex ℝ U) :
    ∃ S : Strip, (∀ z, z ∈ U ↔ CompactSweep.inside S (X z) (Y z)) ∧
      ∀ x, S.active x → S.f x + S.g x ≤ 0 := by
  rcases U.eq_empty_or_nonempty with e|ne
  · refine ⟨⟨1,0,fun _ => 0,fun _ => 0,convexOn_const _ (convex_Icc _ _),
      convexOn_const _ (convex_Icc _ _),continuousOn_const,continuousOn_const⟩,?_,?_⟩
    · intro z
      simp [e,CompactSweep.inside]
    exact fun _ _ => (zero_add _).le
  obtain ⟨S,t⟩ := CompactSweep.describe_closed c h
  obtain ⟨l,r,_,b⟩ := bounds c h ne
  have sub : Icc l r ⊆ Icc S.l S.r := by
    rw [←b]
    rintro _ ⟨z,u,rfl⟩
    exact ((t z).mp u).1
  refine ⟨restrictStrip S l r sub,?_,?_⟩
  · intro z
    exact ⟨fun u => ⟨b.subset ⟨z,u,rfl⟩,((t z).mp u).2⟩,fun m =>
      (t z).mpr ⟨sub m.1,m.2⟩⟩
  intro x a
  obtain ⟨z,u,rfl⟩ := b.symm.subset (show x ∈ Icc l r from ⟨a.1.le,a.2.le⟩)
  obtain ⟨k,v⟩ := ((t z).mp u).2
  change S.f (X z) + S.g (X z) ≤ 0
  linarith only [k,v]
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Width

variable {n d : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance} {q : Bool}

theorem open_contained {U : Fin p.1 → Set Pt} (h : Realizes p U)
    (l : depth p d) (c : ∀ i, IsCompact (closure (U i))) :
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, facets (H i) ⊆ U i) ∧ (∑ i, (H i).card) ≤ budget p.1 d := by
  choose P desc vi using fun i => open_strip (h.1 i) (c i) (h.2.1 i)
  obtain ⟨z,t⟩ := PlaneCode.representatives h
  have old (W) (o : Occurs p W) (i) (m : i ∈ W) := (desc i (z W)).mp ((t W o i).mp m)
  have pair (W) (o : Occurs p W) (i) (m : i ∈ W) (j) (a : j ∈ W) :
      signTest true ((P i).f (X (z W)) + (P j).g (X (z W))) := by
    change (P i).f (X (z W)) + (P j).g (X (z W)) < 0
    linarith only [(old W o i m).2.1,(old W o j a).2.2]
  obtain ⟨T,s,D,u,v,f,g,r,k,l,a,b,d,_,L,R,ts,e,w⟩ := prepare P z (open_control h l desc vi) pair
    (fun W o i m => ⟨(old W o i m).1.1.le,(old W o i m).1.2.le⟩)
  let Q := revise f g
  have ls (i) : (Q i).l ∈ s := ts (L i)
  have us (i) : (Q i).r ∈ s := ts (R i)
  obtain ⟨H,B⟩ := encode (p := p) Q r
  have new (i) (Z : Pt) : Z ∈ facets (H i) ↔ polygon s (Q i) (X Z) (Y Z) :=
    ((B i).2.2.2 Z).trans (d _ _ i)
  have sub (i) : facets (H i) ⊆ U i := by
    intro Z o
    obtain ⟨m,y,j⟩ := inner Q ls us _ _ i ((new i Z).mp o)
    have q : X Z ∈ Icc (P i).l (P i).r := ⟨m.1.le,m.2.le⟩
    exact (desc i Z).mpr ⟨m,(f.ge i _ q).trans_lt y,j.trans_le (neg_le_neg (g.ge i _ q))⟩
  refine ⟨H,⟨fun i => (B i).2.1,fun i => (B i).2.2.1,?_⟩,sub,
    (Finset.sum_le_sum fun i _ => (B i).1).trans b⟩
  intro W
  constructor
  · intro o
    refine ⟨z W,fun i => ⟨fun m => (new i _).mpr ((knot (us i) (w W)).mpr ?_),
      fun m => (t W o i).mpr (sub i m)⟩⟩
    obtain ⟨j,mj,q⟩ := l W o i m
    obtain ⟨j',mj',q'⟩ := a W o i m
    exact ⟨(old W o i m).1,q.trans_lt (old W o j mj).2.1,
      (old W o j' mj').2.2.trans_le (neg_le_neg q')⟩
  rintro ⟨Z,m⟩
  obtain ⟨x,y,j⟩ := sound f g k (fun i => ts (L i)) (fun i => ts (R i))
    (fun a b gap => CompactSweep.step_edge (e a b gap)) (X Z) (Y Z)
  exact (h.2.2 W).mpr ⟨pt x y,fun i => (m i).trans ((new i Z).trans
    ((j i).trans (desc i (pt x y)).symm))⟩
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Width

variable {n d : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance} {q : Bool}
open CompactSweep

theorem closed_contained {U : Fin p.1 → Set Pt} (h : ClosedModel p U)
    (l : depth p d) (c : ∀ i, IsCompact (U i)) :
    ∃ H : Fin p.1 → Finset Wall, Exact p (fun i => region (H i)) ∧
      (∀ i, region (H i) ⊆ U i) ∧ (∑ i, (H i).card) ≤ cap p.1 d := by
  choose P desc vi using fun i => closed_strip (c i) (h.2.1 i)
  obtain ⟨z,t⟩ := choose_points h.2.2
  have old (W) (o : Occurs p W) (i) (m : i ∈ W) := (desc i (z W)).mp ((t W o i).mp m)
  have pair (W) (o : Occurs p W) (i) (m : i ∈ W) (j) (a : j ∈ W) :
      signTest false ((P i).f (X (z W)) + (P j).g (X (z W))) := by
    change (P i).f (X (z W)) + (P j).g (X (z W)) ≤ 0
    linarith only [(old W o i m).2.1,(old W o j a).2.2]
  obtain ⟨T,s,D,u,v,f,g,r,k,l,a,b,_,d,L,R,ts,e,w⟩ := prepare P z (closed_control h l desc vi) pair
    (fun W o i m => (old W o i m).1)
  let Q := revise f g
  have ls (i) : (Q i).l ∈ s := ts (L i)
  have us (i) : (Q i).r ∈ s := ts (R i)
  let H := fun i => boundary (r i) (Q i)
  have new (i) (Z : Pt) : Z ∈ region (H i) ↔ poly s (Q i) (X Z) (Y Z) :=
    (represent (r i) (Q i) Z).trans (d _ _ i)
  have sub (i) : region (H i) ⊆ U i := by
    intro Z o
    obtain ⟨m,y,j⟩ := shrink (ls i) (us i) ((new i Z).mp o)
    exact (desc i Z).mpr ⟨m,(f.ge i _ m).trans y,(g.ge i _ m).trans j⟩
  refine ⟨H,?_,sub,?_⟩
  · intro W
    constructor
    · intro o
      refine ⟨z W,fun i => ⟨fun m => (new i _).mpr ((sample (ls i) (us i) (w W)).mpr ?_),
        fun m => (t W o i).mpr (sub i m)⟩⟩
      obtain ⟨j,mj,q⟩ := l W o i m
      obtain ⟨j',mj',q'⟩ := a W o i m
      exact ⟨(old W o i m).1,q.trans (old W o j mj).2.1,q'.trans (old W o j' mj').2.2⟩
    rintro ⟨Z,m⟩
    obtain ⟨x,y,j⟩ := correct f g k L R ts e (X Z) (Y Z)
    exact (h.2.2 W).mpr ⟨pt x y,fun i => (m i).trans ((new i Z).trans
      ((j i).trans (desc i (pt x y)).symm))⟩
  have m (i) : (H i).card ≤ 2 + (2 + 2*(r i).card) := by
    change (boundary (r i) (Q i)).card ≤ _
    have u := CompactSweep.size (r i) (Q i)
    omega
  apply le_trans (Finset.sum_le_sum fun i _ => m i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_comm p.1]
  exact Nat.add_le_add_left b _
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Width

variable {n d : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance} {q : Bool}

theorem open_bound (h : Ordinary 2 p) (l : depth p d) :
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, IsCompact (closure (facets (H i)))) ∧
      (∑ i, (H i).card) ≤ cap p.1 d := by
  obtain ⟨U,g,c⟩ := clip h
  obtain ⟨H,w,t,b⟩ := open_contained g l c
  exact ⟨H,w,fun i => (c i).of_isClosed_subset isClosed_closure (closure_mono (t i)),
    b.trans (Nat.le_add_left _ (2*p.1))⟩

open CompactSweep

theorem closed_bound {U : Fin p.1 → Set Pt} (h : ClosedModel p U) (l : depth p d) :
    ∃ H : Fin p.1 → Finset Wall, ClosedModel p (fun i => region (H i)) ∧
      (∀ i, IsCompact (region (H i)) ∧ region (H i) ⊆ U i) ∧
      (∑ i, (H i).card) ≤ cap p.1 d := by
  obtain ⟨V,a,c⟩ := clip_closed h
  obtain ⟨H,b,k,j⟩ := closed_contained a l (fun i => (c i).1)
  exact ⟨H,⟨fun i => (CompactSweep.geometry _).1,fun i => (CompactSweep.geometry _).2,b⟩,
    fun i => ⟨(c i).1.of_isClosed_subset (CompactSweep.geometry _).1 (k i),(k i).trans (c i).2⟩,
    j⟩
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Width

variable {n d : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance} {q : Bool}

def factor (n d : ℕ) := n * (8 + 12 * grid n * (d+1))

theorem simple (n d : ℕ) : cap n d ≤ factor n d * 4^d := by
  have t : 3^d ≤ (4:ℕ)^d := Nat.pow_le_pow_left (by decide) _
  have o : 1 ≤ 4^d := Nat.one_le_pow _ _ (by decide)
  have a : 1 + unitCost d ≤ 3 * (d+1) * 4^d := by
    unfold unitCost
    linarith only [t,o]
  calc
    _ = n * (8 + 4 * (grid n * (1 + unitCost d))) := by unfold cap budget; ring
    _ ≤ n * (8 * 4^d + 4 * (grid n * (3 * (d+1) * 4^d))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (by simpa using Nat.mul_le_mul_left 8 o) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)))
    _ = _ := by unfold factor; ring

theorem adaptive {r : ℕ} (h : 2*d ≤ n+r) : cap n d ≤ factor n d * 2^(n+r) := by
  apply (simple n d).trans
  apply Nat.mul_le_mul_left
  rw [show (4:ℕ) = 2^2 by decide,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) h
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Width

variable {n d : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance} {q : Bool}

/-- The same total cost works for each of the two input models. -/
def both (p : Instance) (k : ℕ) : Prop :=
  (Ordinary 2 p →
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, IsCompact (closure (facets (H i)))) ∧ (∑ i, (H i).card) ≤ k) ∧
  (∀ U, CompactSweep.ClosedModel p U →
    ∃ H : Fin p.1 → Finset Wall, CompactSweep.ClosedModel p (fun i => CompactSweep.region (H i)) ∧
      (∀ i, IsCompact (CompactSweep.region (H i)) ∧ CompactSweep.region (H i) ⊆ U i) ∧
      (∑ i, (H i).card) ≤ k)

theorem both.mono {k l : ℕ} (w : both p k) (t : k ≤ l) : both p l := by
  constructor
  · intro h
    obtain ⟨H,e,c,b⟩ := w.1 h
    exact ⟨H,e,c,b.trans t⟩
  intro U h
  obtain ⟨H,e,c,b⟩ := w.2 U h
  exact ⟨H,e,c,b.trans t⟩

theorem overlap_budget (h : depth p d) : both p (factor p.1 d * 4^d) :=
  both.mono ⟨fun o => open_bound o h,fun _ c => closed_bound c h⟩ (simple p.1 d)

theorem factor_estimate (b : d ≤ n) : factor n d ≤ 2^8 * n^4 := by
  by_cases z : n = 0
  · simp [factor,z]
  have h : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr z
  have t : n ≤ n^2 := by nlinarith
  have u : 1 ≤ n^3 := Nat.one_le_pow _ _ h
  have f : grid n ≤ 6 * n^2 := by unfold grid; omega
  have g : d+1 ≤ 2 * n := by omega
  calc
    _ ≤ n * (8 * n^3 + 12 * (6*n^2) * (2*n)) := by
      unfold factor
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (by simpa using Nat.mul_le_mul_left 8 u)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 12 f) g))
    _ = 152 * n^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

def extra (n : ℕ) := 12 + 4 * Nat.log 2 n

theorem absorb (b : d ≤ n) : factor n d ≤ 2^extra n := by
  have e := (Nat.lt_pow_succ_log_self (b := 2) (by decide) n).le
  apply le_trans (factor_estimate b)
  apply le_trans (Nat.mul_le_mul_left (2^8) (Nat.pow_le_pow_left e 4))
  rw [←pow_mul,←pow_add]
  exact le_of_eq (congrArg (fun k : ℕ => (2:ℕ)^k) (by unfold extra; omega))

theorem excess {r : ℕ} (h : depth p d) (a : 2*d ≤ p.1+r) :
    both p (2^(p.1 + (r + extra p.1))) := by
  have e : depth p (min d p.1) := by
    intro W o
    exact le_min (h W o) ((Fintype.card_le_of_injective (fun i : W => i.val) Subtype.val_injective).trans (Fintype.card_fin _).le)
  apply (overlap_budget e).mono
  have b := absorb (Nat.min_le_right d p.1)
  apply le_trans (Nat.mul_le_mul_right _ b)
  rw [show (4:ℕ) = 2^2 by decide,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Width

variable {n d : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ} {p : Instance} {q : Bool}

def sublinear (e : ℕ → ℕ) := Tendsto (fun n => (e n : ℝ) / (n : ℝ)) atTop (𝓝 0)

theorem log_small : sublinear (Nat.log 2) := by
  have g : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop (2^m)] with n t
    exact Nat.le_log_of_pow_le (by decide) t
  have b : Tendsto (fun n : ℕ => (Nat.log 2 n : ℝ) / (2:ℝ)^(Nat.log 2 n))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 2 by norm_num)).comp g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b ?_ ?_
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n h
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp h))

theorem extra_small : sublinear extra := by
  have l := (show Tendsto (fun n => (Nat.log 2 n : ℝ) / (n:ℝ)) atTop (𝓝 0)
    from log_small).const_mul (4:ℝ)
  have h := (tendsto_const_div_atTop_nhds_zero_nat (12:ℝ)).add l
  simpa [sublinear,extra,add_div,mul_div_assoc] using h

theorem sublinear.add {r t : ℕ → ℕ} (h : sublinear r) (g : sublinear t) :
    sublinear (fun n => r n + t n) := by
  unfold sublinear at *
  simpa only [Nat.cast_add,add_div,zero_add] using h.add g

/-- One sublinear additive exponent works uniformly for both models and every input
whose maximum word size obeys the given bound. -/
theorem half_depth {r : ℕ → ℕ} (h : sublinear r) :
    ∃ e : ℕ → ℕ, sublinear e ∧ ∀ (p : Instance) (d : ℕ), depth p d →
      2*d ≤ p.1 + r p.1 → both p (2^(p.1 + e p.1)) :=
  ⟨fun n => r n + extra n,h.add extra_small,fun _ _ w t => excess w t⟩
end Width
end

#print axioms Width.open_strip
#print axioms Width.closed_strip
#print axioms Width.open_contained
#print axioms Width.closed_contained
#print axioms Width.open_bound
#print axioms Width.closed_bound
#print axioms Width.overlap_budget
#print axioms Width.excess
#print axioms Width.half_depth
