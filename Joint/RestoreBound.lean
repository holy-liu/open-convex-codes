import RestoreGrid

/-! # A base-three upper bound and a wider range for base two -/

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Restore

variable {n d m : ℕ} {p : Instance} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {x y : ℝ} {u v : Fin n → ℝ → ℝ} {q : Bool}

theorem open_sub {U : Fin p.1 → Set Pt} (h : Realizes p U)
    (l : depth p d) (c : ∀ i, IsCompact (closure (U i))) :
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, facets (H i) ⊆ U i) ∧ (∑ i, (H i).card) ≤ cost p.1 (words p) d := by
  choose P desc vi using fun i => open_strip (h.1 i) (c i) (h.2.1 i)
  obtain ⟨z,t⟩ := PlaneCode.representatives h
  have ctl := open_control h l desc vi
  obtain ⟨T,s,D,u,v,f,g,r,k,a,b,d,_,L,R,ts,e,w⟩ := ready P z
    (bands_from_depth ctl) (bands_from_depth (Width.flip ctl))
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
    obtain ⟨y,A⟩ := a W o
    refine ⟨pt (X (z W)) y,fun i => (t W o i).trans ((desc i (z W)).trans ?_)⟩
    exact (A i).1.trans (((knot (us i) (w W o)).symm).trans (new i (pt (X (z W)) y)).symm)
  rintro ⟨Z,m⟩
  obtain ⟨x,y,j⟩ := sound f g k (fun i => ts (L i)) (fun i => ts (R i))
    (fun a b gap => CompactSweep.step_edge (e a b gap)) (X Z) (Y Z)
  exact (h.2.2 W).mpr ⟨pt x y,fun i => (m i).trans ((new i Z).trans
    ((j i).trans (desc i (pt x y)).symm))⟩
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Restore

variable {n d m : ℕ} {p : Instance} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {x y : ℝ} {u v : Fin n → ℝ → ℝ} {q : Bool}
open CompactSweep

theorem closed_sub {U : Fin p.1 → Set Pt} (h : ClosedModel p U)
    (l : depth p d) (c : ∀ i, IsCompact (U i)) :
    ∃ H : Fin p.1 → Finset Wall, Exact p (fun i => region (H i)) ∧
      (∀ i, region (H i) ⊆ U i) ∧ (∑ i, (H i).card) ≤ totalCost p.1 (words p) d := by
  choose P desc vi using fun i => closed_strip (c i) (h.2.1 i)
  obtain ⟨z,t⟩ := choose_points h.2.2
  have ctl := closed_control h l desc vi
  obtain ⟨T,s,D,u,v,f,g,r,k,a,b,_,d,L,R,ts,e,w⟩ := ready P z
    (bands_from_depth ctl) (bands_from_depth (Width.flip ctl))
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
      obtain ⟨y,A⟩ := a W o
      refine ⟨pt (X (z W)) y,fun i => (t W o i).trans ((desc i (z W)).trans ?_)⟩
      exact (A i).2.trans (((sample (ls i) (us i) (w W o)).symm).trans (new i (pt (X (z W)) y)).symm)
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
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Restore

variable {n d m : ℕ} {p : Instance} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {x y : ℝ} {u v : Fin n → ℝ → ℝ} {q : Bool}

theorem open_bound (h : Ordinary 2 p) (l : depth p d) :
    ∃ H : Fin p.1 → Finset Wall, Realizes p (fun i => facets (H i)) ∧
      (∀ i, IsCompact (closure (facets (H i)))) ∧
      (∑ i, (H i).card) ≤ totalCost p.1 (words p) d := by
  obtain ⟨U,g,c⟩ := clip h
  obtain ⟨H,w,t,b⟩ := open_sub g l c
  exact ⟨H,w,fun i => (c i).of_isClosed_subset isClosed_closure (closure_mono (t i)),
    b.trans (Nat.le_add_left _ (2*p.1))⟩

open CompactSweep

theorem closed_bound {U : Fin p.1 → Set Pt} (h : ClosedModel p U) (l : depth p d) :
    ∃ H : Fin p.1 → Finset Wall, ClosedModel p (fun i => region (H i)) ∧
      (∀ i, IsCompact (region (H i)) ∧ region (H i) ⊆ U i) ∧
      (∑ i, (H i).card) ≤ totalCost p.1 (words p) d := by
  obtain ⟨V,a,c⟩ := clip_closed h
  obtain ⟨H,b,k,j⟩ := closed_sub a l (fun i => (c i).1)
  exact ⟨H,⟨fun i => (CompactSweep.geometry _).1,fun i => (CompactSweep.geometry _).2,b⟩,
    fun i => ⟨(c i).1.of_isClosed_subset (CompactSweep.geometry _).1 (k i),(k i).trans (c i).2⟩,
    j⟩

theorem via_overlap (l : depth p d) : both p (totalCost p.1 (words p) d) :=
  ⟨fun h => open_bound h l,fun _ h => closed_bound h l⟩
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Restore

variable {n d m : ℕ} {p : Instance} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {x y : ℝ} {u v : Fin n → ℝ → ℝ} {q : Bool}

theorem simplify {z : ℕ} (h : m ≤ z) (b : 3^d ≤ z) :
    totalCost n m d ≤ 236 * n^3 * z := by
  by_cases e : n = 0
  · simp [e,totalCost,cost]
  have l : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr e
  have a : 1 ≤ z := (Nat.one_le_pow _ _ (by decide)).trans b
  have r : n ≤ n^2 := by nlinarith
  have k : grid n ≤ 6*n^2 := by unfold grid; omega
  have o : n ≤ n^3 := by nlinarith
  have t : grid n * (2 + 3^d) ≤ 6*n^2 * (3*z) :=
    Nat.mul_le_mul k (by omega)
  calc
    _ = n * (8 + 12 * (m + grid n * (2 + 3^d))) := by unfold totalCost cost sides; ring
    _ ≤ n * (8*z + 12 * (z + 6*n^2 * (3*z))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (by omega)
        (Nat.mul_le_mul_left _ (Nat.add_le_add h t)))
    _ ≤ _ := by linarith only [Nat.mul_le_mul_right z o]

theorem word_bound (p : Instance) : words p ≤ 2^p.1 := by
  apply le_trans (Finset.card_filter_le _ _)
  simp only [Finset.card_univ,Fintype.card_set,Fintype.card_fin]
  rfl

theorem universal (p : Instance) : both p (236 * p.1^3 * 3^p.1) := by
  have d : depth p p.1 := fun W _ =>
    (Fintype.card_le_of_injective (fun i : W => i.val) Subtype.val_injective).trans
      (Fintype.card_fin _).le
  exact (via_overlap d).mono (simplify
    ((word_bound p).trans (Nat.pow_le_pow_left (by decide) _)) le_rfl)

open CompactSweep

theorem least_budgets (n : ℕ) :
    ExpLower.leastTotal n ≤ 236 * n^3 * 3^n ∧
    CompactSweep.least n ≤ 236 * n^3 * 3^n := by
  have o : ExpLower.budget n (236 * n^3 * 3^n) := by
    intro p a h
    subst n
    exact (universal p).1 h
  have c : works n (236 * n^3 * 3^n) := by
    rintro p a ⟨U,h⟩
    subst n
    obtain ⟨H,w,t,b⟩ := (universal p).2 U h
    exact ⟨H,w,fun i => (t i).1,b⟩
  exact ⟨Nat.find_min' ⟨_,o⟩ o,Nat.find_min' ⟨_,c⟩ c⟩
end Restore
end

open Set Filter Topology SweepAxis ExpSweep Width NeuralCode PlaneCode
open scoped Classical
noncomputable section
namespace Restore

variable {n d m : ℕ} {p : Instance} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {x y : ℝ} {u v : Fin n → ℝ → ℝ} {q : Bool}

theorem bit_estimate (n : ℕ) : 236 * n^3 ≤ 2^extra n := by
  have e := (Nat.lt_pow_succ_log_self (b := 2) (by decide) n).le
  apply le_trans (Nat.mul_le_mul (show 236 ≤ 2^8 by decide) (Nat.pow_le_pow_left e 3))
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold extra; omega)

theorem sparse {r : ℕ} (h : depth p d) (b : 3^d ≤ 2^(p.1+r)) :
    both p (2^(p.1+(r+extra p.1))) := by
  have a : words p ≤ 2^(p.1+r) := (word_bound p).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right p.1 r))
  apply (via_overlap h).mono
  apply (simplify a b).trans
  apply (Nat.mul_le_mul_right _ (bit_estimate p.1)).trans
  rw [←pow_add]
  exact le_of_eq (congrArg (fun k : ℕ => (2:ℕ)^k) (by omega))

theorem sublinear_exponent {r : ℕ → ℕ} (h : sublinear r) :
    ∃ e : ℕ → ℕ, sublinear e ∧ ∀ (p : Instance) (d : ℕ), depth p d →
      3^d ≤ 2^(p.1+r p.1) → both p (2^(p.1+e p.1)) :=
  ⟨fun n => r n + extra n,h.add extra_small,fun _ _ a b => sparse a b⟩

theorem ratio_63 (h : depth p d) (a : 100*d ≤ 63*p.1) : both p (2^(p.1+extra p.1)) := by
  have k : ((3:ℕ)^d)^100 ≤ ((2:ℕ)^p.1)^100 := by
    rw [←pow_mul,←pow_mul,mul_comm d,mul_comm p.1]
    apply le_trans (Nat.pow_le_pow_right (by decide) a)
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have l : (3:ℕ)^d ≤ 2^p.1 := by
    by_contra! t
    exact (Nat.pow_lt_pow_left t (by decide : (100:ℕ) ≠ 0)).not_ge k
  simpa only [add_zero,zero_add] using sparse (r := 0) h l
end Restore
end

#print axioms Restore.open_sub
#print axioms Restore.closed_sub
#print axioms Restore.open_bound
#print axioms Restore.closed_bound
#print axioms Restore.via_overlap
#print axioms Restore.universal
#print axioms Restore.least_budgets
#print axioms Restore.sparse
#print axioms Restore.sublinear_exponent
#print axioms Restore.ratio_63
