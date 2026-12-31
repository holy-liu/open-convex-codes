import FlankVolume

/-! # Golden ratio and selected-label estimates in each band -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}
variable {α β : ℝ} {w : I → ℝ}
variable {t' b K m M L u : ℕ} {δ : ℝ}

def bound (d m M : ℕ) := 2 * (d * (d+1)) * (3+6*(d+1)) * (m*M)

theorem count {n : ℕ} (paths : two F s D R E)
    (g : Price E α β w) (d : 1 ≤ δ) (v : 3 ≤ (1 + α) * δ)
    (r : (1+α)^t' * δ^E.card ≤ M) (u : Fintype.card I ≤ n)
    (e : D.card ≤ 2) (y : R.card ≤ m) (l : 3^n ≤ 3^t' * m) :
    (corners F s).card ≤ bound n m M := by
  have h := Flank.markers paths.1 (D ∪ R) g d v r
  have mp : 1 ≤ m := by
    by_contra! q
    rw [show m = 0 by omega,mul_zero] at l
    exact (by positivity : 0 < 3^n).not_ge l
  have c : (D ∪ R).card ≤ 3*m := (Finset.card_union_le ..).trans (by omega)
  have f := (Nat.pow_le_pow_right (by decide : (0:ℕ) < 3) u).trans l
  have le : 2 * (Fintype.card I * (Fintype.card I + 1) *
      ((D ∪ R).card * (3^t' * M) + M * (3 * ((Fintype.card I+1) *
        (3^Fintype.card I * D.card))))) ≤ 3^t' * bound n m M := by
    calc
      _ ≤ 2 * (n * (n+1) * (3*m * (3^t' * M) + M * (3 * ((n+1) *
              (3^t' * m * 2))))) := by gcongr
      _ = _ := by unfold bound; ring
  have k : (3:ℝ)^t' * (corners F s).card ≤ (3:ℝ)^t' * bound n m M := by
    calc
      _ ≤ (3:ℝ)^t' * (2 * ∑ a ∈ special F s (D ∪ R), amount w a) :=
        mul_le_mul_of_nonneg_left (Flank.cancel paths g) (by positivity)
      _ = 2 * ((3:ℝ)^t' * ∑ a ∈ special F s (D ∪ R), amount w a) := by ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
        exact_mod_cast le
  exact_mod_cast le_of_mul_le_mul_left k (by positivity)
end Flank
end

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}
variable {α β : ℝ} {w : I → ℝ}
variable {t' b K m M L u : ℕ} {δ : ℝ}

open Real

theorem golden (I : Type) :
    Price (∅ : Finset I) (goldenRatio-1) ((goldenRatio-1)^2) (fun _ => goldenRatio-1) := by
  have u := goldenRatio_sq
  have m := one_lt_goldenRatio
  have p := goldenRatio_lt_two
  refine ⟨?_,by linarith only [p],le_rfl,?_,?_,fun _ => le_rfl,fun _ _ => rfl,?_⟩
  · nlinarith only [u,m]
  · intro i
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [p])
  · linarith only [u]
  intro i h
  exact (Finset.notMem_empty _ h).elim

omit [Fintype I] in
theorem tariff (E : Finset I) :
    Price E (2/3) (2/9) (fun i => if i ∈ E then 2 else 2/3) := by
  constructor
  · norm_num
  · norm_num
  · norm_num
  · intro i
    split <;> norm_num
  · norm_num
  · intro i
    split <;> norm_num
  · exact fun _ m => if_neg m
  exact fun _ m => if_pos m

def budget (d z m j : ℕ) :=
  ∃ t M : ℕ, 3^d ≤ 3^t*m ∧ bound d m M ≤ j ∧
    ((z = 0 ∧ goldenRatio^t ≤ M) ∨ (5/3:ℝ)^t * (9/5:ℝ)^z ≤ M)

theorem local_count {n h j : ℕ} (paths : two F s D R E)
    (u : Fintype.card I ≤ n) (a : E.card ≤ h)
    (e : D.card ≤ 2) (y : R.card ≤ m) (b : budget n h m j) :
    (corners F s).card ≤ j := by
  obtain ⟨t,M,l,g,q⟩ := b
  apply le_trans _ g
  rcases q with ⟨rfl,b⟩|b
  · have z := Finset.card_eq_zero.mp (show E.card = 0 by omega)
    subst E
    apply Flank.count paths (golden I) (δ := 2) (by norm_num) _ _ u e y l
    · linarith only [(golden I).half]
    simpa using b
  apply Flank.count paths (tariff E) (δ := 9/5) (by norm_num) (by norm_num) _ u e y l
  rw [show (1:ℝ)+2/3 = 5/3 by norm_num]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/5) a)
    (by positivity)).trans b
end Flank
end

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
open Reach
open Columns
namespace Flank

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {M S : Set I}

variable {B : Set I} {Q : ℝ → Set I → Prop} {z : ℝ}
variable {w : ℕ}

theorem in_band (same : Same F G) (z : pins F G D)
    (ed : endsIn F D) (ds : D ⊆ s) (cap : size d h E C)
    (vi : viable q F G) (read : ∀ x, clean F x → reads q F G C x)
    (f : Good F T D (permit q F G C D R T) u) (g : Allowed G T D v)
    (paths : two (change f.ok) s D R E)
    (gap : Gap D a b) (r : R.card ≤ m) (c : budget d h m w) (i : I) :
    (Width.piece (change f.ok) s i a b).card ≤ w := by
  rcases (Width.piece (change f.ok) s i a b).eq_empty_or_nonempty with e|⟨x,w⟩
  · simp [e]
  obtain ⟨k,hx⟩ := Finset.mem_filter.mp w
  have b₁ : F.atK s i x := own_at (F := change f.ok) k
  have act : clean F x := by
    intro j l
    obtain ⟨m,r⟩ := spans ed gap hx l
    exact ⟨m.trans_lt hx.1,hx.2.trans_le r⟩
  obtain ⟨M,l,u⟩ := common same (read _ act) i
  let A := band q F G x i
  have inc : A ⊆ M := (in_pool vi act i).trans u
  obtain ⟨S,ib,reps⟩ := pick_set (sig C M) (show i ∈ A from ⟨b₁.2,rfl⟩)
  have eq := equal_graphs same z ed f g vi gap hx u
  have h₁ := Flank.localized (group_band (q := q) same z ed ds gap hx i f.ok g)
    reps eq inc gap paths
  have e : ({a,b} : Finset ℝ).card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨n,b'⟩ := sizes cap l inc reps
  exact (Finset.card_le_card (include_corner ib)).trans (Flank.local_count h₁ n b' e r c)

theorem one_label (same : Same F G) (z : pins F G D)
    (ed : endsIn F D) (ds : D ⊆ s) (cap : size d h E C)
    (vi : viable q F G) (read : ∀ x, clean F x → reads q F G C x)
    (f : Good F T D (permit q F G C D R T) u) (g : Allowed G T D v)
    (paths : two (change f.ok) s D R E)
    (r : R.card ≤ m) (c : budget d h m w) (i : I) :
    (own (change f.ok) s i).card ≤ D.card * (1+w) := by
  refine (Finset.card_le_card (cover_knots (F := change f.ok) (D := D) ed i)).trans ?_
  rw [Nat.mul_add,Nat.mul_one]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  apply le_trans Finset.card_biUnion_le
  have cost (p : ℝ × ℝ) (k : p ∈ gaps D) :
      (Width.piece (change f.ok) s i p.1 p.2).card ≤ w :=
    Flank.in_band same z ed ds cap vi read f g paths (Finset.mem_filter.mp k).2 r c i
  apply le_trans (Finset.sum_le_sum cost)
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (gap_count D)

theorem all_labels {k : ℕ} (same : Same F G) (z : pins F G D)
    (ed : endsIn F D) (ds : D ⊆ s) (cap : size d h E C)
    (vi : viable q F G) (read : ∀ x, clean F x → reads q F G C x)
    (f : Good F T D (permit q F G C D R T) u) (g : Allowed G T D v)
    (paths : two (change f.ok) s D R E)
    (r : R.card ≤ m) (c : budget d h m w) (b : D.card ≤ k) :
    (corners (change f.ok) s).card ≤ Columns.charge (Fintype.card I) k w := by
  let U := Finset.univ.biUnion (own (change f.ok) s)
  have sub : corners (change f.ok) s ⊆ U := by
    intro x hx
    obtain ⟨l,i,p,j,o,e,w,u⟩ := Finset.mem_filter.mp hx
    have eq : j = i := e
    subst j
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨l,(),p,(),?_,rfl,w,?_⟩⟩
    · exact fun _ y _ z a b e => o i y i z a b e
    exact fun _ _ y a => u i rfl y a
  apply (Finset.card_le_card sub).trans
  apply le_trans Finset.card_biUnion_le
  apply (Finset.sum_le_sum (fun i _ => Flank.one_label same z ed ds cap vi read f g paths r c i)).trans
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Columns.charge]
  gcongr
end Flank
end

#print axioms Flank.count
#print axioms Flank.golden
#print axioms Flank.tariff
#print axioms Flank.local_count
#print axioms Flank.in_band
#print axioms Flank.one_label
#print axioms Flank.all_labels
