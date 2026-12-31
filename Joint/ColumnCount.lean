import ColumnGeometry

/-! # Two counts on the quotient family of graphs -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
open Reach
namespace Columns

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {M S : Set I}
variable {w : ℕ}

def enough (d h m w : ℕ) :=
  3^d * 2 ≤ w ∨ ∃ t, 3^d ≤ 3^t*m ∧ each d h m t ≤ w

def charge (n k w : ℕ) := n*(k*(1+w))

theorem in_band (same : Same F G) (z : pins F G D)
    (ed : endsIn F D) (ds : D ⊆ s) (cap : size d h E C)
    (vi : viable q F G) (read : ∀ x, clean F x → reads q F G C x)
    (f : Good F T D (permit q F G C D R T) u) (g : Allowed G T D v)
    (paths : strong (change f.ok) s D R E)
    (gap : Gap D a b) (r : R.card ≤ m) (c : enough d h m w) (i : I) :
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
  have h₁ := localized (group_band (q := q) same z ed ds gap hx i f.ok g)
    reps eq inc gap paths
  have e : ({a,b} : Finset ℝ).card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨n,b'⟩ := sizes cap l inc reps
  have pow := Nat.pow_le_pow_right (by decide : (3:ℕ) > 0) n
  apply (Finset.card_le_card (include_corner ib)).trans
  rcases c with a|⟨t,mul,p⟩
  · exact (ExpSweep.count h₁.1).trans ((Nat.mul_le_mul pow e).trans a)
  apply (priced h₁ r e (pow.trans mul)).trans
  apply le_trans _ p
  unfold each Outlet.unitCost
  gcongr <;> decide

theorem one_label (same : Same F G) (z : pins F G D)
    (ed : endsIn F D) (ds : D ⊆ s) (cap : size d h E C)
    (vi : viable q F G) (read : ∀ x, clean F x → reads q F G C x)
    (f : Good F T D (permit q F G C D R T) u) (g : Allowed G T D v)
    (paths : strong (change f.ok) s D R E)
    (r : R.card ≤ m) (c : enough d h m w) (i : I) :
    (own (change f.ok) s i).card ≤ D.card * (1+w) := by
  refine (Finset.card_le_card (cover_knots (F := change f.ok) (D := D) ed i)).trans ?_
  rw [Nat.mul_add,Nat.mul_one]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  apply le_trans Finset.card_biUnion_le
  have cost (p : ℝ × ℝ) (k : p ∈ gaps D) :
      (Width.piece (change f.ok) s i p.1 p.2).card ≤ w :=
    in_band same z ed ds cap vi read f g paths (Finset.mem_filter.mp k).2 r c i
  apply le_trans (Finset.sum_le_sum cost)
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (gap_count D)

theorem all_labels {k : ℕ} (same : Same F G) (z : pins F G D)
    (ed : endsIn F D) (ds : D ⊆ s) (cap : size d h E C)
    (vi : viable q F G) (read : ∀ x, clean F x → reads q F G C x)
    (f : Good F T D (permit q F G C D R T) u) (g : Allowed G T D v)
    (paths : strong (change f.ok) s D R E)
    (r : R.card ≤ m) (c : enough d h m w) (b : D.card ≤ k) :
    (corners (change f.ok) s).card ≤ charge (Fintype.card I) k w := by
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
  apply (Finset.sum_le_sum (fun i _ => one_label same z ed ds cap vi read f g paths r c i)).trans
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,charge]
  gcongr
end Columns
end

#print axioms Columns.in_band
#print axioms Columns.one_label
#print axioms Columns.all_labels
