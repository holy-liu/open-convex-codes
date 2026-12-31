import ColumnTransfer

/-! # Equal columns force equality along an entire band -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
open Reach
namespace Columns

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {M S : Set I}

theorem common (same : Same F G) (r : reads q F G C x) (i : I) :
    ∃ M, C M ∧ pool q F G x i ⊆ M := by
  obtain ⟨y,t⟩ := pool_cut q F G x i
  refine ⟨_,r y,fun j m => ?_⟩
  have b := (t j m).2
  rw [←sub_neg_eq_add] at b
  exact ⟨⟨m.1.1,(t j m).1⟩,⟨by rw [←same]; exact m.1.1,b⟩⟩

omit [Fintype I] in
theorem in_pool (vi : viable q F G) (c : clean F x) (i : I) :
    band q F G x i ⊆ pool q F G x i := by
  rintro j ⟨m,z⟩
  exact ⟨z.symm.subset ⟨m, vi j _ (c _ m).1 (c _ m).2⟩, z.subset⟩

omit [Fintype I] in
theorem pool_same (same : Same F G) (z : pins F G D) (ed : endsIn F D)
    (r : room D x y) (m : j ∈ band q F G x i) :
    pool q F G y j ⊆ pool q F G x i := by
  have eq : row q F G x i = row q F G y j := m.2.trans (z.row_keep same ed r m.1)
  intro k w
  have kx := (r.same_dom ed _).mpr w.1.1
  have u : row q F G x k = row q F G y k := z.row_keep same ed r kx
  exact ⟨eq.symm.subset w.1,eq.subset.trans (w.2.trans u.symm.subset)⟩

omit [Fintype I] in
theorem compare (same : Same F G) (z : pins F G D) (ed : endsIn F D)
    (f : Good F T D (permit q F G C D R T) u) (o : Allowed G T D v)
    (vi : viable q F G) (r : room D x y) (c : clean F y) (k : y ∉ D)
    (pc : pool q F G x i ⊆ M)
    {l : I} (jh : j ∈ band q F G x i) (lh : l ∈ band q F G x i)
    (h : sig C M j = sig C M l) : u l y ≤ u j y := by
  by_contra! lt
  let A := {k | u k y < u l y}
  have cut' : cut F u y A := fun _ a _ b _ _ => lt_of_lt_of_le a (le_of_not_gt b)
  have sep := splits_row (q := q) (z.kept same f.ok o y) cut'
  have j' := (r.same_dom ed _).mp jh.1
  have l' := (r.same_dom ed _).mp lh.1
  have e : row q F G y j = row q F G y l :=
    (z.row_keep same ed r jh.1).symm.trans
      (jh.2.symm.trans (lh.2.trans (z.row_keep same ed r lh.1)))
  have w := (f.cuts _ _ cut' k).1 j l j' l' lt (lt_irrefl (u l y)) e
  have sub : A ∩ row q F G y j ⊆ M := by
    apply Subset.trans _ ((pool_same same z ed r jh).trans pc)
    exact fun n b => ⟨b.2,e.subset.trans (sep n l b.2.1 l' b.1 (lt_irrefl (u l y)))⟩
  have h' : j ∈ row q F G y j := ⟨j',vi j _ (c j j').1 (c j j').2⟩
  exact lt_irrefl (u l y) ((same_bit h w sub).mp ⟨lt,h'⟩).1

omit [Fintype I] in
theorem equal_graphs (same : Same F G) (z : pins F G D) (ed : endsIn F D)
    (f : Good F T D (permit q F G C D R T) u) (o : Allowed G T D v)
    (vi : viable q F G) (gap : Gap D a b) (hx : x ∈ Ioo a b)
    (pc : pool q F G x i ⊆ M) :
    matchesOn (sig C M) (change f.ok) (band q F G x i) a b := by
  intro j h l m t
  have spans' {r : I} (w : r ∈ band q F G x i) : Icc a b ⊆ F.dom r :=
    fun _ v => ⟨(spans ed gap hx w.1).1.trans v.1,v.2.trans (spans ed gap hx w.1).2⟩
  have eq : EqOn (u j) (u l) (Ioo a b) := by
    intro y hy
    have c : clean F y := by
      intro r g
      obtain ⟨l,r⟩ := spans ed gap hy g
      exact ⟨l.trans_lt hy.1,hy.2.trans_le r⟩
    have no : y ∉ D := fun v => hy.2.not_ge (gap.2.2.2 _ v hy.1)
    have r := room_gap gap (Finset.Subset.refl D) hx (Ioo_subset_Icc_self hy) no
    exact (compare same z ed f o vi r c no pc m h t.symm).antisymm
      (compare same z ed f o vi r c no pc h m t)
  exact eq.of_subset_closure ((f.ok.ct j).mono (spans' h)) ((f.ok.ct l).mono (spans' m))
    Ioo_subset_Icc_self (by rw [closure_Ioo gap.2.2.1.ne])

end Columns
end

#print axioms Columns.common
#print axioms Columns.in_pool
#print axioms Columns.pool_same
#print axioms Columns.compare
#print axioms Columns.equal_graphs
