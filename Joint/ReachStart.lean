import ReachWords

/-! # Preserving nonempty vertical fibers during interpolation -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Reach

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {n : ℕ} {P : Fin n → Strip}
variable {C : Set (Fin n) → Prop}

/-- Keep the signs of the diagonal tests also on the preparatory mesh,
so that a nonempty interior fiber remains nonempty. -/
theorem setup (e : endsIn (botF P) T) (ne : T.Nonempty) (a : safe q P C)
    (vi : viable q (botF P) (topF P)) :
    ∃ P' s, T ⊆ s ∧ Outlet.piece P' s ∧ Outlet.sorted P' s ∧ endsIn (botF P') T ∧
      viable q (botF P') (topF P') ∧ safe q P' C ∧ smaller P P' ∧ Restore.keepsCuts P P' T := by
  obtain ⟨D,_,pinset,_⟩ := anchors P
  obtain ⟨s,w,k⟩ := CompactSweep.subdivide P (T ∪ D) (ne.mono Finset.subset_union_left)
  have ts : T ⊆ s := Finset.subset_union_left.trans w
  have ds : D ⊆ s := Finset.subset_union_right.trans w
  have es := ends_mono e ts
  obtain ⟨u,f,l⟩ := interpolate es
  obtain ⟨v,g,r⟩ := interpolate (F := topF P) es
  let P' := revise f g
  have p : Outlet.piece P' s := ⟨es,l,r⟩
  have c : crosses P s u v := by
    intro i j x b t w
    rw [f.fix i x t.1 t.2,g.fix j x w.1 w.2]
    exact id
  refine ⟨P',s,ts,p,fixed_order f g es k,e,?_,?_,sub_revise f g,?_⟩
  · intro i x a b
    have m : x ∈ (botF P).dom i := ⟨a.le,b.le⟩
    exact ((pinset.mono ds).kept (fun _ => rfl) f g x i i m m q).mp (vi i x a b)
  · intro x y
    cases q
    · obtain ⟨z,w,h⟩ := CompactSweep.correct f g c (fun i => Finset.mem_union_left _ (e i).1)
        (fun i => Finset.mem_union_left _ (e i).2) w k x y
      convert a z w using 1
      ext i
      exact (p.matches i x y).2.symm.trans (h i)
    obtain ⟨z,w,h⟩ := sound f g c (fun i => (es i).1)
      (fun i => (es i).2) (fun i j t => CompactSweep.step_edge (k i j t)) x y
    convert a z w using 1
    ext i
    exact (p.matches i x y).1.symm.trans (h i)
  intro x m y
  refine ⟨y,?_⟩
  intro i
  have eq (t : x ∈ (botF P).dom i) :
      (P i).f x = u i x ∧ (P i).g x = v i x :=
    ⟨(f.fix _ _ (ts m) t).symm,(g.fix _ _ (ts m) t).symm⟩
  constructor
  · apply and_congr_right
    intro o
    obtain ⟨l,r⟩ := eq ⟨o.1.le,o.2.le⟩
    rw [l,r]; exact Iff.rfl
  apply and_congr_right
  intro o
  rw [(eq o).1,(eq o).2]
  exact Iff.rfl


omit [Fintype I] in
theorem mirror (same : Same F G) (ok : viable q F G) : viable q G F := by
  intro i x a b
  have y : x ∈ Ioo (F.l i) (F.r i) := by
    have r : Icc (F.l i) (F.r i) = Icc (G.l i) (G.r i) := same i
    have m : x ∈ Ioo (G.l i) (G.r i) := ⟨a,b⟩
    rwa [←interior_Icc,r,interior_Icc]
  rw [add_comm]
  exact ok i x y.1 y.2

def storeCost (n d h m t : ℕ) := 3*(m+2*whole n d h (guardCost n) m t)

def total (n d h m t : ℕ) := n*(8+4*storeCost n d h m t)
end Reach
end

#print axioms Reach.setup
#print axioms Reach.mirror
