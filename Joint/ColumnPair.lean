import ColumnCount

/-! # The stronger obstruction property on a common grid -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
open Reach
namespace Columns

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I} {A : Set I} {q : Bool}
variable {d h m : ℕ} {C : Set I → Prop} {u v : I → ℝ → ℝ}
variable {M S : Set I}
variable {n : ℕ} {P : Fin n → Strip}
structure Packet (E : Finset I) (q : Bool) (F G : Family I) (C : Set I → Prop)
    (T D R s : Finset ℝ) (u : I → ℝ → ℝ) : Prop extends
    Good F T D (policy E F (permit q F G C D R T)) u where
  flat : straight F s u
  paths : strong (change toGood.ok) s D R E

theorem prepare (same : Same F G) (ed : endsIn F D) (z : pins F G D)
    (ts : T ⊆ R) (ds : D ⊆ s) (rs : R ⊆ s) (c : consistent F R T)
    (h : high F T D (policy E F (permit q F G C D R T)) u)
    (a : mesh_agrees F (policy E F (permit q F G C D R T)) s u) :
    Packet E q F G C T D R s u := by
  have f := flat_high (ends_mono ed ds) ds (ts.trans rs) h a
  refine ⟨h.1,f,Columns.fork h ed ds (ts.trans rs) f ts ?_⟩
  intro x n m
  exact inRooms.local (permit_rooms z same ed c) (fun w => (Finset.mem_union.mp w).elim n m)

theorem paired (E : Finset (Fin n)) {C : Set (Fin n) → Prop}
    (el : endsIn (botF P) D) (z : pins (botF P) (topF P) D)
    (zL : piece P L) (gL : sorted P L) (ne : L.Nonempty) (tr : T ⊆ R)
    (c : consistent (botF P) R T) (c' : consistent (topF P) R T)
    (h : ∀ x, clean (botF P) x → reads q (botF P) (topF P) C x) :
    ∃ s u v, D ⊆ s ∧ R ⊆ s ∧ L ⊆ s ∧
      Packet E q (botF P) (topF P) C T D R s u ∧
      Packet E q (topF P) (botF P) C T D R s v := by
  let F := botF P
  let G := topF P
  have a : Same F G := fun _ => rfl
  have b : Same G F := fun _ => rfl
  have eh : endsIn G D := el
  obtain ⟨u,U⟩ := attain el T (initial E (initial_permit (R := R) (T := T) a el h))
  have j : ∀ x, clean G x → reads q G F C x := fun x m => reads.flip (h x m)
  obtain ⟨v,V⟩ := attain eh T (initial E (initial_permit (R := R) (T := T) b eh j))
  obtain ⟨s,d,l,e,f⟩ := mesh_pair (P := P) U.1.ok V.1.ok
    (ends_mono el (Finset.subset_union_left.trans Finset.subset_union_left))
    (rooms (E := E) zL.1 zL.2.1 gL.1 (permit_rooms (q := q) (C := C) z a el c))
    (rooms (F := G) (E := E) zL.1 zL.2.2 gL.2 (permit_rooms (q := q) (C := C) z.flip b eh c')) L ne
  have w : D ∪ R ⊆ s := Finset.subset_union_left.trans d
  have ds : D ⊆ s := Finset.subset_union_left.trans w
  have rs : R ⊆ s := Finset.subset_union_right.trans w
  exact ⟨s,u,v,ds,rs,l,Columns.prepare a el z tr ds rs c U e,
    Columns.prepare b eh z.flip tr ds rs c' V f⟩
end Columns
end

#print axioms Columns.prepare
#print axioms Columns.paired
