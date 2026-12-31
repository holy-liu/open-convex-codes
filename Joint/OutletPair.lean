import OutletGuide

/-! # Simultaneously saturating the two sides without charging the interpolating mesh -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}
variable {G : Family I} {q : Bool} {C : Set I → Prop} {B : Set I}
variable {R L : Finset ℝ}
variable {n : ℕ} {P : Fin n → Strip}

omit [Fintype I] in
theorem ends_mono (ed : endsIn F D) (ds : D ⊆ s) : endsIn F s :=
  fun i => ⟨ds (ed i).1,ds (ed i).2⟩

theorem anchors (P : Fin n → Strip) :
    ∃ D, endsIn (botF P) D ∧ pins (botF P) (topF P) D ∧ D.card ≤ 2*n+3*n^2 := by
  obtain ⟨t,m,z⟩ := make_pins (botF P) (topF P)
  let u := Finset.univ.image fun i => (P i).l
  let v := Finset.univ.image fun i => (P i).r
  refine ⟨u ∪ v ∪ t,?_,z.mono Finset.subset_union_right,?_⟩
  · intro i
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))),Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  have a : u.card ≤ n := Finset.card_image_le.trans (by simp)
  have b : v.card ≤ n := Finset.card_image_le.trans (by simp)
  rw [Fintype.card_fin] at m
  exact (Finset.card_union_le ..).trans (Nat.add_le_add
    ((Finset.card_union_le ..).trans (by omega)) m)

def unitCost (n k m t : ℕ) :=
  n*(n+1)*(1+3*((n+1)*k))*(2^t*m)+2^n*k

structure Prepared (q : Bool) (F G : Family I) (C : Set I → Prop)
    (T D R s : Finset ℝ) (u : I → ℝ → ℝ) : Prop extends
    Good F T D (permit q F G C D R T) u where
  flat : straight F s u
  paths : branching (change toGood.ok) s D R

theorem Prepared.count {k m t : ℕ} (h : Prepared q F G C T D R s u)
    (d : D.card ≤ k) (r : R.card ≤ m) (v : 3^Fintype.card I ≤ 3^t*m) :
    (corners (change h.ok) s).card ≤ unitCost (Fintype.card I) k m t :=
  both_counts h.paths r d v

theorem prepare_side (same : Same F G) (ed : endsIn F D) (z : pins F G D)
    (ts : T ⊆ R) (ds : D ⊆ s) (rs : R ⊆ s) (c : consistent F R T)
    (h : high F T D (permit q F G C D R T) u)
    (a : mesh_agrees F (permit q F G C D R T) s u) :
    Prepared q F G C T D R s u := by
  have f := flat_high (ends_mono ed ds) ds (ts.trans rs) h a
  refine ⟨h.1,f,fork h ed ds (ts.trans rs) f ts ?_⟩
  intro x n m
  exact inRooms.local (permit_rooms z same ed c) (fun w => (Finset.mem_union.mp w).elim n m)


omit [Fintype I] in
theorem reads.flip (h : reads q F G C x) : reads q G F C x := by
  intro y
  rw [inter_comm]
  simpa only [neg_neg] using h (-y)

theorem prepare_pair {C : Set (Fin n) → Prop}
    (el : endsIn (botF P) D) (z : pins (botF P) (topF P) D)
    (ne : L.Nonempty) (tr : T ⊆ R)
    (c : consistent (botF P) R T) (c' : consistent (topF P) R T)
    (h : ∀ x, clean (botF P) x → reads q (botF P) (topF P) C x) :
    ∃ s u v, D ⊆ s ∧ R ⊆ s ∧ L ⊆ s ∧
      Prepared q (botF P) (topF P) C T D R s u ∧
      Prepared q (topF P) (botF P) C T D R s v := by
  let F := botF P
  let G := topF P
  have a : Same F G := fun _ => rfl
  have b : Same G F := fun _ => rfl
  have eh : endsIn G D := el
  obtain ⟨u,U⟩ := attain el T (initial_permit (R := R) (T := T) a el h)
  have j : ∀ x, clean G x → reads q G F C x := fun x m => reads.flip (h x m)
  obtain ⟨v,V⟩ := attain eh T (initial_permit (R := R) (T := T) b eh j)
  obtain ⟨s,d,l,e,f⟩ := mesh_pair (P := P) U.1.ok V.1.ok
    (ends_mono el Finset.subset_union_left) (permit_rooms (q := q) (C := C) z a el c)
    (permit_rooms (q := q) (C := C) z.flip b eh c') L ne
  have ds : D ⊆ s := Finset.subset_union_left.trans d
  have rs : R ⊆ s := Finset.subset_union_right.trans d
  exact ⟨s,u,v,ds,rs,l,prepare_side a el z tr ds rs c U e,
    prepare_side b eh z.flip tr ds rs c' V f⟩
end Outlet
end

#print axioms Outlet.anchors
#print axioms Outlet.Prepared.count
#print axioms Outlet.prepare_pair
