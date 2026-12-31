import TraceShift

/-! # A common mesh with selected comparisons -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet
open scoped Classical
noncomputable section
namespace TraceCut

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I}
variable {u v w : I → ℝ → ℝ} {Q : ℝ → Set I → Prop} {A B : Set I}
variable {C : Set I → Prop} {q : Bool}
variable {n : ℕ} {P : Fin n → Strip} {K : I → ℝ → ℝ} {ε : ℝ}

omit [Fintype I] in
theorem room_order (e : endsIn F L) (l : straight F L F.f) (a : arranged F L)
    (r : room L x y) (h : tests F E x A) : tests F E y A := by
  by_cases m : x ∈ L
  · rwa [r.eq m]
  intro i p j q k w ix jx
  by_contra! v
  have i' := (r.same_dom e i).mpr ix
  have j' := (r.same_dom e j).mpr jx
  obtain ⟨b,c,g,u,z⟩ := neighbours (e i).1 (e i).2
    (i'.1.lt_of_ne (fun q => m (q ▸ (e i).1)))
    (i'.2.lt_of_ne (fun q => m (q.symm ▸ (e i).2))) m
  obtain ⟨d,o,t⟩ := a b c g
  have iy : y ∈ Ioo b c := ⟨(r b g.1).1.mp u,(r c g.2.1).2.mp z⟩
  exact (h i p j q k w i' j').not_ge ((ordered_gap e l g d o t iy jx ix v).2.2 x ⟨u,z⟩)

omit [Fintype I] in
theorem rooms (e : endsIn F L) (l : straight F L F.f) (a : arranged F L)
    (iq : inRooms R Q) : inRooms (R ∪ L) (policy E F Q) := by
  intro x y v A z
  exact ⟨iq (v.restrict Finset.subset_union_left) _ z.1,
    room_order e l a (v.restrict Finset.subset_union_right) z.2⟩

omit [Fintype I] in
theorem initial (E : Finset I) (a : agrees F Q F.f) :
    agrees F (policy E F Q) F.f := fun _ _ h => ⟨a _ _ h,plain h⟩
structure Traced (E : Finset I) (q : Bool) (F G : Family I) (C : Set I → Prop)
    (T D R s : Finset ℝ) (u : I → ℝ → ℝ) : Prop extends
    Good F T D (policy E F (permit q F G C D R T)) u where
  flat : straight F s u
  paths : alternatives (change toGood.ok) s D R E

theorem Traced.count {k m t : ℕ} (h : Traced E q F G C T D R s u)
    (d : D.card ≤ k) (r : R.card ≤ m) (v : 3^Fintype.card I ≤ 3^t*m) :
    (corners (change h.ok) s).card ≤ Outlet.unitCost (Fintype.card I) k m t * 2^E.card :=
  priced h.paths r d v

theorem prepare (same : Same F G) (ed : endsIn F D) (z : pins F G D)
    (ts : T ⊆ R) (ds : D ⊆ s) (rs : R ⊆ s) (c : consistent F R T)
    (h : high F T D (policy E F (permit q F G C D R T)) u)
    (a : mesh_agrees F (policy E F (permit q F G C D R T)) s u) :
    Traced E q F G C T D R s u := by
  have f := flat_high (ends_mono ed ds) ds (ts.trans rs) h a
  refine ⟨h.1,f,fork h ed ds (ts.trans rs) f ts ?_⟩
  intro x n m
  exact inRooms.local (permit_rooms z same ed c) (fun w => (Finset.mem_union.mp w).elim n m)

theorem paired (E : Finset (Fin n)) {C : Set (Fin n) → Prop}
    (el : endsIn (botF P) D) (z : pins (botF P) (topF P) D)
    (zL : piece P L) (gL : sorted P L) (ne : L.Nonempty) (tr : T ⊆ R)
    (c : consistent (botF P) R T) (c' : consistent (topF P) R T)
    (h : ∀ x, clean (botF P) x → reads q (botF P) (topF P) C x) :
    ∃ s u v, D ⊆ s ∧ R ⊆ s ∧ L ⊆ s ∧
      Traced E q (botF P) (topF P) C T D R s u ∧
      Traced E q (topF P) (botF P) C T D R s v := by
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
  exact ⟨s,u,v,ds,rs,l,prepare a el z tr ds rs c U e,
    prepare b eh z.flip tr ds rs c' V f⟩
end TraceCut
end

#print axioms TraceCut.room_order
#print axioms TraceCut.prepare
#print axioms TraceCut.paired
