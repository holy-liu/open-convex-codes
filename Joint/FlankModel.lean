import FlankCount

/-! # A pair of convex families on a common mesh -/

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
variable {n : ℕ} {P : Fin n → Strip}
structure Packet (E : Finset I) (q : Bool) (F G : Family I) (C : Set I → Prop)
    (T D R s : Finset ℝ) (u : I → ℝ → ℝ) : Prop extends
    Good F T D (policy E F (permit q F G C D R T)) u where
  flat : straight F s u
  paths : two (change toGood.ok) s D R E

theorem prepare (same : Same F G) (ed : endsIn F D) (z : pins F G D)
    (ts : T ⊆ R) (ds : D ⊆ s) (rs : R ⊆ s) (c : consistent F R T)
    (h : high F T D (policy E F (permit q F G C D R T)) u)
    (me : meets E C) (read : ∀ x, clean F x → reads q F G C x) (o : Allowed G T D v)
    (a : mesh_agrees F (policy E F (permit q F G C D R T)) s u) :
    Packet E q F G C T D R s u := by
  have f := flat_high (ends_mono ed ds) ds (ts.trans rs) h a
  exact ⟨h.1,f,Flank.fork same ed z me read c h o ds (ts.trans rs) f ts⟩

theorem paired (E : Finset (Fin n)) {C : Set (Fin n) → Prop}
    (me : meets E C)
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
  exact ⟨s,u,v,ds,rs,l,Flank.prepare a el z tr ds rs c U me h V.1.ok e,
    Flank.prepare b eh z.flip tr ds rs c' V me j U.1.ok f⟩
end Flank
end

open Set Filter Topology SweepAxis ExpSweep Width Outlet
open scoped Classical
noncomputable section
open TraceCut
open Reach
open Columns
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}
variable {G : Family I} {q : Bool} {B : Set I}
variable {R L : Finset ℝ}
variable {n : ℕ} {P : Fin n → Strip}
variable {C : Set (Fin n) → Prop} {P' : Fin n → Strip}
open Restore
variable {u v K J : Fin n → ℝ → ℝ} {δ ε : ℝ}
variable {E : Finset (Fin n)}

theorem pair_cost {m j d z : ℕ} (w : budget d z m j)
    (cap : size d z E C) (vi : viable q (botF P) (topF P)) (ds : D ⊆ s)
    (a : safe q P C) (me : meets E C) (e : endsIn (botF P) D)
    (l : endsIn (botF P) R) (tr : T ⊆ R) (p : pins (botF P) (topF P) D)
    (c : consistent (botF P) R T) (c' : consistent (topF P) R T)
    (h : Packet E q (botF P) (topF P) C T D R s u)
    (g : Packet E q (topF P) (botF P) C T D R s v)
    (pi : piece P L) (ls : L ⊆ s) (rs : R ⊆ s) (rn : R.Nonempty)
    (db : D.card ≤ guardCost n) (rb : R.card ≤ m) :
    ∃ B W, ∃ M : Finset ℝ, M.card ≤ storage n m j ∧ Model q P P B W C T M := by
  obtain ⟨K,k⟩ := profiles (botF P) tr rn
  obtain ⟨J,j'⟩ := profiles (topF P) tr rn
  obtain ⟨δ,pos,q₁⟩ := gentle s (botF P) u K
  obtain ⟨ε,b,q₂⟩ := gentle s (topF P) v J
  let A₁ := corners (change h.ok) s
  let A₂ := corners (change g.ok) s
  let r := R ∪ (A₁ ∪ A₂)
  have r₁ : r ⊆ s := Finset.union_subset rs (Finset.union_subset
    (Outlet.corners_sub _ _) (Outlet.corners_sub _ _))
  have rr : R ⊆ r := Finset.subset_union_left
  have ec := ends_mono l (rr.trans (core_in s r))
  have same : Same (botF P) (topF P) := fun _ => rfl
  have a₁ : A₁.card ≤ Columns.charge n (guardCost n) j := by
    simpa using Flank.all_labels same p e ds cap vi a.read
      (ordinary h.toGood) g.ok h.paths rb w db
  have a₂ : A₂.card ≤ Columns.charge n (guardCost n) j := by
    have flip : Same (topF P) (botF P) := fun _ => rfl
    have read : ∀ x, clean (topF P) x → reads q (topF P) (botF P) C x :=
      fun _ w => reads.flip (a.read _ w)
    simpa using Flank.all_labels flip p.flip e ds cap (mirror same vi) read
      (ordinary g.toGood) h.ok g.paths rb w db
  let f := k.moves l tr h.ok pos
  let z := j'.moves l tr g.ok b
  refine ⟨shiftedStrips h.ok g.ok k j' pos b,revise f z,enlarge s r,?_,
    sub_revise f z,safe_final a me e l tr p c c' h.toGood g.toGood k j' pos b,
    kept_pins f z (k.strict h.ok pos) (j'.strict g.ok b) p (Finset.Subset.refl T),
    apply_sides h.ok g.ok k j' pos b l tr ec ?_ ?_⟩
  · apply (enlarge_size s r).trans
    unfold storage
    apply Nat.mul_le_mul_left
    exact (Finset.card_union_le ..).trans (Nat.add_le_add rb
      ((Finset.card_union_le ..).trans (by omega)))
  · exact fun i => coarse_side pi.1 l ls rr r₁ pi.2.1 h.ok h.flat
      (Finset.subset_union_left.trans Finset.subset_union_right) k q₁ i _ rfl rfl
  exact fun i => coarse_side (F := topF P) pi.1 l ls rr r₁ pi.2.2 g.ok g.flat
    (Finset.subset_union_right.trans Finset.subset_union_right) j' q₂ i _ rfl rfl


theorem thin {m j d z : ℕ} (w : budget d z m j)
    (cap : size d z E C) (vi : viable q (botF P) (topF P))
    (a : safe q P C) (me : meets E C) (ne : T.Nonempty)
    (l : endsIn (botF P) T) (b : 3*T.card ≤ m) :
    ∃ A B W, ∃ M : Finset ℝ, M.card ≤ storage n m j ∧ Model q P A B W C T M := by
  obtain ⟨A,L,tl,pi,arr,et,j,h,sub,k⟩ := setup l ne a vi
  obtain ⟨D,e,p,db⟩ := anchors A
  let R := enlarge L T
  have tr : T ⊆ R := core_in L T
  have rl : R ⊆ L := enlarged_sub tl
  have c := aligned pi.1 pi.2.1 arr.1 rl (Finset.Subset.refl R)
  have c' := aligned (F := topF A) pi.1 pi.2.2 arr.2 rl (Finset.Subset.refl R)
  obtain ⟨s,u,v,ds,rs,ls,f,g⟩ := Flank.paired E me e p pi arr (ne.mono tl) tr c c' h.read
  obtain ⟨B,W,M,z,q⟩ := Flank.pair_cost w cap j ds h me e (ends_mono et tr) tr p c c' f g
    pi ls rs (ne.mono tr) db ((enlarge_size L T).trans b)
  refine ⟨A,B,W,M,z,fun i d x y t => sub _ _ _ _ (q.sub i d x y t),
    q.ok,?_,q.exactCuts⟩
  intro x m y
  obtain ⟨z,r⟩ := k x m y
  obtain ⟨w,b⟩ := q.keep x m z
  exact ⟨w,fun i => ⟨(r i).1.trans (b i).1,(r i).2.trans (b i).2⟩⟩
end Flank
end

#print axioms Flank.prepare
#print axioms Flank.paired
#print axioms Flank.pair_cost
#print axioms Flank.thin
