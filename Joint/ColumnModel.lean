import ColumnPair

/-! # Bounding the mesh in terms of local membership columns -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet
open scoped Classical
noncomputable section
open TraceCut
open Reach
namespace Columns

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

def storage (n m w : ℕ) := 3*(m+2*charge n (guardCost n) w)

def total (n m w : ℕ) := n*(8+4*storage n m w)

theorem pair_cost {m j d z : ℕ} (w : enough d z m j)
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
  have a₁ : A₁.card ≤ charge n (guardCost n) j := by
    simpa using Columns.all_labels same p e ds cap vi a.read
      (ordinary h.toGood) g.ok h.paths rb w db
  have a₂ : A₂.card ≤ charge n (guardCost n) j := by
    have flip : Same (topF P) (botF P) := fun _ => rfl
    have read : ∀ x, clean (topF P) x → reads q (topF P) (botF P) C x :=
      fun _ w => reads.flip (a.read _ w)
    simpa using Columns.all_labels flip p.flip e ds cap (mirror same vi) read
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


theorem thin {m j d z : ℕ} (w : enough d z m j)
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
  obtain ⟨s,u,v,ds,rs,ls,f,g⟩ := Columns.paired E e p pi arr (ne.mono tl) tr c c' h.read
  obtain ⟨B,W,M,z,q⟩ := Columns.pair_cost w cap j ds h me e (ends_mono et tr) tr p c c' f g
    pi ls rs (ne.mono tr) db ((enlarge_size L T).trans b)
  refine ⟨A,B,W,M,z,fun i d x y t => sub _ _ _ _ (q.sub i d x y t),
    q.ok,?_,q.exactCuts⟩
  intro x m y
  obtain ⟨z,r⟩ := k x m y
  obtain ⟨w,b⟩ := q.keep x m z
  exact ⟨w,fun i => ⟨(r i).1.trans (b i).1,(r i).2.trans (b i).2⟩⟩
end Columns
end

#print axioms Columns.pair_cost
#print axioms Columns.thin
