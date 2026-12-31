import OutletSides

/-! # A small model with all marked cuts, under local intersection closure -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}
variable {G : Family I} {q : Bool} {B : Set I}
variable {R L : Finset ℝ}
variable {n : ℕ} {P : Fin n → Strip}
variable {C : Set (Fin n) → Prop} {P' : Fin n → Strip}
open Restore
variable {K J u v : Fin n → ℝ → ℝ} {δ ε : ℝ}
variable {r M : Finset ℝ} {S : Strip} {f g : ℝ → ℝ}
open CompactSweep

def guardCost (n : ℕ) := 2*n+3*n^2
def coarseCost (n m t : ℕ) := 3*(m+2*unitCost n (guardCost n) m t)

structure Model (q : Bool) (P A B W : Fin n → Strip) (C : Set (Fin n) → Prop)
    (T s : Finset ℝ) : Prop where
  sub : smaller P W
  ok : safe q W C
  keep : keepsCuts P W T
  exactCuts : twoSides A B W s

theorem corners_sub (F : Family I) (s : Finset ℝ) : corners F s ⊆ s :=
  Finset.filter_subset _ _

theorem combine_sides {m t : ℕ} (w : 3^n ≤ 3^t*m)
    (a : safe q P C) (me : localMeet C) (e : endsIn (botF P) D)
    (l : endsIn (botF P) R) (tr : T ⊆ R) (p : pins (botF P) (topF P) D)
    (c : consistent (botF P) R T) (c' : consistent (topF P) R T)
    (h : Prepared q (botF P) (topF P) C T D R s u)
    (g : Prepared q (topF P) (botF P) C T D R s v)
    (pi : piece P L) (ls : L ⊆ s) (rs : R ⊆ s) (rn : R.Nonempty)
    (db : D.card ≤ guardCost n) (rb : R.card ≤ m) :
    ∃ B W, ∃ M : Finset ℝ, M.card ≤ coarseCost n m t ∧ Model q P P B W C T M := by
  obtain ⟨K,k⟩ := profiles (botF P) tr rn
  obtain ⟨J,j⟩ := profiles (topF P) tr rn
  obtain ⟨δ,d,q₁⟩ := gentle s (botF P) u K
  obtain ⟨ε,b,q₂⟩ := gentle s (topF P) v J
  let A₁ := corners (change h.ok) s
  let A₂ := corners (change g.ok) s
  let r := R ∪ (A₁ ∪ A₂)
  have r₁ : r ⊆ s := Finset.union_subset rs (Finset.union_subset
    (corners_sub _ _) (corners_sub _ _))
  have rr : R ⊆ r := Finset.subset_union_left
  have ec := ends_mono l (rr.trans (core_in s r))
  have ct : 3^Fintype.card (Fin n) ≤ 3^t*m := by simpa using w
  have a₁ : A₁.card ≤ unitCost n (guardCost n) m t := by simpa using h.count db rb ct
  have a₂ : A₂.card ≤ unitCost n (guardCost n) m t := by simpa using g.count db rb ct
  let f := k.moves l tr h.ok d
  let z := j.moves l tr g.ok b
  refine ⟨shiftedStrips h.ok g.ok k j d b,revise f z,enlarge s r,?_,
    sub_revise f z,safe_output a me e l tr p c c' h.toGood g.toGood k j d b,
    kept_pins f z (k.strict h.ok d) (j.strict g.ok b) p (Finset.Subset.refl T),
    apply_sides h.ok g.ok k j d b l tr ec ?_ ?_⟩
  · apply (enlarge_size s r).trans
    apply Nat.mul_le_mul_left
    exact (Finset.card_union_le ..).trans (Nat.add_le_add rb
      ((Finset.card_union_le ..).trans (by omega)))
  · exact fun i => coarse_side pi.1 l ls rr r₁ pi.2.1 h.ok h.flat
      (Finset.subset_union_left.trans Finset.subset_union_right) k q₁ i _ rfl rfl
  exact fun i => coarse_side (F := topF P) pi.1 l ls rr r₁ pi.2.2 g.ok g.flat
    (Finset.subset_union_right.trans Finset.subset_union_right) j q₂ i _ rfl rfl


theorem thin_model {m t : ℕ} (w : 3^n ≤ 3^t*m)
    (a : safe q P C) (me : localMeet C) (ne : T.Nonempty)
    (l : endsIn (botF P) T) (b : 3*T.card ≤ m) :
    ∃ A B W, ∃ M : Finset ℝ, M.card ≤ coarseCost n m t ∧ Model q P A B W C T M := by
  obtain ⟨A,L,tl,pi,arr,et,h,sub,k⟩ := start l ne a
  obtain ⟨D,e,p,db⟩ := anchors A
  let R := enlarge L T
  have tr : T ⊆ R := core_in L T
  have rl : R ⊆ L := enlarged_sub tl
  have c := aligned pi.1 pi.2.1 arr.1 rl (Finset.Subset.refl R)
  have c' := aligned (F := topF A) pi.1 pi.2.2 arr.2 rl (Finset.Subset.refl R)
  obtain ⟨s,u,v,_,rs,ls,f,g⟩ := prepare_pair e p (ne.mono tl) tr c c' h.read
  obtain ⟨B,W,M,z,q⟩ := combine_sides w h me e (ends_mono et tr) tr p c c' f g
    pi ls rs (ne.mono tr) db ((enlarge_size L T).trans b)
  refine ⟨A,B,W,M,z,fun i d x y t => sub _ _ _ _ (q.sub i d x y t),
    q.ok,?_,q.exactCuts⟩
  intro x m y
  obtain ⟨z,r⟩ := k x m y
  obtain ⟨w,b⟩ := q.keep x m z
  exact ⟨w,fun i => ⟨(r i).1.trans (b i).1,(r i).2.trans (b i).2⟩⟩
end Outlet
end

#print axioms Outlet.combine_sides
#print axioms Outlet.thin_model
