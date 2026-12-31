import TraceOutput

/-! # The cost of retaining the chosen comparisons -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet
open scoped Classical
noncomputable section
namespace TraceCut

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

theorem pair_cost {m t : ℕ} (w : 3^n ≤ 3^t*m)
    (a : safe q P C) (me : meets E C) (e : endsIn (botF P) D)
    (l : endsIn (botF P) R) (tr : T ⊆ R) (p : pins (botF P) (topF P) D)
    (c : consistent (botF P) R T) (c' : consistent (topF P) R T)
    (h : Traced E q (botF P) (topF P) C T D R s u)
    (g : Traced E q (topF P) (botF P) C T D R s v)
    (pi : piece P L) (ls : L ⊆ s) (rs : R ⊆ s) (rn : R.Nonempty)
    (db : D.card ≤ guardCost n) (rb : R.card ≤ m) :
    ∃ B W, ∃ M : Finset ℝ, M.card ≤ coarseCost n m t * 2^E.card ∧ Model q P P B W C T M := by
  obtain ⟨K,k⟩ := profiles (botF P) tr rn
  obtain ⟨J,j⟩ := profiles (topF P) tr rn
  obtain ⟨δ,d,q₁⟩ := gentle s (botF P) u K
  obtain ⟨ε,b,q₂⟩ := gentle s (topF P) v J
  let A₁ := corners (change h.ok) s
  let A₂ := corners (change g.ok) s
  let r := R ∪ (A₁ ∪ A₂)
  have r₁ : r ⊆ s := Finset.union_subset rs (Finset.union_subset
    (Outlet.corners_sub _ _) (Outlet.corners_sub _ _))
  have rr : R ⊆ r := Finset.subset_union_left
  have ec := ends_mono l (rr.trans (core_in s r))
  have ct : 3^Fintype.card (Fin n) ≤ 3^t*m := by simpa using w
  have a₁ : A₁.card ≤ Outlet.unitCost n (guardCost n) m t * 2^E.card := by simpa using h.count db rb ct
  have a₂ : A₂.card ≤ Outlet.unitCost n (guardCost n) m t * 2^E.card := by simpa using g.count db rb ct
  let f := k.moves l tr h.ok d
  let z := j.moves l tr g.ok b
  refine ⟨shiftedStrips h.ok g.ok k j d b,revise f z,enlarge s r,?_,
    sub_revise f z,safe_final a me e l tr p c c' h.toGood g.toGood k j d b,
    kept_pins f z (k.strict h.ok d) (j.strict g.ok b) p (Finset.Subset.refl T),
    apply_sides h.ok g.ok k j d b l tr ec ?_ ?_⟩
  · apply (enlarge_size s r).trans
    have x := rb.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^E.card))
    unfold coarseCost
    rw [mul_assoc 3,add_mul,mul_assoc 2]
    apply Nat.mul_le_mul_left
    exact (Finset.card_union_le ..).trans (Nat.add_le_add x
      ((Finset.card_union_le ..).trans (by omega)))
  · exact fun i => coarse_side pi.1 l ls rr r₁ pi.2.1 h.ok h.flat
      (Finset.subset_union_left.trans Finset.subset_union_right) k q₁ i _ rfl rfl
  exact fun i => coarse_side (F := topF P) pi.1 l ls rr r₁ pi.2.2 g.ok g.flat
    (Finset.subset_union_right.trans Finset.subset_union_right) j q₂ i _ rfl rfl


theorem thin {m t : ℕ} (w : 3^n ≤ 3^t*m)
    (a : safe q P C) (me : meets E C) (ne : T.Nonempty)
    (l : endsIn (botF P) T) (b : 3*T.card ≤ m) :
    ∃ A B W, ∃ M : Finset ℝ, M.card ≤ coarseCost n m t * 2^E.card ∧ Model q P A B W C T M := by
  obtain ⟨A,L,tl,pi,arr,et,h,sub,k⟩ := start l ne a
  obtain ⟨D,e,p,db⟩ := anchors A
  let R := enlarge L T
  have tr : T ⊆ R := core_in L T
  have rl : R ⊆ L := enlarged_sub tl
  have c := aligned pi.1 pi.2.1 arr.1 rl (Finset.Subset.refl R)
  have c' := aligned (F := topF A) pi.1 pi.2.2 arr.2 rl (Finset.Subset.refl R)
  obtain ⟨s,u,v,_,rs,ls,f,g⟩ := paired E e p pi arr (ne.mono tl) tr c c' h.read
  obtain ⟨B,W,M,z,q⟩ := pair_cost w h me e (ends_mono et tr) tr p c c' f g
    pi ls rs (ne.mono tr) db ((enlarge_size L T).trans b)
  refine ⟨A,B,W,M,z,fun i d x y t => sub _ _ _ _ (q.sub i d x y t),
    q.ok,?_,q.exactCuts⟩
  intro x m y
  obtain ⟨z,r⟩ := k x m y
  obtain ⟨w,b⟩ := q.keep x m z
  exact ⟨w,fun i => ⟨(r i).1.trans (b i).1,(r i).2.trans (b i).2⟩⟩
end TraceCut
end

#print axioms TraceCut.pair_cost
#print axioms TraceCut.thin
