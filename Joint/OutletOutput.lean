import OutletBlend

/-! # No extraneous word and every marked slice is retained -/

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
variable {u v K J : Fin n → ℝ → ℝ} {δ ε : ℝ}

theorem safe_output (a : safe q P C) (me : localMeet C) (e : endsIn (botF P) D)
    (l : endsIn (botF P) R) (tr : T ⊆ R) (p : pins (botF P) (topF P) D)
    (c : consistent (botF P) R T) (c' : consistent (topF P) R T)
    (h : Good (botF P) T D (permit q (botF P) (topF P) C D R T) u)
    (g : Good (topF P) T D (permit q (topF P) (botF P) C D R T) v)
    (k : Profile (botF P) T R K) (j : Profile (topF P) T R J)
    (d : 0 < δ) (b : 0 < ε) :
    safe q (revise (k.moves l tr h.ok d) (j.moves l tr g.ok b)) C := by
  let f := k.moves l tr h.ok d
  let w := j.moves l tr g.ok b
  let S := revise f w
  have same : Same (botF P) (topF P) := fun _ => rfl
  intro x y
  by_cases t : x ∈ D
  · convert a x y using 1
    ext i
    constructor
    · exact sub_revise f w i q x y
    have eq (z : x ∈ (botF P).dom i) :
        (S i).f x = (P i).f x ∧ (S i).g x = (P i).g x :=
      ⟨f.fix _ _ t z,w.fix _ _ t z⟩
    change hit q (P i) x y → hit q (S i) x y
    cases q
    · intro z
      exact ⟨z.1,(eq z.1).1.trans_le z.2.1,(eq z.1).2.trans_le z.2.2⟩
    intro z
    have m := eq ⟨z.1.1.le,z.1.2.le⟩
    exact ⟨z.1,m.1.trans_lt z.2.1,z.2.2.trans_eq (congrArg Neg.neg m.2.symm)⟩
  have cl : clean (botF P) x := fun i m =>
    ⟨m.1.lt_of_ne (fun z => t (z ▸ (e i).1)),m.2.lt_of_ne
      (fun z => t (z.symm ▸ (e i).2))⟩
  have read := a.read x cl
  have z := p.kept same h.ok g.ok x
  rw [sit (P := S) cl]
  exact combine (F := botF P) (G := topF P) same read f.ge w.ge (p.kept same f w x)
    (safe_blend same me read l tr h z t k c d y)
    (safe_blend (fun i => (same i).symm) me (reads.flip read) l tr g
      (reverse_cross same z) t j c' b (-y))

theorem tip_order_pins (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
    (a : strictAt (botF P) s T u) (b : strictAt (topF P) s T v)
    (tr : pins (botF P) (topF P) D) (xt : x ∈ T) (xs : x ∈ s)
    (i : Tip n) (hi : x ∈ (botF P).dom i.1) (j : Tip n) (hj : x ∈ (botF P).dom j.1) :
    height P x i < height P x j ↔ height (revise f g) x i < height (revise f g) x j := by
  have si : (botF P).atK s i.1 x := ⟨xs,hi⟩
  have sj : (botF P).atK s j.1 x := ⟨xs,hj⟩
  have ti : (topF P).atK s i.1 x := ⟨xs,hi⟩
  have tj : (topF P).atK s j.1 x := ⟨xs,hj⟩
  rcases i with ⟨i,i'⟩
  rcases j with ⟨j,j'⟩
  cases i' <;> cases j'
  · exact strict_iff f a si sj xt
  · have eq := tr.kept (fun _ => rfl) f g x i j hi hj true
    change (P i).f x + (P j).g x < 0 ↔ u i x + v j x < 0 at eq
    change (P i).f x < -(P j).g x ↔ u i x < -v j x
    exact (show (P i).f x < -(P j).g x ↔ (P i).f x + (P j).g x < 0 by
      constructor <;> intro h <;> linarith only [h]).trans (eq.trans (by
        constructor <;> intro h <;> linarith only [h]))
  · have eq := tr.kept (fun _ => rfl) f g x j i hj hi false
    change (P j).f x + (P i).g x ≤ 0 ↔ u j x + v i x ≤ 0 at eq
    change -(P i).g x < (P j).f x ↔ -v i x < u j x
    rw [←not_le,←not_le (a := u j x)]
    apply not_congr
    exact (show (P j).f x ≤ -(P i).g x ↔ (P j).f x + (P i).g x ≤ 0 by
      constructor <;> intro h <;> linarith only [h]).trans (eq.trans (by
        constructor <;> intro h <;> linarith only [h]))
  change -(P i).g x < -(P j).g x ↔ -v i x < -v j x
  rw [neg_lt_neg_iff,neg_lt_neg_iff]
  exact strict_iff g b tj ti xt

theorem kept_pins (f : Allowed (botF P) s D u) (g : Allowed (topF P) s D v)
    (a : strictAt (botF P) s T u) (b : strictAt (topF P) s T v)
    (tr : pins (botF P) (topF P) D) (ts : T ⊆ s) :
    keepsCuts P (revise f g) T := by
  intro x k y
  let A := {i : Tip n | x ∈ (botF P).dom i.1}
  obtain ⟨z,w⟩ := SweepAxis.transport A (height P x) (height (revise f g) x)
    (tip_order_pins f g a b tr k (ts k)) y
  refine ⟨z,?_⟩
  intro i
  have cut (h : x ∈ (botF P).dom i) :
      ((P i).f x < y ↔ u i x < z) ∧ (y < -(P i).g x ↔ z < -v i x) ∧
      ((P i).f x ≤ y ↔ u i x ≤ z) ∧ ((P i).g x ≤ -y ↔ v i x ≤ -z) := by
    have lo := w (i,false) h
    have hi := w (i,true) h
    refine ⟨lo.1,hi.2,not_lt.symm.trans ((not_congr lo.2).trans not_lt),?_⟩
    have e : -(P i).g x < y ↔ -v i x < z := hi.1
    have eq : y ≤ -(P i).g x ↔ z ≤ -v i x :=
      not_lt.symm.trans ((not_congr e).trans not_lt)
    exact le_neg.trans (eq.trans le_neg.symm)
  constructor
  · apply and_congr_right
    intro o
    obtain ⟨lo,hi,_⟩ := cut ⟨o.1.le,o.2.le⟩
    exact and_congr lo hi
  apply and_congr_right
  intro o
  exact and_congr (cut o).2.2.1 (cut o).2.2.2
end Outlet
end

#print axioms Outlet.safe_output
#print axioms Outlet.tip_order_pins
#print axioms Outlet.kept_pins
