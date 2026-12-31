import TracePair

/-! # Legal intersections after the witness perturbation -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet
open scoped Classical
noncomputable section
namespace TraceCut

variable {I : Type} [Fintype I] {F G : Family I} {s D T R L : Finset ℝ} {E : Finset I}
variable {a b p t x y : ℝ} {i j : I}
variable {u v w : I → ℝ → ℝ} {Q : ℝ → Set I → Prop} {A B : Set I}
variable {C : Set I → Prop} {q : Bool}
variable {n : ℕ} {P : Fin n → Strip} {K : I → ℝ → ℝ} {ε : ℝ}

theorem licensed_final (same : Same F G) (me : meets E C)
    (r : reads q F G C x) (e : endsIn F R) (tr : T ⊆ R)
    (h : Good F T D (policy E F (permit q F G C D R T)) u)
    (co : crossing F G u v x) (n : x ∉ D)
    (k : Profile F T R K) (c : consistent F R T) (d : 0 < ε) (y : ℝ) :
    licensed q F G C x (passes q F (blend F u K ε) x y) := by
  by_cases t : x ∈ T
  · exact natural same r (at_mark (k.moves e tr h.ok d) t (passes_cut _ _ _ _ _))
  by_cases m : corridor R T x
  · exact natural same r (inside_cut d k c (ordinary h) n m (passes_cut _ _ _ _ _))
  have p := passes_cut q F F.f x y
  have z := outside_cut k e t m (passes_cut q F (shift u K ε) x y)
  have orig' : crossing F G F.f G.f x := fun _ _ _ _ _ => Iff.rfl
  rw [blend_pass]
  exact combine_cuts same r me (plain p) (h.cuts _ _ z).2 (splits_row orig' p) (splits_row co z)
    (natural same r p) ((h.cuts x _ z).1 n).1
end TraceCut
end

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

theorem safe_final (a : safe q P C) (me : meets E C) (e : endsIn (botF P) D)
    (l : endsIn (botF P) R) (tr : T ⊆ R) (p : pins (botF P) (topF P) D)
    (c : consistent (botF P) R T) (c' : consistent (topF P) R T)
    (h : Good (botF P) T D (policy E (botF P) (permit q (botF P) (topF P) C D R T)) u)
    (g : Good (topF P) T D (policy E (topF P) (permit q (topF P) (botF P) C D R T)) v)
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
    (licensed_final same me read l tr h z t k c d y)
    (licensed_final (fun i => (same i).symm) me (reads.flip read) l tr g
      (reverse_cross same z) t j c' b (-y))
end TraceCut
end

#print axioms TraceCut.licensed_final
#print axioms TraceCut.safe_final
