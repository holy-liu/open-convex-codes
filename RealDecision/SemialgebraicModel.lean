import Mathlib.Algebra.MvPolynomial.Eval
import SpecializedModel

/-! # Semialgebraic models with unrestricted real coefficients -/
open QuantCover.Lattice SampleAccess
open scoped Classical
noncomputable section
namespace RealDec
variable {I J : Type} {d : ℕ} {p : OpenConvexCodes.Input}

def plug (a : Env I) (x : Space d) : Env (I ⊕ Fin d) :=
  Sum.elim a (fun i => x i)

/-- Finite Boolean combinations of strict polynomial inequalities.
The coefficients can be arbitrary real numbers. -/
inductive Semialgebraic : Set (Space d) → Prop
  | pos (q : MvPolynomial (Fin d) ℝ) :
      Semialgebraic {x | 0 < MvPolynomial.eval (fun i => x i) q}
  | inter {U V} : Semialgebraic U → Semialgebraic V → Semialgebraic (U ∩ V)
  | union {U V} : Semialgebraic U → Semialgebraic V → Semialgebraic (U ∪ V)
  | compl {U} : Semialgebraic U → Semialgebraic Uᶜ

theorem polynomial (q : MvPolynomial (Fin d) ℝ) :
    ∃ (I : Type) (_ : Finite I) (f : Env (I ⊕ Fin d) → ℝ) (a : Env I),
      Expr f ∧ ∀ x : Space d, f (plug a x) = MvPolynomial.eval (fun i => x i) q := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Unit,inferInstance,fun z => z (.inl ()),fun _ => c,Expr.idx _,?_⟩
    intro x
    rw [MvPolynomial.eval_C]
    rfl
  | add u v hu hv =>
    obtain ⟨I,fi,f,a,h,e⟩ := hu
    obtain ⟨J,fj,g,b,k,t⟩ := hv
    let L := fun z : Env ((I ⊕ J) ⊕ Fin d) => Sum.elim (base (base z)) (more z)
    let R := fun z : Env ((I ⊕ J) ⊕ Fin d) => Sum.elim (more (base z)) (more z)
    have s : Subst L := by
      rintro (i|j)
      · exact (base_ok.comp base_ok) i
      exact more_ok j
    have w : Subst R := by
      rintro (i|j)
      · exact (more_ok.comp base_ok) i
      exact more_ok j
    refine ⟨I ⊕ J,inferInstance,_,Sum.elim a b,(h.pre s).add (k.pre w),?_⟩
    intro x
    rw [map_add]
    exact congrArg₂ (· + ·) (e x) (t x)
  | mul_X u i hu =>
    obtain ⟨I,fi,f,a,h,e⟩ := hu
    refine ⟨I,fi,_,a,h.mul (Expr.idx (.inr i)),?_⟩
    intro x
    rw [map_mul,MvPolynomial.eval_X]
    exact congrArg (fun r => r * x i) (e x)

theorem Semialgebraic.described {U : Set (Space d)} (h : Semialgebraic U) :
    Described U := by
  induction h with
  | pos q =>
    obtain ⟨I,fi,f,a,t,e⟩ := polynomial q
    refine ⟨I,fi,fun z => {x | 0 < f (plug z x)},a,?_,?_⟩
    · have sub : Subst (fun z : Env (I ⊕ Fin d) => plug (base z) (lastPt z)) := by
        rintro (i|j)
        · exact base_ok i
        exact more_ok j
      exact Expr.zero.lt (t.pre sub)
    ext x
    simp [e x]
  | inter _ _ hu hv =>
    obtain ⟨I,fi,T,a,h,rfl⟩ := hu
    obtain ⟨J,fj,V,b,k,rfl⟩ := hv
    exact ⟨I ⊕ J,inferInstance,fun z => T (base z) ∩ V (more z),Sum.elim a b,
      Pred.and (h.pre base_ok) (k.pre more_ok),rfl⟩
  | union _ _ hu hv =>
    obtain ⟨I,fi,T,a,h,rfl⟩ := hu
    obtain ⟨J,fj,V,b,k,rfl⟩ := hv
    exact ⟨I ⊕ J,inferInstance,fun z => T (base z) ∪ V (more z),Sum.elim a b,
      Pred.or (h.pre base_ok) (k.pre more_ok),rfl⟩
  | compl _ hu =>
    obtain ⟨I,fi,T,a,h,rfl⟩ := hu
    exact ⟨I,fi,fun z => (T z)ᶜ,a,Pred.not h,rfl⟩

theorem semialgebraic_effective {U : Fin p.1 → Set (Space d)} (a : Family p U)
    (s : ∀ i, Semialgebraic (U i)) : CEBalls.effective d p :=
  described_effective a (fun i => (s i).described)

#print axioms polynomial
#print axioms Semialgebraic.described
#print axioms semialgebraic_effective
end RealDec
end
