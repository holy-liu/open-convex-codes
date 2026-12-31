import SweepPlane
import BallDistances
import SpectrumBoundary

/-! # The planar side of the dimension threshold -/
open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace PlaneCode

open PositiveInfo BallNet

theorem budget_pr : Primrec budget := by
  have n := Primrec.id (α := ℕ)
  have t := Primrec.nat_mul.comp n (.const 2)
  have b := Primrec.nat_mul.comp (pow_pr (.const (2*2)) n)
    (pow_pr (pow_pr (.const 2) t) t)
  have v := Primrec.nat_add.comp (Primrec.nat_add.comp (pow_pr (.const 2) n) n) n
  have k := Primrec.nat_add.comp (Primrec.nat_mul.comp b
    (Primrec.nat_add.comp v (.const 1))) (.const 1)
  exact Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp (.const 2) k)

theorem ordinary_pr : PrimrecPred (Ordinary 2) :=
  (bounded_pr.comp ((budget_pr.comp .fst).pair Primrec.id)).of_eq
    fun p => (bounded_iff p).symm

theorem oracle_iff_plain (p : Instance) (Y : ℕ → ℕ) :
    WithOracle Y 2 p ↔ Ordinary 2 p :=
  ⟨fun h => (oracle_iff.mp h).ordinary,fun h => all_oracles ((polyhedral_iff p).mp h) Y⟩

theorem effective_iff_plain (p : Instance) : Effective 2 p ↔ Ordinary 2 p :=
  zero_oracle.symm.trans (oracle_iff_plain p _)

theorem effective_pr : PrimrecPred (Effective 2) :=
  ordinary_pr.of_eq fun p => (effective_iff_plain p).symm

def Incl (z : Instance × Instance) :=
  ∀ Y, WithOracle Y 2 z.1 → WithOracle Y 2 z.2
def Same (z : Instance × Instance) :=
  ∀ Y, WithOracle Y 2 z.1 ↔ WithOracle Y 2 z.2

theorem dichotomy (p : Instance) :
    (∀ Y, WithOracle Y 2 p) ∨ (∀ Y, ¬WithOracle Y 2 p) := by
  by_cases h : Ordinary 2 p
  · exact .inl fun Y => (oracle_iff_plain p Y).mpr h
  exact .inr fun Y a => h ((oracle_iff_plain p Y).mp a)

theorem incl (p q : Instance) : Incl (p,q) ↔ (Ordinary 2 p → Ordinary 2 q) := by
  unfold Incl
  simp only [oracle_iff_plain,forall_const]

theorem same (p q : Instance) : Same (p,q) ↔ (Ordinary 2 p ↔ Ordinary 2 q) := by
  unfold Same
  simp only [oracle_iff_plain,forall_const]

theorem incl_pr : PrimrecPred Incl :=
  ((ordinary_pr.comp Primrec.fst).not.or (ordinary_pr.comp Primrec.snd)).of_eq
    fun z => (or_iff_not_imp_left.trans (by simp)).trans (incl z.1 z.2).symm

theorem same_pr : PrimrecPred Same := by
  apply (incl_pr.and (incl_pr.comp (Primrec.snd.pair Primrec.fst))).of_eq
  intro z
  exact ((incl z.1 z.2).and (incl z.2 z.1)).trans (iff_def.symm.trans (same z.1 z.2).symm)

theorem planar :
    PrimrecPred (Ordinary 2) ∧ PrimrecPred (Effective 2) ∧
    (∀ p Y, WithOracle Y 2 p ↔ Ordinary 2 p) ∧
    PrimrecPred (fun z : Instance × Instance => ∀ Y, WithOracle Y 2 z.1 → WithOracle Y 2 z.2) ∧
    PrimrecPred (fun z : Instance × Instance => ∀ Y, WithOracle Y 2 z.1 ↔ WithOracle Y 2 z.2) :=
  ⟨ordinary_pr,effective_pr,oracle_iff_plain,incl_pr,same_pr⟩

end PlaneCode
end
#print axioms PlaneCode.dichotomy
#print axioms PlaneCode.incl
#print axioms PlaneCode.same
#print axioms PlaneCode.planar

open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace PlaneCode

open BaireTree Nat.Partrec

theorem dual {A : Type} [Primcodable A] {P : A → Prop} (h : PrimrecPred P) :
    Coanalytic (fun a => ¬P a) := by
  refine ⟨fun z => P z.1,h.comp Primrec.fst,fun a => not_congr ?_⟩
  exact ⟨fun e => ⟨fun _ => 0,fun _ => e⟩,fun ⟨_,t⟩ => t 0⟩

theorem stops : REPred (fun c : Code => (c.eval 0).Dom) :=
  (Code.eval_part.comp Computable.id (Computable.const 0)).dom_re

theorem no_sigma2 : ¬Complete2 (Ordinary 2) := by
  intro h
  obtain ⟨r,a,b⟩ := GridCode.Board.Check.approx stops
  have g : Sigma2 (fun c : Code => (c.eval 0).Dom) := by
    refine ⟨fun z => r z.1.1 z.1.2,(a.comp (Primrec.fst.comp .fst)
      (Primrec.snd.comp .fst)).computablePred,fun c => ?_⟩
    simp only [forall_const,b]
  obtain ⟨f,k,t⟩ := h.2 _ g
  exact ComputablePred.halting_problem 0 ((cpComp ordinary_pr.computablePred k).of_eq
    fun c => (t c).symm)

theorem no_sigma3 : ¬Complete3 (Effective 2) := by
  intro h
  obtain ⟨r,a,b⟩ := GridCode.Board.Check.approx stops
  have g : Sigma3 (fun c : Code => (c.eval 0).Dom) := by
    refine ⟨fun z => r z.1.1.1 z.1.1.2,(a.comp (Primrec.fst.comp (Primrec.fst.comp .fst))
      (Primrec.snd.comp (Primrec.fst.comp .fst))).computablePred,fun c => ?_⟩
    simp only [exists_const,forall_const,b]
  obtain ⟨f,k,t⟩ := h.2 _ g
  exact ComputablePred.halting_problem 0 ((cpComp effective_pr.computablePred k).of_eq
    fun c => (t c).symm)

theorem no_pi11 : ¬MComplete Incl ∧ ¬MComplete Same :=
  ⟨fun h => h.not_dual (dual incl_pr),fun h => h.not_dual (dual same_pr)⟩

end PlaneCode
end
#print axioms PlaneCode.no_sigma2
#print axioms PlaneCode.no_sigma3
#print axioms PlaneCode.no_pi11

open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace PlaneCode

open PositiveInfo FiniteOracle SpectrumOrder RecognitionMode BaireTree

abbrev Mixed := Instance × Task

def Forward (z : Mixed) := ∀ Y, WithOracle Y 2 z.1 → FiniteOracle.Spectrum z.2 Y
def Reverse (z : Mixed) := ∀ Y, FiniteOracle.Spectrum z.2 Y → WithOracle Y 2 z.1
def Agree (z : Mixed) := ∀ Y, WithOracle Y 2 z.1 ↔ FiniteOracle.Spectrum z.2 Y

def SumTest (z : Bool × Task) :=
  if z.1 then computableModel z.2 else ¬plain z.2

theorem mixed_formula (p : Instance) (q : Task) :
    (Forward (p,q) ↔ (Ordinary 2 p → computableModel q)) ∧
    (Reverse (p,q) ↔ (plain q → Ordinary 2 p)) ∧
    (Agree (p,q) ↔ if Ordinary 2 p then computableModel q else ¬plain q) := by
  have a : Forward (p,q) ↔ (Ordinary 2 p → computableModel q) :=
    ⟨fun h u => full_iff.mpr fun Y => h Y ((oracle_iff_plain _ _).mpr u),
      fun h Y v => full_iff.mp (h ((oracle_iff_plain _ _).mp v)) Y⟩
  have b : Reverse (p,q) ↔ (plain q → Ordinary 2 p) := by
    constructor
    · intro h u
      obtain ⟨Y,v⟩ := inhabited_iff.mp u
      exact (oracle_iff_plain _ _).mp (h Y v)
    exact fun h Y v => (oracle_iff_plain _ _).mpr (h (spectrum_plain v))
  have t : Agree (p,q) ↔ Forward (p,q) ∧ Reverse (p,q) :=
    ⟨fun h => ⟨fun Y => (h Y).mp,fun Y => (h Y).mpr⟩,
      fun h Y => ⟨h.1 Y,h.2 Y⟩⟩
  refine ⟨a,b,?_⟩
  rw [t,a,b]
  by_cases v : Ordinary 2 p <;> simp [v]

theorem constants :
    ∃ p q : Instance, Ordinary 2 p ∧ ¬Ordinary 2 q := by
  obtain ⟨q,h,_,_⟩ := NeuralCode.maximal_degree
  refine ⟨(0,[]),q,?_,fun t => ?_⟩
  · refine ⟨fun _ => ∅,fun _ => isOpen_empty,fun _ => convex_empty,fun A =>
      ⟨fun _ => ⟨0,fun i => Fin.elim0 i⟩,fun _ => ⟨[],by simp,Set.ext fun i => Fin.elim0 i⟩⟩⟩
  have g := (h.1 2).mp t
  omega

theorem plane_task (p : Instance) :
    (plain (3,p) ↔ Ordinary 2 p) ∧ (computableModel (3,p) ↔ Ordinary 2 p) := by
  simp only [plain,computableModel,test,show (3:ℕ) ≠ 0 by decide,if_false]
  exact ⟨trivial,effective_iff_plain _⟩

theorem mixed_degrees :
    ManyOneEquiv Forward computableModel ∧
    ManyOneEquiv Reverse (fun q => ¬plain q) ∧
    ManyOneEquiv Agree SumTest := by
  obtain ⟨p,q,u,v⟩ := constants
  have k := ordinary_pr.comp (Primrec.fst (α := Instance) (β := Task))
  have g (x : Instance) := ((Primrec.const x).pair (Primrec.id (α := Task))).to_comp
  have a := (plane_task p).2.mpr u
  have b := mt (plane_task q).1.mp v
  refine ⟨⟨⟨_,(Primrec.ite k .snd (.const (3,p))).to_comp,?_⟩,⟨_,g p,?_⟩⟩,
    ⟨⟨_,(Primrec.ite k (.const (3,q)) .snd).to_comp,?_⟩,⟨_,g q,?_⟩⟩,
    ⟨⟨_,(k.decide.pair .snd).to_comp,?_⟩,?_⟩⟩
  · rintro ⟨x,y⟩
    rw [(mixed_formula x y).1]
    by_cases h : Ordinary 2 x <;> simp [h,a]
  · intro x
    simp [(mixed_formula p x).1,u]
  · rintro ⟨x,y⟩
    rw [(mixed_formula x y).2.1]
    by_cases h : Ordinary 2 x <;> simp [h,b]
  · intro x
    simp [(mixed_formula q x).2.1,v]
  · rintro ⟨x,y⟩
    simp [SumTest,(mixed_formula x y).2.2]
  refine ⟨_,((Primrec.cond (Primrec.fst (α := Bool) (β := Task))
    (.const p) (.const q)).pair .snd).to_comp,?_⟩
  rintro ⟨i,x⟩
  cases i <;> simp [SumTest,(mixed_formula p x).2.2,(mixed_formula q x).2.2,u,v]

end PlaneCode
end
#print axioms PlaneCode.mixed_formula
#print axioms PlaneCode.mixed_degrees

open RealDec PlaneField NeuralCode
open scoped Classical
noncomputable section
namespace PlaneCode

open PositiveInfo FiniteOracle SpectrumOrder RecognitionMode BaireTree

theorem split_test {A : Type} [Primcodable A] {R P Q : A → Prop}
    (c : PrimrecPred R) (p : Coanalytic P) (q : Coanalytic Q) :
    Coanalytic (fun z => if R z then P z else Q z) := by
  obtain ⟨a,f,e⟩ := p
  obtain ⟨b,g,k⟩ := q
  have d := c.comp (Primrec.fst (α := A) (β := Seq))
  refine ⟨_,(d.and f).or (d.not.and g),fun z => ?_⟩
  by_cases h : R z <;> simp [h,e,k,Well,PathAt]

theorem mixed_not_complete :
    ¬MComplete Forward ∧ ¬MComplete Reverse ∧ ¬MComplete Agree := by
  have a := plain_coanalytic.pre (Primrec.snd (α := Instance))
  have b := non_effective.pre (Primrec.snd (α := Instance))
  have r := ordinary_pr.comp (Primrec.fst (α := Instance) (β := Task))
  refine ⟨fun h => h.not_dual ?_,fun h => h.not_dual ?_,fun h => h.not_dual ?_⟩
  · apply ((dual r.not).and b).congr
    rintro ⟨x,y⟩
    simp [(mixed_formula x y).1]
  · apply ((dual r).and a).congr
    rintro ⟨x,y⟩
    simp [(mixed_formula x y).2.1,and_comm]
  apply (split_test r b a).congr
  rintro ⟨x,y⟩
  by_cases t : Ordinary 2 x <;> simp [(mixed_formula x y).2.2,t]

end PlaneCode
end
#print axioms PlaneCode.mixed_not_complete
