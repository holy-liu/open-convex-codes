import ProgramAccess
import ArithmeticBridge

/-! # The unbounded projection predicate is primitive recursive -/
open scoped Classical
open FieldProgram
noncomputable section
namespace RealDec
namespace RingData

variable {D Ω : Type} [Primcodable D] (M : RingData D Ω)

def variableX := [M.z,M.o]

@[simp] theorem eval_new (w : Ω) (x : ℝ) :
    M.up.ev (w,x) M.variableX = x := by
  simp [variableX,up_ev,M.eo]

@[simp] theorem eval_old (w : Ω) (x : ℝ) (d : D) :
    M.up.ev (w,x) [d] = M.ev w d := by simp [up_ev]

theorem onFrame (b : D) (v : Quad D) :
    Access M (fun c w => decide (M.ev w b ≤ (M.point v w).1 ∧ run c (M.point v w) [] = [1])) := by
  have h : Access M (fun _ : Code => fun w => decide (M.ev w b ≤ (M.point v w).1)) :=
    ((Access.const M (M.whole b)).fle (Access.const M (M.whole v.1))).congr
      (by intros; apply decide_eq_decide.mpr; simp [point])
  exact h.both (M.accepts_access v)

theorem project (b : D) :
    Access M (fun c w => decide (∃ p : Point, M.ev w b ≤ p.1 ∧ run c p [] = [1])) := by
  let v : Quad (List (List (List (List D)))) :=
    ([[[M.variableX]]],[[M.up.variableX]],[M.up.up.variableX],M.up.up.up.variableX)
  have h := M.up.up.up.up.onFrame [[[[b]]]] v
  apply h.exists_real.exists_real.exists_real.exists_real.congr
  intro c w
  apply decide_eq_decide.mpr
  simp only [v,point,eval_old,eval_new]
  constructor
  · rintro ⟨a,x,y,z,t⟩
    exact ⟨(a,x,y,z),t⟩
  rintro ⟨⟨a,x,y,z⟩,t⟩
  exact ⟨a,x,y,z,t⟩

theorem unbounded_access : Access M (fun c _ => decide (unbounded c)) := by
  apply (M.up.project M.variableX).forall_real.congr
  intro c w
  apply decide_eq_decide.mpr
  simp only [eval_new,unbounded]

end RingData
end RealDec

namespace FieldProgram

theorem unbounded_primitive : PrimrecPred unbounded :=
  RealDec.conclude RealDec.ground.unbounded_access

theorem unbounded_computable : ComputablePred unbounded :=
  unbounded_primitive.computablePred

open GridCode GridCode.Board Tape.Effective

/-- Ordinary recognition of a single exact code, with no decision oracle. -/
theorem ordinary_complete : ManyTwo target ∧ ∀ d ≥ 3, ManyTwo (fixed d) :=
  ordinaryClassification unbounded_computable

#print axioms unbounded_primitive
#print axioms ordinary_complete
end FieldProgram
end
