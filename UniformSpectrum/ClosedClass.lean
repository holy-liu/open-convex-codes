import RepairRepresentation
import TreeEquations
import SquareAccess

/-! # Representing any nonempty effectively closed class by a single code

All information sources and dimensions refer to the very same code.
The choice of this finite code is not asserted to be uniform.
-/
open PositiveInfo PairBoard RealizationDegrees NeuralCode
open scoped Classical
noncomputable section
namespace PathCodes
open Finset

namespace System
variable (Q : System)

def tests : Checks Record where
  ok e n o := Q.net (e+1) n o
  eq _ _ _ _ h := h.1 rfl
  pr a b := Q.net_pr (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) Primrec.snd a b

theorem solvesIn {A : ℕ → Prop} : SolvesIn A Q.tests ↔ ∃ x, Q.Solves x ∧ Palette A x := by
  constructor
  · rintro ⟨e,v,t,h⟩
    have k : Q.Valid (e+1) v := t
    exact ⟨_,k.solves (Nat.succ_pos e),(read_visible h).total _⟩
  rintro ⟨x,h,a⟩
  obtain ⟨C,v⟩ := Q.ideal_exists (m := 1) (by decide) h
  obtain ⟨D,k,t,_⟩ := Q.flexible v ∅ (by simp) h a
  exact ⟨0,D,Q.ideal_valid (by decide : 0 < 1) k,t⟩

theorem can_repair {x : Vector} (p : Q.Solves x) : Flexible Q.tests := by
  intro N
  let e := 3*N
  obtain ⟨C,t⟩ := Q.ideal_exists (Nat.succ_pos e) p
  refine ⟨e,{v | Q.Ideal (e+1) v},⟨C,t⟩,fun v h => Q.ideal_valid (Nat.succ_pos e) h,?_⟩
  intro v u T b A a
  obtain ⟨y,k,z⟩ := Q.solvesIn.mp a
  exact Q.flexible u T (Nat.lt_succ_of_le (Nat.mul_le_mul_left 3 b)) k z

theorem represent {x : Vector} (p : Q.Solves x) :
    ∃ q : Instance, Geometry q ∧
      ∀ A d, ModelIn A d q ↔ 3 ≤ d ∧ ∃ y, Q.Solves y ∧ Palette A y := by
  obtain ⟨q,r,h⟩ := representation (Q.can_repair p)
  exact ⟨q,r,fun A d => (h A d).trans (and_congr_right fun _ => Q.solvesIn)⟩

end System

theorem closed_class {P : Node → Prop} (h : REPred (fun L => ¬P L)) (g : ∃ f, Path P f) :
    ∃ q : Instance, Geometry q ∧ ∀ A d, ModelIn A d q ↔ 3 ≤ d ∧ HasPath A P := by
  obtain ⟨Q,t,u⟩ := systems h
  obtain ⟨x,a⟩ := t.mp g
  obtain ⟨q,r,k⟩ := Q.represent a
  exact ⟨q,r,fun A d => (k A d).trans (and_congr_right fun _ => (u A).symm)⟩

#print axioms System.represent
#print axioms closed_class
end PathCodes
end
