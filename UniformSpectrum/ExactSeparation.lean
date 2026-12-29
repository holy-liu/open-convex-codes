import PrescribePrefix

/-! # A partial decision procedure with exactly the required domain -/
open RealDec Nat.Partrec
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {A : ℕ → Prop} {P T : ℕ → Prop}

theorem compete_exact (p : REPred P) (t : REPred T) :
    ∃ c : Code, ∀ x, (P x → ¬T x → 0 ∈ c.eval x) ∧ (T x → ¬P x → 1 ∈ c.eval x) ∧
      (∀ y, y ∈ c.eval x → P x ∨ T x) := by
  obtain ⟨r,a,k⟩ := GridCode.Board.Check.approx p
  obtain ⟨s,b,u⟩ := GridCode.Board.Check.approx t
  let search := fun x n => Part.some (decide (r x n ∨ s x n))
  let arm := fun x n => if r x n then 0 else 1
  have h : Partrec₂ search := (show PrimrecPred
    (fun z : ℕ × ℕ => r z.1 z.2 ∨ s z.1 z.2) from PrimrecPred.or a b).decide.to_comp.to₂
  have y : Computable₂ arm :=
    (Primrec.ite (show PrimrecPred (fun z : ℕ × ℕ => r z.1 z.2) from a)
      (Primrec.const (0:ℕ)) (Primrec.const 1)).to_comp.to₂
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp ((Partrec.rfind h).map y))
  refine ⟨c,fun x => ?_⟩
  rw [hc]
  have v (w : P x ∨ T x) :
      ∃ n, n ∈ Nat.rfind (search x) ∧ (r x n ∨ s x n) := by
    have m : ∃ n, r x n ∨ s x n := by
      rw [k,u] at w
      exact w.elim (fun ⟨n,h⟩ => ⟨n,Or.inl h⟩) (fun ⟨n,h⟩ => ⟨n,Or.inr h⟩)
    obtain ⟨n,j⟩ := m
    have d := (Nat.rfind_dom (p := search x)).mpr
      ⟨n,Part.mem_some_iff.mpr (decide_eq_true j).symm,fun _ => trivial⟩
    obtain ⟨l,g⟩ := Part.dom_iff_mem.mp d
    exact ⟨_,g,of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec g)).symm⟩
  constructor
  · intro p q
    obtain ⟨n,m,h⟩ := v (Or.inl p)
    have e := h.resolve_right fun i => q ((u x).mpr ⟨_,i⟩)
    exact (Part.mem_map_iff (arm x)).mpr ⟨n,m,by simp [arm,e]⟩
  constructor
  · intro q p
    obtain ⟨n,m,_⟩ := v (Or.inr q)
    have e : ¬r x n := fun i => p ((k x).mpr ⟨_,i⟩)
    exact (Part.mem_map_iff (arm x)).mpr ⟨n,m,by simp [arm,e]⟩
  intro y m
  obtain ⟨n,z,_⟩ := (Part.mem_map_iff (arm x)).mp m
  have d : r x n ∨ s x n := of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec z)).symm
  exact d.imp (fun l => (k x).mpr ⟨n,l⟩) (fun l => (u x).mpr ⟨n,l⟩)

end PositiveInfo
open PositiveInfo
namespace RealizationDegrees

def Separates (P T L : ℕ → Prop) := ∀ n, (P n → L n) ∧ (T n → ¬L n)

theorem predicates {P T : ℕ → Prop} (p : REPred P) (t : REPred T)
    (dis : ∀ j, P j → ¬T j) :
    ∃ c : Code, ∀ A, Extends A c ↔
      ∃ L, Separates P T L ∧ Pos A L ∧ Pos A (fun n => ¬L n) := by
  obtain ⟨c,g⟩ := compete_exact p t
  refine ⟨c,fun A => ⟨?_,?_⟩⟩
  · rintro ⟨L,h,a,b⟩
    refine ⟨L,fun j => ⟨?_,?_⟩,a,b⟩
    · exact fun q => (h j _ ((g j).1 q (dis j q))).mpr rfl
    exact fun q l => Nat.one_ne_zero ((h j _ ((g j).2.1 q (fun m => dis _ m q))).mp l)
  rintro ⟨L,h,a,b⟩
  refine ⟨L,?_,a,b⟩
  intro j v w
  rcases (g j).2.2 v w with q|q
  · exact iff_of_true ((h j).1 q) (Part.mem_unique w ((g j).1 q (dis _ q)))
  have z := Part.mem_unique w ((g j).2.1 q (fun m => dis _ m q))
  exact iff_of_false ((h j).2 q) (by omega)

#print axioms predicates
end RealizationDegrees
end
