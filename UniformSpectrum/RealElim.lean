import SignRealizable

/-! # Real quantifier elimination for primitive recursive families of finite sign tests -/
open Polynomial
open scoped Classical
noncomputable section
namespace RealDec

variable {D Ω α : Type} [Primcodable D] [Primcodable α]
variable {M : RingData D Ω}

namespace Access

theorem exists_real {P : α → Ω × ℝ → Prop} [∀ a, DecidablePred (P a)]
    (h : Access M.up (fun a z => decide (P a z))) :
    Access M (fun a w => decide (∃ x : ℝ, P a (w,x))) := by
  obtain ⟨q,hq,r,hr,c⟩ := h
  have a := Access.pure M (tables_pr.comp hq)
  have b := (Access.pure M (hr.comp Primrec.fst Primrec.snd)).eq (Access.const M true)
  have d := M.realize_access.pre (Primrec.snd (α := α))
  apply (a.any (b.both d)).congr
  intro u w
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨t,ht,m,x,hx⟩
    have e := faithful M.up (w,x) ht hx
    change r u t = true at m
    rw [← e,c _ _ _ (List.Subset.refl _)] at m
    exact ⟨x,of_decide_eq_true m⟩
  · rintro ⟨x,hx⟩
    refine ⟨_,reports M.up (w,x) (q u),?_,x,?_⟩
    · exact (c _ _ _ (List.Subset.refl _)).trans (decide_eq_true hx)
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    rfl

theorem forall_real {P : α → Ω × ℝ → Prop} [∀ a, DecidablePred (P a)]
    (h : Access M.up (fun a z => decide (P a z))) :
    Access M (fun a w => decide (∀ x : ℝ, P a (w,x))) :=
  h.flip.exists_real.flip.congr (by intros; simp)

theorem discharge {β : Type} [Primcodable β] {f : α → Ω → β} (h : Access M f)
    (w : Ω) (e : Primrec (fun i => sg (M.ev w i))) : Primrec (fun a => f a w) := by
  obtain ⟨q,hq,r,hr,c⟩ := h
  have tab : Primrec (fun a => report M w (q a)) :=
    Primrec.list_map hq (Primrec₂.mk (Primrec.snd.pair (e.comp Primrec.snd)))
  exact (hr.comp Primrec.id tab).of_eq (fun a => c _ _ _ (List.Subset.refl _))

end Access

def ground : RingData ℤ Unit where
  ev _ i := i
  z := 0
  o := 1
  add x y := x+y
  neg x := -x
  mul x y := x*y
  pa := intAdd
  pn := intNeg
  pm := intMul
  ez := by simp
  eo := by simp
  ea := by simp
  en := by simp
  em := by simp

theorem ground_sign : Primrec (fun i => sg (ground.ev () i)) := by
  apply (Primrec.ite intPos (Primrec.const (1:ℤ))
    (Primrec.ite (intPos.comp intNeg) (Primrec.const (-1:ℤ)) (Primrec.const 0))).of_eq
  intro i
  change _ = sg (i:ℝ)
  simp [sg]

theorem conclude {P : α → Prop} [DecidablePred P]
    (h : Access ground (fun a _ => decide (P a))) : PrimrecPred P := by
  exact PrimrecPred.of_eq (Primrec.eq.comp (h.discharge () ground_sign) (Primrec.const true))
    (by intro a; simp)

#print axioms Access.exists_real
#print axioms conclude
end RealDec
end
