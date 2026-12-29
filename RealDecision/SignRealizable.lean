import SignSamples
import IndexAccess

/-! # Deciding the realizability of a sign table in one variable -/
open Polynomial
open scoped Classical
noncomputable section
namespace RealDec

variable {D Ω A : Type} [Primcodable D] [Primcodable A]

theorem expand_pr (one : A) {mul : A → A → A} (hm : Primrec₂ mul) :
    Primrec (expand one mul) := by
  have a : Primrec (atom one mul) := by
    have f := Primrec.fst (α := A) (β := ℤ)
    have g := Primrec.snd (α := A) (β := ℤ)
    have sq := hm.comp f f
    have test (i : ℤ) := Primrec.eq.comp g (Primrec.const i)
    exact Primrec.ite (test 0)
      (Primrec.list_cons.comp (Primrec.const (one,2))
        (Primrec.list_cons.comp (sq.pair (Primrec.const (-2:ℤ))) (Primrec.const [])))
      (Primrec.ite ((test 1).or (test (-1)))
        (Primrec.list_cons.comp (sq.pair (Primrec.const (1:ℤ)))
          (Primrec.list_cons.comp Primrec.id (Primrec.const []))) (Primrec.const []))
  have m : Primrec₂ (mix mul) := by
    apply Primrec₂.mk
    unfold mix
    apply Primrec.list_flatMap Primrec.fst
    apply Primrec₂.mk
    apply Primrec.list_map (Primrec.snd.comp Primrec.fst)
    apply Primrec₂.mk
    have v := Primrec.snd (α := (Series A × Series A) × A × ℤ) (β := A × ℤ)
    have u := Primrec.snd.comp (Primrec.fst (α := (Series A × Series A) × A × ℤ) (β := A × ℤ))
    exact (hm.comp (Primrec.fst.comp u) (Primrec.fst.comp v)).pair
      (intMul.comp (Primrec.snd.comp u) (Primrec.snd.comp v))
  have s : Primrec₂ (fun _ : Series A => fun z : (A × ℤ) × Series A =>
      mix mul (atom one mul z.1) z.2) := Primrec₂.mk
        (m.comp (a.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr Primrec.id (Primrec.const [(one,1)]) s

namespace RingData
variable (M : RingData D Ω)

theorem roots_access : Access M (fun z : List D × Table (List D) => fun w =>
    decide (∃ x ∈ zeros (M.pol w z.1), meets (M.pol w) z.2 x)) := by
  have k := Access.pure M (Primrec.id (α := (List D × Table (List D)) × List D × ℤ))
  have a := k.snd.snd.bin ((k.fst.fst.pair k.snd.fst).bind M.query_access) intMul
  have E := Access.pure M ((expand_pr [M.o] M.prod_pr).comp
    (Primrec.snd (α := List D) (β := Table (List D))))
  apply (((E.mapWith a).post intSum).post intPos.decide).congr
  rintro ⟨p,l⟩ w
  have e := root_test (M.pol w) (one := [M.o]) (by simp [M.eo]) (M.pol_prod w) l (M.pol w p)
  exact decide_eq_decide.mpr e

def master (l : Table (List D)) (w : Ω) : List D :=
  l.foldr (fun z t => if M.pol w z.1 = 0 then t else M.prod z.1 t) [M.o]

theorem master_access : Access M M.master := by
  have v := Access.pure M (Primrec.id (α := (List D × ℤ) × List D))
  exact (Access.pure M Primrec.id).fold (Access.const M [M.o])
    ((v.fst.fst.bind M.zero_access).branch v.snd (v.fst.fst.bin v.snd M.prod_pr))

theorem master_spec (l : Table (List D)) (w : Ω) :
    M.pol w (M.master l w) ≠ 0 ∧
    ∀ z ∈ l, zeros (M.pol w z.1) ⊆ zeros (M.pol w (M.master l w)) := by
  induction l with
  | nil => simp [master,M.eo]
  | cons a l ih =>
    have e : M.master (a::l) w =
        if M.pol w a.1 = 0 then M.master l w else M.prod a.1 (M.master l w) := rfl
    rw [e]
    split
    next h =>
      refine ⟨ih.1,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | m
      · simp [h,zeros]
      exact ih.2 z m
    next h =>
      rw [pol_prod]
      have n := mul_ne_zero h ih.1
      refine ⟨n,?_⟩
      intro z hz x hx
      apply mem_zeros.mpr
      refine ⟨n,?_⟩
      rw [eval_mul]
      rcases List.mem_cons.mp hz with rfl | m
      · rw [(mem_zeros.mp hx).2,zero_mul]
      rw [(mem_zeros.mp (ih.2 z m hx)).2,mul_zero]

theorem realize_access : Access M (fun l : Table (List D) => fun w =>
    decide (∃ x, meets (M.pol w) l x)) := by
  have t := Access.pure M (Primrec.id (α := Table (List D)))
  have r := Access.pure M (Primrec.snd (α := Table (List D)) (β := List D × ℤ))
  have p := t.all ((r.fst.bind M.pos_access).eq r.snd)
  have q := t.all ((r.fst.bind M.neg_access).eq r.snd)
  have a := (M.master_access.pair t).bind M.roots_access
  have b := ((M.master_access.post M.diff_pr).pair t).bind M.roots_access
  apply (p.either (q.either (a.either b))).congr
  intro l w
  have v := sample (M.pol w) (M.master_spec l w).2
  apply decide_eq_decide.mpr
  simp only [pol_diff]
  exact v.symm

#print axioms roots_access
#print axioms realize_access
end RingData
end RealDec
end
