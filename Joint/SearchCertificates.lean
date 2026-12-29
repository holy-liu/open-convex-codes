import NineClasses
import SmallCore

/-! # Inspecting two outer program constructors -/
namespace PathCheck
theorem as_comp {c : Program} (h : (parts false c).1 = true) :
    c = (parts false c).2.1.comp (parts false c).2.2 := by
  cases c <;> first | rfl | exact (Bool.false_ne_true h).elim

theorem as_prec {c : Program} (h : (parts true c).1 = true) :
    c = (parts true c).2.1.prec (parts true c).2.2 := by
  cases c <;> first | rfl | exact (Bool.false_ne_true h).elim

theorem parts_pr (r : Bool) : Primrec (parts r) := by
  unfold parts
  apply Nat.Partrec.Code.primrec_recOn Primrec.id
    (.const absent) (.const absent) (.const absent) (.const absent)
    (pr := fun _ _ _ _ _ => absent)
    (co := fun _ a b _ _ => (!r,a,b))
    (pc := fun _ a b _ _ => (r,a,b))
    (rf := fun _ _ _ => absent)
  · exact Primrec.const _
  · exact Primrec.pair (.const _) ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  · exact Primrec.pair (.const _) ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.const _

theorem first_stuck (n : ℕ) (v : 0 < n.unpair.1) :
    ¬ ((Nat.Partrec.Code.rfind' .left).eval n).Dom := by
  intro h
  obtain ⟨_,g⟩ := Part.dom_iff_mem.mp h
  rw [Nat.Partrec.Code.eval,Nat.unpaired,Part.mem_map_iff] at g
  obtain ⟨j,w,_⟩ := g
  have z := Nat.rfind_spec w
  simp only [Part.map_eq_map,Part.mem_map_iff,decide_eq_true_eq] at z
  obtain ⟨_,b,rfl⟩ := z
  change 0 ∈ Part.some (Nat.pair n.unpair.1 (j+n.unpair.2)).unpair.1 at b
  rw [Nat.unpair_pair,Part.mem_some_iff] at b
  exact (ne_of_lt v) b

theorem second_stuck (n : ℕ) (v : 0 < n.unpair.2) :
    ¬ ((Nat.Partrec.Code.rfind' .right).eval n).Dom := by
  intro h
  obtain ⟨_,g⟩ := Part.dom_iff_mem.mp h
  rw [Nat.Partrec.Code.eval,Nat.unpaired,Part.mem_map_iff] at g
  obtain ⟨j,w,_⟩ := g
  have z := Nat.rfind_spec w
  simp only [Part.map_eq_map,Part.mem_map_iff,decide_eq_true_eq] at z
  obtain ⟨_,b,rfl⟩ := z
  change 0 ∈ Part.some (Nat.pair n.unpair.1 (j+n.unpair.2)).unpair.2 at b
  rw [Nat.unpair_pair,Part.mem_some_iff] at b
  exact (ne_of_lt (v.trans_le (Nat.le_add_left _ j))) b

end PathCheck
#print axioms PathCheck.parts_pr
#print axioms PathCheck.second_stuck

/-! # Certificates of divergence for composed searches -/
namespace PathCheck
open Nat.Partrec

theorem stuck_ok (f : Program) (n : ℕ) (h : stuck f n = true) :
    ¬ (f.eval n).Dom := by
  simp only [stuck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨v,a⟩|⟨v,a⟩
  · rw [Encodable.encode_injective v]
    exact first_stuck _ a
  rw [Encodable.encode_injective v]
  exact second_stuck _ a

theorem compose_fails {a b : Program} {v n : ℕ} (h : v ∈ b.eval n)
    (f : ¬ (a.eval v).Dom) : ¬ ((a.comp b).eval n).Dom := by
  intro u
  obtain ⟨t,g⟩ := Part.dom_iff_mem.mp u
  obtain ⟨x,bx,y⟩ := (Part.mem_bind_iff (f := b.eval n) (g := a.eval) (b := t)).mp g
  obtain rfl := Part.mem_unique h bx
  exact f (Part.dom_iff_mem.mpr ⟨_,y⟩)

theorem blocked_ok (c : Program) (t n : ℕ) (h : blocked c t n = true) :
    ¬ (c.eval n).Dom := by
  obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp h
  rw [as_comp u]
  cases v : Nat.Partrec.Code.evaln t (parts false c).2.2 n with
  | none =>
    rw [v] at w
    simp [stuck] at w
  | some x =>
    rw [v] at w
    exact compose_fails (Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr v)) (stuck_ok _ _ w)

theorem stuck_pr : Primrec₂ stuck :=
  Primrec.or.comp
    (Primrec.and.comp (Primrec.eq.decide.comp (Primrec.encode.comp .fst) (.const _))
      (Primrec.nat_lt.decide.comp (.const 0) (Primrec.fst.comp (Primrec.unpair.comp .snd))))
    (Primrec.and.comp (Primrec.eq.decide.comp (Primrec.encode.comp .fst) (.const _))
      (Primrec.nat_lt.decide.comp (.const 0) (Primrec.snd.comp (Primrec.unpair.comp .snd))))

theorem blocked_pr : Primrec (fun x : (Program × ℕ) × ℕ => blocked x.1.1 x.1.2 x.2) := by
  have a : Primrec (fun x : (Program × ℕ) × ℕ => parts false x.1.1) :=
    (parts_pr _).comp (Primrec.fst.comp .fst)
  exact Primrec.and.comp (Primrec.fst.comp a) (stuck_pr.comp
    (Primrec.fst.comp (Primrec.snd.comp a))
    (Primrec.option_getD.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.snd.comp a))).pair .snd))
        (.const 0)))

end PathCheck
#print axioms PathCheck.blocked_ok
#print axioms PathCheck.blocked_pr

/-! # A positive certificate covering proper closed classes -/
open NeuralCode PrefixShape
namespace PathCheck

theorem flag_stop (c : Program) (n : ℕ) (h : (!(flags c).1) = true) : Free c n := by
  intro v
  obtain ⟨_,g⟩ := Part.dom_iff_mem.mp v
  simp [(sound c g).1] at h

theorem denied_ok {t n : ℕ} {c : Program} (h : denied c t n = true) : Free c n := by
  rw [denied,Bool.or_eq_true,Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact flag_stop c n h
  · exact stuck_ok c n h
  exact blocked_ok c t n h

theorem starts {a b : Program} (i : ℕ) (h : Free a i) :
    Free (a.prec b) (Nat.pair i 0) := by
  rw [Free,Nat.Partrec.Code.eval_prec_zero]
  exact h

theorem certified_ok {c : Program} {t : ℕ} (h : certified c t = true) :
    Path c witness := by
  simp only [certified,Bool.and_eq_true,Bool.or_eq_true] at h
  obtain ⟨⟨u,v⟩,w⟩ := h
  rw [as_prec u]
  refine cylinder (prec_down _ _) (starts 0 (denied_ok v)) ?_ rfl rfl
  rcases w with w|w
  · exact prec_down _ _ 1 0 3 (by decide) (starts 1 (denied_ok w))
  intro g
  obtain ⟨_,_,r⟩ := (step_dom (parts true c).2.1 (parts true c).2.2 1 2).mp g
  exact flag_stop _ _ w r

theorem denied_pr : Primrec (fun x : (Program × ℕ) × ℕ => denied x.1.1 x.1.2 x.2) := by
  have a : Primrec (fun x : (Program × ℕ) × ℕ => x.1.1) := Primrec.fst.comp .fst
  exact Primrec.or.comp (Primrec.or.comp
    (Primrec.not.comp (Primrec.fst.comp (flags_pr.comp a))) (stuck_pr.comp a .snd)) blocked_pr

theorem certified_pr : Primrec₂ certified := by
  have p : Primrec (fun x : Program × ℕ => parts true x.1) := (parts_pr true).comp .fst
  have a := Primrec.fst.comp (Primrec.snd.comp p)
  have b := Primrec.snd.comp (Primrec.snd.comp p)
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.fst.comp p) (denied_pr.comp ((a.pair .snd).pair (.const 0))))
    (Primrec.or.comp (denied_pr.comp ((a.pair .snd).pair (.const 1)))
      (Primrec.not.comp (Primrec.fst.comp (flags_pr.comp b))))

end PathCheck
#print axioms PathCheck.certified_ok
#print axioms PathCheck.certified_pr

