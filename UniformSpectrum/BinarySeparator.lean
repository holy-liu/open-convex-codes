import RelativeOpen

/-! # Separating competing searches by one universal binary extension -/
open RealDec Nat.Partrec
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {A : ℕ → Prop} {P T : ℕ → Prop}

theorem compete (p : REPred P) (t : REPred T) :
    ∃ c : Code, ∀ x, (P x → ¬T x → 0 ∈ c.eval x) ∧ (T x → ¬P x → 1 ∈ c.eval x) := by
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
  intro q p
  obtain ⟨n,m,_⟩ := v (Or.inr q)
  have e : ¬r x n := fun i => p ((k x).mpr ⟨_,i⟩)
  exact (Part.mem_map_iff (arm x)).mpr ⟨n,m,by simp [arm,e]⟩

theorem ChoicePower.separator (h : ChoicePower A) (p : REPred P) (t : REPred T) :
    ∃ f : ℕ → Bool, Pos A (fun z : ℕ × Bool => f z.1 = z.2) ∧
      ∀ x, (P x → ¬T x → f x = true) ∧ (T x → ¬P x → f x = false) := by
  obtain ⟨S,u,v,w⟩ := h
  obtain ⟨c,r⟩ := compete p t
  let g := fun x => Nat.pair (Encodable.encode c) x
  have k : Primrec g := (show Primrec₂ Nat.pair from Primrec₂.mk Primrec.encode).comp
    (Primrec.const _) Primrec.id
  refine ⟨fun x => decide (S (g x)),?_,fun x => ⟨?_,?_⟩⟩
  · have e := k.comp (Primrec.fst (β := Bool))
    have a := v.pre e
    have b := w.pre e
    have l (z : Bool) : Pos A (fun p : ℕ × Bool => p.2 = z) :=
      Pos.prim (Primrec.eq.comp Primrec.snd (Primrec.const z))
    apply ((a.and (l true)).or (b.and (l false))).congr
    rintro ⟨x,_|_⟩ <;> simp
  · exact fun a b => decide_eq_true ((u _ _ _ ((r x).1 a b)).mpr rfl)
  exact fun a b => decide_eq_false (fun v => Nat.one_ne_zero ((u _ _ _ ((r x).2 a b)).mp v))

#print axioms ChoicePower.separator
end PositiveInfo
end
