import SemialgebraicModel

/-! # Eventual constancy with arbitrary real parameters

Along a rational parametrization, finitely many univariate polynomial
signs decide the trace. The real parameters need no effective names. -/
open Filter QuantCover.Lattice GridCode.Board.Drawing OrbitRead
open scoped Classical
noncomputable section
namespace RealDec
variable {D Ω I : Type} [Primcodable D] {M : RingData D Ω} {d : ℕ}

/-- Compile an arbitrary finite list of real parameters into one
coefficient presentation. No computability of its signs is asserted. -/
theorem contain (s : Finset ℝ) :
    ∃ (D Ω : Type) (_ : Primcodable D) (M : RingData D Ω) (w : Ω),
      ∀ x ∈ s, ∃ i, M.ev w i = x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,_,inferInstance,ground,(),by simp⟩
  | insert x s _ ih =>
    obtain ⟨D,Ω,inst,M,w,h⟩ := ih
    refine ⟨_,_,inferInstance,M.up,(w,x),?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h'
    · exact ⟨M.variableX,M.eval_new _ _⟩
    obtain ⟨i,rfl⟩ := h z h'
    exact ⟨[i],M.eval_old _ _ _⟩

def Stable {α : Type} [Preorder α] (P : α → Prop) :=
  ∃ b : Prop, ∀ᶠ t in atTop, P t ↔ b

theorem Q.stable {P : Ω × ℝ → Prop} (h : Q M.up (fun _ : Unit => P)) (w : Ω) :
    Stable (fun t => P (w,t)) := by
  obtain ⟨q,_,r,_,spec⟩ := h
  let ts := (q ()).map (fun i => (i,posEnd (M.pol w i)))
  have far : ∀ᶠ t in atTop, ∀ i ∈ (q ()).toFinset, atP (M.pol w i) t = posEnd (M.pol w i) :=
    (Finset.eventually_all _).mpr fun i _ => topSign _
  refine ⟨r () ts = true,?_⟩
  filter_upwards [far] with t eq
  have e : report M.up (w,t) (q ()) = ts := by
    apply List.map_congr_left
    intro i hi
    exact Prod.ext rfl (eq i (List.mem_toFinset.mpr hi))
  rw [← e,spec () (w,t) _ (List.Subset.refl _)]
  simp

theorem Pred.stable [Finite I] {P : Env (I ⊕ Unit) → Prop}
    (h : Pred P) (c : Env I) :
    Stable (fun t : ℝ => P (Sum.elim c (fun _ => t))) := by
  let _ := Fintype.ofFinite I
  obtain ⟨D,Ω,inst,M,w,a⟩ := contain (Finset.univ.image c)
  choose j eq using fun i => a (c i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  let p := fun u : Ω × ℝ => Sum.elim (fun i => M.ev u.1 (j i)) (fun _ : Unit => u.2)
  have y : Q M.up (fun _ : Unit => fun u => P (p u)) := by
    apply h Unit M.up (fun _ => p)
    rintro (i|i)
    · exact (V.var M _).lift
    exact V.last M
  simpa only [p,eq] using y.stable w

theorem Expr.div {f g : Env I → ℝ} (h : Expr f) (k : Expr g) :
    Expr (fun z => f z / g z) :=
  fun _ => fun M x v => (h _ M x v).div (k _ M x v)

#print axioms Q.stable
#print axioms Pred.stable
end RealDec
end
