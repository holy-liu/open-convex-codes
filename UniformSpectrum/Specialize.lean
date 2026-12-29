import SignedWitness

/-! # Finite-dimensional specialization and transport of sign programs -/
open scoped Classical
noncomputable section
namespace RealDec
variable {D Ω α β I : Type} [Primcodable D] [Primcodable α] [Primcodable β] {M : RingData D Ω}

/-- A witness with a primitive recursive sign test for every expression
in a common presentation. There is no claim of a uniform selector. -/
def Witness (P : (I → ℝ) → Prop) :=
  ∃ (D Ω : Type) (_ : Primcodable D) (M : RingData D Ω) (w : Ω) (z : I → D),
    Signed M w ∧ P (fun i => M.ev w (z i))

theorem specialize [Finite I] {P : (I → ℝ) → Prop}
    (test : ∀ {D Ω : Type} [Primcodable D] (M : RingData D Ω) (z : I → D),
      Q M (fun _ : Unit => fun w => P (fun i => M.ev w (z i))))
    (ex : ∃ y, P y) : Witness P := by
  let _ := Fintype.ofFinite I
  let fit := fun s : Finset I => fun f : I → ℝ =>
    ∃ y, (∀ i ∉ s, y i = f i) ∧ P y
  have main (s : Finset I) : ∀ {D Ω : Type} [Primcodable D] (M : RingData D Ω) (z : I → D),
      Q M (fun _ : Unit => fun w => fit s (fun i => M.ev w (z i))) ∧
      ∀ w, Signed M w → fit s (fun i => M.ev w (z i)) → Witness P := by
    induction s using Finset.induction_on with
    | empty =>
      intro D Ω inst M z
      have e (w : Ω) : fit ∅ (fun i => M.ev w (z i)) ↔ P (fun i => M.ev w (z i)) := by
        constructor
        · rintro ⟨y,h,t⟩
          exact (show y = _ from funext fun i => h i (by simp)) ▸ t
        exact fun h => ⟨_,by simp,h⟩
      exact ⟨(test M z).congr (fun _ w => (e w).symm),
        fun w g h => ⟨D,Ω,inst,M,w,z,g,(e w).mp h⟩⟩
    | insert i s ni ih =>
      intro D Ω inst M z
      let u := fun j : I => if j = i then M.variableX else [z j]
      let R := fun a : Ω × ℝ => fit s (fun j => M.up.ev a (u j))
      have e (w : Ω) : (∃ r, R (w,r)) ↔ fit (insert i s) (fun j => M.ev w (z j)) := by
        constructor
        · rintro ⟨r,y,eq,h⟩
          refine ⟨y,?_,h⟩
          intro j hj
          obtain ⟨ji,nj⟩ := by simpa using hj
          simpa [u,ji] using eq j nj
        rintro ⟨y,eq,h⟩
        refine ⟨y i,y,?_,h⟩
        intro j nj
        by_cases ji : j = i
        · simp [u,ji]
        simp [u,ji,eq j (by simp [ji,nj])]
      obtain ⟨t,h⟩ := ih M.up u
      refine ⟨t.someReal.congr (fun _ w => e w),?_⟩
      intro w g a
      obtain ⟨x,v,sig⟩ := g.witness (P := R) t ((e w).mpr a)
      exact h (w,x) sig v
  apply (main Finset.univ ground (fun _ => 0)).2 () ground_sign
  simpa [fit] using ex

/-- A program over the old parameter space can ignore the new variable. -/
theorem Access.lift {f : α → Ω → β} (h : Access M f) :
    Access M.up (fun a w => f a w.1) := by
  obtain ⟨q,p,r,t,e⟩ := h
  have s := Access.pure M.up (Primrec.id (α := D))
  have x := (s.bin (Access.const M.up []) Primrec.list_cons).readAt
  have g := (Access.pure M.up p).map (s.pair x)
  apply ((Access.pure M.up Primrec.id).bin g t).congr
  rintro a ⟨w,y⟩
  simpa [report] using e a w (q a) (List.Subset.refl _)

theorem V.lift {f : α → Ω → ℝ} (h : V M f) : V M.up (fun a w => f a w.1) := by
  obtain ⟨t,b,e⟩ := h
  have x := b.lift
  have m := (x.fst.bin (Access.const M.up []) Primrec.list_cons).pair
    (x.snd.bin (Access.const M.up []) Primrec.list_cons)
  refine ⟨_,m,?_⟩
  rintro a ⟨w,y⟩
  simpa [RingData.value] using e a w

#print axioms specialize
#print axioms V.lift
end RealDec
end
