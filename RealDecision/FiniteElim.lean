import RationalTests
import OrdinaryComplete

/-! # Elimination over any fixed finite real parameter space -/
open scoped Classical
noncomputable section
namespace RealDec

variable {α I : Type} [Primcodable α] [Finite I]

/-- The discrete parameter may encode a list of arbitrary length. Only
the dimension of the real variable space must be fixed. -/
theorem finite_test {P : α → (I → ℝ) → Prop}
    (test : ∀ {D Ω : Type} [Primcodable D] (M : RingData D Ω) (z : I → D),
      Q M (fun a w => P a (fun i => M.ev w (z i)))) :
    PrimrecPred (fun a => ∀ y, P a y) := by
  let _ := Fintype.ofFinite I
  have main (s : Finset I) : ∀ {D Ω : Type} [Primcodable D] (M : RingData D Ω) (z : I → D),
      Q M (fun a w => ∀ y : I → ℝ, (∀ i ∉ s, y i = M.ev w (z i)) → P a y) := by
    induction s using Finset.induction_on with
    | empty =>
      intro D Ω inst M z
      apply (test M z).congr
      intro a w
      constructor
      · intro h y e
        have v : y = (fun i => M.ev w (z i)) := funext fun i => e i (by simp)
        rwa [v]
      exact fun h => h _ (by simp)
    | insert i s ni ih =>
      intro D Ω inst M z
      let u := fun j : I => if j = i then M.variableX else [z j]
      apply (ih M.up u).bindReal.congr
      intro a w
      constructor
      · intro h y e
        apply h (y i) y
        intro j hj
        by_cases ji : j = i
        · simp [u,ji]
        simp [u,ji,e j (by simp [ji,hj])]
      intro h r y e
      apply h y
      intro j hj
      obtain ⟨ji,nj⟩ := by simpa using hj
      simpa [u,ji] using e j nj
  apply Q.closed
  apply (main Finset.univ ground (fun _ => 0)).congr
  intros
  simp

#print axioms finite_test
end RealDec
end
