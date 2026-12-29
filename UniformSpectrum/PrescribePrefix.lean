import FrozenImage

/-! # Prescribing a finite prefix of an extension without extra oracle power -/
open GridCode GridCode.Board GridCode.Pen EffectiveBoard TransferCE
open PositiveInfo BinaryExtension Nat.Partrec
open scoped Classical
noncomputable section
namespace RealizationDegrees
variable {A : ℕ → Prop} {e : ℕ}

def Extends (A : ℕ → Prop) (c : Code) :=
  ∃ P : ℕ → Prop, (∀ j v, v ∈ c.eval j → (P j ↔ v = 0)) ∧ Pos A P ∧ Pos A (fun j => ¬P j)

theorem finite_change (a : Paths e) (n : ℕ) {P : ℕ → Prop}
    (h : Pos A P) (k : Pos A (fun j => ¬P j)) :
    let g := fun i => if i ≤ n then a.val i else if P i then 1 else 0
    Pos A (fun j => g j = 1) ∧ Pos A (fun j => g j ≠ 1) := by
  let L := List.ofFn (fun i : Fin (n+1) => a.val i)
  have v (j : ℕ) (t : j ≤ n) : L.getD j 0 = a.val j := by
    have b : j < L.length := by simp [L]; omega
    exact (List.getD_eq_getElem L _ b).trans (List.getElem_ofFn b)
  have p : PrimrecPred (fun i => i ≤ n) :=
    Primrec.nat_le.comp Primrec.id (Primrec.const _)
  have q : PrimrecPred (fun i => L.getD i 0 = 1) :=
    Primrec.eq.comp ((Primrec.list_getD _).comp (Primrec.const L) Primrec.id) (Primrec.const _)
  constructor
  · apply (((Pos.prim p).and (Pos.prim q)).or ((Pos.prim p.not).and h)).congr
    intro i
    by_cases t : i ≤ n
    · rw [v i t]; simp [t]
    simp [t]
  apply (((Pos.prim p).and (Pos.prim q.not)).or ((Pos.prim p.not).and k)).congr
  intro i
  by_cases t : i ≤ n
  · rw [v i t]; simp [t]
  simp [t]

theorem realize_prefix (a : Paths e) (n : ℕ) (h : Extends A (program e)) :
    ∃ b : Paths e, agree n a b ∧ Pos A (fun j => b.val j = 1) ∧ Pos A (fun j => b.val j ≠ 1) := by
  obtain ⟨P,ext,p,q⟩ := h
  let g := fun i => if i ≤ n then a.val i else if P i then 1 else 0
  have v : Path (program e) g := by
    constructor
    · intro j
      unfold g
      split
      · exact a.property.1 _
      split <;> decide
    intro j v hv
    unfold g
    split
    · exact a.property.2 _ _ hv
    simp only [ext j v hv,BinaryExtension.flip]
  exact ⟨⟨g,v⟩,fun j t => (if_pos t).symm,finite_change a n p q⟩

#print axioms realize_prefix
end RealizationDegrees
end
