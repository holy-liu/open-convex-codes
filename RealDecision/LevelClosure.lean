import Promise
import RationalVectors

/-! # Elementary closure properties of the third arithmetical level -/
open RealDec
open scoped Classical
noncomputable section
namespace ConvexRecognition
variable {α : Type} [Primcodable α] {P Q : α → Prop}

theorem Three.congr (h : Three P) (e : ∀ x, P x ↔ Q x) : Three Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ h

theorem Three.test (h : ComputablePred P) : Three P := by
  refine ⟨fun v => P v.1.1.1,cpComp h (Computable.fst.comp
    (Computable.fst.comp Computable.fst)),?_⟩
  simp

theorem Two.up (h : Two P) : Three P := by
  obtain ⟨R,c,e⟩ := h
  refine ⟨fun v => R v.1,cpComp c Computable.fst,?_⟩
  simpa using e

theorem Two.negative (h : Two P) : Three (fun x => ¬P x) := by
  obtain ⟨R,c,e⟩ := h
  let a := Computable.fst (α := (α × ℕ) × ℕ) (β := ℕ)
  refine ⟨fun v => ¬R ((v.1.1.1,v.1.2),v.2),cpComp c.not
    (((Computable.fst.comp (Computable.fst.comp a)).pair
      (Computable.snd.comp a)).pair Computable.snd),?_⟩
  intro x
  simp [e]

theorem Three.and (h : Three P) (k : Three Q) : Three (fun x => P x ∧ Q x) := by
  obtain ⟨R,r,t⟩ := normal.mp h
  obtain ⟨S,s,u⟩ := normal.mp k
  let f := Primrec.fst (α := (α × ℕ) × ℕ) (β := ℕ)
  let a := Primrec.fst.comp f
  let x := Primrec.fst.comp a
  let y := Primrec.unpair.comp (Primrec.snd.comp a)
  let j := Primrec.snd.comp f
  let z := Primrec.unpair.comp (Primrec.snd (α := (α × ℕ) × ℕ) (β := ℕ))
  have v := r.comp (((x.pair (Primrec.fst.comp y)).pair j).pair (Primrec.fst.comp z))
  have w := s.comp (((x.pair (Primrec.snd.comp y)).pair j).pair (Primrec.snd.comp z))
  apply normal.mpr
  refine ⟨_,v.and w,?_⟩
  intro m
  simp only [t,u]
  constructor
  · rintro ⟨⟨a,ha⟩,b,hb⟩
    refine ⟨Nat.pair a b,fun n => ?_⟩
    obtain ⟨i,hi⟩ := ha n
    obtain ⟨j,hj⟩ := hb n
    exact ⟨Nat.pair i j,by simpa only [Nat.unpair_pair] using And.intro hi hj⟩
  rintro ⟨z,hz⟩
  refine ⟨⟨z.unpair.1,fun n => ?_⟩,z.unpair.2,fun n => ?_⟩
  · obtain ⟨j,v,_⟩ := hz n
    exact ⟨j.unpair.1,v⟩
  obtain ⟨j,_,w⟩ := hz n
  exact ⟨j.unpair.2,w⟩

theorem Three.ex {P : α × ℕ → Prop} (h : Three P) :
    Three (fun x => ∃ i, P (x,i)) := by
  obtain ⟨R,r,t⟩ := h
  let f := Primrec.fst (α := (α × ℕ) × ℕ) (β := ℕ)
  let a := Primrec.fst.comp f
  let x := Primrec.fst.comp a
  let y := Primrec.unpair.comp (Primrec.snd.comp a)
  let j := Primrec.snd.comp f
  have v := ((((x.pair (Primrec.fst.comp y)).pair
    (Primrec.snd.comp y)).pair j).pair Primrec.snd)
  refine ⟨_,cpComp r v.to_comp,?_⟩
  intro m
  simp only [t]
  constructor
  · rintro ⟨i,k,hk⟩
    exact ⟨Nat.pair i k,by simpa only [Nat.unpair_pair] using hk⟩
  rintro ⟨z,hz⟩
  exact ⟨z.unpair.1,z.unpair.2,hz⟩

theorem Two.test (h : ComputablePred P) : Two P := by
  refine ⟨fun z => P z.1.1,cpComp h (Computable.fst.comp Computable.fst),?_⟩
  simp

theorem Three.or_test (h : Three P) (k : ComputablePred Q) : Three (fun x => P x ∨ Q x) :=
  (h.or_compl (Two.test k.not)).congr (fun x => by simp)

/-- A variable finite block needs a list of leading existential
witnesses. The universal challenge codes both an index and its local
challenge. -/
theorem Three.bounded {P : α × ℕ → Prop} (h : Three P) {n : α → ℕ} (p : Primrec n) :
    Three (fun x => ∀ i < n x, P (x,i)) := by
  obtain ⟨R,r,t⟩ := normal.mp h
  let f := Primrec.fst (α := (α × ℕ) × ℕ) (β := ℕ)
  let a := Primrec.fst.comp f
  let x := Primrec.fst.comp a
  let l := (parseN_pr (A := List ℕ)).comp (Primrec.snd.comp a)
  let b := Primrec.unpair.comp (Primrec.snd.comp f)
  let i := Primrec.fst.comp b
  let j := Primrec.snd.comp b
  have v := (Primrec.nat_lt.comp i (p.comp x)).not.or
    (r.comp ((((x.pair i).pair ((getD_pr 0).comp l i)).pair j).pair Primrec.snd))
  apply normal.mpr
  refine ⟨_,v,?_⟩
  intro m
  simp only [t]
  constructor
  · intro s
    choose g k using fun i : Fin (n m) => s i i.isLt
    refine ⟨packN (List.ofFn g),?_⟩
    intro z
    by_cases e : z.unpair.1 < n m
    · obtain ⟨y,hy⟩ := k ⟨_,e⟩ z.unpair.2
      refine ⟨y,Or.inr ?_⟩
      rw [parse_pack,List.getD_eq_getElem _ _ (by simpa using e),List.getElem_ofFn]
      exact hy
    exact ⟨0,Or.inl e⟩
  rintro ⟨g,k⟩ i hi
  refine ⟨(parseN g : List ℕ).getD i 0,fun j => ?_⟩
  simpa only [Nat.unpair_pair,hi,not_true_eq_false,false_or] using k (Nat.pair i j)

#print axioms Three.bounded
end ConvexRecognition
end
