import OracleGraph
import GeometryTheorems

/-! # Strict Turing separation on the geometric promise

Even a negative semidecision procedure with an arbitrary second-level
oracle is impossible on the promise. It is allowed to behave arbitrarily
on inputs outside the promise.
-/
open OracleLevel
open scoped Classical
noncomputable section
namespace NeuralCode

def query (P : Instance → Prop) : ℕ →. ℕ :=
  characteristic (fun n => P (CEBalls.unpack n))

def MatchesEffective (E : Instance → Prop) :=
  ∀ p, Geometry p → ((∀ d ≥ 3, Effective d p) → E p) ∧ (E p → SomeDimension Effective p)

theorem actual : MatchesEffective (SomeDimension Effective) := fun _ _ => ⟨fun v => ⟨3,v 3 le_rfl⟩,id⟩

theorem fixed_match {d : ℕ} (hd : 3 ≤ d) : MatchesEffective (Effective d) :=
  fun _ _ => ⟨fun v => v d hd, fun a => ⟨d,a⟩⟩

theorem no_negative_test {E : Instance → Prop} (h : MatchesEffective E)
    {T : Instance → Prop} (e : ∀ p, Geometry p → (T p ↔ ¬E p)) :
    ¬Sigma3 T := by
  intro t
  obtain ⟨F,c,r⟩ := promised (ConvexRecognition.normal.mpr ConvexRecognition.universal_three)
  apply universal_not_pi
  apply (ConvexRecognition.Three.pre t c).congr
  intro x
  have v := (r x).1
  have same : E (F x) ↔ ConvexRecognition.universal x := by
    constructor
    · intro a
      obtain ⟨d,u⟩ := (h _ v).2 a
      exact (((r x).2 d).mp u).2
    · exact fun m => (h _ v).1 (fun d hd => ((r x).2 d).mpr ⟨hd,m⟩)
  exact (e _ v).trans (not_congr same)

/-- The semidecision program is supplied the standard natural encoding
of each instance. It may make arbitrarily many adaptive oracle queries. -/
theorem no_negative_machine {E : Instance → Prop} (h : MatchesEffective E)
    {Q : ℕ → Prop} (k : Sigma2 Q) :
    ¬∃ f : ℕ →. ℕ, TuringReducible f (characteristic Q) ∧
      ∀ p, Geometry p → ((f (Encodable.encode p)).Dom ↔ ¬E p) := by
  rintro ⟨f,c,correct⟩
  have v := relative_graph k c
  apply no_negative_test (T := fun p => (f (Encodable.encode p)).Dom) h correct
  exact ((ConvexRecognition.Three.ex v).pre Primrec.encode.to_comp).congr
    (fun x => (Part.dom_iff_mem (o := f (Encodable.encode x))).symm)

theorem no_decider {E : Instance → Prop} (h : MatchesEffective E)
    {Q : ℕ → Prop} (k : Sigma2 Q) :
    ¬TuringReducible (query E) (characteristic Q) := by
  intro m
  have v := (relative_graph k m).at_inputs (Primrec.encode (α := Instance)) (Primrec.const 0)
  apply no_negative_test (T := fun p => 0 ∈ query E (Encodable.encode p)) h _ v
  intro p _
  by_cases t : E p <;> simp [query,characteristic,CEBalls.full,t]

theorem turing_of_many {O E : Instance → Prop} (h : ManyOneReducible O E) :
    TuringReducible (query O) (query E) := by
  obtain ⟨f,c,r⟩ := h
  let v := fun n => Encodable.encode (f (CEBalls.unpack n))
  have t : Computable v := Primrec.encode.to_comp.comp (c.comp CEBalls.unpack_pr.to_comp)
  have w : Nat.RecursiveIn {query E} (query E) := .oracle _ rfl
  apply RecursiveIn.iff_nat.mpr
  apply (w.comp (RecursiveIn.iff_nat.mp t.partrec.recursiveIn)).of_eq
  intro n
  change (Part.some (v n)).bind (query E) = query O n
  refine (Part.bind_some (v n) (query E)).trans ?_
  simp [query,characteristic,v,CEBalls.full,r]

theorem strict {O E : Instance → Prop} (o : Sigma2 O) (e : Complete3 E)
    (h : MatchesEffective E) :
    TuringReducible (query O) (query E) ∧ ¬ TuringReducible (query E) (query O) :=
  ⟨turing_of_many (e.2 _ (ConvexRecognition.Two.up o)),
    no_decider h (ConvexRecognition.Two.pre o CEBalls.unpack_pr.to_comp)⟩

theorem fixed_strict {d k : ℕ} (hd : 3 ≤ d) (hk : 3 ≤ k) :
    TuringReducible (query (Ordinary d)) (query (Effective k)) ∧
      ¬ TuringReducible (query (Effective k)) (query (Ordinary d)) :=
  strict (ordinary.2 d hd).1 (effective.2 k hk) (fixed_match hk)

theorem unrestricted_strict :
    TuringReducible (query (SomeDimension Ordinary)) (query (SomeDimension Effective)) ∧
      ¬TuringReducible (query (SomeDimension Effective)) (query (SomeDimension Ordinary)) :=
  strict ordinary.1.1 effective.1 actual

theorem ordinary_oracle_cannot_refute :
    ¬∃ f : ℕ →. ℕ, TuringReducible f (query (SomeDimension Ordinary)) ∧
      ∀ p, Geometry p → ((f (Encodable.encode p)).Dom ↔ ¬SomeDimension Effective p) :=
  no_negative_machine actual (ConvexRecognition.Two.pre ordinary.1.1 CEBalls.unpack_pr.to_comp)

#print axioms fixed_strict
#print axioms no_negative_machine
#print axioms ordinary_oracle_cannot_refute
#print axioms unrestricted_strict
end NeuralCode
end
