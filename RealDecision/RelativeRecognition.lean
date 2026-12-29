import OracleSeparation

/-! # An exact relative semidecision theorem

A single complete ordinary recognition problem suffices as an oracle
for enumerating every third-level set, and only these sets.
-/
open OracleLevel
open scoped Classical
noncomputable section
namespace NeuralCode
variable {α : Type} [Primcodable α] {O : Instance → Prop} {P : α → Prop}

def EnumeratedWith (O : Instance → Prop) (P : α → Prop) :=
  ∃ f : ℕ →. ℕ, TuringReducible f (query O) ∧
    ∀ x, (f (Encodable.encode x)).Dom ↔ P x

theorem enumerated_upper (o : Sigma2 O) (h : EnumeratedWith O P) : Sigma3 P := by
  obtain ⟨f,k,r⟩ := h
  have v := relative_graph (ConvexRecognition.Two.pre o CEBalls.unpack_pr.to_comp) k
  apply ((ConvexRecognition.Three.ex v).pre Primrec.encode.to_comp).congr
  exact fun x => (Part.dom_iff_mem (o := f (Encodable.encode x))).symm.trans (r x)

theorem search_oracle {g : ℕ → Instance} (c : Computable g) :
    ∃ f : ℕ →. ℕ, TuringReducible f (query O) ∧
      ∀ n, (f n).Dom ↔ ∃ i, ¬ O (g (Nat.pair n i)) := by
  have w : Nat.RecursiveIn {query O} (query O) := .oracle _ rfl
  have u : Nat.RecursiveIn {query O} (fun n => query O (Encodable.encode (g n))) := by
    have t := Primrec.encode.to_comp.comp c
    apply (w.comp (RecursiveIn.iff_nat.mp t.partrec.recursiveIn)).of_eq
    exact fun n => Part.bind_some _ _
  refine ⟨_,RecursiveIn.iff_nat.mpr u.rfind,fun n => ?_⟩
  refine Nat.rfind_dom.trans ?_
  simp [query,characteristic,CEBalls.full]

theorem enumerated_lower (o : Complete2 O) (h : Sigma3 P) : EnumeratedWith O P := by
  rcases isEmpty_or_nonempty α with e|⟨z⟩
  · exact ⟨_,RecursiveIn.none,fun x => isEmptyElim x⟩
  let _ : Inhabited α := ⟨Classical.choice z⟩
  obtain ⟨R,c,k⟩ := h
  let Q : α × ℕ → Prop := fun x => ∃ j, ∀ l, ¬R ((x,j),l)
  have q : Sigma2 Q := ⟨_,c.not,fun _ => Iff.rfl⟩
  obtain ⟨g,v,r⟩ := o.2 Q q
  let a (n : ℕ) := (CEBalls.unpack (α := α) n.unpair.1,n.unpair.2)
  have t : Primrec a :=
    (CEBalls.unpack_pr.comp (Primrec.fst.comp Primrec.unpair)).pair (Primrec.snd.comp Primrec.unpair)
  obtain ⟨f,b,d⟩ := search_oracle (O := O) (v.comp t.to_comp)
  refine ⟨_,b,fun x => ?_⟩
  rw [d,k x]
  simp [a,CEBalls.full,←r,Q]

theorem relative_iff (o : Complete2 O) : EnumeratedWith O P ↔ Sigma3 P :=
  ⟨enumerated_upper o.1,enumerated_lower o⟩

/-- The uniform reduction to a single instance preserves the entire
dimension spectrum, even for an adaptive partial oracle computation. -/
theorem universal_simulation {f : ℕ →. ℕ} {Q : ℕ → Prop} (q : Sigma2 Q)
    (a : TuringReducible f (characteristic Q)) :
    ∃ F : ℕ → Instance, Computable F ∧ ∀ n, Geometry (F n) ∧
      ∀ d, Effective d (F n) ↔ 3 ≤ d ∧ (f n).Dom := by
  have v := relative_graph q a
  apply promised
  exact (ConvexRecognition.Three.ex v).congr (fun n => (Part.dom_iff_mem (o := f n)).symm)

/-- The oracle answers the unrestricted ordinary recognition question. -/
theorem relative_completeness :
    EnumeratedWith (SomeDimension Ordinary) (SomeDimension Effective) ∧
    ∀ f : ℕ →. ℕ, TuringReducible f (query (SomeDimension Ordinary)) →
      ∃ F : ℕ → Instance, Computable F ∧ ∀ n, Geometry (F n) ∧
        ∀ d, Effective d (F n) ↔ 3 ≤ d ∧ (f n).Dom :=
  ⟨enumerated_lower ordinary.1 effective.1.1,
    fun _ a => universal_simulation (ConvexRecognition.Two.pre ordinary.1.1
      CEBalls.unpack_pr.to_comp) a⟩

theorem fixed_relative {d k : ℕ} (hd : 3 ≤ d) (hk : 3 ≤ k) :
    EnumeratedWith (Ordinary d) (Effective k) ∧
    ¬∃ f : ℕ →. ℕ, TuringReducible f (query (Ordinary d)) ∧
      ∀ p, Geometry p → ((f (Encodable.encode p)).Dom ↔ ¬ Effective k p) :=
  ⟨enumerated_lower (ordinary.2 d hd) (effective.2 k hk).1,
    no_negative_machine (fixed_match hk) (ConvexRecognition.Two.pre (ordinary.2 d hd).1
      CEBalls.unpack_pr.to_comp)⟩

#print axioms relative_completeness
#print axioms universal_simulation
#print axioms fixed_relative
#print axioms relative_iff
end NeuralCode
end
