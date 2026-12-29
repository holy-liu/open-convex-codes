import BinaryDNR
import UniversalModel

/-! # The exact oracle threshold for open convex realizations

One finite code has the same requirement as realizing every realizable
finite code in its given dimension. The comparison concerns the existence
of a presentation in each case. No map from codes to witnesses is assumed.
-/
open Nat.Partrec RealDec OracleLevel PositiveInfo
open scoped Classical
noncomputable section
namespace NeuralCode
variable {p : Instance} {d : ℕ} {Y : ℕ → ℕ}

theorem zero_oracle : WithOracle (fun _ => 0) d p ↔ Effective d p := by
  constructor
  · rintro ⟨f,h,t⟩
    have a : Partrec f := RecursiveIn.partrec_of_const (s := Part.some 0) h
    obtain ⟨c,rfl⟩ := Code.exists_code.mp (Partrec.nat_iff.mp a)
    exact ⟨c,t⟩
  rintro ⟨c,t⟩
  exact ⟨c.eval,(Partrec.nat_iff.mpr (Code.exists_code.mpr ⟨c,rfl⟩)).recursiveIn,t⟩

theorem no_computable_dnr (h : Computable Y) : ¬ BinaryDNR Y := by
  rintro ⟨g,_,p,e⟩
  have a : TuringReducible (answer Y) (answer (fun _ => 0)) := h.partrec.recursiveIn
  have k : Partrec (answer g) := RecursiveIn.partrec_of_const (s := Part.some 0) (p.trans a)
  obtain ⟨c,t⟩ := Code.exists_code.mp (Partrec.nat_iff.mp k)
  exact e c (by rw [t]; exact Part.mem_some _)

theorem oracle_threshold :
    (∀ d p, Ordinary d p → WithOracle Y d p) ↔ BinaryDNR Y := by
  rw [←binary_iff,←all_iff]
  exact ⟨fun h _ _ a => oracle_iff.mp (h _ _ a),fun h _ _ a => oracle_iff.mpr (h _ _ a)⟩

/-- The dimension and oracle requirements are independent for this code. -/
theorem maximal_degree :
    ∃ u : Instance, Geometry u ∧ (¬SomeDimension Effective u) ∧
      ∀ Y : ℕ → ℕ,
        (∀ d, WithOracle Y d u ↔ 3 ≤ d ∧ BinaryDNR Y) ∧
        ((∃ d, WithOracle Y d u) ↔ ∀ d p, Ordinary d p → WithOracle Y d p) := by
  obtain ⟨u,g,v⟩ := universal_model
  have t Y d : WithOracle Y d u ↔ 3 ≤ d ∧ BinaryDNR Y :=
    oracle_iff.trans (((v (supply Y)).2 d).trans (and_congr_right fun _ => binary_iff))
  refine ⟨u,g,?_,fun Y => ⟨t Y,?_⟩⟩
  · rintro ⟨d,h⟩
    exact no_computable_dnr (Computable.const _) ((t _ d).mp (zero_oracle.mpr h)).2
  rw [oracle_threshold]
  exact ⟨fun ⟨d,b⟩ => ((t _ d).mp b).2,fun b => ⟨3,(t Y 3).mpr ⟨le_rfl,b⟩⟩⟩

#print axioms zero_oracle
#print axioms oracle_threshold
#print axioms maximal_degree
end NeuralCode
end
