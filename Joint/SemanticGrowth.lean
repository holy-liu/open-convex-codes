import PreserveIncidence
import EveryPresentation

/-! # Semantic counts, independent of the presentation of a finite code -/
open Set NeuralCode
namespace Incidence
noncomputable section

def support (p : Instance) := {W ∈ Codebook p | W.Nonempty}
def incidence (p : Instance) (i : Fin p.1) : Set (support p) :=
  {W | i ∈ W.val}

def columns (p : Instance) := (Set.range (incidence p)).ncard
def rows (p : Instance) := (support p).ncard

variable {p : Instance}

theorem distinguish {i j : Fin p.1} :
    incidence p i = incidence p j ↔ rename p i = rename p j := by
  rw [same]
  constructor
  · intro h L g
    by_cases e : ({u : Fin p.1 | u.val ∈ L} : Set _).Nonempty
    · let W : support p := ⟨_,⟨L,List.mem_cons_of_mem _ g,rfl⟩,e⟩
      exact Set.ext_iff.mp h W
    exact iff_of_false (fun y => e ⟨i,y⟩) (fun y => e ⟨j,y⟩)
  intro h
  ext W
  obtain ⟨W,⟨L,g,rfl⟩,_⟩ := W
  rcases List.mem_cons.mp g with rfl|v
  · exact iff_of_false List.not_mem_nil List.not_mem_nil
  exact h L v

theorem minimal (p : Instance) : (reduce p).1 = columns p := by
  obtain ⟨r,t⟩ := (onto p).hasRightInverse
  have v : Function.Injective (incidence p ∘ r) := by
    intro a b h
    have w := distinguish.mp h
    rwa [t,t] at w
  have y : Set.range (incidence p ∘ r) = Set.range (incidence p) := by
    refine Set.ext fun W => ⟨fun ⟨i,h⟩ => ⟨r i,h⟩,?_⟩
    rintro ⟨i,rfl⟩
    exact ⟨rename p i,distinguish.mpr (t _)⟩
  rw [columns,← y,Set.ncard_range_of_injective v,Nat.card_fin]

theorem cap_columns (p : Instance) : columns p ≤ 2 ^ rows p := by
  classical
  let _ := Fintype.ofFinite (support p)
  have h := Set.ncard_le_card (Set.range (incidence p))
  rw [Nat.card_eq_fintype_card,Fintype.card_set,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at h
  exact h

theorem cap_rows (p : Instance) : rows p + 1 ≤ 2 ^ columns p := by
  have z : (∅ : Set (Fin p.1)) ∈ Codebook p :=
    ⟨[],List.mem_cons_self,Set.ext (by simp)⟩
  have a : Codebook p = insert ∅ (support p) := by
    ext W
    constructor
    · intro w
      rcases W.eq_empty_or_nonempty with h|h
      · exact .inl h
      exact .inr ⟨w,h⟩
    rintro (rfl|h)
    · exact z
    exact h.1
  have e : (∅ : Set (Fin p.1)) ∉ support p := fun h => not_nonempty_empty h.2
  have b : rows p + 1 = (Codebook p).ncard := by
    rw [a,Set.ncard_insert_of_notMem e];rfl
  rw [b,(quotient p).2,Set.ncard_image_of_injective _ (Set.preimage_injective.mpr (onto p)),
    ← minimal]
  have h := Set.ncard_le_card (Codebook (reduce p))
  rw [Nat.card_eq_fintype_card,Fintype.card_set,Fintype.card_fin] at h
  exact h

end
end Incidence
#print axioms Incidence.minimal
#print axioms Incidence.cap_columns
#print axioms Incidence.cap_rows

/-! # Unbounded distinct rows and distinct columns on every nonempty predicate -/
open NeuralCode PathSplice
namespace Incidence

theorem packed_test {F : ℕ → Instance} (t : Tests F) : Tests (reduce ∘ F) :=
  fun j a => ((quotient (F j)).effective 3).symm.trans (t j a)

theorem semantic_growth {F : ℕ → Instance} (c : Computable F) (t : Tests F)
    {i : ℕ} (a : Live i) (N : ℕ) :
    ∃ j, allowedAt j = allowedAt i ∧ N < columns (F j) ∧ N < rows (F j) := by
  obtain ⟨j,h,r⟩ := width_on_every_fiber (reduce_pr.to_comp.comp c) (packed_test t) a
    (max N (2 ^ N))
  change max N (2 ^ N) < (reduce (F j)).1 at r
  rw [minimal] at r
  refine ⟨j,h,(le_max_left ..).trans_lt r,?_⟩
  by_contra! v
  exact ((le_max_right ..).trans_lt r).not_ge
    ((cap_columns _).trans (Nat.pow_le_pow_right (by decide) v))

theorem row_bound (p : Instance) {l : Row} (h : l ∈ (reduce p).2) :
    l.Pairwise (· < ·) := by
  obtain ⟨L,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
  exact List.pairwise_lt_range.filter _

theorem unique_rows (p : Instance) : (reduce p).2.Nodup := List.nodup_dedup _

theorem unique_columns (p : Instance) : Function.Injective (incidence (reduce p)) := by
  rintro i j h
  obtain ⟨a,rfl⟩ := onto p i
  obtain ⟨b,rfl⟩ := onto p j
  have v := same.mp (distinguish.mp h)
  apply same.mpr
  intro L u
  have y : render p L ∈ (reduce p).2 :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨L,u,rfl⟩)
  exact (display (List.mem_cons_of_mem _ u) a).symm.trans
    ((v _ y).trans (display (List.mem_cons_of_mem _ u) b))

end Incidence
#print axioms Incidence.semantic_growth
#print axioms Incidence.row_bound
#print axioms Incidence.unique_columns

