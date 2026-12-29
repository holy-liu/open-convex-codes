import UniversalGrowth
import PrimitiveInterfaces

/-! # Primitive recursive measurement of semantic incidence size -/
open NeuralCode Set
namespace Incidence
open Comparison

def occupied (p : Instance) := (reduce p).2.filter (fun L => decide (L ≠ []))

theorem occupied_pr : Primrec occupied :=
  filter_pr (q := fun _ L => decide (L ≠ [])) (Primrec.snd.comp reduce_pr)
    ((Primrec.eq.comp Primrec.snd (.const ([] : Row))).not.decide)

theorem mem_occupied {p : Instance} {L : Row} : L ∈ occupied p ↔
    L ∈ (reduce p).2 ∧ L ≠ [] := by
  simp [occupied]

theorem block_sub {p : Instance} {L M : Row}
    (a : L ∈ (reduce p).2) (b : M ∈ (reduce p).2)
    (h : block (reduce p) L = block (reduce p) M) : L.Sublist M := by
  have r : L ⊆ M := fun i v =>
    (Set.ext_iff.mp h ⟨i,bounded p a i v⟩).mp v
  have u := row_bound p a
  exact List.sublist_of_subperm_of_pairwise (u.nodup.subperm r) u (row_bound p b)

theorem row_count (p : Instance) : rows p = (occupied p).length := by
  let S : Set Row := ↑(occupied p).toFinset
  have l (L) : L ∈ S ↔ L ∈ (reduce p).2 ∧ L ≠ [] := List.mem_toFinset.trans mem_occupied
  have h : support (reduce p) = block (reduce p) '' S := by
    ext W
    constructor
    · rintro ⟨⟨L,t,rfl⟩,i,d⟩
      have v : L ≠ [] := by rintro rfl;exact List.not_mem_nil d
      exact ⟨L,(l L).mpr ⟨(List.mem_cons.mp t).resolve_left v,v⟩,rfl⟩
    rintro ⟨L,u,rfl⟩
    obtain ⟨a,b⟩ := (l L).mp u
    obtain ⟨i,t⟩ := List.exists_mem_of_ne_nil L b
    exact ⟨⟨L,List.mem_cons_of_mem [] a,rfl⟩,⟨i,bounded p a i t⟩,t⟩
  have w : Set.InjOn (block (reduce p)) S := by
    intro L a M b e
    have x := ((l _).mp a).1
    have y := ((l _).mp b).1
    exact (block_sub x y e).antisymm (block_sub y x e.symm)
  rw [(quotient p).row_count,rows,h,w.ncard_image,Set.ncard_coe_finset]
  exact List.toFinset_card_of_nodup ((unique_rows p).filter _)

theorem columns_pr : Primrec columns :=
  (Primrec.fst.comp reduce_pr).of_eq fun p => minimal p

theorem rows_pr : Primrec rows :=
  (Primrec.list_length.comp occupied_pr).of_eq fun p => (row_count p).symm

end Incidence
#print axioms Incidence.columns_pr
#print axioms Incidence.rows_pr

/-! # A bounded search for a presentation with large outputs on both sides -/
open NeuralCode PathSplice NameFamily GridCode.Tape.Effective
namespace Incidence

theorem bound_pr : Primrec bound :=
  Primrec.nat_mul.comp Primrec.succ
    (power.comp (.const _) (power.comp (.const _) Primrec.id))

def large (k : ℕ) (p : Instance) : Bool :=
  decide (k < (reduce p).1 ∧ k < (occupied p).length)

theorem large_iff (k : ℕ) (p : Instance) :
    large k p = true ↔ k < columns p ∧ k < rows p := by
  rw [large,decide_eq_true_eq,minimal,row_count]

def pickPosition (F : ℕ → Instance) (z : ℕ → ℕ → ℕ) (i k : ℕ) : ℕ :=
  Nat.findGreatest (fun n => large k (F (z i n)) = true) (2 * bound k)

theorem pickPosition_pr {F : ℕ → Instance} {z : ℕ → ℕ → ℕ}
    (c : Primrec F) (p : Primrec₂ z) : Primrec₂ (pickPosition F z) := by
  have u : Primrec (fun a : (ℕ × ℕ) × ℕ => F (z a.1.1 a.2)) :=
    c.comp (p.comp (Primrec.fst.comp .fst) .snd)
  have v : Primrec (fun a : (ℕ × ℕ) × ℕ => a.1.2) := Primrec.snd.comp .fst
  exact Primrec.nat_findGreatest (Primrec.nat_mul.comp (.const 2) (bound_pr.comp .snd))
    (((Primrec.nat_lt.comp v (columns_pr.comp u)).and
      (Primrec.nat_lt.comp v (rows_pr.comp u))).of_eq fun _ => (large_iff ..).symm)

theorem boost {F : ℕ → Instance} (c : Primrec F) (t : Tests F) :
    ∃ b : ℕ → ℕ → ℕ, Primrec₂ b ∧
      ∀ i, PathSplice.Live i → ∀ k, allowedAt (b i k) = allowedAt i ∧
        k < columns (F (b i k)) ∧ k < rows (F (b i k)) := by
  have g : REPred (fun z : ℕ × Instance => z.2 = F z.1) :=
    (Primrec.eq.comp .snd (c.comp .fst)).computablePred.to_re
  have d : Certified (fun z : ℕ × Instance => z.2 = F z.1) (Effective 3) :=
    fun j l => ⟨⟨F j,rfl⟩,fun p e => by
      change p = F j at e
      rw [e]
      exact t j l⟩
  obtain ⟨z,p,h⟩ := NameFamily.array g d
  refine ⟨fun i k => z i (pickPosition F z i k),p.comp .fst (pickPosition_pr c p),
    fun i a k => ⟨(h i a).2.1 _,?_⟩⟩
  obtain ⟨m,b,r⟩ := (h i a).2.2.2.2.2.1 k 0
  have s : m ≤ 2 * bound k := by simpa using b.2
  apply (large_iff ..).mp
  exact Nat.findGreatest_spec (P := fun n => large k (F (z i n)) = true)
    s ((large_iff ..).mpr (r (F (z i m)) rfl))

end Incidence
#print axioms Incidence.pickPosition_pr
#print axioms Incidence.boost

/-! # Prescribed primitive recursive growth, with no change to a live predicate -/
open NeuralCode PathSplice

namespace ExactCompiler

theorem tidy_test : Tests tidy := by
  intro j _
  exact ((tidy_ok j).2.2.1 3).trans (and_iff_right le_rfl)

theorem grows_as_requested {r : ℕ → ℕ} (g : Primrec r) :
    ∃ z : ℕ → ℕ → ℕ, Primrec₂ z ∧ ∀ i, PathSplice.Live i → ∀ n,
      allowedAt (z i n) = allowedAt i ∧
      r n < Incidence.columns (tidy (z i n)) ∧ r n < Incidence.rows (tidy (z i n)) ∧
      Normal (tidy (z i n)) ∧ ExactBoard.Correct i (tidy (z i n)) := by
  obtain ⟨b,t,w⟩ := Incidence.boost tidy_pr tidy_test
  refine ⟨fun i n => b i (r n),t.comp .fst (g.comp .snd),fun i a n => ?_⟩
  obtain ⟨e,s,u⟩ := w i a (r n)
  have v := tidy_ok (b i (r n))
  refine ⟨e,s,u,normalized _,?_⟩
  unfold ExactBoard.Correct at v ⊢
  rw [e] at v
  exact v

end ExactCompiler
#print axioms ExactCompiler.tidy_test
#print axioms ExactCompiler.grows_as_requested

