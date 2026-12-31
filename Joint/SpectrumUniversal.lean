import SpectrumBoundary

/-! # One recoverable family for all coanalytic comparison problems

The right task, the tree program and the argument can all be read back
from any incidence-equivalent presentation of an output.
-/
open RealDec FiniteOracle PositiveInfo RecognitionMode BaireTree
open NeuralCode (Branch ComputesBranch Instance Ordinary Geometry)
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {p q : Task} {Y Z : Oracle} {s t : ℕ}

open Nat.Partrec Incidence InputFamily

def indexedTest (z : Input × Seq) :=
  Safe (parseN z.1.2.unpair.1) (z.1.2.unpair.2,z.2)

theorem indexedTest_pr : PrimrecPred indexedTest := by
  have p := Primrec.fst (α := Input × Seq) (β := ℕ)
  have v := Primrec.snd.comp p
  have w := Primrec.unpair.comp (Primrec.snd.comp (Primrec.fst.comp p))
  have c := (parseN_pr (A := Machine)).comp (Primrec.fst.comp w)
  have t := Primrec.encode.comp ((Primrec.snd.comp w).pair (Primrec.list_take.comp .snd v))
  exact RatTest.ball (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp .snd)))
    (Primrec.eq.comp (Code.primrec_evaln.comp
      (((Primrec.list_length.comp v).pair c).pair t)) (.const (some 0))).not

theorem indexedTest_all {B : ℕ → Prop} (b : Coanalytic B) :
    ∃ e : ℕ, ∀ (q : Task) i, B i ↔ Well indexedTest (q,Nat.pair e i) := by
  obtain ⟨P,a,h⟩ := b
  obtain ⟨c,t⟩ := safe_path a.computablePred
  refine ⟨packN c,fun q i => (h i).trans (not_congr (exists_congr fun f => ?_))⟩
  simpa only [PathAt,indexedTest,Nat.unpair_pair,parse_pack] using (t i f).symm

def Recoverable (F : Input → Instance) (read : Instance → Input) :=
  Primrec F ∧ Primrec read ∧ (∀ z u, Similar u (F z) → read u = z) ∧
  PrimrecPred (fun u => ∃ z, Similar u (F z))

theorem compile_recoverable {A : Extra} (a : PrimrecPred A) :
    ∃ F read, Recoverable F read ∧ ∀ z, Compiled A z (F z) := by
  obtain ⟨j,k,m,r⟩ := SpectrumIndex.indexed (join_pr a)
  let K := fun i => UnionCompiler.distinct (j i)
  have c : Primrec K := UnionCompiler.distinct_pr.comp k
  have t : sorted K := UnionCompiler.distinct_growth.comp m
  let F := fun z => K (source z)
  let read := fun u => (parseN (readAt K u) : Input)
  have v : Primrec F := c.comp Primrec.encode
  have w : Primrec read := parseN_pr.comp (readAt_pr c)
  have b (z u) (e : Similar u (F z)) : read u = z := by
    unfold read
    rw [readAt_valid t (n := source z) e]
    exact parse_pack _
  refine ⟨F,read,⟨v,w,b,?_⟩,compile r⟩
  apply (similar_pr.comp Primrec.id (v.comp w)).of_eq
  intro u
  constructor
  · exact fun e => ⟨read u,e⟩
  rintro ⟨z,e⟩
  rw [b z u e]
  exact e

end SpectrumOrder
end


open RealDec FiniteOracle PositiveInfo RecognitionMode BaireTree
open NeuralCode (Branch ComputesBranch Instance Ordinary Geometry)
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {p q : Task} {Y Z : Oracle} {s t : ℕ}

/-- The encoder and its inverse are fixed before choosing the coanalytic
predicate. Its program parameter is fixed before choosing the target. -/
theorem universal_comparison :
    ∃ F read, Recoverable F read ∧
      (∀ z, Proper z.1 → Promised (F z)) ∧
      ∀ B : ℕ → Prop, Coanalytic B → ∃ e : ℕ, ∀ q, Proper q → ∀ i s, high s →
        Compares (B i) (s,F (q,Nat.pair e i)) q := by
  obtain ⟨F,read,r,c⟩ := compile_recoverable (newTree_pr indexedTest_pr)
  refine ⟨F,read,r,fun z h => (c z).promised indexedTest_pr h,fun B b => ?_⟩
  obtain ⟨e,a⟩ := indexedTest_all b
  refine ⟨e,fun q h i s m => ?_⟩
  rw [a q i]
  exact (c (q,Nat.pair e i)).compares indexedTest_pr h m

end SpectrumOrder
end
#print axioms SpectrumOrder.indexedTest_all
#print axioms SpectrumOrder.compile_recoverable
#print axioms SpectrumOrder.universal_comparison
