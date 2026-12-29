import BallSchedule
import PrimitiveUnion
import RecognitionMode

/-! # Uniform indices for countable unions of grid certificates

The index takes a mode and a literal finite instance as input. Mode
zero allows any finite dimension. Mode d+1 prescribes dimension d.
The same program handles ordinary, effective and oracle realizations.
-/
open NeuralCode Nat.Partrec RealDec PositiveInfo
open scoped Classical
noncomputable section
namespace SpectrumIndex

abbrev Predicate := ℕ → ℕ → List Bool → Prop

def Represents (P : Predicate) (j : ℕ → ℕ) :=
  ∀ x k g, ColumnPath.Column (Code.ofNatCode (j x)) k g ↔ Branch (P x k) g

theorem decode_code (c : Nat.Partrec.Code) : Code.ofNatCode (packN c) = c := by
  apply Encodable.encode_injective
  rw [Code.encodeCode_eq,PrefixMachine.write_decode]
  exact congrFun Code.encodeCode_eq c

theorem indexed {P : Predicate}
    (e : PrimrecPred (fun z : ℕ × ℕ × List Bool => P z.1 z.2.1 z.2.2)) :
    ∃ j, Primrec j ∧ StrictMono j ∧ Represents P j := by
  have a := Primrec.fst.comp Primrec.unpair
  have b := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have t := a.pair ((Primrec.fst.comp b).pair
    ((parseN_pr (A := List Bool)).comp (Primrec.snd.comp b)))
  have neg := (e.not.comp t).computablePred.to_re
  have z := show Partrec _ from neg
  have m : Computable₂ (fun _ : ℕ => fun _ : Unit => (0:ℕ)) := (Computable.const 0).to₂
  obtain ⟨c,h⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (z.map m))
  refine ⟨fun x => packN (c.curry x),
    Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const _) Primrec.id),
    InputFamily.mono_program c,?_⟩
  intro x k g
  apply forall_congr'
  intro n
  change ¬((Code.ofNatCode (packN (c.curry x))).eval
    (Nat.pair k (packN (PrefixShape.word g n)))).Dom ↔ P x k (PrefixShape.word g n)
  rw [decode_code,Code.eval_curry,h]
  simp [Nat.unpair_pair,parse_pack,Part.assert]

end SpectrumIndex
end
#print axioms SpectrumIndex.indexed

open NeuralCode Nat.Partrec RealDec PositiveInfo
open scoped Classical
noncomputable section
namespace SpectrumIndex

open RecognitionMode BallNet

def row (d : ℕ) (p : Instance) (v : ℕ) :=
  Accept d p.1 v.unpair.1 v.unpair.2 p.2

def grids : Predicate := fun x k => row (dim (untag x).1 k) (untag x).2 k.unpair.2

theorem grids_pr : PrimrecPred (fun z : ℕ × ℕ × List Bool => grids z.1 z.2.1 z.2.2) := by
  have a := Primrec.fst (α := ℕ) (β := ℕ × List Bool)
  have b := Primrec.snd (α := ℕ) (β := ℕ × List Bool)
  have j := untag_pr.comp a
  have k := Primrec.fst.comp b
  have r := Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp k))
  exact accept_pr (dim_pr.comp (Primrec.fst.comp j) k) (Primrec.fst.comp (Primrec.snd.comp j))
    (Primrec.fst.comp r) (Primrec.snd.comp r) (Primrec.snd.comp (Primrec.snd.comp j)) (Primrec.snd.comp b)

theorem grid_indices : ∃ j, Primrec j ∧ StrictMono j ∧ Represents grids j := indexed grids_pr

theorem mode {Q : ℕ → Instance → Prop} {B : (List Bool → Prop) → Prop}
    (t : ℕ) (p : Instance)
    (h : ∀ d l L, Q d (l,L) ↔ ∃ R s, B (Accept d l R s L)) :
    test Q t p ↔ ∃ k, B (grids (tag t p) k) := by
  have z (d : ℕ) (p : Instance) : Q d p ↔ ∃ v, B (row d p v) := by
    obtain ⟨l,L⟩ := p
    rw [h]
    constructor
    · rintro ⟨R,s,b⟩
      exact ⟨Nat.pair R s,by simpa only [row,Nat.unpair_pair] using b⟩
    exact fun ⟨v,b⟩ => ⟨_,_,b⟩
  simpa only [grids,untag_tag] using (RecognitionMode.choose t p
    (M := fun d p v => B (row d p v)) z)

end SpectrumIndex
end
#print axioms SpectrumIndex.grid_indices
#print axioms SpectrumIndex.mode

open NeuralCode Nat.Partrec RealDec PositiveInfo
open scoped Classical
noncomputable section
namespace SpectrumIndex

open RecognitionMode BallNet

theorem Represents.witness {j : ℕ → ℕ} (h : Represents grids j) (t : ℕ) (p : Instance) :
    test Ordinary t p ↔ ∃ g, UnionCompiler.Member (j (tag t p)) g := by
  rw [mode (B := fun P => ∃ g, Branch P g) t p ordinary_branch]
  unfold UnionCompiler.Member
  rw [exists_comm]
  exact exists_congr fun g => exists_congr fun k => (h _ k g).symm

theorem Represents.computes {j : ℕ → ℕ} (h : Represents grids j) (Y : ℕ → ℕ)
    (t : ℕ) (p : Instance) :
    test (WithOracle Y) t p ↔ UnionCompiler.Computes Y (j (tag t p)) := by
  rw [mode (B := ComputesBranch Y) t p (oracle_branch Y)]
  unfold ComputesBranch UnionCompiler.Computes UnionCompiler.Member
  constructor
  · rintro ⟨k,g,a,b⟩
    exact ⟨g,⟨k,(h _ k g).mpr a⟩,b⟩
  rintro ⟨g,⟨k,a⟩,b⟩
  exact ⟨k,g,(h _ k g).mp a,b⟩

theorem zero (t : ℕ) (p : Instance) :
    test (WithOracle (fun _ => 0)) t p ↔ test NeuralCode.Effective t p := by
  have e : WithOracle (fun _ => 0) = NeuralCode.Effective := by
    funext d b
    exact propext zero_oracle
  rw [e]

/-- A single effective union records all three interpretations of a task. -/
def Captures (t : ℕ) (p : Instance) (j : ℕ) : Prop :=
  (test Ordinary t p ↔ ∃ g, UnionCompiler.Member j g) ∧
  (test NeuralCode.Effective t p ↔ UnionCompiler.Computes (fun _ => 0) j) ∧
  ∀ Y, test (WithOracle Y) t p ↔ UnionCompiler.Computes Y j

theorem Represents.captures {j : ℕ → ℕ} (h : Represents grids j) (t : ℕ) (p : Instance) :
    Captures t p (j (tag t p)) :=
  ⟨h.witness t p,(zero t p).symm.trans (h.computes _ t p),fun Y => h.computes Y t p⟩

theorem classification :
    ∃ j, Primrec j ∧ StrictMono j ∧ ∀ t p, Captures t p (j (tag t p)) := by
  obtain ⟨j,a,b,h⟩ := grid_indices
  exact ⟨j,a,b,h.captures⟩

end SpectrumIndex
end
#print axioms SpectrumIndex.Represents.computes
#print axioms SpectrumIndex.classification

open NeuralCode Nat.Partrec RealDec PositiveInfo
open scoped Classical
noncomputable section
namespace SpectrumIndex

open RecognitionMode

def Absolute (t : ℕ) (p q : Instance) :=
  (test Ordinary t p → Geometry q) ∧
  (∀ d, Ordinary d q ↔ 3 ≤ d ∧ test Ordinary t p) ∧
  (∀ d, NeuralCode.Effective d q ↔ 3 ≤ d ∧ test NeuralCode.Effective t p) ∧
  ∀ Y d, WithOracle Y d q ↔ 3 ≤ d ∧ test (WithOracle Y) t p

theorem Captures.absolute {t : ℕ} {p : Instance} {j : ℕ} (a : Captures t p j) :
    Absolute t p (UnionCompiler.generate j) := by
  obtain ⟨u,v,w⟩ := UnionCompiler.realization_spectrum j
  exact ⟨fun h => UnionCompiler.forced_geometry j (a.1.mp h),
    fun d => (u d).trans (and_congr_right fun _ => a.1.symm),
    fun d => (v d).trans (and_congr_right fun _ => a.2.1.symm),
    fun Y d => (w Y d).trans (and_congr_right fun _ => (a.2.2 Y).symm)⟩

theorem normalization :
    ∃ f : ℕ → Instance → Instance, Primrec₂ f ∧ ∀ t p,
      (∀ L ∈ (f t p).2, ∀ n ∈ L, n < (f t p).1) ∧ Absolute t p (f t p) := by
  obtain ⟨j,c,_,h⟩ := classification
  exact ⟨fun t p => UnionCompiler.generate (j (tag t p)),
    UnionCompiler.generate_pr.comp (c.comp tag_pr),
    fun t p => ⟨fun _ h => UnionCompiler.bounded _ h,(h t p).absolute⟩⟩

def Spectra (t : ℕ) : Set (Set (ℕ → ℕ)) :=
  {S | ∃ p, ∀ Y, Y ∈ S ↔ test (WithOracle Y) t p}

def Unions : Set (Set (ℕ → ℕ)) :=
  {S | ∃ j, ∀ Y, Y ∈ S ↔ UnionCompiler.Computes Y j}

theorem upper (t : ℕ) : Spectra t ⊆ Unions := by
  obtain ⟨j,_,_,h⟩ := classification
  rintro S ⟨p,w⟩
  exact ⟨_,fun Y => (w Y).trans ((h t p).2.2 Y)⟩

theorem equality {t : ℕ} (a : high t) : Spectra t = Unions := by
  refine Set.Subset.antisymm (upper t) ?_
  rintro S ⟨j,w⟩
  refine ⟨UnionCompiler.generate j,fun Y => (w Y).trans ?_⟩
  exact (threshold ((UnionCompiler.realization_spectrum j).2.2 Y) a).symm

theorem fixed (d : ℕ) (h : 3 ≤ d) (S : Set (ℕ → ℕ)) :
    (∃ p, ∀ Y, Y ∈ S ↔ WithOracle Y d p) ↔
      ∃ j, ∀ Y, Y ∈ S ↔ UnionCompiler.Computes Y j := by
  have a : high (d+1) := Or.inr (by omega)
  have t : S ∈ Spectra (d+1) ↔ S ∈ Unions := by rw [equality a]
  simpa only [Spectra,Unions,Set.mem_ofPred_eq,test,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] using t

end SpectrumIndex
end
#print axioms SpectrumIndex.normalization
#print axioms SpectrumIndex.equality
#print axioms SpectrumIndex.fixed

