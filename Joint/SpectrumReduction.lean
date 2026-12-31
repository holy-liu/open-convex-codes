import BinaryEnvelope
import SpectrumIso
import OracleComparison

/-! # Adjoining a Baire problem to a geometric spectrum

One binary component carries the extra problem. Each positive component
keeps a grid tree for the input task. All components are compiled into
one finite code. The construction is uniform in the task.
-/
open RealDec FiniteOracle PositiveInfo RecognitionMode BaireTree
open NeuralCode (Branch ComputesBranch Instance Ordinary Geometry)
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {p q : Task} {Y Z : Oracle} {s t : ℕ}

def Proper (p : Task) := plain p ∧ ¬computableModel p

theorem spectrum_plain (h : Spectrum p Y) : plain p := by
  unfold FiniteOracle.Spectrum test at h
  unfold plain test
  by_cases j : p.1 = 0
  · rw [if_pos j] at h ⊢
    obtain ⟨d,u⟩ := h
    exact ⟨d,(oracle_iff.mp u).ordinary⟩
  rw [if_neg j] at h ⊢
  exact (oracle_iff.mp h).ordinary

theorem dnr_in (h : plain p) (a : BinaryDNR Y) : Spectrum p Y := by
  have b := NeuralCode.oracle_threshold.mpr a
  unfold FiniteOracle.Spectrum test
  unfold plain test at h
  by_cases j : p.1 = 0
  · rw [if_pos j] at h ⊢
    obtain ⟨d,u⟩ := h
    exact ⟨d,b _ _ u⟩
  rw [if_neg j] at h ⊢
  exact b _ _ h

theorem upwards (a : Spectrum p Z) (h : Total Y Z) : Spectrum p Y := by
  have w : TuringReducible (answer Z) (answer Y) :=
    RecursiveIn.iff_nat.mpr h
  have m {d : ℕ} (u : WithOracle Z d p.2) : WithOracle Y d p.2 := by
    obtain ⟨f,e,r⟩ := u
    exact ⟨f,e.trans w,r⟩
  unfold FiniteOracle.Spectrum test at a ⊢
  by_cases j : p.1 = 0
  · rw [if_pos j] at a ⊢
    obtain ⟨d,b⟩ := a
    exact ⟨d,m b⟩
  rw [if_neg j] at a ⊢
  exact m a

theorem bottom (p : Task) : Spectrum p OracleBarrier.zero ↔ computableModel p :=
  SpectrumIndex.zero _ _

abbrev Input := Task × ℕ
abbrev Extra := Input × Bits → Prop
def source (z : Input) := packN z

def join (A : Extra) : SpectrumIndex.Predicate := fun j k h =>
  let z := parseN (A := Input) j
  if k = 0 then A (z,h)
  else SpectrumIndex.grids (tag z.1.1 z.1.2) (k-1) h

theorem join_pr {A : Extra} (a : PrimrecPred A) :
    PrimrecPred (fun z : ℕ × ℕ × Bits => join A z.1 z.2.1 z.2.2) := by
  have u := (parseN_pr (A := Input)).comp (Primrec.fst (β := ℕ × Bits))
  have p := Primrec.fst.comp u
  have b := Primrec.snd (α := ℕ) (β := ℕ × Bits)
  have k := Primrec.fst.comp b
  have h := Primrec.snd.comp b
  have f := tag_pr.comp (Primrec.fst.comp p) (Primrec.snd.comp p)
  have v := Primrec.eq.comp k (.const 0)
  have r := SpectrumIndex.grids_pr.comp
    (f.pair ((Primrec.nat_sub.comp k (.const 1)).pair h))
  apply ((v.and (a.comp (u.pair h))).or (v.not.and r)).of_eq
  intro z
  by_cases g : z.2.1 = 0 <;> simp [join,g]

end SpectrumOrder
end
#print axioms SpectrumOrder.join_pr

open RealDec FiniteOracle PositiveInfo RecognitionMode BaireTree
open NeuralCode (Branch ComputesBranch Instance Ordinary Geometry)
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {p q : Task} {Y Z : Oracle} {s t : ℕ}

variable {A : Extra} {j : ℕ → ℕ} {z : Input}

def Appended (A : Extra) (z : Input) (Y : Oracle) :=
  Spectrum z.1 Y ∨ ComputesBranch Y (fun u => A (z,u))

theorem zero_col (A : Extra) (z : Input) :
    join A (source z) 0 = fun u => A (z,u) := by
  funext u
  simp [join,source,parse_pack]

theorem more_col (A : Extra) (z : Input) (k : ℕ) :
    join A (source z) (k+1) = SpectrumIndex.grids (tag z.1.1 z.1.2) k := by
  funext u
  simp [join,source,parse_pack]

theorem joined (h : SpectrumIndex.Represents (join A) j) (z : Input) (Y : Oracle) :
    UnionCompiler.Computes Y (j (source z)) ↔ Appended A z Y := by
  have a : Spectrum z.1 Y ↔
      ∃ k, ComputesBranch Y (SpectrumIndex.grids (tag z.1.1 z.1.2) k) :=
    SpectrumIndex.mode (B := ComputesBranch Y) _ _ (BallNet.oracle_branch Y)
  unfold Appended
  rw [a]
  constructor
  · rintro ⟨g,⟨k,t⟩,b⟩
    have e := (h _ _ g).mp t
    cases k with
    | zero =>
      rw [zero_col] at e
      exact Or.inr ⟨g,e,b⟩
    | succ m =>
      rw [more_col] at e
      exact Or.inl ⟨m,g,e,b⟩
  rintro (⟨k,g,t,b⟩|⟨g,t,b⟩)
  · exact ⟨g,⟨k+1,(h _ _ g).mpr (by rw [more_col]; exact t)⟩,b⟩
  exact ⟨g,⟨0,(h _ _ g).mpr (by rw [zero_col]; exact t)⟩,b⟩

theorem inhabited (h : SpectrumIndex.Represents (join A) j) (z : Input) (t : plain z.1) :
    ∃ g, UnionCompiler.Member (j (source z)) g := by
  obtain ⟨k,g,b⟩ := (SpectrumIndex.mode (B := fun L => ∃ g, Branch L g) z.1.1 z.1.2
    BallNet.ordinary_branch).mp t
  exact ⟨g,k+1,(h _ _ g).mpr (by rw [more_col]; exact b)⟩

def Compiled (A : Extra) (z : Input) (p : Instance) :=
  ExactCompiler.Normal p ∧
  (plain z.1 → Geometry p ∧ ∀ d, Ordinary d p ↔ 3 ≤ d) ∧
  ∀ Y d, WithOracle Y d p ↔ 3 ≤ d ∧ Appended A z Y

theorem compile (h : SpectrumIndex.Represents (join A) j) (z : Input) :
    Compiled A z (UnionCompiler.distinct (j (source z))) := by
  obtain ⟨b,t,v,_,w⟩ := UnionCompiler.distinct_ok (j (source z))
  refine ⟨b,fun a => ?_,fun Y d => (w Y d).trans (and_congr_right fun _ => joined h z Y)⟩
  have i := inhabited h z a
  exact ⟨t i,fun d => (v d).trans (and_iff_left i)⟩

end SpectrumOrder
end
#print axioms SpectrumOrder.compile

open RealDec FiniteOracle PositiveInfo RecognitionMode BaireTree
open NeuralCode (Branch ComputesBranch Instance Ordinary Geometry)
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {p q : Task} {Y Z : Oracle} {s t : ℕ}

open Incidence

def Separated (F : Input → Instance) :=
  ∀ x y, Similar (F x) (F y) → x = y

theorem Separated.inj {F : Input → Instance} (h : Separated F) :
    Function.Injective F := by
  intro x y a
  apply h x y
  rw [a]
  exact identical _

theorem compile_all {A : Extra} (a : PrimrecPred A) :
    ∃ F : Input → Instance, Primrec F ∧ Separated F ∧ ∀ z, Compiled A z (F z) := by
  obtain ⟨j,k,m,r⟩ := SpectrumIndex.indexed (join_pr a)
  refine ⟨fun z => UnionCompiler.distinct (j (source z)),
    UnionCompiler.distinct_pr.comp (k.comp Primrec.encode),?_,compile r⟩
  intro x y e
  have q := UnionCompiler.decode e
  rw [UnionCompiler.inverse _] at q
  exact Encodable.encode_injective (m.injective q)

open SplittingMap WitnessColumns

abbrev PrefixTest := Input × Seq → Prop

def newTree (P : PrefixTest) (z : Input × Bits) :=
  BinaryEnvelope.Tree (valid (Matrix P gridTest)) (z.1.1,z.1) z.2

theorem newTree_pr {P : PrefixTest} (a : PrimrecPred P) :
    PrimrecPred (newTree P) := by
  have h := BinaryEnvelope.tree_pr (valid_pr (matrix_pr a gridTest_pr))
  have t := Primrec.fst (α := Input) (β := Bits)
  exact h.comp (((Primrec.fst.comp t).pair t).pair .snd)

def Enlarged (P : PrefixTest) (z : Input) (Y : Oracle) :=
  Spectrum z.1 Y ∨ Solves (Matrix P gridTest) (z.1,z) Y

theorem enlarged {P : PrefixTest} (a : PrimrecPred P) {z : Input} (b : plain z.1)
    (Y : Oracle) : Appended (newTree P) z Y ↔ Enlarged P z Y := by
  have e : ComputesBranch Y (fun u => newTree P (z,u)) ↔
      BinaryDNR Y ∨ Solves (Matrix P gridTest) (z.1,z) Y :=
    (BinaryEnvelope.envelope (matrix_pr a gridTest_pr)).2 (z.1,z) Y
  unfold Appended Enlarged
  rw [e]
  exact ⟨fun h => h.elim Or.inl (fun c => c.imp (dnr_in b) id),
    fun h => h.imp id Or.inr⟩

end SpectrumOrder
end
#print axioms SpectrumOrder.compile_all
#print axioms SpectrumOrder.enlarged

open RealDec FiniteOracle PositiveInfo RecognitionMode BaireTree
open NeuralCode (Branch ComputesBranch Instance Ordinary Geometry)
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {p q : Task} {Y Z : Oracle} {s t : ℕ}

open SplittingMap WitnessColumns OracleBarrier

variable {P : PrefixTest} {z : Input}

theorem no_zero (h : Proper z.1) : ¬Enlarged P z zero := by
  have e := (SplittingMap.separation P gridTest_pr (task_excludes h.2) z).2
  rintro (a|⟨Y,b,c⟩)
  · exact h.2 ((bottom _).mp a)
  exact (e Y b).2 c

theorem extends_iff (h : Proper z.1) :
    Well P z ↔ ∀ Y, Enlarged P z Y → Spectrum z.1 Y := by
  obtain ⟨w,a⟩ := SplittingMap.separation P gridTest_pr (task_excludes h.2) z
  constructor
  · rintro e Y (v|⟨f,b,_⟩)
    · exact v
    exact (e (w.mp ⟨f,b⟩)).elim
  rintro k f
  obtain ⟨Y,b⟩ := w.mpr f
  have t := k Y (Or.inr ⟨Y,b,Total.self⟩)
  exact (a Y b).1 ((uniform.2 _ _).mp t)

def Promised (u : Instance) :=
  ExactCompiler.Normal u ∧ Geometry u ∧
  (∀ d, Ordinary d u ↔ 3 ≤ d) ∧ ¬NeuralCode.SomeDimension NeuralCode.Effective u

def Compares (b : Prop) (x y : Task) :=
  Included (y,x) ∧ (b ↔ Included (x,y)) ∧ (b ↔ Equal (x,y))

theorem Compiled.promised {u : Instance} (c : Compiled (newTree P) z u)
    (a : PrimrecPred P) (h : Proper z.1) : Promised u := by
  obtain ⟨v,b⟩ := c.2.1 h.1
  refine ⟨c.1,v,b,?_⟩
  rintro ⟨d,t⟩
  have e := ((c.2.2 zero d).mp (NeuralCode.zero_oracle.mpr t)).2
  exact no_zero h ((enlarged a h.1 zero).mp e)

theorem Compiled.compares {u : Instance} (c : Compiled (newTree P) z u)
    (a : PrimrecPred P) (h : Proper z.1) (m : high s) :
    Compares (Well P z) (s,u) z.1 := by
  have r (Y) : Spectrum (s,u) Y ↔ Enlarged P z Y :=
    (threshold (c.2.2 Y) m).trans (enlarged a h.1 Y)
  have i : Included (z.1,(s,u)) := fun Y b => (r Y).mpr (Or.inl b)
  have k : Well P z ↔ Included ((s,u),z.1) :=
    extends_iff h |>.trans (forall_congr' fun Y => imp_congr_left (r Y).symm)
  exact ⟨i,k,k.trans ⟨fun j Y => ⟨j Y,i Y⟩,fun j Y => (j Y).mp⟩⟩

theorem uniform_comparison {B : Input → Prop} (b : Coanalytic B) :
    ∃ F : Input → Instance, Primrec F ∧ Separated F ∧ ∀ z, Proper z.1 →
      Promised (F z) ∧ ∀ s, high s → Compares (B z) (s,F z) z.1 := by
  obtain ⟨P,a,d⟩ := b
  obtain ⟨F,l,j,c⟩ := compile_all (newTree_pr a)
  refine ⟨F,l,j,fun z h => ⟨(c z).promised a h,fun s m => ?_⟩⟩
  rw [d]
  exact (c z).compares a h m

end SpectrumOrder
end
#print axioms SpectrumOrder.no_zero
#print axioms SpectrumOrder.extends_iff
#print axioms SpectrumOrder.uniform_comparison
