import UniformSpectrum

/-! # Index conventions, Muchnik comparison and an unavoidable size cost

Even if only one test in dimension three is required and an algorithm
need only be correct on nonempty classes, no constant can bound the
number of labels it outputs on all descriptions of the full space. -/

open RealDec Nat.Partrec PositiveInfo
open scoped Classical
noncomputable section
namespace NeuralCode

/-- A uniformly enumerable family of forbidden lists can be
specialized by primitive recursive substitution of the parameter. -/
theorem indices_of_family {P : ℕ → List Bool → Prop}
    (neg : REPred (fun z : ℕ × List Bool => ¬P z.1 z.2)) :
    ∃ j : ℕ → ℕ, Primrec j ∧ ∀ x, allowedAt (j x) = P x := by
  have a := (Primrec.fst.comp Primrec.unpair).pair
    ((parseN_pr (A := List Bool)).comp (Primrec.snd.comp Primrec.unpair))
  have z := (show Partrec _ from neg).comp a.to_comp
  have t : Computable₂ (fun _ : ℕ => fun _ : Unit => (0:ℕ)) := (Computable.const 0).to₂
  obtain ⟨c,h⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (z.map t))
  refine ⟨fun x => packN (c.curry x),
    Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const _) Primrec.id),?_⟩
  intro x
  funext L
  unfold allowedAt
  rw [parse_pack,Code.eval_curry,h]
  simp [Nat.unpair_pair,parse_pack,Part.assert]

theorem index_of_class {P : List Bool → Prop} (neg : REPred (fun L => ¬P L)) :
    ∃ i : ℕ, allowedAt i = P := by
  have h : REPred (fun z : ℕ × List Bool => ¬P z.2) := (show Partrec _ from neg).comp Computable.snd
  obtain ⟨j,_,t⟩ := indices_of_family (P := fun _ => P) h
  exact ⟨j 0,t 0⟩

/-- Every member of Q computes some member of P, with no required
uniformity in the choice of a Turing functional. -/
def Muchnik (P Q : List Bool → Prop) :=
  ∀ g, Branch Q g → ComputesBranch (fun n => (g n).toNat) P

def Easier (p q : Instance) :=
  ∀ (Y : ℕ → ℕ) (d : ℕ), WithOracle Y d q → WithOracle Y d p

theorem muchnik_iff {P Q : List Bool → Prop} : Muchnik P Q ↔
    ∀ Y, ComputesBranch Y Q → ComputesBranch Y P := by
  constructor
  · rintro h Y ⟨g,b,t⟩
    obtain ⟨f,k,v⟩ := h g b
    exact ⟨f,k,v.trans t⟩
  exact fun h g a => h _ ⟨g,a,TuringReducible.refl _⟩

theorem uniform_order :
    ∃ F : ℕ → Instance, Computable F ∧
    (∀ i Y d, WithOracle Y d (F i) ↔ 3 ≤ d ∧ ComputesBranch Y (allowedAt i)) ∧
    ∀ i j, Muchnik (allowedAt i) (allowedAt j) ↔ Easier (F i) (F j) := by
  obtain ⟨F,c,w⟩ := uniform_path_spectrum
  have k i := (w i).2.2.2
  refine ⟨F,c,k,fun i j => ?_⟩
  rw [muchnik_iff]
  constructor
  · intro h Y d v
    obtain ⟨m,t⟩ := (k _ _ _).mp v
    exact (k _ _ _).mpr ⟨m,h Y t⟩
  intro h Y v
  exact ((k i Y 3).mp (h Y 3 ((k j Y 3).mpr ⟨le_rfl,v⟩))).2

#print axioms indices_of_family
#print axioms index_of_class
#print axioms uniform_order
end NeuralCode
end

open RealDec PositiveInfo Nat.Partrec
open scoped Classical
noncomputable section
namespace NeuralCode
namespace SizeBound

def halt (i : ℕ) := ((parseN i : Code).eval 0).Dom

def conflicts (l : List Bool) :=
  let i := l.length - 1
  0 < l.length ∧ (l.getD i false).toNat ∈ (parseN i : Code).eval i

def tree (i : ℕ) (l : List Bool) := ¬(halt i ∧ conflicts l)

theorem conflict_re : REPred conflicts := by
  have l := Primrec.fst (α := List Bool) (β := ℕ)
  have m := Primrec.list_length.comp l
  have i := Primrec.nat_sub.comp m (Primrec.const 1)
  have c := (parseN_pr (A := Code)).comp i
  have z := Code.primrec_evaln.comp ((Primrec.snd.pair c).pair i)
  have a := Primrec.cond ((Primrec.list_getD false).comp l i) (Primrec.const (1:ℕ)) (Primrec.const 0)
  have b := (Primrec.nat_lt.comp (Primrec.const 0) m).and
    (Primrec.eq.comp z (Primrec.option_some.comp a))
  apply (ConvexRecognition.semi b.computablePred).of_eq
  intro L
  simp only [conflicts,Code.evaln_complete,Option.mem_def,Bool.toNat,exists_and_left]

theorem family_re : REPred (fun z : ℕ × List Bool => ¬tree z.1 z.2) := by
  have h : REPred halt := (Code.eval_part.comp (parseN_pr (A := Code)).to_comp (Computable.const 0)).dom_re
  have a := ((Pos.re (A := fun _ => True) h).pre (Primrec.fst (β := List Bool))).and
    ((Pos.re conflict_re).pre Primrec.snd)
  have b := UniformCodes.plain_re (a.pre parseN_pr)
  have q : REPred (fun z : ℕ × List Bool => halt (parseN (packN z) : ℕ × List Bool).1 ∧
      conflicts (parseN (packN z) : ℕ × List Bool).2) :=
    (show Partrec _ from b).comp Computable.encode
  apply REPred.of_eq q
  intro z
  simp [parse_pack,tree]

def avoid (n : ℕ) := decide (0 ∈ (parseN n : Code).eval n)

theorem safe (n : ℕ) : (avoid n).toNat ∉ (parseN n : Code).eval n := by
  by_cases h : 0 ∈ (parseN n : Code).eval n
  · have t : (1:ℕ) ∉ (parseN n : Code).eval n := fun x => one_ne_zero (Part.mem_unique x h)
    simpa [avoid,h] using t
  simp [avoid,h]

theorem last (g : ℕ → Bool) (n : ℕ) :
    conflicts (List.ofFn (fun i : Fin (n+1) => g i.val)) ↔
      (g n).toNat ∈ (parseN n : Code).eval n := by
  simp only [conflicts,List.length_ofFn,Nat.add_sub_cancel,Nat.succ_pos,true_and]
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

theorem inhabited (i : ℕ) : Branch (tree i) avoid := by
  intro n
  rintro ⟨_,c⟩
  cases n with
  | zero => simp [conflicts] at c
  | succ n => exact safe n ((last _ _).mp c)

theorem none_if {i : ℕ} (h : halt i) :
    ¬ComputesBranch (fun _ => 0) (tree i) := by
  rintro ⟨g,b,v⟩
  have a : Partrec (fun n => Part.some (g n).toNat) :=
    RecursiveIn.partrec_of_const (s := Part.some 0) v
  obtain ⟨c,t⟩ := Code.exists_code.mp (Partrec.nat_iff.mp a)
  let n := packN c
  apply b (n+1)
  refine ⟨h,(last _ _).mpr ?_⟩
  rw [show (parseN n : Code) = c from parse_pack _,t]
  exact Part.mem_some _

open GridCode.Board
def words (n : ℕ) (L : List (List ℕ)) : Set (Set (Fin n)) :=
  {W | ∃ l ∈ [] :: L, {i | i.val ∈ l} = W}

theorem word_pr (n : ℕ) (W : Set (Fin n)) :
    PrimrecPred (fun L => W ∈ words n L) := by
  have a : PrimrecPred (fun z : List (List ℕ) × List ℕ => {i : Fin n | i.val ∈ z.2} = W) := by
    have b : ∀ i : Fin n, PrimrecPred (fun z : List (List ℕ) × List ℕ => i.val ∈ z.2 ↔ i ∈ W) := by
      intro i
      have v := Check.mem (Primrec.snd (α := List (List ℕ))) (Primrec.const i.val)
      by_cases h : i ∈ W
      · exact v.of_eq (by simp [h])
      exact v.not.of_eq (by simp [h])
    exact (Check.all _ b).of_eq fun _ => Set.ext_iff.symm
  exact (Q.anyList (Primrec.list_cons.comp (Primrec.const ([] : List ℕ)) Primrec.id)
    (Q.discrete ground a)).closed

theorem same {n : ℕ} {L M : List (List ℕ)} (h : words n L = words n M) :
    Effective 3 (n,L) → Effective 3 (n,M) := by
  rintro ⟨c,o,v,t⟩
  refine ⟨c,o,v,fun W => ?_⟩
  exact (show W ∈ words n M ↔ W ∈ words n L by rw [h]).trans (t W)

theorem finite_disj {T D : Type} [Finite T] [Primcodable D] (R : T → D → Prop)
    (h : ∀ i, PrimrecPred (R i)) : PrimrecPred (fun z => ∃ i, R i z) :=
  (Check.all _ (fun i => (h i).not)).not.of_eq (by simp)

theorem fixed_pr (n : ℕ) : PrimrecPred (fun L => Effective 3 (n,L)) := by
  let ok := fun V => ∃ M, words n M = V ∧ Effective 3 (n,M)
  have t (V : Set (Set (Fin n))) :
      PrimrecPred (fun L => ok V ∧ words n L = V) := by
    refine (PathCodes.System.fixed _).and ?_
    have b : ∀ W : Set (Fin n), PrimrecPred (fun L => W ∈ words n L ↔ W ∈ V) := by
      intro W
      by_cases h : W ∈ V
      · exact (word_pr _ W).of_eq (by simp [h])
      exact (word_pr _ W).not.of_eq (by simp [h])
    exact (Check.all _ b).of_eq fun _ => Set.ext_iff.symm
  apply (finite_disj _ t).of_eq
  intro L
  exact ⟨fun ⟨_,⟨M,g,e⟩,j⟩ => same (g.trans j.symm) e,fun e => ⟨_,⟨L,rfl,e⟩,rfl⟩⟩

theorem bounded_pr (N : ℕ) :
    PrimrecPred (fun p : Instance => p.1 ≤ N ∧ Effective 3 p) := by
  have t (i : Fin (N+1)) := (Primrec.eq.comp (Primrec.fst (β := List (List ℕ)))
    (Primrec.const i.val)).and ((fixed_pr i).comp Primrec.snd)
  apply (finite_disj _ t).of_eq
  rintro ⟨n,L⟩
  constructor
  · rintro ⟨i,h,z⟩
    change n = i.val at h
    subst n
    exact ⟨Nat.le_of_lt_succ i.isLt,z⟩
  exact fun ⟨h,z⟩ => ⟨⟨n,Nat.lt_succ_of_le h⟩,rfl,z⟩

theorem impossible : ¬ComputablePred halt := by
  intro h
  apply ComputablePred.halting_problem 0
  apply (FieldProgram.cpPre h (Computable.encode (α := Code))).of_eq
  intro c
  change ((parseN (packN c) : Code).eval 0).Dom ↔ _
  rw [parse_pack]

end SizeBound

/-- A selector cannot bound its label count even on indices having no
forbidden prefixes. This holds assuming correctness only on nonempty
classes, and only for the computable-oracle test in dimension three. -/
theorem unbounded_on_full {F : ℕ → Instance} (c : Computable F)
    (t : ∀ i, (∃ g, Branch (allowedAt i) g) →
      (Effective 3 (F i) ↔ ComputesBranch (fun _ => 0) (allowedAt i))) (N : ℕ) :
    ∃ i, (∀ L, allowedAt i L) ∧ N < (F i).1 := by
  by_contra! b
  obtain ⟨j,k,h⟩ := indices_of_family (P := SizeBound.tree) SizeBound.family_re
  have test (x) : Effective 3 (F (j x)) ↔ ComputesBranch (fun _ => 0) (SizeBound.tree x) := by
    have v := t (j x)
    rw [h x] at v
    exact v ⟨_,SizeBound.inhabited x⟩
  apply SizeBound.impossible
  have r := FieldProgram.cpPre (SizeBound.bounded_pr N).computablePred (c.comp k.to_comp)
  apply r.not.of_eq
  intro x
  rw [test]
  by_cases a : SizeBound.halt x
  · exact iff_of_true (fun u => SizeBound.none_if a u.2) a
  have all (L) : SizeBound.tree x L := fun q => a q.1
  have small := b (j x) (by rw [h]; exact all)
  have z : ComputesBranch (fun _ => 0) (SizeBound.tree x) :=
    ⟨fun _ => false,fun _ => all _,TuringReducible.refl _⟩
  exact iff_of_false (fun q => q ⟨small,z⟩) a

#print axioms unbounded_on_full
end NeuralCode
end

