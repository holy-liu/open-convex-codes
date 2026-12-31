import SpectrumCompleteness

/-! # Exact boundary for a fixed target

A diagonal argument separates the tree definition from its dual.
The two exceptional targets have either an empty or a full spectrum.
-/
open FiniteOracle RealDec Nat.Partrec
open scoped Classical
noncomputable section
namespace BaireTree

def universal (z : ℕ × Seq) := Safe (parseN z.1) z

theorem universal_pr : PrimrecPred universal := by
  have p := Primrec.fst (α := ℕ × Seq) (β := ℕ)
  have v := Primrec.snd.comp p
  have c := (parseN_pr (A := Machine)).comp (Primrec.fst.comp p)
  have s := Primrec.encode.comp ((Primrec.fst.comp p).pair (Primrec.list_take.comp .snd v))
  exact RatTest.ball (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp .snd)))
    (Primrec.eq.comp (Code.primrec_evaln.comp
      (((Primrec.list_length.comp v).pair c).pair s)) (.const (some 0))).not

theorem diagonal : ¬Coanalytic (fun i => ¬Well universal i) := by
  rintro ⟨P,a,h⟩
  obtain ⟨c,e⟩ := safe_path a.computablePred
  have b (f) : PathAt universal (packN c) f ↔ PathAt P (packN c) f := by
    simpa only [PathAt,universal,parse_pack] using e (packN c) f
  exact not_iff_self ((h (packN c)).trans (not_congr (exists_congr b)).symm)

variable {X : Type} [Primcodable X] {A : X → Prop}

/-- The ordinary many-one convention, with no injectivity assumption. -/
def MComplete (A : X → Prop) :=
  Coanalytic A ∧ ∀ B : ℕ → Prop, Coanalytic B → ManyOneReducible B A

theorem Complete.toMany (a : Complete A) : MComplete A :=
  ⟨a.1,fun _ b => a.many_one b⟩

theorem Coanalytic.along {f : ℕ → X} (a : Coanalytic A) (p : Computable f) :
    Coanalytic (fun i => A (f i)) := by
  obtain ⟨P,r,h⟩ := a
  obtain ⟨d,t⟩ := r.computablePred
  have b := (p.comp (Computable.fst (β := Seq))).pair .snd
  exact recursive_iff.mpr ⟨fun z => P (f z.1,z.2),⟨fun z => d (f z.1,z.2),t.comp b⟩,
    fun i => h (f i)⟩

theorem MComplete.not_dual (h : MComplete A) :
    ¬Coanalytic (fun x => ¬A x) := by
  intro c
  obtain ⟨f,p,e⟩ := h.2 (Well universal) ⟨_,universal_pr,fun _ => Iff.rfl⟩
  exact diagonal ((c.along p).congr fun i => not_congr (e i).symm)

theorem Complete.not_dual (h : Complete A) :
    ¬Coanalytic (fun x => ¬A x) := h.toMany.not_dual

end BaireTree
end
#print axioms BaireTree.MComplete.not_dual

open RealDec FiniteOracle PositiveInfo RecognitionMode BaireTree
open NeuralCode (Branch ComputesBranch Instance Ordinary Geometry)
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {p q : Task} {Y Z : Oracle} {s t : ℕ}

open OracleBarrier

theorem universal_oracle : ∃ Y, BinaryDNR Y := by
  let Y : Oracle := fun n => OracleBarrier.diagonal n n
  refine ⟨Y,Y,?_,RecursiveIn.iff_nat.mpr Total.self,?_⟩
  · intro i
    unfold Y OracleBarrier.diagonal
    split <;> omega
  intro c h
  have b : parseN (A := Machine) (packN c) = c := parse_pack c
  unfold Y OracleBarrier.diagonal at h
  rw [b] at h
  split at h
  · rename_i k
    exact Nat.zero_ne_one (Part.mem_unique k h)
  · rename_i k
    exact k h

theorem inhabited_iff : plain p ↔ ∃ Y, Spectrum p Y := by
  obtain ⟨Y,a⟩ := universal_oracle
  exact ⟨fun b => ⟨_,dnr_in b a⟩,fun ⟨_,u⟩ => spectrum_plain u⟩

theorem full_iff : computableModel p ↔ ∀ Y, Spectrum p Y :=
  ⟨fun a _ => upwards ((bottom _).mpr a) (Total.prim (Primrec.const 0)),
    fun a => (bottom _).mp (a _)⟩

theorem plain_coanalytic : Coanalytic plain := by
  obtain ⟨u,w⟩ := proper_target
  have t := w 0 (Or.inl rfl)
  have k := inclusion.pre ((Primrec.const ((0,u) : Task)).pair (Primrec.id (α := Task)))
  refine k.congr fun p => ⟨?_,fun a Y b => dnr_in a ((t.2 Y).mp b)⟩
  intro h
  obtain ⟨Y,d⟩ := universal_oracle
  exact spectrum_plain (h Y ((t.2 Y).mpr d))

theorem empty_target (e : ¬plain q) :
    (Included (p,q) ↔ ¬plain p) ∧ (Equal (p,q) ↔ ¬plain p) := by
  have k : Included (p,q) ↔ ¬plain p := by
    constructor
    · intro h b
      obtain ⟨Y,t⟩ := inhabited_iff.mp b
      exact e (spectrum_plain (h Y t))
    exact fun h _ b => (h (spectrum_plain b)).elim
  exact ⟨k,⟨fun h => k.mp fun Y => (h Y).mp,fun h Y => ⟨k.mpr h Y,
      fun b => (e (spectrum_plain b)).elim⟩⟩⟩

theorem full_target (e : computableModel q) :
    Included (p,q) ∧ (Equal (p,q) ↔ computableModel p) :=
  ⟨fun Y _ => full_iff.mp e Y,
    ⟨fun h => full_iff.mpr fun Y => (h Y).mpr (full_iff.mp e Y),
      fun h Y => iff_of_true (full_iff.mp h Y) (full_iff.mp e Y)⟩⟩

end SpectrumOrder
end
#print axioms SpectrumOrder.plain_coanalytic
#print axioms SpectrumOrder.empty_target
#print axioms SpectrumOrder.full_target

open RealDec FiniteOracle PositiveInfo RecognitionMode BaireTree
open NeuralCode (Branch ComputesBranch Instance Ordinary Geometry)
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {p q : Task} {Y Z : Oracle} {s t : ℕ}

open OracleBarrier

/-- A branch names a program at entry zero and its finite evidence
for request i at entry i+1. -/
def Answer (z : Task × Seq) :=
  ∀ i ∈ List.range (z.2.length - 1),
    let w := parseN (A := Seq × ℕ) (z.2.getD (i+1) 0)
    Along zero w.1 ∧ gridTest (z.1,z.2.getD 0 0,i,w)

theorem zero_pr : PrimrecPred (Along zero) := by
  have k := RatTest.ball (p := fun v : Seq => fun i => 0 = v.getD i 0)
    (Primrec.list_range.comp Primrec.list_length)
    (Primrec.eq.comp (.const 0) ((Primrec.list_getD 0).comp .fst .snd))
  exact k.of_eq fun v => by simp [Along,OracleBarrier.zero]

theorem answer_pr : PrimrecPred Answer := by
  have b := Primrec.fst (α := Task × Seq) (β := ℕ)
  have u := Primrec.snd.comp b
  have w := (parseN_pr (A := Seq × ℕ)).comp
    ((Primrec.list_getD 0).comp u (Primrec.succ.comp .snd))
  have j := (Primrec.list_getD 0).comp u (.const 0)
  have d := gridTest_pr.comp ((Primrec.fst.comp b).pair (j.pair (Primrec.snd.pair w)))
  exact RatTest.ball (Primrec.list_range.comp (Primrec.nat_sub.comp
    (Primrec.list_length.comp .snd) (.const 1))) ((zero_pr.comp (Primrec.fst.comp w)).and d)

theorem effective_path (p : Task) : computableModel p ↔ ∃ f, PathAt Answer p f := by
  rw [← bottom,FiniteOracle.uniform.2]
  constructor
  · rintro ⟨e,b⟩
    choose u m a using b
    let f := fun k => Nat.casesOn (motive := fun _ => ℕ) k e (fun i => packN (u i,m i))
    refine ⟨f,fun n i j => ?_⟩
    have k : i < n - 1 := by simpa using j
    simp only [cut_get f 0 (by omega : i+1 < n),cut_get f 0 (by omega : 0 < n)]
    change Along zero (parseN (A := Seq × ℕ) (packN (u i,m i))).1 ∧
      gridTest (p,e,i,parseN (packN (u i,m i)))
    rw [parse_pack]
    exact a i
  rintro ⟨f,h⟩
  refine ⟨f 0,fun i => ?_⟩
  have b := h (i+2) i (by simp)
  simp only [cut_get f 0 (by omega : i+1 < i+2),cut_get f 0 (by omega : 0 < i+2)] at b
  exact ⟨_,_,b.1,b.2⟩

theorem non_effective : Coanalytic fun p => ¬computableModel p :=
  ⟨_,answer_pr,fun p => not_congr (effective_path p)⟩

end SpectrumOrder
end
#print axioms SpectrumOrder.non_effective

open RealDec FiniteOracle PositiveInfo RecognitionMode BaireTree
open NeuralCode (Branch ComputesBranch Instance Ordinary Geometry)
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {p q : Task} {Y Z : Oracle} {s t : ℕ}

theorem many_one_boundary (m : high s) (q : Task) :
    (MComplete (SubAt s q) ↔ Proper q) ∧ (MComplete (EqAt s q) ↔ Proper q) := by
  have b := (Primrec.const s).pair (Primrec.id (α := Instance))
  have a := plain_coanalytic.pre b
  have c := non_effective.pre b
  have w : ∀ q, Proper q → MComplete (SubAt s q) ∧ MComplete (EqAt s q) :=
    fun _ h => ⟨(complete_fixed m h).1.toMany,(complete_fixed m h).2.toMany⟩
  by_cases e : plain q
  · by_cases j : computableModel q
    · have t : ¬Proper q := fun d => d.2 j
      have r : ¬MComplete (SubAt s q) := by
        intro h
        apply h.not_dual
        apply (BaireTree.Coanalytic.congr (A := fun _ : Instance => False))
        · refine ⟨_,(Primrec.eq.comp (Primrec.const (0:ℕ)) (.const 0)),fun x => ?_⟩
          exact iff_of_false (fun k => k) (fun k => k ⟨OracleBarrier.zero,fun _ => rfl⟩)
        intro u
        exact iff_of_false id fun k => k (full_target j).1
      have k : ¬MComplete (EqAt s q) := by
        intro h
        apply h.not_dual
        exact c.congr fun u => not_congr (full_target (p := (s,u)) j).2.symm
      exact ⟨iff_of_false r t,iff_of_false k t⟩
    have h : Proper q := ⟨e,j⟩
    exact ⟨iff_of_true (w _ h).1 h,iff_of_true (w _ h).2 h⟩
  have t : ¬Proper q := fun d => e d.1
  have r : ¬MComplete (SubAt s q) := by
    intro h
    exact h.not_dual (a.congr fun u => not_not.symm.trans
      (not_congr (empty_target (p := (s,u)) e).1.symm))
  have k : ¬MComplete (EqAt s q) := by
    intro h
    exact h.not_dual (a.congr fun u => not_not.symm.trans
      (not_congr (empty_target (p := (s,u)) e).2.symm))
  exact ⟨iff_of_false r t,iff_of_false k t⟩

theorem exact_boundary (m : high s) (q : Task) :
    (Complete (SubAt s q) ↔ Proper q) ∧ (Complete (EqAt s q) ↔ Proper q) :=
  ⟨⟨fun a => (many_one_boundary m q).1.mp a.toMany,
     fun a => (complete_fixed m a).1⟩,
   ⟨fun a => (many_one_boundary m q).2.mp a.toMany,
     fun a => (complete_fixed m a).2⟩⟩

theorem nontrivial_iff (q : Task) :
    Proper q ↔ (∃ Y, Spectrum q Y) ∧ (∃ Y, ¬Spectrum q Y) := by
  unfold Proper
  rw [inhabited_iff,full_iff,not_forall]

theorem boundary (m : high s) (q : Task) :
    (MComplete (SubAt s q) ↔ (∃ Y, Spectrum q Y) ∧ (∃ Y, ¬Spectrum q Y)) ∧
    (MComplete (EqAt s q) ↔ (∃ Y, Spectrum q Y) ∧ (∃ Y, ¬Spectrum q Y)) := by
  rw [← nontrivial_iff]
  exact many_one_boundary m q

end SpectrumOrder
end
#print axioms SpectrumOrder.many_one_boundary
#print axioms SpectrumOrder.exact_boundary
#print axioms SpectrumOrder.boundary
