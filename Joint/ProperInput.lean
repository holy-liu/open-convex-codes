import SearchCertificates
import NineClasses
import CompactCompiler

/-! # One computable witness for every nonempty downward instance -/
open NeuralCode
namespace PrefixShape

theorem witness_pr : Primrec witness :=
  Primrec.nat_lt.decide.comp (.const 0) .id

theorem computable_path (j : ℕ) (d : Down (Nat.Partrec.Code.ofNatCode j))
    (b : ∃ g, Branch (allowedAt j) g) (Y : ℕ → ℕ) :
    ComputesBranch Y (allowedAt j) := by
  refine ⟨witness,uniform d b rfl rfl,?_⟩
  have h : Computable (fun n => (witness n).toNat) :=
    TraceComp.boolean Bool.toNat witness_pr.to_comp
  exact h.partrec.turingReducible

theorem oracle_iff (j : ℕ) (d : Down (Nat.Partrec.Code.ofNatCode j)) (Y : ℕ → ℕ) :
    ComputesBranch Y (allowedAt j) ↔ ∃ g, Branch (allowedAt j) g :=
  ⟨fun ⟨g,a,_⟩ => ⟨g,a⟩,fun b => computable_path j d b Y⟩

theorem equal_spectra (j : ℕ) (d : Down (Nat.Partrec.Code.ofNatCode j))
    {p : ExactCompiler.Instance} (h : ExactCompiler.Spectrum j p) (Y : ℕ → ℕ) (n : ℕ) :
    PositiveInfo.WithOracle Y n p ↔ Ordinary n p := by
  rw [h.2.2,h.1,oracle_iff j d]

theorem cylinders (c : Program) (d : Down c) (a : ∃ g, Path c g) :
    ∃ f : Stream → Stream, Function.Injective f ∧ ∀ g, Path c (f g) := by
  let f (u : Stream) (n : ℕ) := if n = 0 then false else if n = 1 then true else u (n-2)
  refine ⟨f,?_,fun g => uniform d a rfl rfl⟩
  intro u v h
  exact funext fun n => by simpa [f] using congrFun h (n+2)

end PrefixShape
#print axioms PrefixShape.computable_path
#print axioms PrefixShape.equal_spectra
#print axioms PrefixShape.cylinders

/-! # One explicit proper class with a positive certificate

The class consists of all binary sequences except those starting with
two zeros. Its index is interpreted with Mathlib's Nat.Partrec.Code.
-/
namespace PrefixShape

def first := Nat.Partrec.Code.comp (.rfind' .right) .succ
def stop := Nat.Partrec.Code.rfind' .succ
def exampleProgram := Nat.Partrec.Code.prec first stop

theorem index_value : Encodable.encode exampleProgram = 9369769 := by
  rw [Nat.Partrec.Code.encodeCode_eq]
  simp only [exampleProgram,first,stop,Nat.Partrec.Code.encodeCode]
  rfl

theorem decode_example : Nat.Partrec.Code.ofNatCode 9369769 = exampleProgram := by
  rw [←index_value,←Nat.Partrec.Code.ofNatCode_eq,Denumerable.ofNat_encode]

theorem certified_example : PathCheck.certified exampleProgram 4 = true := by
  change (true && PathCheck.denied first 4 0 &&
    (PathCheck.denied first 4 1 || true)) = true
  have ev : Nat.Partrec.Code.evaln 4 .succ 0 = some 1 := by rw [Nat.Partrec.Code.evaln];rfl
  have a : PathCheck.blocked first 4 0 = true := by
    change (true && PathCheck.stuck (.rfind' .right)
      ((Nat.Partrec.Code.evaln 4 .succ 0).getD 0)) = true
    rw [ev]
    rfl
  simp [PathCheck.denied,a]

theorem allowed_example : Path exampleProgram witness :=
  PathCheck.certified_ok certified_example

theorem excluded : ¬Free exampleProgram 2 := by
  have a : 0 ∈ (Nat.Partrec.Code.rfind' .right).eval 2 := by
    have h : Nat.Partrec.Code.evaln 3 (.rfind' .right) 2 = some 0 := by
      rw [Nat.Partrec.Code.evaln]
      simp [Nat.Partrec.Code.evaln, Nat.unpaired,show Nat.unpair 2 = (1,0) from Nat.unpair_pair 1 0]
      rfl
    exact Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr h)
  intro z
  have v : (first.eval 1).Dom := by
    change ((Part.some (2:ℕ)).bind (Nat.Partrec.Code.rfind' .right).eval).Dom
    exact ⟨trivial,Part.dom_iff_mem.mpr ⟨0,a⟩⟩
  exact z ((Nat.Partrec.Code.eval_prec_zero first stop 1).symm ▸ v)

theorem example_exact (g : Stream) :
    Path exampleProgram g ↔ g 0 = true ∨ g 1 = true := by
  have d := prec_down first stop
  have z : Free exampleProgram 0 := allowed_example 0
  have p : Free exampleProgram 10 := (necessary d allowed_example).2
  have s (n : ℕ) : Free stop n := PathCheck.flag_stop stop n rfl
  have f (a b : ℕ) : Free exampleProgram (Nat.pair a (b+1)) := by
    intro h
    obtain ⟨_,_,w⟩ := (step_dom first stop a b).mp h
    exact s _ w
  have x : Free exampleProgram 3 := f 1 0
  have y : Free exampleProgram 6 :=
    PathCheck.starts 2 (PathCheck.compose_fails (v := 3)
      (show 3 ∈ Nat.Partrec.Code.succ.eval 2 from Part.mem_some_iff.mpr rfl)
      (PathCheck.second_stuck 3 (by rw [show Nat.unpair 3 = (1,1) from Nat.unpair_pair 1 1]; decide)))
  have e : Free exampleProgram 11 := f 2 2
  have l : Free exampleProgram 102 := f 2 9
  rw [form (c := exampleProgram) d z p]
  simp only [x,y,e,l,excluded,true_and,ite_self]
  cases g 0 <;> cases g 1 <;> simp

end PrefixShape
#print axioms PrefixShape.index_value
#print axioms PrefixShape.certified_example
#print axioms PrefixShape.example_exact

/-! # A spectrum-preserving compiler with certificates for proper classes -/
open NeuralCode PositiveInfo PrefixShape PathCheck
namespace ExactCompiler

def check (j t : ℕ) := certified (Nat.Partrec.Code.ofNatCode j) t

def tryEmit (j t : ℕ) : Option Instance :=
  if check j t then some NC.yesCode else preview j t

def compile (j t : ℕ) : Instance :=
  if check j t then NC.yesCode else compact j t

theorem check_pr : Primrec₂ check := certified_pr.comp (decode_pr.comp .fst) .snd

theorem tryEmit_comp : Computable₂ tryEmit :=
  TraceComp.iteB check_pr.to_comp (.const _) preview_comp

theorem compile_comp : Computable₂ compile :=
  TraceComp.iteB check_pr.to_comp (.const _) compact_comp

theorem small_ok {j t : ℕ} (h : check j t = true) : Spectrum j NC.yesCode := by
  have w : Branch (allowedAt j) PrefixShape.witness := certified_ok h
  apply short_code (b := true) (iff_of_true rfl ⟨_,w⟩)
  intro Y
  have k : Computable (fun n => (PrefixShape.witness n).toNat) :=
    TraceComp.boolean Bool.toNat witness_pr.to_comp
  exact iff_of_true rfl ⟨_,w,k.partrec.turingReducible⟩

theorem compile_ok (j t : ℕ) : Spectrum j (compile j t) := by
  unfold compile
  split
  next h => exact small_ok h
  exact compact_ok _ _

theorem exact_preview (j t : ℕ) :
    (tryEmit j t).getD (generate j) = compile j t := by
  unfold tryEmit compile
  split
  · rfl
  exact preview_eq _ _

theorem returned {j t : ℕ} {p : Instance} (h : tryEmit j t = some p) :
    p = compile j t ∧ Spectrum j p := by
  have v := exact_preview j t
  rw [h] at v
  exact ⟨v,(show p = compile j t from v).symm ▸ compile_ok j t⟩

theorem fallback {j t : ℕ} (h : tryEmit j t = none) :
    compile j t = generate j ∧ ExactBoard.Correct j (compile j t) := by
  have v := exact_preview j t
  rw [h] at v
  have e : compile j t = generate j := v.symm
  exact ⟨e,e.symm ▸ correct j⟩

theorem proper_example : tryEmit 9369769 4 = some NC.yesCode := by
  unfold tryEmit check
  rw [decode_example,if_pos certified_example]

theorem index_verified (t : ℕ) :
    Computable (fun j => compile j t) ∧ ∀ j, Spectrum j (compile j t) :=
  ⟨compile_comp.comp .id (.const t),fun j => compile_ok j t⟩

end ExactCompiler
#print axioms ExactCompiler.compile_comp
#print axioms ExactCompiler.compile_ok
#print axioms ExactCompiler.returned
#print axioms ExactCompiler.fallback
#print axioms ExactCompiler.proper_example
#print axioms ExactCompiler.index_verified

/-! # Specification of the lightweight preview under all oracles -/
namespace ExactCompiler

theorem lightweight (j t : ℕ) : PathCheck.attempt j t = tryEmit j t := rfl

theorem preview_verified :
    Computable₂ PathCheck.attempt ∧ ∀ j t,
      (∀ p, PathCheck.attempt j t = some p → p = compile j t ∧ Spectrum j p) ∧
      (PathCheck.attempt j t = none →
        compile j t = generate j ∧ ExactBoard.Correct j (compile j t)) :=
  ⟨tryEmit_comp,fun _ _ => ⟨fun _ => returned,fallback⟩⟩

end ExactCompiler
#print axioms ExactCompiler.preview_verified

