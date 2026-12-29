import ColumnPrefixes
import EvenCompiler

/-! # Coding and decoding paths without increasing the oracle -/
open CodeBuilder Nat.Partrec Filter PrefixMachine.EvenTail
open NeuralCode RealizationDegrees PositiveInfo
namespace ColumnPath

def join (k : ℕ) (g : Stream) (n : ℕ) : Bool :=
  if n < k+k then true else if n%2 = 0 then false else g (n/2-k)

theorem start (k : ℕ) (g : Stream) : Starts (join k g) k := by
  refine ⟨fun i b => if_pos (by omega),?_⟩
  rw [join,if_neg (by omega),if_pos (by omega)]

theorem valid (k : ℕ) (g : Stream) : Quiet (join k g) := by
  filter_upwards [eventually_ge_atTop k] with i hi
  rw [join,if_neg (by omega),if_pos (by omega)]

theorem project (k : ℕ) (g : Stream) : data (join k g) k = g := by
  funext i
  rw [data,after,join,if_neg (by omega),if_neg (by omega)]
  congr 1
  omega

theorem found {f : Stream} (h : Quiet f) : ∃ k, Starts f k := by
  have p : ∃ i, f (i+i) = false := h.exists
  refine ⟨Nat.find p,fun i b => ?_,Nat.find_spec p⟩
  exact Bool.eq_true_of_not_eq_false (Nat.find_min p b)

variable {A : ℕ → Prop}

theorem join_visible (k : ℕ) {g : Stream} (h : Palette A g) : Palette A (join k g) :=
  Palette.select (Primrec.nat_lt.comp .id (.const (k+k))) (Palette.const _ true)
    (Palette.select (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0))
      (Palette.const _ false) (h.pre (Primrec.nat_sub.comp
        (Primrec.nat_div.comp .id (.const 2)) (.const k))))

theorem data_visible (k : ℕ) {f : Stream} (h : Palette A f) : Palette A (data f k) :=
  h.pre (Primrec.nat_add.comp (.const (k+k))
    (Primrec.succ.comp (Primrec.nat_add.comp .id .id)))

def program (j : ℕ) := (answer (Code.ofNatCode j)).encodeCode

theorem decode (j : ℕ) {f : Stream} (h : EvenCompiler.Member (program j) f) :
    ∃ k, Starts f k ∧ Column (Code.ofNatCode j) k (data f k) := by
  obtain ⟨k,t⟩ := found h.2
  refine ⟨k,t,(path_iff t _).mp ?_⟩
  have v := (PrefixShape.path_iff _ _).mp h.1
  rw [program,PrefixMachine.read_encode] at v
  exact v

theorem encode (j k : ℕ) {g : Stream} (h : Column (Code.ofNatCode j) k g) :
    EvenCompiler.Member (program j) (join k g) := by
  refine ⟨(PrefixShape.path_iff _ _).mpr ?_,valid _ _⟩
  rw [program,PrefixMachine.read_encode,path_iff (start k g),project]
  exact h

end ColumnPath
#print axioms ColumnPath.join_visible
#print axioms ColumnPath.data_visible
#print axioms ColumnPath.decode
#print axioms ColumnPath.encode

/-! # Compiling an arbitrary uniformly effective countable union of closed classes -/
open Nat.Partrec NeuralCode RealizationDegrees PositiveInfo OracleLevel
namespace UnionCompiler
open ColumnPath

def generate (j : ℕ) : Instance := EvenCompiler.generate (program j)

def Member (j : ℕ) (g : ℕ → Bool) := ∃ k, Column (Code.ofNatCode j) k g
def Computes (Y : ℕ → ℕ) (j : ℕ) :=
  ∃ g, Member j g ∧ TuringReducible (fun n => (g n).toNat) Y

theorem bounded (j : ℕ) {L : List ℕ} (h : L ∈ (generate j).2) : ∀ n ∈ L, n < (generate j).1 :=
  EvenCompiler.bounded _ h

theorem ordinary_iff (j : ℕ) :
    (∃ f, EvenCompiler.Member (program j) f) ↔ ∃ g, Member j g := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨k,_,v⟩ := ColumnPath.decode j h
    exact ⟨_,k,v⟩
  rintro ⟨g,k,a⟩
  exact ⟨_,ColumnPath.encode j k a⟩

theorem relative_iff (Y : ℕ → ℕ) (j : ℕ) :
    EvenCompiler.Computes Y (program j) ↔ Computes Y j := by
  constructor
  · rintro ⟨f,h,t⟩
    obtain ⟨k,_,v⟩ := ColumnPath.decode j h
    exact ⟨_,⟨k,v⟩,(bool_palette Y _).mp (data_visible k ((bool_palette Y f).mpr t))⟩
  rintro ⟨g,⟨k,a⟩,t⟩
  exact ⟨_,ColumnPath.encode j k a,(bool_palette Y _).mp
    (join_visible k ((bool_palette Y g).mpr t))⟩

theorem realization_spectrum (j : ℕ) :
    (∀ d, Ordinary d (generate j) ↔ 3 ≤ d ∧ ∃ g, Member j g) ∧
    (∀ d, NeuralCode.Effective d (generate j) ↔ 3 ≤ d ∧ Computes (fun _ => 0) j) ∧
    ∀ Y d, WithOracle Y d (generate j) ↔ 3 ≤ d ∧ Computes Y j := by
  obtain ⟨a,b,c⟩ := EvenCompiler.realization_spectrum (program j)
  exact ⟨fun d => (a d).trans (and_congr_right fun _ => ordinary_iff j),
    fun d => (b d).trans (and_congr_right fun _ => relative_iff _ j),
    fun Y d => (c Y d).trans (and_congr_right fun _ => relative_iff Y j)⟩

theorem ordinary (j d : ℕ) :
    Ordinary d (generate j) ↔ 3 ≤ d ∧ ∃ (k : ℕ) (g : ℕ → Bool),
      ∀ n : ℕ, ¬((Code.ofNatCode j).eval (Nat.pair k
        (Encodable.encode (List.ofFn (fun i : Fin n => g i.val))))).Dom := by
  rw [(realization_spectrum j).1]
  exact and_congr_right fun _ => exists_comm

theorem forced_geometry (j : ℕ) (a : ∃ g, Member j g) : Geometry (generate j) :=
  EvenCompiler.forced_geometry _ ((ordinary_iff j).mpr a)

end UnionCompiler
#print axioms UnionCompiler.generate
#print axioms UnionCompiler.relative_iff
#print axioms UnionCompiler.realization_spectrum
#print axioms UnionCompiler.ordinary
#print axioms UnionCompiler.forced_geometry

/-! # The translation of program numbers is primitive recursive -/
open Nat.Partrec CodeBuilder
namespace ColumnPath

def reader := Code.prec Code.id loop |>.comp
  (((Builds.left.seq scanner).both (alternate.seq (Builds.right.seq scanner))).both
    ((Builds.right.seq scanner).fork (Builds.succ.seq Builds.zero) Builds.zero)).prog

theorem program_eq (j : ℕ) : program j =
    Encodable.encode ((Denumerable.ofNat Code j).comp reader) := rfl

theorem program_pr : Primrec program :=
  (Primrec.encode.comp (Code.primrec₂_comp.comp (Primrec.ofNat Code)
    (Primrec.const reader))).of_eq fun j => (program_eq j).symm

theorem formula (j : ℕ) : program j = 4 * Nat.pair j reader.encodeCode + 6 := by
  rw [program_eq,Code.encodeCode_eq,Code.encodeCode.eq_6]
  have p : (Denumerable.ofNat Code j).encodeCode = j := PrefixMachine.write_decode j
  rw [p]
  exact (show ∀ n : ℕ, 2 * (2 * n + 1) + 4 = 4*n+6 by intro n; omega) _

theorem program_mono : StrictMono program := by
  intro i j h
  rw [formula,formula]
  have t := Nat.pair_lt_pair_left reader.encodeCode h
  omega

theorem program_injective : Function.Injective program := program_mono.injective

end ColumnPath
#print axioms ColumnPath.program_pr
#print axioms ColumnPath.program_mono

