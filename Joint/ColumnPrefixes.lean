import ColumnReader
import PrefixGeometry

/-! # Parsing a witness uniformly over all prefixes -/
open CodeBuilder PrefixShape Nat.Partrec Encodable
namespace ColumnPath
abbrev Stream := ℕ → Bool

def Starts (f : Stream) (k : ℕ) :=
  (∀ i < k, f (i+i) = true) ∧ f (k+k) = false

def after (f : Stream) (k : ℕ) (i : ℕ) := f (k+k+i)
def data (f : Stream) (k : ℕ) (i : ℕ) := after f k (i+i+1)

theorem after_zero (f : Stream) : after f 0 = f := by funext i; simp [after]

theorem after_step (f : Stream) (k : ℕ) :
    after f (k+1) = after (PrefixShape.tail (PrefixShape.tail f)) k := by
  funext i
  unfold after PrefixShape.tail
  congr 1
  omega

theorem step {f : Stream} {k : ℕ} (h : Starts f (k+1)) :
    f 0 = true ∧ Starts (PrefixShape.tail (PrefixShape.tail f)) k := by
  refine ⟨h.1 0 (by omega),fun i b => ?_,?_⟩
  · simpa only [PrefixShape.tail,show i+i+1+1 = i+1+(i+1) by omega] using h.1 (i+1) (by omega)
  simpa only [PrefixShape.tail,show k+k+1+1 = k+1+(k+1) by omega] using h.2

theorem short {f : Stream} {k n : ℕ} (h : Starts f k) (b : n ≤ k+k) (a : ℕ) :
    ∃ i, cut (PrefixShape.word f n) a = Nat.pair i 0 := by
  induction k generalizing f n a with
  | zero =>
    have t : n = 0 := by omega
    rw [t,show PrefixShape.word f 0 = [] by rfl,cut]
    exact ⟨a,rfl⟩
  | succ k ih =>
    obtain ⟨t,z⟩ := step h
    match n with
    | 0 => exact ⟨a,by rw [show PrefixShape.word f 0 = [] by rfl,cut]⟩
    | 1 =>
      rw [PrefixShape.cons,t,show PrefixShape.word (PrefixShape.tail f) 0 = [] by rfl,cut,List.tail_nil,cut]
      exact ⟨a+1,rfl⟩
    | n+2 =>
      rw [PrefixShape.cons,PrefixShape.cons,t,cut,List.tail_cons]
      exact ih z (by omega) _

theorem long {f : Stream} {k : ℕ} (h : Starts f k) (a r : ℕ) :
    cut (PrefixShape.word f (k+k+(r+1))) a = Nat.pair (a+k) (Encodable.encode (PrefixShape.word (after f k) (r+1))) := by
  induction k generalizing f a with
  | zero =>
    have z : f 0 = false := h.2
    simp only [after_zero,Nat.add_zero,Nat.zero_add,PrefixShape.cons,z]
    rw [cut]
  | succ k ih =>
    obtain ⟨t,z⟩ := step h
    rw [show k+1+(k+1)+(r+1) = k+k+(r+1)+2 by omega,PrefixShape.cons,PrefixShape.cons,t,cut,
      List.tail_cons,ih z,after_step,show a+1+k = a+(k+1) by omega]

end ColumnPath
#print axioms ColumnPath.short
#print axioms ColumnPath.long

/-! # The selected column receives every prefix length, starting at zero -/
open CodeBuilder Nat.Partrec
namespace ColumnPath

def decodeBits (f : Stream) (i : ℕ) := f (i+i+1)

theorem projected (f : Stream) (n : ℕ) :
    stride (PrefixShape.word f n).tail =
      PrefixShape.word (decodeBits f) (n/2) := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero => rw [show (PrefixShape.word f 0).tail = [] by rfl,stride]; rfl
  | one => rw [show (PrefixShape.word f 1).tail = [] by rfl,stride]; rfl
  | more n ih _ =>
    have q : PrefixShape.tail (decodeBits f) =
        decodeBits (PrefixShape.tail (PrefixShape.tail f)) := by
      funext i
      simp only [PrefixShape.tail,decodeBits]
      congr 1
      omega
    rw [show (n+2)/2 = n/2+1 by omega,PrefixShape.cons,PrefixShape.cons,List.tail_cons,stride,
      ih,PrefixShape.cons,q]
    rfl

def Column (c : Code) (k : ℕ) (g : Stream) :=
  ∀ n, ¬(c.eval (Nat.pair k (Encodable.encode (PrefixShape.word g n)))).Dom

theorem probe_short {f : Stream} {k n : ℕ} (h : Starts f k) (b : n ≤ k+k) (c : Code) :
    (answer c).eval (Encodable.encode (PrefixShape.word f n)) = Part.none := by
  obtain ⟨i,a⟩ := short h b 0
  exact (run_answer c _ i [] ((scan_ok _).trans a)).trans (if_pos rfl)

theorem probe_long {f : Stream} {k : ℕ} (h : Starts f k) (c : Code) (r : ℕ) :
    (answer c).eval (Encodable.encode (PrefixShape.word f (k+k+(r+1)))) =
      c.eval (Nat.pair k (Encodable.encode (PrefixShape.word (data f k) ((r+1)/2)))) := by
  have z := long h 0 r
  rw [Nat.zero_add] at z
  have q : PrefixShape.word (after f k) (r+1) ≠ [] := by rw [PrefixShape.cons]; simp
  rw [run_answer c _ _ _ ((scan_ok _).trans z),if_neg q,projected]
  rfl

theorem path_iff {f : Stream} {k : ℕ} (h : Starts f k) (c : Code) :
    PrefixShape.Path (answer c) f ↔ Column c k (data f k) := by
  constructor
  · intro v n
    have t := v (k+k+(n+n+1))
    rw [PrefixShape.Free,probe_long h,show (n+n+1)/2 = n by omega] at t
    exact t
  intro v n
  by_cases b : n ≤ k+k
  · rw [PrefixShape.Free,probe_short h b]
    exact id
  obtain ⟨r,rfl⟩ : ∃ r, n = k+k+(r+1) := ⟨n-(k+k)-1,by omega⟩
  rw [PrefixShape.Free,probe_long h]
  exact v _

end ColumnPath
#print axioms ColumnPath.projected
#print axioms ColumnPath.path_iff

