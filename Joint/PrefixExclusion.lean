import ForcedComputation

/-! # Path bits and the exclusion of all forbidden prefixes -/
open Nat.Partrec
namespace PrefixMachine

def word (g : ℕ → Bool) (j : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => g j :: word g (j+1) n

def value (g : ℕ → Bool) (j n : ℕ) := Encodable.encode (word g j n)

@[simp] theorem empty (g : ℕ → Bool) (j : ℕ) : value g j 0 = 0 := rfl
theorem cons (g : ℕ → Bool) (j n : ℕ) :
    value g j (n+1) = Nat.pair (g j).toNat (value g (j+1) n) + 1 := by
  simp only [value,word,Encodable.encode_list_cons]
  cases g j <;> rfl

def Avoids (i : ℕ) (g : ℕ → Bool) := ∀ n, ¬((Code.ofNatCode i).eval (value g 0 n)).Dom

def read (T : Table) (j : ℕ) := T .bit j j j j

namespace Forced
variable {e : ℕ} {T : Table} (h : (book e T).Sound)
include h

theorem prefixTest (j n x a b t p y : ℕ) : (book e T).prefixTest j n x a b t p y :=
  (h j n x a b t p y 0 0 0 0 0 0).2.2.2.2.2.2.1

theorem encode (j n : ℕ) : (book e T).L j n (value (read T) j n) := by
  induction n generalizing j with
  | zero => exact (prefixTest h j 0 0 0 0 0 0 0).1 (by simp [book])
  | succ n ih =>
    rw [cons]
    refine (prefixTest h j n _ (j+1) (n+1) (read T j).toNat _ _).2
      (by simp [book]) (by simp [book]) (ih _) (pair h _ _) (by simp [book]) ?_
    change (read T j → _) ∧ (¬read T j → _)
    cases read T j <;> simp [book]

theorem avoids : Avoids e.unpair.1 (read T) := by
  intro n bad
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp bad
  obtain ⟨k,hk⟩ := Code.evaln_complete.mp hy
  have w := run h hk
  rw [write_decode] at w
  exact (h e e.unpair.1 e.unpair.2 0 n _ k y 0 0 0 0 0 0).2.2.2.2.2.2.2
    (by simp [book]) (by simpa only [Nat.pair_unpair] using pair h e.unpair.1 e.unpair.2)
    (by simp [book]) (encode h 0 n) w
end Forced

/-- The concrete table uses only finite evaluation and finite prefixes of the given path. -/
def exactTable (g : ℕ → Bool) : Table
  | .add,a,b,c,_ => decide (a + b = c)
  | .mul,a,b,c,_ => decide (a * b = c)
  | .pair,a,b,c,_ => decide (Nat.pair a b = c)
  | .both,a,b,c,_ => decide (binary 4 a b = c)
  | .compose,a,b,c,_ => decide (binary 6 a b = c)
  | .recurse,a,b,c,_ => decide (binary 5 a b = c)
  | .search,a,_,c,_ => decide (4*a + 7 = c)
  | .step,k,c,n,y => decide (Code.evaln k (Code.ofNatCode c) n = some y)
  | .bit,j,_,_,_ => g j
  | .segment,j,n,x,_ => decide (value g j n = x)

@[simp] theorem read_exact (g : ℕ → Bool) : read (exactTable g) = g := rfl

end PrefixMachine
#print axioms PrefixMachine.Forced.avoids
