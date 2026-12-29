import ForcedArithmetic

/-! # Every convergent bounded computation is forced -/
open Nat.Partrec
namespace PrefixMachine

@[simp] theorem read_encode (c : Code) : Code.ofNatCode c.encodeCode = c :=
  Denumerable.ofNat_encode c

@[simp] theorem write_decode (n : ℕ) : (Code.ofNatCode n).encodeCode = n :=
  Denumerable.encode_ofNat (α := Code) n

@[simp] theorem code_both (f g : Code) :
    (f.pair g).encodeCode = binary 4 f.encodeCode g.encodeCode := by
  rw [Code.encodeCode,binary]
  omega
@[simp] theorem code_compose (f g : Code) :
    (f.comp g).encodeCode = binary 6 f.encodeCode g.encodeCode := by
  rw [Code.encodeCode,binary]
  omega
@[simp] theorem code_recurse (f g : Code) :
    (f.prec g).encodeCode = binary 5 f.encodeCode g.encodeCode := by
  rw [Code.encodeCode,binary]
  omega
@[simp] theorem code_search (f : Code) :
    f.rfind'.encodeCode = 4*f.encodeCode+7 := by
  rw [Code.encodeCode]
  omega

namespace Forced
variable {e : ℕ} {T : Table} (h : (book e T).Sound)
include h

theorem basic (k c n a b : ℕ) : (book e T).basic k c n a b :=
  (h k c n a b 0 0 0 0 0 0 0 0 0).2.2.1
theorem combine (k c n f g a b y : ℕ) : (book e T).combine k c n f g a b y :=
  (h k c n f g a b y 0 0 0 0 0 0).2.2.2.1
theorem iterate (k c n f g a b y l m i p q r : ℕ) : (book e T).iterate k c n f g a b y l m i p q r :=
  (h k c n f g a b y l m i p q r).2.2.2.2.1
theorem seek (k c n f a m x y l j p : ℕ) : (book e T).seek k c n f a m x y l j p :=
  (h k c n f a m x y l j p 0 0 0).2.2.2.2.2.1

theorem run {k : ℕ} {c : Code} {n x : ℕ} (v : x ∈ Code.evaln k c n) :
    (book e T).E k c.encodeCode n x := by
  induction k generalizing c n x with
  | zero => simp [Code.evaln] at v
  | succ k prev =>
    have z : (book e T).lt n (k+1) := decide_eq_true (Code.evaln_bound v)
    induction c generalizing x n <;> simp [Code.evaln,Option.bind_eq_some_iff,Seq.seq] at v <;>
      obtain ⟨_,v⟩ := v
    case zero =>
      subst x
      exact (basic h (k+1) 0 n 0 0 z).1 (by simp [book])
    case succ =>
      subst x
      exact (basic h (k+1) 1 n (n+1) 0 z).2.1 (by simp [book]) (by simp [book])
    case left =>
      subst x
      exact (basic h (k+1) 2 n n.unpair.1 n.unpair.2 z).2.2.1 (by simp [book])
        (by simpa only [Nat.pair_unpair] using pair h n.unpair.1 n.unpair.2)
    case right =>
      subst x
      exact (basic h (k+1) 3 n n.unpair.1 n.unpair.2 z).2.2.2 (by simp [book])
        (by simpa only [Nat.pair_unpair] using pair h n.unpair.1 n.unpair.2)
    case pair f g hf hg _ =>
      obtain ⟨a,fa,b,gb,rfl⟩ := v
      rw [code_both]
      exact (combine h (k+1) _ n _ _ a b _ z).1 (both h _ _) (hf fa z) (hg gb z) (pair h _ _)
    case comp f g hf hg _ =>
      obtain ⟨a,ga,fy⟩ := v
      rw [code_compose]
      exact (combine h (k+1) _ n _ _ a 0 x z).2 (compose h _ _) (hg ga z)
        (hf fy (decide_eq_true (Code.evaln_bound fy)))
    case prec f g hf hg _ =>
      obtain ⟨a,b,eq⟩ : ∃ a b, Nat.pair a b = n := ⟨_,_,Nat.pair_unpair n⟩
      subst n
      rw [code_recurse]
      cases b with
      | zero =>
        simp at v
        exact (iterate h (k+1) _ _ _ _ a 0 x 0 0 0 0 0 0 z (recurse h _ _) (pair h _ _)).1
          (by simp [book]) (hf v (decide_eq_true (Code.evaln_bound v)))
      | succ m =>
        simp [Option.bind_eq_some_iff] at v
        obtain ⟨i,vi,vg⟩ := v
        apply (iterate h (k+1) _ _ _ _ a (m+1) x k m i (Nat.pair a m)
          (Nat.pair m i) (Nat.pair a (Nat.pair m i)) z (recurse h _ _) (pair h _ _)).2
          (by simp [book]) (by simp [book]) (pair h _ _) _ (pair h _ _) (pair h _ _)
          (hg vg (decide_eq_true (Code.evaln_bound vg)))
        simpa only [code_recurse] using prev vi
    case rfind' f hf _ =>
      obtain ⟨i,vi,r⟩ := v
      rw [code_search]
      have p := seek h (k+1) _ n f.encodeCode n.unpair.1 n.unpair.2 i x k
        (n.unpair.2+1) (Nat.pair n.unpair.1 (n.unpair.2+1)) z (search h _)
        (by simpa only [Nat.pair_unpair] using pair h n.unpair.1 n.unpair.2) (hf vi z)
      by_cases u : i = 0
      · simp [u] at r
        subst x
        exact p.1 (by simp [book,u])
      simp [u] at r
      exact p.2 (by simp [book,u]) (by simp [book]) (by simp [book]) (pair h _ _)
        (by simpa only [code_search] using prev r)

end Forced
end PrefixMachine
#print axioms PrefixMachine.Forced.run
