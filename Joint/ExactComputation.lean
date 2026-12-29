import PrefixExclusion

/-! # Local completeness of the concrete bounded evaluator -/
open Nat.Partrec
namespace PrefixMachine

@[simp] theorem read_both (a b : ℕ) :
    Code.ofNatCode (binary 4 a b) = Code.pair (Code.ofNatCode a) (Code.ofNatCode b) := by
  simpa only [code_both,write_decode] using read_encode ((Code.ofNatCode a).pair (Code.ofNatCode b))
@[simp] theorem read_compose (a b : ℕ) :
    Code.ofNatCode (binary 6 a b) = Code.comp (Code.ofNatCode a) (Code.ofNatCode b) := by
  simpa only [code_compose,write_decode] using read_encode ((Code.ofNatCode a).comp (Code.ofNatCode b))
@[simp] theorem read_recurse (a b : ℕ) :
    Code.ofNatCode (binary 5 a b) = Code.prec (Code.ofNatCode a) (Code.ofNatCode b) := by
  simpa only [code_recurse,write_decode] using read_encode ((Code.ofNatCode a).prec (Code.ofNatCode b))
@[simp] theorem read_search (a : ℕ) :
    Code.ofNatCode (4*a+7) = Code.rfind' (Code.ofNatCode a) := by
  simpa only [code_search,write_decode] using read_encode (Code.ofNatCode a).rfind'

namespace Exact
variable (e : ℕ) (v : ℕ → Bool)

theorem sums (a b c d f : ℕ) : (book e (exactTable v)).sums a b c d f := by
  simp only [View.sums,View.A,View.M,View.P,View.tri,book,exactTable,decide_eq_true_eq]
  refine ⟨fun w => by rw [w.1,Nat.add_zero],?_,fun w => by rw [w.1,Nat.mul_zero],?_,?_,?_⟩
  · rintro rfl rfl rfl
    omega
  · rintro rfl rfl rfl
    rw [Nat.mul_succ]
  · rintro h rfl rfl
    rw [Nat.pair,if_pos h]
  rintro h rfl rfl rfl
  rw [Nat.pair,if_neg h]

theorem nodes (f g p q r a c : ℕ) : (book e (exactTable v)).nodes f g p q r a c := by
  simp only [View.nodes,View.A,View.P,View.tri,book,exactTable,decide_eq_true_eq,binary]
  constructor
  · rintro rfl rfl rfl rfl
    refine ⟨?_,?_,?_⟩ <;> rintro ⟨rfl,_⟩ <;> apply decide_eq_true <;> omega
  rintro rfl rfl rfl h
  omega

theorem basic (k c n a b : ℕ) : (book e (exactTable v)).basic k c n a b := by
  simp only [View.basic,View.E,View.P,View.tri,book,exactTable,decide_eq_true_eq]
  cases k with
  | zero => exact fun h => (Nat.not_lt_zero n h).elim
  | succ k =>
    intro hn
    have l : n ≤ k := Nat.le_of_lt_succ hn
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨rfl,_⟩
      rw [show Code.ofNatCode 0 = .zero from read_encode .zero]
      simp [Code.evaln,l]
    · rintro ⟨rfl,_⟩ rfl
      rw [show Code.ofNatCode 1 = .succ from read_encode .succ]
      simp [Code.evaln,l]
    · rintro ⟨rfl,_⟩ rfl
      rw [show Code.ofNatCode 2 = .left from read_encode .left]
      simp [Code.evaln,l]
    rintro ⟨rfl,_⟩ rfl
    rw [show Code.ofNatCode 3 = .right from read_encode .right]
    simp [Code.evaln,l]

theorem combine (k c n f g a b y : ℕ) : (book e (exactTable v)).combine k c n f g a b y := by
  simp only [View.combine,View.E,View.P,View.tri,book,exactTable,decide_eq_true_eq]
  cases k with
  | zero => exact fun h => (Nat.not_lt_zero n h).elim
  | succ k =>
    intro hn
    have l : n ≤ k := Nat.le_of_lt_succ hn
    constructor
    · rintro rfl s t rfl
      simp [Code.evaln,l,s,t,Seq.seq]
    rintro rfl s t
    simp [Code.evaln,l,s,t]

theorem iterate (k c n f g a b y l m i p q r : ℕ) :
    (book e (exactTable v)).iterate k c n f g a b y l m i p q r := by
  simp only [View.iterate,View.E,View.P,View.tri,book,exactTable,decide_eq_true_eq]
  rintro hn rfl rfl
  constructor
  · rintro ⟨rfl,_⟩ h
    cases k with
    | zero => omega
    | succ k =>
      have b : Nat.pair a 0 ≤ k := Nat.le_of_lt_succ hn
      simp [Code.evaln,b,h]
  rintro rfl rfl rfl u rfl rfl t
  have b : Nat.pair a (m+1) ≤ l := Nat.le_of_lt_succ hn
  rw [read_recurse] at u
  simp [Code.evaln,b,u,t]

theorem seek (k c n f a m x y l j p : ℕ) :
    (book e (exactTable v)).seek k c n f a m x y l j p := by
  simp only [View.seek,View.E,View.P,View.tri,book,exactTable,decide_eq_true_eq]
  rintro hn rfl rfl u
  constructor
  · rintro ⟨rfl,_⟩
    cases k with
    | zero => omega
    | succ k =>
      have b : Nat.pair a m ≤ k := Nat.le_of_lt_succ hn
      simp [Code.evaln,b,u]
  rintro nz rfl rfl rfl t
  have b : Nat.pair a m ≤ l := Nat.le_of_lt_succ hn
  have h : x ≠ 0 := fun w => nz ⟨w,by decide⟩
  rw [read_search] at t
  simp [Code.evaln,b,u,h,t]

theorem prefixTest (j n x a b t p y : ℕ) :
    (book e (exactTable v)).prefixTest j n x a b t p y := by
  simp only [View.prefixTest,View.B,View.L,View.P,View.tri,book,exactTable,decide_eq_true_eq]
  constructor
  · rintro ⟨rfl,_⟩
    rfl
  rintro rfl rfl rfl rfl rfl w
  rw [cons]
  cases u : v j
  · rw [(w.2 (by simp [u])).1]
    rfl
  · rw [(w.1 u).1]
    rfl

theorem exclude (z : Avoids e.unpair.1 v) (r i p j n x k y : ℕ) :
    (book e (exactTable v)).exclude r i p j n x k y := by
  simp only [View.exclude,View.E,View.L,View.P,View.tri,book,exactTable,decide_eq_true_eq]
  rintro rfl rfl ⟨rfl,_⟩ rfl h
  rw [Nat.unpair_pair] at z
  exact z n (Part.dom_iff_mem.mpr ⟨y,Code.evaln_sound (k := k) h⟩)

theorem sound (z : Avoids e.unpair.1 v) : (book e (exactTable v)).Sound := by
  intro a b c d f g h i j k l m n p
  exact ⟨sums e v _ _ _ _ _,nodes e v _ _ _ _ _ _ _,basic e v _ _ _ _ _,
    combine e v _ _ _ _ _ _ _ _,iterate e v _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    seek e v _ _ _ _ _ _ _ _ _ _ _,prefixTest e v _ _ _ _ _ _ _ _,exclude e v z _ _ _ _ _ _ _ _⟩

end Exact

theorem consistency (e : ℕ) (g : ℕ → Bool) :
    (∃ T, (book e T).Sound ∧ read T = g) ↔ Avoids e.unpair.1 g := by
  constructor
  · rintro ⟨T,z,rfl⟩
    exact Forced.avoids z
  exact fun z => ⟨exactTable g,Exact.sound e g z,rfl⟩
end PrefixMachine
#print axioms PrefixMachine.Exact.iterate
#print axioms PrefixMachine.Exact.seek
#print axioms PrefixMachine.consistency
