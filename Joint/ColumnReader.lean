import CodeBuilder

/-! # Reading a binary list directly from its standard natural-number code -/
open Nat.Partrec Encodable
namespace CodeBuilder

abbrev Word := List Bool
def hd (n : ℕ) := n.pred.unpair.1
def tl (n : ℕ) := n.pred.unpair.2
def push (n m : ℕ) := (Nat.pair n m).succ

theorem cons (b : Bool) (l : Word) : encode (b :: l) = push (encode b) (encode l) := rfl

@[simp] theorem head (b : Bool) (l : Word) : hd (encode (b :: l)) = encode b := by
  simp only [hd,cons,push,Nat.pred_succ,Nat.unpair_pair]

@[simp] theorem tail (b : Bool) (l : Word) : tl (encode (b :: l)) = encode l := by
  simp only [tl,cons,push,Nat.pred_succ,Nat.unpair_pair]

@[simp] theorem empty : encode ([] : Word) = 0 := rfl
@[simp] theorem tl_zero : tl 0 = 0 := rfl
@[simp] theorem hd_zero : hd 0 = 0 := rfl
@[simp] theorem full (b : Bool) (l : Word) : encode (b :: l) ≠ 0 := Nat.succ_ne_zero _

theorem fuel (l : Word) : l.length ≤ encode l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons b l ih =>
    exact Nat.succ_le_succ (ih.trans (Nat.right_le_pair ..))

namespace Builds
variable {f g : ℕ → ℕ}
def hdB (a : Builds f) : Builds (fun n => hd (f n)) := left.seq (pred.seq a)
def tlB (a : Builds f) : Builds (fun n => tl (f n)) := right.seq (pred.seq a)
def pushB (a : Builds f) (b : Builds g) : Builds (fun n => push (f n) (g n)) :=
  succ.seq (a.both b)
end Builds

def transfer (d : ℕ → ℕ) (z : ℕ) :=
  if z.unpair.1 = 0 then z else
    Nat.pair (d z.unpair.1) (push (hd z.unpair.1) z.unpair.2)

def collect (d : ℕ → ℕ) (n : ℕ) :=
  ((transfer d)^[n] (Nat.pair n 0)).unpair.2

def collector {d : ℕ → ℕ} (c : Builds d) : Builds (collect d) :=
  let t := Builds.left.fork Builds.id
    ((c.seq Builds.left).both (Builds.left.hdB.pushB Builds.right))
  Builds.right.seq (t.iterate (Builds.id.both Builds.zero) Builds.id)

@[simp] theorem transfer_zero (d : ℕ → ℕ) (a : ℕ) :
    transfer d (Nat.pair 0 a) = Nat.pair 0 a := by simp [transfer]

theorem transfer_step (d : ℕ → ℕ) (b : Bool) (l r : Word) :
    transfer d (Nat.pair (encode (b :: l)) (encode r)) =
      Nat.pair (d (encode (b :: l))) (encode (b :: r)) := by
  simp only [transfer,Nat.unpair_pair,full,if_false,head]
  rfl

end CodeBuilder
#print axioms CodeBuilder.collector
#print axioms CodeBuilder.transfer_step

/-! # A verified projection onto alternate letters -/
open Nat.Partrec Encodable
namespace CodeBuilder

theorem collect_ok (d : ℕ → ℕ) (P : Word → Word) (z : P [] = [])
    (h : ∀ a l, ∃ w : Word, d (encode (a :: l)) = encode w ∧
      P (a :: l) = a :: P w ∧ w.length ≤ l.length) (w : Word) :
    collect d (encode w) = encode (P w).reverse := by
  have t (n : ℕ) (l r : Word) (b : l.length ≤ n) :
      (transfer d)^[n] (Nat.pair (encode l) (encode r)) =
        Nat.pair 0 (encode ((P l).reverse ++ r)) := by
    induction n generalizing l r with
    | zero =>
      have q : l = [] := List.length_eq_zero_iff.mp (by omega)
      simp [q,z]
    | succ n ih =>
      cases l with
      | nil => simp only [empty,Function.iterate_fixed (transfer_zero _ _),z,
          List.reverse_nil,List.nil_append]
      | cons a l =>
        obtain ⟨u,g,p,m⟩ := h a l
        rw [Function.iterate_succ_apply,transfer_step,g,ih u _ (m.trans (Nat.le_of_succ_le_succ b)),p]
        simp
  have a := t _ w [] (fuel w)
  simp only [empty,List.append_nil] at a
  rw [collect,a,Nat.unpair_pair]

def stride : Word → Word
  | [] => []
  | b :: l => b :: stride l.tail
termination_by l => l.length
decreasing_by simp only [List.length_tail,List.length_cons]; omega

def everySecond (n : ℕ) := collect tl (collect (fun z => tl (tl z)) (tl n))

def alternate : Builds everySecond :=
  (collector Builds.id.tlB).seq
    ((collector Builds.id.tlB.tlB).seq Builds.id.tlB)

theorem everySecond_ok (l : Word) :
    everySecond (encode l) = encode (stride l.tail) := by
  have h (x : Word) : tl (encode x) = encode x.tail := by
    cases x with
    | nil => rfl
    | cons a l => exact tail a l
  have v (x : Word) : collect tl (encode x) = encode x.reverse :=
    collect_ok tl (fun y => y) rfl (fun a y => ⟨y,tail a y,rfl,le_rfl⟩) x
  have q := collect_ok (fun z => tl (tl z)) stride (by rw [stride])
    (fun a y => ⟨y.tail,by rw [tail,h],by rw [stride],by simp⟩) l.tail
  rw [everySecond,h,q,v,List.reverse_reverse]

end CodeBuilder
#print axioms CodeBuilder.collect_ok
#print axioms CodeBuilder.alternate
#print axioms CodeBuilder.everySecond_ok

/-! # The first false even letter selects a column -/
open Nat.Partrec Encodable
namespace CodeBuilder

def skip (z : ℕ) :=
  if hd z.unpair.2 = 0 then z else Nat.pair z.unpair.1.succ (tl (tl z.unpair.2))

def scan (n : ℕ) := skip^[n] (Nat.pair 0 n)

def scanner : Builds scan :=
  let step := Builds.right.hdB.fork Builds.id
    ((Builds.succ.seq Builds.left).both Builds.right.tlB.tlB)
  step.iterate (Builds.zero.both Builds.id) Builds.id

def answer (c : Code) : Code := guardNZ (Builds.right.seq scanner)
  ((Builds.left.seq scanner).both (alternate.seq (Builds.right.seq scanner))) c

theorem run_answer (c : Code) (w : Word) (k : ℕ) (r : Word)
    (z : scan (encode w) = Nat.pair k (encode r)) :
    (answer c).eval (encode w) =
      if r = [] then Part.none else c.eval (Nat.pair k (encode (stride r.tail))) := by
  rw [answer,eval_guard,z,Nat.unpair_pair,everySecond_ok]
  cases r with
  | nil => exact if_pos rfl
  | cons b l => rw [if_neg (full _ _),if_neg (List.cons_ne_nil _ _)]

def cut : Word → ℕ → ℕ
  | [], k => Nat.pair k 0
  | false :: l, k => Nat.pair k (encode (false :: l))
  | true :: l, k => cut l.tail (k+1)
termination_by l _ => l.length
decreasing_by simp only [List.length_tail,List.length_cons]; omega

theorem scan_ok (w : Word) : scan (encode w) = cut w 0 := by
  have h (n k : ℕ) (l : Word) (b : l.length ≤ n) :
      skip^[n] (Nat.pair k (encode l)) = cut l k := by
    induction n generalizing k l with
    | zero =>
      have q : l = [] := List.length_eq_zero_iff.mp (by omega)
      rw [q,cut,empty]
      rfl
    | succ n ih =>
      cases l with
      | nil =>
        have r : skip (Nat.pair k 0) = Nat.pair k 0 := by simp [skip]
        rw [empty,Function.iterate_fixed r,cut]
      | cons a l =>
        cases a with
        | false =>
          have r : skip (Nat.pair k (encode (false :: l))) = Nat.pair k (encode (false :: l)) := by
            simp only [skip,Nat.unpair_pair,head,show encode false = 0 by rfl,if_true]
          rw [Function.iterate_fixed r,cut]
        | true =>
          have t : tl (encode l) = encode l.tail := by cases l <;> first | rfl | exact tail _ _
          rw [Function.iterate_succ_apply,cut]
          simp only [skip,Nat.unpair_pair,head,show encode true = 1 by rfl,one_ne_zero,if_false,tail,t]
          exact ih (k+1) l.tail (by simp at b ⊢; omega)
  exact h _ _ w (fuel w)

end CodeBuilder
#print axioms CodeBuilder.answer
#print axioms CodeBuilder.run_answer
#print axioms CodeBuilder.scan_ok

