import LazySweep
import Mathlib.Computability.Partrec

/-! # Ordered traces of the depth-first iterator

The output trace preserves every repeated row. No quotienting by
permutations or extensional equality of sets is used here.
-/
namespace Sweep
variable {A B D : Type}

def collect (s : Sweep A) (f : A → List B) : List B :=
  s.list.flatMap f

theorem fold_append (s : Sweep A) (l : List A) :
    s.fold List.cons l = s.list ++ l := by
  induction s generalizing l with
  | nil => rfl
  | give a => rfl
  | split p q i j =>
    unfold list
    rw [fold,fold,i () _,i () _,j () l,List.append_assoc]
    rfl

@[simp] theorem collect_nil (f : A → List B) : (nil : Sweep A).collect f = [] := rfl
@[simp] theorem collect_give (a : A) (f : A → List B) : (give a).collect f = f a :=
  List.append_nil _

theorem collect_split (p q : Unit → Sweep A) (f : A → List B) :
    (split p q).collect f = (p ()).collect f ++ (q ()).collect f := by
  simp only [collect,list,fold]
  rw [fold_append,List.flatMap_append]
  rfl

theorem collect_union (p q : Sweep A) (f : A → List B) :
    (p.union q).collect f = p.collect f ++ q.collect f :=
  collect_split _ _ _

theorem collect_bind (s : Sweep A) (f : A → Sweep B) (g : B → List D) :
    (s.bind f).collect g = s.collect (fun a => (f a).collect g) := by
  induction s with
  | nil => rfl
  | give a => simp [bind]
  | split p q i j => simp only [bind,collect_split,i,j]

theorem collect_map (s : Sweep A) (f : A → B) (g : B → List D) :
    (s.map f).collect g = s.collect (fun a => g (f a)) := by
  simp only [map,collect_bind,collect_give]

theorem collect_keep (s : Sweep A) (f : A → Bool) (g : A → List D) :
    (s.keep f).collect g = s.collect (fun a => if f a then g a else []) := by
  rw [keep,collect_bind]
  congr 1
  funext a
  split <;> simp

theorem collect_guard (b : Bool) (p : Unit → Sweep A) (g : A → List D) :
    (guard b p).collect g = if b then (p ()).collect g else [] := by
  cases b <;> rfl

theorem list_collect (s : Sweep A) : s.list = s.collect (fun a => [a]) := by
  induction s with
  | nil => rfl
  | give a => rfl
  | split p q i j =>
    have h : (split p q).list = (p ()).list ++ (q ()).list := by
      unfold list
      rw [fold]
      exact fold_append (p ()) ((q ()).list)
    rw [h,collect_split,i (),j ()]

theorem collect_span (a n : ℕ) (f : ℕ → List B) :
    (span a n).collect f = (List.range' a n).flatMap f := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    match n with
    | 0 => simp [span]
    | 1 => simp [span]
    | m+2 =>
      let k := (m+2)/2
      have h : List.range' a k ++ List.range' (a+k) (m+2-k) = List.range' a (m+2) := by
        simpa only [one_mul,Nat.add_sub_of_le (show k ≤ m+2 by unfold k;omega)] using
          (List.range'_append (s := a) (step := 1) (m := k) (n := m+2-k))
      rw [span,collect_split,ih _ (by omega),ih _ (by omega),← List.flatMap_append,h]

theorem collect_zero (n : ℕ) (f : ℕ → List B) :
    (span 0 n).collect f = (List.range n).flatMap f := by
  simp [collect_span,List.range'_eq_map_range]

end Sweep
#print axioms Sweep.collect_bind
#print axioms Sweep.collect_span

/-! # Computability of ordered list production

A continuation need only be computable at fixed values of a static
alphabet. The alphabet can include arbitrary functions without an
instance of Primcodable.
-/
namespace TraceComp
variable {X Y B : Type} [Primcodable X] [Primcodable Y] [Primcodable B]

theorem iteB {p : X → Bool} {f g : X → B}
    (hp : Computable p) (hf : Computable f) (hg : Computable g) :
    Computable (fun x => if p x then f x else g x) :=
  (Computable.cond hp hf hg).of_eq fun x => by cases p x <;> rfl

theorem one {f : X → B} (hf : Computable f) :
    Computable (fun x => [f x]) :=
  Computable.list_cons.comp hf (.const _)

theorem interval {n : X → ℕ} {g : X → ℕ → List B}
    (hn : Computable n) (hg : Computable₂ g) :
    Computable (fun x => (List.range (n x)).flatMap (g x)) := by
  let h (x : X) (q : ℕ × List B) := q.2 ++ g x q.1
  have hh : Computable₂ h :=
    Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec hn (Computable.const []) hh).of_eq ?_
  intro x
  generalize n x = m
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,ih,h]

theorem span {n : X → ℕ} {g : X → ℕ → List B}
    (hn : Computable n) (hg : Computable₂ g) :
    Computable (fun x => (Sweep.span 0 (n x)).collect (g x)) := by
  simp only [Sweep.collect_zero]
  exact interval hn hg

theorem fixed {A : Type} (s : Sweep A) {g : X → A → List B}
    (hg : ∀ a, Computable (fun x => g x a)) :
    Computable (fun x => s.collect (g x)) := by
  induction s with
  | nil => exact Computable.const []
  | give a =>
    simp only [Sweep.collect_give]
    exact hg a
  | split p q i j =>
    simp only [Sweep.collect_split]
    exact Computable.list_append.comp (i ()) (j ())

end TraceComp
#print axioms TraceComp.interval
#print axioms TraceComp.fixed

/-! # Varying finite integer arrays

The continuation may be evaluated on any computable reparameterization
of the input, with each cell of the array individually computable.
-/
namespace TraceComp
variable {I X B : Type} [DecidableEq I] [Primcodable X] [Primcodable B]

theorem tables (l : List I) (d : ℕ) {n : X → ℕ} {g : X → (I → ℕ) → List B}
    (hn : Computable n)
    (hg : ∀ {Y : Type} [Primcodable Y] (z : Y → X) (m : Y → I → ℕ),
      Computable z → (∀ i, Computable (fun y => m y i)) →
      Computable (fun y => g (z y) (m y))) :
    Computable (fun x => (Sweep.tables d (Sweep.through (n x)) l).collect (g x)) := by
  induction l generalizing X with
  | nil =>
    simp only [Sweep.tables,Sweep.collect_give]
    exact hg id (fun _ _ => d) .id (fun _ => .const _)
  | cons a l ih =>
    simp only [Sweep.tables,Sweep.collect_bind,Sweep.collect_map]
    apply span (Computable.succ.comp hn)
    apply ih (hn.comp (Computable.fst (β := ℕ)))
    intro Y inst z m hz hm
    refine hg (fun y => (z y).1) (fun y => Function.update (m y) a (z y).2)
      (Computable.fst.comp hz) ?_
    intro i
    by_cases v : i = a
    · simp only [v,Function.update_self]
      exact Computable.snd.comp hz
    simp only [Function.update_of_ne v]
    exact hm i

end TraceComp
#print axioms TraceComp.tables

