import Mathlib.Data.List.Sublists
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Function.Basic

/-! # A finite depth-first enumeration with delayed children

The binary tree is inductive. No infinite branch is admitted. Children
are thunks so a fold does not build the whole search space in memory.
-/
inductive Sweep (A : Type) where
  | nil : Sweep A
  | give (x : A) : Sweep A
  | split (left right : Unit → Sweep A) : Sweep A

namespace Sweep
variable {A B D : Type}

def Has (x : A) : Sweep A → Prop
  | nil => False
  | give y => x = y
  | split p q => Has x (p ()) ∨ Has x (q ())

instance : Membership A (Sweep A) := ⟨fun s x => Has x s⟩

@[simp] theorem mem_nil (a : A) : a ∉ (nil : Sweep A) := id
@[simp] theorem mem_give (a b : A) : a ∈ give b ↔ a = b := Iff.rfl
@[simp] theorem mem_split (a : A) (p q : Unit → Sweep A) :
    a ∈ split p q ↔ a ∈ p () ∨ a ∈ q () := Iff.rfl

def union (p q : Sweep A) := split (fun _ => p) (fun _ => q)

def bind : Sweep A → (A → Sweep B) → Sweep B
  | nil,_ => nil
  | give a,f => f a
  | split p q,f => split (fun _ => bind (p ()) f) (fun _ => bind (q ()) f)

def map (f : A → B) (s : Sweep A) := s.bind (fun a => give (f a))
def keep (f : A → Bool) (s : Sweep A) := s.bind (fun a => if f a then give a else nil)
def guard (b : Bool) (p : Unit → Sweep A) := if b then p () else nil

@[simp] theorem mem_union (a : A) (p q : Sweep A) : a ∈ union p q ↔ a ∈ p ∨ a ∈ q :=
  Iff.rfl

theorem mem_bind {b : B} {s : Sweep A} {f : A → Sweep B} :
    b ∈ s.bind f ↔ ∃ a ∈ s, b ∈ f a := by
  induction s with
  | nil => simp [bind]
  | give a => simp [bind]
  | split p q i j => simp only [bind,mem_split,i,j,or_and_right,exists_or]

theorem mem_map {b : B} {s : Sweep A} {f : A → B} :
    b ∈ s.map f ↔ ∃ a ∈ s, f a = b := by
  simp only [map,mem_bind,mem_give,eq_comm (a := b)]

@[simp] theorem mem_keep {a : A} {s : Sweep A} {f : A → Bool} :
    a ∈ s.keep f ↔ a ∈ s ∧ f a = true := by
  rw [keep,mem_bind]
  constructor
  · rintro ⟨x,h,k⟩
    split at k
    · obtain rfl := mem_give .. |>.mp k
      exact ⟨h,by assumption⟩
    exact (mem_nil _ k).elim
  exact fun ⟨h,j⟩ => ⟨a,h,by simp [j]⟩

@[simp] theorem mem_guard (a : A) (b : Bool) (p : Unit → Sweep A) :
    a ∈ guard b p ↔ b = true ∧ a ∈ p () := by
  cases b <;> simp [guard]

def fold (f : A → B → B) : Sweep A → B → B
  | nil,t => t
  | give a,t => f a t
  | split p q,t => fold f (p ()) (fold f (q ()) t)

def list (s : Sweep A) := s.fold List.cons []
def top (f : A → ℕ) : Sweep A → ℕ
  | nil => 0
  | give a => f a
  | split p q => max (top f (p ())) (top f (q ()))

theorem mem_fold (s : Sweep A) (l : List A) (a : A) :
    a ∈ s.fold List.cons l ↔ a ∈ s ∨ a ∈ l := by
  induction s generalizing l with
  | nil => simp [fold]
  | give b => simp [fold]
  | split p q i j => simp only [fold,i,j,mem_split,or_assoc]

@[simp] theorem mem_list {s : Sweep A} {a : A} : a ∈ s.list ↔ a ∈ s := by
  simp [list,mem_fold]

theorem le_top {s : Sweep A} {a : A} (f : A → ℕ) (h : a ∈ s) : f a ≤ s.top f := by
  induction s with
  | nil => exact (mem_nil _ h).elim
  | give x => obtain rfl := (mem_give ..).mp h; exact le_rfl
  | split p q i j =>
    rw [top]
    rcases (mem_split ..).mp h with k|k
    · exact le_max_of_le_left (i () k)
    exact le_max_of_le_right (j () k)

def any (f : A → Bool) : Sweep A → Bool
  | nil => false
  | give a => f a
  | split p q => any f (p ()) || any f (q ())

def all (f : A → Bool) : Sweep A → Bool
  | nil => true
  | give a => f a
  | split p q => all f (p ()) && all f (q ())

theorem any_ok {s : Sweep A} {f : A → Bool} :
    s.any f = true ↔ ∃ a ∈ s, f a = true := by
  induction s with
  | nil => simp [any]
  | give a => simp [any]
  | split p q i j => simp only [any,Bool.or_eq_true,i,j,mem_split,or_and_right,exists_or]

theorem all_ok {s : Sweep A} {f : A → Bool} :
    s.all f = true ↔ ∀ a ∈ s, f a = true := by
  induction s with
  | nil => simp [all]
  | give a => simp [all]
  | split p q i j => simp only [all,Bool.and_eq_true,i,j,mem_split,or_imp,forall_and]

def ofList : List A → Sweep A
  | [] => nil
  | a::l => split (fun _ => give a) (fun _ => ofList l)

@[simp] theorem mem_ofList {a : A} {l : List A} : a ∈ ofList l ↔ a ∈ l := by
  induction l <;> simp [ofList, *]

def bits := ofList [false,true]
@[simp] theorem mem_bits (b : Bool) : b ∈ bits := by cases b <;> simp [bits]

def cross (p : Sweep A) (q : Sweep B) := p.bind (fun a => q.map (fun b => (a,b)))
@[simp] theorem mem_cross {p : Sweep A} {q : Sweep B} {a : A} {b : B} :
    (a,b) ∈ cross p q ↔ a ∈ p ∧ b ∈ q := by
  simp [cross,mem_bind,mem_map]

end Sweep
#print axioms Sweep.mem_bind
#print axioms Sweep.mem_list
#print axioms Sweep.le_top

/-! # Balanced integer intervals and all tables on a finite set of keys -/
namespace Sweep

def span (a : ℕ) : ℕ → Sweep ℕ
  | 0 => nil
  | 1 => give a
  | m+2 =>
    let k := (m+2)/2
    split (fun _ => span a k) (fun _ => span (a+k) (m+2-k))
termination_by n => n
decreasing_by all_goals omega

theorem mem_span {a x n : ℕ} : x ∈ span a n ↔ a ≤ x ∧ x < a+n := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    match n with
    | 0 => simp [span]
    | 1 => simp [span]; omega
    | m+2 =>
      rw [span,mem_split,ih _ (by omega),ih _ (by omega)]
      omega

def through (n : ℕ) := span 0 (n+1)

@[simp] theorem mem_through {n x : ℕ} : x ∈ through n ↔ x ≤ n := by
  simp only [through,mem_span,Nat.zero_add,Nat.zero_le,true_and,Nat.lt_succ_iff]

variable {A B : Type} [DecidableEq A]

def tables (d : B) (s : Sweep B) : List A → Sweep (A → B)
  | [] => give (fun _ => d)
  | a::l => s.bind fun b => (tables d s l).map (fun f => Function.update f a b)

theorem tables_sound {l : List A} {s : Sweep B} {d : B} {f : A → B}
    (h : f ∈ tables d s l) : ∀ a ∈ l, f a ∈ s := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [tables,mem_bind] at h
    obtain ⟨b,k,t⟩ := h
    obtain ⟨u,r,rfl⟩ := mem_map.mp t
    intro i hi
    by_cases z : i = a
    · simpa [z] using k
    simpa only [Function.update_of_ne z] using ih r i ((List.mem_cons.mp hi).resolve_left z)

theorem tables_full {l : List A} {s : Sweep B} (d : B) (f : A → B) (h : ∀ a ∈ l, f a ∈ s) :
    ∃ g ∈ tables d s l, ∀ a ∈ l, g a = f a := by
  induction l with
  | nil => exact ⟨fun _ => d,by simp [tables],by simp⟩
  | cons a l ih =>
    obtain ⟨u,r,y⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    refine ⟨Function.update u a (f a),?_,?_⟩
    · rw [tables,mem_bind]
      exact ⟨f a,h _ List.mem_cons_self,mem_map.mpr ⟨u,r,rfl⟩⟩
    intro i hi
    by_cases z : i = a
    · simp [z]
    rw [Function.update_of_ne z]
    exact y _ ((List.mem_cons.mp hi).resolve_left z)

theorem tables_ok {l : List A} {s : Sweep B} {d : B} {f : A → B} (c : ∀ a, a ∈ l) :
    f ∈ tables d s l ↔ ∀ a, f a ∈ s := by
  refine ⟨fun h a => tables_sound h a (c a),fun h => ?_⟩
  obtain ⟨g,r,t⟩ := tables_full (l := l) d f fun a _ => h a
  exact (show g = f from funext fun a => t a (c a)) ▸ r

def subsets (l : List A) := tables false bits l

theorem subsets_full (l : List A) (f : A → Bool) :
    ∃ g ∈ subsets l, ∀ i ∈ l, g i = f i :=
  tables_full false f (fun _ _ => mem_bits _)

theorem subsets_ok {l : List A} (c : ∀ a, a ∈ l) (f : A → Bool) :
    f ∈ subsets l := (tables_ok c).mpr fun _ => mem_bits _

end Sweep
#print axioms Sweep.mem_through
#print axioms Sweep.tables_ok

