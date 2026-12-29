import Three
import Mathlib.Computability.Reduce

/-! # Effective compilation of four-variable ordered-field programs

Each program is a finite list of instructions. The only data are natural
literals, four real inputs and a fixed set of arithmetic and truth operations.
Division uses the field convention at zero. -/
open GridCode.Board
open scoped Classical
noncomputable section
namespace FieldProgram

abbrev Point := ℝ × Slice.Tri
abbrev Code := List (ℕ × ℕ)

def bit (p : Prop) : ℝ := if p then 1 else 0

def op : ℕ → ℝ → ℝ → ℝ
  | 0 => fun x y => x + y
  | 1 => fun x y => x - y
  | 2 => fun x y => x * y
  | 3 => fun x y => x / y
  | 4 => fun x y => bit (x < y)
  | 5 => fun x y => bit (x ≤ y)
  | 6 => fun x y => bit (x = 1 ∧ y = 1)
  | 7 => fun x y => bit (x = 1 ∨ y = 1)
  | 8 => fun x y => bit (x = y)
  | _ => fun _ _ => 0

def coord (p : Point) : ℕ → ℝ
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | _ => p.2.2.2

def step (p : Point) (s : List ℝ) : ℕ × ℕ → List ℝ
  | (0,m) => (m:ℝ) :: s
  | (1,i) => coord p i :: s
  | (_,i) => match s with
    | y :: x :: r => op i x y :: r
    | _ => []

def run (c : Code) (p : Point) (s : List ℝ) := c.foldl (step p) s

/-- Unbounded projection onto the first coordinate of an acceptance set. -/
def unbounded (c : Code) := ∀ M : ℝ, ∃ p : Point, M ≤ p.1 ∧ run c p [] = [1]

variable {α β : Type} [Primcodable α] [Primcodable β]

def Term (f : α → Point → ℝ) :=
  ∃ c : α → Code, Computable c ∧ ∀ a p s, run (c a) p s = f a p :: s

def Test (f : α → Point → Prop) := Term (fun a p => bit (f a p))

variable {f g : α → Point → ℝ} {P Q : α → Point → Prop}

theorem Term.pre (h : Term f) {a : β → α} (ha : Computable a) :
    Term (fun z => f (a z)) := by
  obtain ⟨c,hc,r⟩ := h
  exact ⟨_,hc.comp ha,fun z => r (a z)⟩

theorem Test.pre (h : Test P) {a : β → α} (ha : Computable a) :
    Test (fun z => P (a z)) := Term.pre h ha

theorem Test.congr (h : Test P) (e : ∀ a p, P a p ↔ Q a p) : Test Q :=
  (show P = Q from funext fun a => funext fun p => propext (e a p)) ▸ h

theorem Term.bin (i : ℕ) (hf : Term f) (hg : Term g) :
    Term (fun z p => op i (f z p) (g z p)) := by
  obtain ⟨a,ca,ra⟩ := hf
  obtain ⟨b,cb,rb⟩ := hg
  refine ⟨fun z => a z ++ b z ++ [(2,i)],Primrec.list_append.to_comp.comp
    (Primrec.list_append.to_comp.comp ca cb) (Computable.const _),?_⟩
  intro z p s
  unfold run at *
  rw [List.foldl_append,List.foldl_append,ra,rb]
  rfl

theorem Term.nat {m : α → ℕ} (h : Computable m) :
    Term (fun z _ => (m z:ℝ)) :=
  ⟨fun z => [(0,m z)],Primrec.list_cons.to_comp.comp
    ((Computable.const 0).pair h) (Computable.const []),fun _ _ _ => rfl⟩

theorem Term.var (i : ℕ) : Term (fun (_ : α) p => coord p i) :=
  ⟨_,Computable.const [(1,i)],fun _ _ _ => rfl⟩

theorem Term.zero : Term (fun _ : α => fun _ => 0) :=
  ⟨_,Computable.const [(0,0)],fun _ _ _ => by simp [run,step]⟩
theorem Term.one : Term (fun _ : α => fun _ => 1) :=
  ⟨_,Computable.const [(0,1)],fun _ _ _ => by simp [run,step]⟩
theorem Term.add (hf : Term f) (hg : Term g) :
    Term (fun a p => f a p + g a p) := Term.bin 0 hf hg
theorem Term.sub (hf : Term f) (hg : Term g) :
    Term (fun a p => f a p - g a p) := Term.bin 1 hf hg
theorem Term.mul (hf : Term f) (hg : Term g) :
    Term (fun a p => f a p * g a p) := Term.bin 2 hf hg
theorem Term.div (hf : Term f) (hg : Term g) :
    Term (fun a p => f a p / g a p) := Term.bin 3 hf hg
theorem Term.lt (hf : Term f) (hg : Term g) :
    Test (fun a p => f a p < g a p) := Term.bin 4 hf hg
theorem Term.le (hf : Term f) (hg : Term g) :
    Test (fun a p => f a p ≤ g a p) := Term.bin 5 hf hg
theorem Term.sq (hf : Term f) : Term (fun a p => f a p ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem Term.rat (q : ℚ) : Term (fun _ : α => fun _ => (q:ℝ)) := by
  have h : Term (fun _ : α => fun _ => (q.num:ℝ)) := by
    cases e : q.num with
    | ofNat n => simpa using Term.nat (α := α) (Computable.const n)
    | negSucc n =>
      simpa using Term.zero.sub (Term.nat (α := α) (Computable.const (n+1)))
  simpa only [Rat.cast_def] using h.div (Term.nat (Computable.const q.den))

@[simp] theorem bit_one (p : Prop) : bit p = 1 ↔ p := by by_cases h : p <;> simp [bit,h]
@[simp] theorem bit_zero (p : Prop) : bit p = 0 ↔ ¬ p := by by_cases h : p <;> simp [bit,h]
@[simp] theorem bit_eq (p q : Prop) : bit p = bit q ↔ (p ↔ q) := by
  by_cases h : p <;> by_cases g : q <;> simp [bit,h,g]

theorem Test.and (hp : Test P) (hq : Test Q) : Test (fun a p => P a p ∧ Q a p) := by
  unfold Test at *
  simpa only [op,bit_one] using Term.bin 6 hp hq

theorem Test.or (hp : Test P) (hq : Test Q) : Test (fun a p => P a p ∨ Q a p) := by
  unfold Test at *
  simpa only [op,bit_one] using Term.bin 7 hp hq

theorem Test.iff (hp : Test P) (hq : Test Q) : Test (fun a p => P a p ↔ Q a p) := by
  unfold Test at *
  simpa only [op,bit_eq] using Term.bin 8 hp hq

theorem Test.not (hp : Test P) : Test (fun a p => ¬P a p) := by
  unfold Test at *
  simpa only [op,bit_zero] using Term.bin 8 hp Term.zero

theorem Test.imp (hp : Test P) (hq : Test Q) : Test (fun a p => P a p → Q a p) :=
  (hp.not.or hq).congr fun _ _ => or_iff_not_imp_left.trans (by simp)

theorem Test.const (v : Prop) : Test (fun _ : α => fun _ => v) := by
  by_cases hv : v
  · simpa [Test,bit,hv] using (Term.one (α := α))
  simpa [Test,bit,hv] using (Term.zero (α := α))

theorem Test.bool {v : α → Prop} (hv : ComputablePred v) :
    Test (fun a _ => v a) := by
  refine ⟨_,Computable.cond hv.decide (Computable.const ([(0,1)] : Code))
    (Computable.const [(0,0)]),?_⟩
  intro a p s
  by_cases h : v a <;> simp [h,run,step,bit]

theorem Test.all {I : Type} [Finite I] {f : α → Point → I → Prop}
    (h : ∀ i, Test (fun a p => f a p i)) : Test (fun a p => ∀ i, f a p i) := by
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, Test (fun a p => ∀ i ∈ s, f a p i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Test.const (α := α) True)
  | insert i s _ ih => simpa using (h i).and ih

theorem Test.ex {I : Type} [Finite I] {f : α → Point → I → Prop}
    (h : ∀ i, Test (fun a p => f a p i)) : Test (fun a p => ∃ i, f a p i) := by
  simpa using (Test.all (f := fun a p i => ¬ f a p i) (fun i => (h i).not)).not

/-- A variable-size conjunction uses computable recursion on the input
bound. It never performs recursion or search on real inputs. -/
theorem Test.below {n : α → ℕ} (hn : Computable n) {f : α → Point → ℕ → Prop}
    (h : Test (fun z : α × ℕ => fun p => f z.1 p z.2)) :
    Test (fun a p => ∀ i < n a, f a p i) := by
  obtain ⟨c,hc,r⟩ := h
  let k := fun a (v : ℕ × Code) => v.2 ++ c (a,v.1) ++ [(2,6)]
  have ck : Computable₂ k := by
    have z := Computable.snd (α := α) (β := ℕ × Code)
    apply Computable₂.mk
    exact Primrec.list_append.to_comp.comp
      (Primrec.list_append.to_comp.comp (Computable.snd.comp z)
        (hc.comp (Computable.fst.pair (Computable.fst.comp z)))) (Computable.const _)
  refine ⟨_,Computable.nat_rec hn (Computable.const ([(0,1)] : Code)) ck,?_⟩
  intro a p s
  simp only
  generalize n a = b
  induction b with
  | zero => simp [run,step,bit]
  | succ b ih =>
    change run (_ ++ c (a,b) ++ [(2,6)]) p s = _
    unfold run at *
    rw [List.foldl_append,List.foldl_append,ih,r]
    simp only [List.foldl_cons,List.foldl_nil,step,op,bit_one,Nat.forall_lt_succ_right]

theorem Test.bound {n : α → ℕ} (hn : Computable n) {f : α → Point → ℕ → Prop}
    (h : Test (fun z : α × ℕ => fun p => f z.1 p z.2)) :
    Test (fun a p => ∀ i ≤ n a, f a p i) :=
  (Test.below (f := f) (Primrec.nat_add.to_comp.comp hn (Computable.const 1)) h).congr
    fun _ _ => by simp

theorem Term.mask (hp : Test P) (hf : Term f) :
    Term (fun a p => if P a p then f a p else 0) := by
  unfold Test at hp
  simpa [bit,ite_mul] using hp.mul hf

theorem Test.reduce (h : Test P) :
    ∃ c : α → Code, Computable c ∧ ∀ a,
    (∀ M : ℝ, ∃ p : Point, M ≤ p.1 ∧ P a p) ↔ unbounded (c a) := by
  obtain ⟨c,hc,r⟩ := h
  exact ⟨c,hc,fun a => by simp only [unbounded,r,List.cons.injEq,bit_one,and_true]⟩

#print axioms Test.bound
#print axioms Test.reduce
end FieldProgram
end

