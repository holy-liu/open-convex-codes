import JointProgram
import OrdinaryComplete

/-! # Primitive recursive compilation of the varying field tests

The values of a fixed chart are constants. Only the variable natural
inputs and the static circuit operations need primitive recursive
program production. Evaluation reuses the existing real decision theorem.
-/
open scoped Classical
open FieldProgram
noncomputable section
namespace BoundedField

variable {α : Type} [Primcodable α]

def Term (f : α → FieldProgram.Point → ℝ) :=
  ∃ c : α → FieldProgram.Code, Primrec c ∧ ∀ a p s, run (c a) p s = f a p :: s

def Test (f : α → FieldProgram.Point → Prop) := Term (fun a p => FieldProgram.bit (f a p))

variable {f g : α → FieldProgram.Point → ℝ} {P Q : α → FieldProgram.Point → Prop}

theorem Test.congr (h : Test P) (e : ∀ a p, P a p ↔ Q a p) : Test Q :=
  (show P = Q from funext fun a => funext fun p => propext (e a p)) ▸ h

theorem Term.bin (i : ℕ) (hf : Term f) (hg : Term g) :
    Term (fun z p => op i (f z p) (g z p)) := by
  obtain ⟨a,ca,ra⟩ := hf
  obtain ⟨b,cb,rb⟩ := hg
  refine ⟨fun z => a z ++ b z ++ [(2,i)],Primrec.list_append.comp
    (Primrec.list_append.comp ca cb) (Primrec.const _),?_⟩
  intro z p s
  unfold run at *
  rw [List.foldl_append,List.foldl_append,ra,rb]
  rfl

theorem Term.nat {m : α → ℕ} (h : Primrec m) :
    Term (fun z _ => (m z:ℝ)) :=
  ⟨fun z => [(0,m z)],Primrec.list_cons.comp
    ((Primrec.const 0).pair h) (Primrec.const []),fun _ _ _ => rfl⟩

theorem Term.zero : Term (fun _ : α => fun _ => 0) :=
  ⟨_,Primrec.const [(0,0)],fun _ _ _ => by simp [run,step]⟩
theorem Term.one : Term (fun _ : α => fun _ => 1) :=
  ⟨_,Primrec.const [(0,1)],fun _ _ _ => by simp [run,step]⟩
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

theorem Test.and (hp : Test P) (hq : Test Q) : Test (fun a p => P a p ∧ Q a p) := by
  unfold Test at *
  simpa only [op,bit_one] using Term.bin 6 hp hq

theorem Test.or (hp : Test P) (hq : Test Q) : Test (fun a p => P a p ∨ Q a p) := by
  unfold Test at *
  simpa only [op,bit_one] using Term.bin 7 hp hq

theorem Test.not (hp : Test P) : Test (fun a p => ¬P a p) := by
  unfold Test at *
  simpa only [op,bit_zero] using Term.bin 8 hp Term.zero

theorem Test.const (v : Prop) : Test (fun _ : α => fun _ => v) := by
  by_cases hv : v
  · simpa [Test,FieldProgram.bit,hv] using (Term.one (α := α))
  simpa [Test,FieldProgram.bit,hv] using (Term.zero (α := α))

theorem Test.all {I : Type} [Finite I] {f : α → FieldProgram.Point → I → Prop}
    (h : ∀ i, Test (fun a p => f a p i)) : Test (fun a p => ∀ i, f a p i) := by
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, Test (fun a p => ∀ i ∈ s, f a p i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Test.const (α := α) True)
  | insert i s _ ih => simpa using (h i).and ih

theorem Test.ex {I : Type} [Finite I] {f : α → FieldProgram.Point → I → Prop}
    (h : ∀ i, Test (fun a p => f a p i)) : Test (fun a p => ∃ i, f a p i) := by
  simpa using (Test.all (f := fun a p i => ¬ f a p i) (fun i => (h i).not)).not

theorem Test.reduce (h : Test P) :
    ∃ c : α → FieldProgram.Code, Primrec c ∧ ∀ a,
    (∀ M : ℝ, ∃ p : FieldProgram.Point, M ≤ p.1 ∧ P a p) ↔ unbounded (c a) := by
  obtain ⟨c,hc,r⟩ := h
  exact ⟨c,hc,fun a => by simp only [unbounded,r,List.cons.injEq,bit_one,and_true]⟩


theorem Term.fixed {f : FieldProgram.Point → ℝ}
    (h : FieldProgram.Term (fun (_ : Unit) p => f p)) :
    Term (fun (_ : α) p => f p) := by
  obtain ⟨c,_,v⟩ := h
  exact ⟨_,Primrec.const (c ()),fun _ => v ()⟩

theorem Test.fixed {f : FieldProgram.Point → Prop}
    (h : FieldProgram.Test (fun (_ : Unit) p => f p)) :
    Test (fun (_ : α) p => f p) :=
  Term.fixed (f := fun p => FieldProgram.bit (f p)) h

theorem Test.decide_closed (h : Test P) :
    PrimrecPred (fun x => ∀ M : ℝ, ∃ p : FieldProgram.Point, M ≤ p.1 ∧ P x p) := by
  obtain ⟨c,g,r⟩ := h.reduce
  exact (unbounded_primitive.comp g).of_eq fun x => (r x).symm

end BoundedField
end
#print axioms BoundedField.Term.bin
#print axioms BoundedField.Test.decide_closed

/-! # Variable panels and boxes for a fixed rational chart -/
open GridCode GridCode.Board GridCode.Model GridCode.Pen GridCode.Board.Slice
open LocalReadout LastTest Set RationalSetup FieldProgram FullImage ExteriorGeometry
open scoped Classical
noncomputable section
namespace BoundedField
variable {α : Type} [Primcodable α] {J : Type} {k : J → ℕ}
  {D : Dirs} {R : ℝ} {s : Size k} {d : Width} {n : α → ℕ}
  {x y m : α → FieldProgram.Point → ℝ}

theorem Term.two : Term (fun _ : α => fun _ => 2) := Term.fixed FieldProgram.Term.two
theorem Term.ten : Term (fun _ : α => fun _ => 10) := Term.fixed FieldProgram.Term.ten
theorem Term.hundred : Term (fun _ : α => fun _ => 100) := Term.fixed FieldProgram.Term.hundred
theorem Term.q {r : ℝ} (h : r ∈ pts) : Term (fun _ : α => fun _ => r) :=
  Term.fixed (FieldProgram.Term.q h)

theorem line_term (b : Term m) (a : Term x) : Term (fun z p => line (m z p) (x z p)) :=
  ((((Term.two.mul b).add Term.one).mul a).sub (b.mul (b.add Term.one))).sub
    (Term.one.div Term.hundred)

theorem strip_test (a : Term x) (b : Term y) : Test (fun z p => strip (x z p) (y z p)) :=
  ((Term.one.div Term.two).lt a).and (((a.sq.sub Term.one).le b).and
    (b.le ((a.sq.add (Term.two.mul a)).add Term.two)))

theorem center_test (a : Term x) (b : Term m) : Test (fun z p => center (x z p) (m z p)) :=
  (b.le (a.add (Term.one.div Term.two))).and
    ((a.add (Term.one.div Term.two)).lt (b.add Term.one))

theorem check_test (a : Term x) (b : Term y) (u : Term m) (e : d.e ∈ pts) (g : Bool)
    (v : Prop) : Test (fun z p => check d g (x z p) (y z p) (m z p) v) := by
  have r : Term (fun z p => adjust g (x z p) (y z p)) := by
    cases g
    · exact b
    exact (b.sub (Term.two.mul a)).sub Term.one
  have h := (r.sub (Term.one.div Term.hundred)).add (Term.q e)
  have t := ((((Term.two.mul u).mul a).sub u.sq).add (Term.one.div Term.ten)).lt h
  exact (((Term.one.div Term.two).lt a).and
    (((a.sq.add (Term.two.mul a)).add Term.two).lt b)).or
    ((strip_test a b).and (((line_term u a).lt h).and
      (((line_term (u.sub Term.one) a).lt h).and ((Test.const v).or t))))

theorem coords (hd : D ∈ pts) (hr : R ∈ pts) (k : J → ℕ) (l : Probe J) :
    Term (fun (_ : α) p => xx k l (FieldProgram.loc D R p)) ∧
    Term (fun (_ : α) p => yy k l (FieldProgram.loc D R p)) ∧
    Term (fun (_ : α) p => l.2.ww (FieldProgram.loc D R p)) := by
  obtain ⟨a,b,c⟩ := ExteriorGeometry.coords (α := Unit) hd hr k l
  exact ⟨Term.fixed a,Term.fixed b,Term.fixed c⟩

variable {M : α → FieldProgram.Point → Probe J → ℝ}

theorem probe_test (hd : D ∈ pts) (hr : R ∈ pts) (e : s.d.e ∈ pts)
    (u : ∀ l, Term (fun z p => M z p l)) (l : Probe J) (b : Bool) (v : Prop) :
    Test (fun z p => test s (FieldProgram.loc D R p) (M z p) l b v) := by
  obtain ⟨x0,y0,w⟩ := coords (α := α) hd hr k l
  exact (Term.zero.lt w).and (check_test x0 y0 (u l) e b v)

theorem inside (hd : D ∈ pts) (hr : R ∈ pts) (hn : Primrec n) :
    Test (fun z p => p.2 ∈ FullImage.box (clip D R) (n z)) := by
  change Test (fun z p => CrossReadout.Box (n z) (loc D R p))
  unfold CrossReadout.Box
  apply Test.ex
  intro j
  obtain ⟨x,y,t⟩ := FieldProgram.axes (α := Unit) hd hr j
  have a := Term.fixed (α := α) x
  have b := Term.fixed (α := α) y
  have w := Term.fixed (α := α) t
  have m := (Term.nat hn).mul w
  exact (Term.zero.lt w).and ((w.le (Term.two.mul a)).and ((a.le m).and (b.le m)))


end BoundedField
end
#print axioms BoundedField.probe_test
#print axioms BoundedField.inside

