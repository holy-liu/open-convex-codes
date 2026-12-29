import VariableTests
import ReduceIncidence

/-! # Primitive recursive dependence of the unbounded real query -/
open GridCode GridCode.Board GridCode.Model GridCode.Pen GridCode.Board.Slice
open LocalReadout LastTest Set RationalSetup FieldProgram
open scoped Classical
noncomputable section
namespace BoundedField
variable {α : Type} [Primcodable α] {J T : Type} {k : J → ℕ}
variable {n : α → ℕ} {x y : α → FieldProgram.Point → ℝ} {d : Width}

variable {D : Dirs} {R : ℝ} {S : TestSet} {s : Size k}
open FullImage

theorem axis_terms (hd : D ∈ pts) (hr : R ∈ pts) (j : Shift) :
    Term (fun (_ : α) p => j.xx (FieldProgram.loc D R p)) ∧
    Term (fun (_ : α) p => j.yy (FieldProgram.loc D R p)) ∧
    Term (fun (_ : α) p => j.ww (FieldProgram.loc D R p)) := by
  obtain ⟨a,b,c⟩ := FieldProgram.axes (α := Unit) hd hr j
  exact ⟨Term.fixed a,Term.fixed b,Term.fixed c⟩

theorem mainLabel (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (hn : Primrec n) {c : α → ℕ → T} (hc : Colours c) (i : J) (e : α → ℕ)
    (l : B J T S) :
    Test (fun z p => (finiteWord s S i (clip D R) (e z) (n z) (c z) p.1 p.2).1 l) := by
  rcases l with _|⟨h,b⟩|⟨t,j⟩
  · exact Test.fixed (FieldProgram.roofTest hd hr)
  · exact Test.fixed (FieldProgram.sign hd hr (q.tests h.val h.property) b)
  obtain ⟨a,b,w⟩ := axis_terms (α := α) hd hr j
  exact (Term.zero.lt w).and (base (a.div w) (b.div w) hn q.width hc t)

theorem slotLabel (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (hn : Primrec n) (i : J) {e : α → ℕ} (he : Primrec e) (l : Slot) :
    Test (fun z p => shade (flagCheck s i (n z) (e z) l.1) l.2 (FieldProgram.loc D R p)) := by
  obtain ⟨a,b,w⟩ := axis_terms (α := α) hd hr l.2
  exact (Term.zero.lt w).and (slot (a.div w) (b.div w) hn q.width i he l.1)

#print axioms mainLabel
#print axioms slotLabel

variable [Fintype J] [Fintype T]
open ExactRequest

theorem compareWord {e : α → ℕ} (he : Primrec e) {l : α → List ℕ} (hl : Primrec l)
    {b : α → FieldProgram.Point → Word (B J T S)} {g : α → FieldProgram.Point → ℕ → Word Slot}
    (hb : ∀ j, Test (fun a p => b a p j))
    (hg : ∀ j, Test (fun z : α × ℕ => fun p => g z.1 p z.2 j)) :
    Test (fun a p => (b a p,fun i : Fin (e a+1) => g a p i.val) =
      ExactRequest.parse (B J T S) Slot (e a) (l a)) := by
  have baseEq : Test (fun a p => ∀ j, b a p j ↔ baseList (B J T S) (l a) j) := by
    apply Test.all
    intro j
    apply (hb j).iff
    exact Test.bool (Check.mem hl (Primrec.const _))
  have slotEq : Test (fun a p => ∀ i ≤ e a, ∀ j, g a p i j ↔ unitList (B J T S) Slot i (l a) j) := by
    apply Test.bound he
    apply Test.all
    intro j
    apply (hg j).iff
    exact Test.bool (Check.mem (hl.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.const _)
        (Primrec.nat_add.comp (Primrec.const _)
          (Primrec.nat_mul.comp (Primrec.const _) Primrec.snd))))
  apply (baseEq.and slotEq).congr
  intro a p
  constructor
  · rintro ⟨u,v⟩
    exact Prod.ext (funext fun j => propext (u j))
      (funext fun i => funext fun j => propext (v i.val (Nat.le_of_lt_succ i.isLt) j))
  intro h
  have u := congrArg Prod.fst h
  have v := congrArg Prod.snd h
  exact ⟨fun j => Iff.of_eq (congrFun u j),
    fun i hi j => Iff.of_eq (congrFun (congrFun v ⟨i,Nat.lt_succ_of_le hi⟩) j)⟩

theorem exterior {e : α → ℕ} (he : Primrec e) {l : α → List ℕ} (hl : Primrec l)
    (A : Set (Outer J T S)) :
    Test (fun a _ => ExactRequest.parse (B J T S) Slot (e a) (l a) ∈ FullImage.lift S (e a) '' A) := by
  have t : Test (fun a (_ : FieldProgram.Point) => ∃ v : A,
      FullImage.lift S (e a) v.val = ExactRequest.parse (B J T S) Slot (e a) (l a)) := by
    apply Test.ex
    intro v
    exact compareWord he hl (b := fun _ _ => v.val.1) (g := fun _ _ _ => v.val.2)
      (fun _ => Test.const _) (fun _ => Test.const _)
  apply t.congr
  intro a p
  exact ⟨fun ⟨v,h⟩ => ⟨v.val,v.property,h⟩,fun ⟨v,h,g⟩ => ⟨⟨v,h⟩,g⟩⟩

theorem exactWord (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (hn : Primrec n) {c : α → ℕ → T} (hc : Colours c) (i : J)
    {e : α → ℕ} (he : Primrec e) {l : α → List ℕ} (hl : Primrec l) :
    Test (fun a p => finiteWord s S i (clip D R) (e a) (n a) (c a) p.1 p.2 =
      ExactRequest.parse (B J T S) Slot (e a) (l a)) := by
  exact compareWord he hl
    (b := fun a p => (finiteWord s S i (clip D R) (e a) (n a) (c a) p.1 p.2).1)
    (g := fun a p j z => shade (flagCheck s i (n a) j z.1) z.2 (FieldProgram.loc D R p))
    (mainLabel q hd hr hn hc i e) (slotLabel q hd hr (hn.comp Primrec.fst) i Primrec.snd)

theorem compile (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (hn : Primrec n) {c : α → ℕ → T} (hc : Colours c) (i : J)
    {e : α → ℕ} (he : Primrec e) {l : α → List ℕ} (hl : Primrec l)
    {r : Rules J T} (a : α → Run k r) (eq : ∀ z m, m ≤ budget (n z) → (a z).val m = c z m)
    (A : Set (Outer J T S)) :
    ∃ u : α → FieldProgram.Code, Primrec u ∧ ∀ z,
      ExactRequest.parse (B J T S) Slot (e z) (l z) ∈
        candidate s S i (clip D R) A (e z) (n z) (a z) ↔ unbounded (u z) := by
  have w := exactWord q hd hr hn hc i he hl
  obtain ⟨u,hu,t⟩ := (((inside hd hr hn).and w).or (exterior he hl A)).reduce
  refine ⟨u,hu,fun z => ?_⟩
  rw [decision s S i (clip D R) _ _ _ (c z) (eq z),← t]
  constructor
  · rintro (h|h) M
    · obtain ⟨t,ht,x,hx,v⟩ := h M
      exact ⟨(t,x),ht,Or.inl ⟨hx,v⟩⟩
    exact ⟨(M,0),le_rfl,Or.inr h⟩
  intro h
  apply or_iff_not_imp_right.mpr
  intro out M
  obtain ⟨p,hp,v⟩ := h M
  exact ⟨p.1,hp,p.2,v.resolve_right out⟩


end BoundedField
end
#print axioms BoundedField.compareWord
#print axioms BoundedField.compile

/-! # A primitive recursive version of the exact serial emitter -/
open GridCode GridCode.Board GridCode.Pen LocalReadout Set ExactRequest
open scoped Classical
noncomputable section
namespace BoundedField
variable {B H : Type} [Fintype B] [Fintype H] {A : Template B H}

theorem serialize {j : ℕ → ℕ} (hj : Primrec j)
    {C : ∀ x, Set (Both B H (j x))}
    (h : PrimrecPred (fun p : ℕ × List ℕ =>
      ExactRequest.parse B H (j p.1) p.2 ∈ C p.1)) :
    Primrec (fun x => serial (C x)) :=
  Incidence.filter_pr (q := fun x l => decide (ExactRequest.parse B H (j x) l ∈ C x))
    ((Check.subs.comp (RatTest.rangeP (Check.width_pr B H))).comp hj) h.decide

theorem machine {j : ℕ → ℕ} (hj : Primrec j) {C : ∀ x, Set (Both B H (j x))}
    (h : PrimrecPred (fun p : ℕ × List ℕ => ExactRequest.parse B H (j p.1) p.2 ∈ C p.1)) :
    Primrec (fun x => ExactRequest.emit A (j x) (C x)) := by
  have l := serialize hj h
  have v := (Check.valid A).decide.comp (hj.pair l)
  apply (Primrec.cond v (((Check.width_pr B H).comp hj).pair l)
    (Primrec.const reject.choose)).of_eq
  intro x
  by_cases q : A.Valid (j x) (serial (C x)) <;> simp [ExactRequest.emit,q]


end BoundedField
end
#print axioms BoundedField.serialize
#print axioms BoundedField.machine

