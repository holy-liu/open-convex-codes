import RationalSetup
import FieldProgram
import LastTest

/-! # Compiling the finite geometry into real arithmetic -/
open GridCode GridCode.Board GridCode.Model GridCode.Pen GridCode.Board.Slice
open LocalReadout LastTest Set RationalSetup
open scoped Classical
noncomputable section
namespace FieldProgram
variable {α : Type} [Primcodable α] {J T : Type} {k : J → ℕ}
variable {n : α → ℕ} {x y : α → Point → ℝ} {d : Width}

theorem Term.two : Term (fun _ : α => fun _ => 2) := by
  simpa using Term.nat (α := α) (Computable.const 2)

theorem Term.q {r : ℝ} (h : r ∈ pts) : Term (fun _ : α => fun _ => r) := by
  obtain ⟨v,rfl⟩ := h
  exact Term.rat v

theorem Term.hundred : Term (fun _ : α => fun _ => 100) := by
  simpa using Term.nat (α := α) (Computable.const 100)

theorem Term.ten : Term (fun _ : α => fun _ => 10) := by
  simpa using Term.nat (α := α) (Computable.const 10)

theorem total (hn : Computable n) : Computable (fun z => budget (n z)) :=
  Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const _)
    (Primrec.nat_add.to_comp.comp hn (Computable.const _))) (Computable.const _)

def Colours (c : α → ℕ → T) := ∀ t, ComputablePred fun z : α × ℕ => c z.1 z.2 = t

theorem chords (hx : Term x) (hy : Term y) (hn : Computable n) :
    Test (fun z p => chord (n z) (x z p) < y z p) := by
  have m := Term.nat hn
  exact ((((Term.two.mul m).add Term.one).mul hx).sub
    (m.mul (m.add Term.one)) |>.sub (Term.one.div Term.hundred)).lt hy

theorem tangents (hx : Term x) (hy : Term y) (hn : Computable n) :
    Test (fun z p => tangent (n z) (x z p) < y z p) := by
  have m := Term.nat hn
  exact ((((Term.two.mul m).mul hx).sub m.sq).add (Term.one.div Term.ten)).lt hy

theorem queries (hx : Term x) (hy : Term y) (hn : Computable n)
    {c : α → ℕ → T} (hc : Colours c) (t : T) :
    Test (fun z p => query (n z) (c z) t (x z p) (y z p)) := by
  have v := hx.le (Term.two.mul ((Term.nat hn).add Term.two))
  have h := (Term.one.div Term.two).lt hx
  have f := Computable.fst (α := α) (β := ℕ)
  have m := Computable.snd (α := α) (β := ℕ)
  have pos : ComputablePred (fun z : α × ℕ => 1 ≤ z.2) :=
    (Primrec.nat_le.comp (Primrec.const _) Primrec.snd).computablePred
  unfold query
  refine v.and (h.and (Test.and ?_ ?_))
  · apply Test.bound (total hn)
    exact chords (hx.pre f) (hy.pre f) m
  apply Test.bound (total hn)
  exact (Test.bool pos).imp ((Test.bool (hc t)).not.imp (tangents (hx.pre f) (hy.pre f) m))

theorem uniformBool (b : Bool) : Colours (fun _ : α => fun _ => b) :=
  fun _ => computablePred_iff_computable_decide.mpr (Computable.const _)

theorem thin (hx : Term x) (hy : Term y) (hn : Computable n) (hd : d.e ∈ pts) (b : Bool) :
    Test (fun z p => thinField (n z) d b (x z p) (y z p)) := by
  have v : Term (fun a p => if b then y a p - 2*x a p - 1 else y a p) := by
    cases b
    · exact hy
    exact (hy.sub (Term.two.mul hx)).sub Term.one
  exact queries hx ((v.sub (Term.one.div Term.hundred)).add (Term.q hd)) hn (uniformBool true) true

theorem finite (hx : Term x) (hy : Term y) (hn : Computable n) (hd : d.e ∈ pts)
    {c : α → ℕ → T} (hc : Colours c) (t : T)
    {a b : ℝ} (ha : Term (fun _ : α => fun _ => a)) (hb : Term (fun _ : α => fun _ => b)) :
    Test (fun z p => finiteField (n z) d a b (c z) t (x z p) (y z p)) :=
  queries (hx.div ha) (((hy.div hb).sub (Term.one.div Term.hundred)).add (Term.q hd)) hn hc t

theorem exception (hx : Term x) (hy : Term y) :
    Test (fun z p => Exceptional (x z p) (y z p)) :=
  (Term.zero.lt hx).and (hx.sq.lt hy)

theorem base (hx : Term x) (hy : Term y) (hn : Computable n)
    {s : Size k} (hd : s.d.e ∈ pts) {c : α → ℕ → T} (hc : Colours c) (l : Name J T) :
    Test (fun z p => baseCheck s (n z) (c z) l (x z p) (y z p)) := by
  have v (j : J) := Term.nat (α := α) (Computable.const (k j))
  rcases l with ((b | (_|j)) | ⟨t,_ | ⟨j,b⟩⟩)
  · exact thin hx hy hn hd b
  · exact exception hx hy
  · exact exception (hx.div (v j)) hy
  · exact finite hx hy hn hd hc t Term.one Term.one
  cases b
  · exact finite hx hy hn hd hc t Term.one (v j).sq
  exact finite hx hy hn hd hc t (v j) (v j).sq

theorem flags (i : J) {e : α → ℕ} (he : Computable e) :
    Colours (fun z => flag k i (e z)) := by
  intro t
  have h : ComputablePred (fun z : α × ℕ => z.2 = k i ^ e z.1) :=
    computablePred_iff_computable_decide.mpr (Primrec.eq.decide.to_comp.comp
      Computable.snd (Tape.Effective.power.to_comp.comp (Computable.const _)
        (he.comp Computable.fst)))
  cases t
  · simpa [flag] using h.not
  simpa [flag] using h

theorem slot (hx : Term x) (hy : Term y) (hn : Computable n)
    {s : Size k} (hd : s.d.e ∈ pts) (i : J) {e : α → ℕ} (he : Computable e) (l : Option Bool) :
    Test (fun z p => flagCheck s i (n z) (e z) l (x z p) (y z p)) := by
  have v := Term.nat (α := α) (Computable.const (k i))
  have a := flags (k := k) i he
  rcases l with _ | (_|_)
  · exact finite hx hy hn hd a true Term.one Term.one
  · exact finite hx hy hn hd a true Term.one v.sq
  exact finite hx hy hn hd a true v v.sq

variable {D : Dirs} {R : ℝ} {S : TestSet} {s : Size k}

theorem originQ : origin ∈ pts := by
  have h : (0:ℝ) ∈ pts := ⟨0,by simp⟩
  have g : (1:ℝ) ∈ pts := ⟨1,by simp⟩
  exact ⟨⟨⟨h,h,h,g⟩,h⟩,h⟩

theorem reading (hd : D ∈ pts) (hr : R ∈ pts) {h : Dual Large} (hh : form h) :
    Term (fun (_ : α) p => h (clip D R p.2)) := by
  have a := Term.q (α := α) (hh _ originQ)
  have b := (Term.var (α := α) 3).mul (Term.q (hh _ hd.2.2))
  have c := (Term.var (α := α) 2).mul (Term.q (hh _ hd.2.1))
  have d := (Term.var (α := α) 1).mul (Term.q (hh _ hd.1))
  have f := (Term.var (α := α) 1).lt (Term.q hr)
  simpa only [clip,apply_ite h,map_zero,plane,map_add,map_smul,smul_eq_mul,coord]
    using Term.mask f (((a.add b).add c).add d)

theorem sign (hd : D ∈ pts) (hr : R ∈ pts) {h : Dual Large} (hh : form h) (b : Bool) :
    Test (fun (_ : α) p => Sign b (h (clip D R p.2))) := by
  cases b
  · exact (reading hd hr hh).lt Term.zero
  exact Term.zero.lt (reading hd hr hh)

abbrev loc (D : Dirs) (R : ℝ) (p : Point) := (clip D R p.2).1.1

theorem axes (hd : D ∈ pts) (hr : R ∈ pts) (j : Shift) :
    Term (fun (_ : α) p => j.xx (loc D R p)) ∧
    Term (fun (_ : α) p => j.yy (loc D R p)) ∧
    Term (fun (_ : α) p => j.ww (loc D R p)) := by
  have ax : form j.xx := by cases j <;> first | exact pinX | exact pinX.add pinZ
  have ay : form j.yy := by cases j <;> first | exact pinY | exact pinY.add pinZ
  have aw : form j.ww := by cases j <;> first | exact pinW | exact pinW.add pinZ
  exact ⟨reading hd hr ax.testQ,reading hd hr ay.testQ,reading hd hr aw.testQ⟩

theorem inside (hd : D ∈ pts) (hr : R ∈ pts) (hn : Computable n) :
    Test (fun z p => p.2 ∈ FullImage.box (clip D R) (n z)) := by
  change Test (fun z p => CrossReadout.Box (n z) (loc D R p))
  unfold CrossReadout.Box
  apply Test.ex
  intro j
  obtain ⟨a,b,w⟩ := axes (α := α) hd hr j
  have m := (Term.nat hn).mul w
  exact (Term.zero.lt w).and ((w.le (Term.two.mul a)).and ((a.le m).and (b.le m)))

theorem roofTest (hd : D ∈ pts) (hr : R ∈ pts) :
    Test (fun (_ : α) p => cut (loc D R p) p.1) := by
  have a := Term.two.mul (reading (α := α) hd hr pinY.testQ)
  have b := reading (α := α) hd hr pinZ.testQ
  have w := reading (α := α) hd hr pinW.testQ
  exact Term.zero.lt ((a.add b).sub ((Term.two.mul ((Term.var 0).add Term.one).sq).mul w))

open FullImage

theorem mainLabel (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (hn : Computable n) {c : α → ℕ → T} (hc : Colours c) (i : J) (e : α → ℕ)
    (l : B J T S) :
    Test (fun z p => (finiteWord s S i (clip D R) (e z) (n z) (c z) p.1 p.2).1 l) := by
  rcases l with _|⟨h,b⟩|⟨t,j⟩
  · exact roofTest hd hr
  · exact sign hd hr (q.tests h.val h.property) b
  obtain ⟨a,b,w⟩ := axes (α := α) hd hr j
  exact (Term.zero.lt w).and (base (a.div w) (b.div w) hn q.width hc t)

theorem slotLabel (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (hn : Computable n) (i : J) {e : α → ℕ} (he : Computable e) (l : Slot) :
    Test (fun z p => shade (flagCheck s i (n z) (e z) l.1) l.2 (loc D R p)) := by
  obtain ⟨a,b,w⟩ := axes (α := α) hd hr l.2
  exact (Term.zero.lt w).and (slot (a.div w) (b.div w) hn q.width i he l.1)

#print axioms mainLabel
#print axioms slotLabel

variable [Fintype J] [Fintype T]
open ExactRequest

theorem compareWord {e : α → ℕ} (he : Computable e) {l : α → List ℕ} (hl : Primrec l)
    {b : α → Point → Word (B J T S)} {g : α → Point → ℕ → Word Slot}
    (hb : ∀ j, Test (fun a p => b a p j))
    (hg : ∀ j, Test (fun z : α × ℕ => fun p => g z.1 p z.2 j)) :
    Test (fun a p => (b a p,fun i : Fin (e a+1) => g a p i.val) =
      parse (B J T S) Slot (e a) (l a)) := by
  have baseEq : Test (fun a p => ∀ j, b a p j ↔ baseList (B J T S) (l a) j) := by
    apply Test.all
    intro j
    apply (hb j).iff
    exact Test.bool (Check.mem hl (Primrec.const _)).computablePred
  have slotEq : Test (fun a p => ∀ i ≤ e a, ∀ j, g a p i j ↔ unitList (B J T S) Slot i (l a) j) := by
    apply Test.bound he
    apply Test.all
    intro j
    apply (hg j).iff
    exact Test.bool (Check.mem (hl.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.const _)
        (Primrec.nat_add.comp (Primrec.const _)
          (Primrec.nat_mul.comp (Primrec.const _) Primrec.snd)))).computablePred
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

theorem exterior {e : α → ℕ} (he : Computable e) {l : α → List ℕ} (hl : Primrec l)
    (A : Set (Outer J T S)) :
    Test (fun a _ => parse (B J T S) Slot (e a) (l a) ∈ FullImage.lift S (e a) '' A) := by
  have t : Test (fun a (_ : Point) => ∃ v : A,
      FullImage.lift S (e a) v.val = parse (B J T S) Slot (e a) (l a)) := by
    apply Test.ex
    intro v
    exact compareWord he hl (b := fun _ _ => v.val.1) (g := fun _ _ _ => v.val.2)
      (fun _ => Test.const _) (fun _ => Test.const _)
  apply t.congr
  intro a p
  exact ⟨fun ⟨v,h⟩ => ⟨v.val,v.property,h⟩,fun ⟨v,h,g⟩ => ⟨⟨v,h⟩,g⟩⟩

theorem exactWord (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (hn : Computable n) {c : α → ℕ → T} (hc : Colours c) (i : J)
    {e : α → ℕ} (he : Computable e) {l : α → List ℕ} (hl : Primrec l) :
    Test (fun a p => finiteWord s S i (clip D R) (e a) (n a) (c a) p.1 p.2 =
      parse (B J T S) Slot (e a) (l a)) := by
  exact compareWord he hl
    (b := fun a p => (finiteWord s S i (clip D R) (e a) (n a) (c a) p.1 p.2).1)
    (g := fun a p j z => shade (flagCheck s i (n a) j z.1) z.2 (loc D R p))
    (mainLabel q hd hr hn hc i e) (slotLabel q hd hr (hn.comp Computable.fst) i Computable.snd)

theorem compile (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (hn : Computable n) {c : α → ℕ → T} (hc : Colours c) (i : J)
    {e : α → ℕ} (he : Computable e) {l : α → List ℕ} (hl : Primrec l)
    {r : Rules J T} (a : α → Run k r) (eq : ∀ z m, m ≤ budget (n z) → (a z).val m = c z m)
    (A : Set (Outer J T S)) :
    ∃ u : α → Code, Computable u ∧ ∀ z,
      parse (B J T S) Slot (e z) (l z) ∈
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

#print axioms compile
end FieldProgram
end

