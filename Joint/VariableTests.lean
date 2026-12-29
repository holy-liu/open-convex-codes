import BoundedField

/-! # Primitive recursive compilation of formulas with a varying finite conjunction

The stack semantics and operations are those of FieldProgram. The generators
below strengthen the input dependence of the original tests.
-/
open FieldProgram
open scoped Classical
noncomputable section
namespace BoundedField
variable {α β : Type} [Primcodable α] [Primcodable β]
variable {f : α → FieldProgram.Point → ℝ} {P Q : α → FieldProgram.Point → Prop}

theorem Term.pre (h : Term f) {a : β → α} (ha : Primrec a) :
    Term (fun z => f (a z)) := by
  obtain ⟨c,hc,r⟩ := h
  exact ⟨_,hc.comp ha,fun z => r (a z)⟩

theorem Test.pre (h : Test P) {a : β → α} (ha : Primrec a) :
    Test (fun z => P (a z)) := Term.pre h ha

theorem Test.iff (hp : Test P) (hq : Test Q) : Test (fun a p => P a p ↔ Q a p) := by
  unfold Test at *
  simpa only [op,bit_eq] using Term.bin 8 hp hq

theorem Test.imp (hp : Test P) (hq : Test Q) : Test (fun a p => P a p → Q a p) :=
  (hp.not.or hq).congr fun _ _ => or_iff_not_imp_left.trans (by simp)

theorem Test.bool {v : α → Prop} (hv : PrimrecPred v) :
    Test (fun a _ => v a) := by
  refine ⟨_,Primrec.cond hv.decide (Primrec.const ([(0,1)] : FieldProgram.Code))
    (Primrec.const [(0,0)]),?_⟩
  intro a p s
  by_cases h : v a <;> simp [h,run,step,FieldProgram.bit]

theorem Test.below {n : α → ℕ} (hn : Primrec n) {f : α → FieldProgram.Point → ℕ → Prop}
    (h : Test (fun z : α × ℕ => fun p => f z.1 p z.2)) :
    Test (fun a p => ∀ i < n a, f a p i) := by
  obtain ⟨c,hc,r⟩ := h
  let k := fun a (v : ℕ × FieldProgram.Code) => v.2 ++ c (a,v.1) ++ [(2,6)]
  have ck : Primrec₂ k := by
    have z := Primrec.snd (α := α) (β := ℕ × FieldProgram.Code)
    apply Primrec₂.mk
    exact Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.snd.comp z)
        (hc.comp (Primrec.fst.pair (Primrec.fst.comp z)))) (Primrec.const _)
  refine ⟨_,Primrec.nat_rec' hn (Primrec.const ([(0,1)] : FieldProgram.Code)) ck,?_⟩
  intro a p s
  simp only
  generalize n a = b
  induction b with
  | zero => simp [run,step,FieldProgram.bit]
  | succ b ih =>
    change run (_ ++ c (a,b) ++ [(2,6)]) p s = _
    unfold run at *
    rw [List.foldl_append,List.foldl_append,ih,r]
    simp only [List.foldl_cons,List.foldl_nil,step,op,bit_one,Nat.forall_lt_succ_right]

theorem Test.bound {n : α → ℕ} (hn : Primrec n) {f : α → FieldProgram.Point → ℕ → Prop}
    (h : Test (fun z : α × ℕ => fun p => f z.1 p z.2)) :
    Test (fun a p => ∀ i ≤ n a, f a p i) :=
  (Test.below (f := f) (Primrec.nat_add.comp hn (Primrec.const 1)) h).congr
    fun _ _ => by simp


end BoundedField
end
#print axioms BoundedField.Test.bound

/-! # Truncated color comparisons using primitive recursive address and radius data -/
open GridCode GridCode.Board GridCode.Model GridCode.Pen GridCode.Board.Slice
open LocalReadout LastTest Set RationalSetup FieldProgram
open scoped Classical
noncomputable section
namespace BoundedField
variable {α : Type} [Primcodable α] {J T : Type} {k : J → ℕ}
variable {n : α → ℕ} {x y : α → FieldProgram.Point → ℝ} {d : Width}

theorem total (hn : Primrec n) : Primrec (fun z => budget (n z)) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _)
    (Primrec.nat_add.comp hn (Primrec.const _))) (Primrec.const _)

def Colours (c : α → ℕ → T) := ∀ t, PrimrecPred fun z : α × ℕ => c z.1 z.2 = t

theorem chords (hx : Term x) (hy : Term y) (hn : Primrec n) :
    Test (fun z p => chord (n z) (x z p) < y z p) := by
  have m := Term.nat hn
  exact ((((Term.two.mul m).add Term.one).mul hx).sub
    (m.mul (m.add Term.one)) |>.sub (Term.one.div Term.hundred)).lt hy

theorem tangents (hx : Term x) (hy : Term y) (hn : Primrec n) :
    Test (fun z p => tangent (n z) (x z p) < y z p) := by
  have m := Term.nat hn
  exact ((((Term.two.mul m).mul hx).sub m.sq).add (Term.one.div Term.ten)).lt hy

theorem queries (hx : Term x) (hy : Term y) (hn : Primrec n)
    {c : α → ℕ → T} (hc : Colours c) (t : T) :
    Test (fun z p => query (n z) (c z) t (x z p) (y z p)) := by
  have v := hx.le (Term.two.mul ((Term.nat hn).add Term.two))
  have h := (Term.one.div Term.two).lt hx
  have f := Primrec.fst (α := α) (β := ℕ)
  have m := Primrec.snd (α := α) (β := ℕ)
  have pos : PrimrecPred (fun z : α × ℕ => 1 ≤ z.2) :=
    (Primrec.nat_le.comp (Primrec.const _) Primrec.snd)
  unfold LastTest.query
  refine v.and (h.and (Test.and ?_ ?_))
  · apply Test.bound (total hn)
    exact chords (hx.pre f) (hy.pre f) m
  apply Test.bound (total hn)
  exact (Test.bool pos).imp ((Test.bool (hc t)).not.imp (tangents (hx.pre f) (hy.pre f) m))

theorem uniformBool (b : Bool) : Colours (fun _ : α => fun _ => b) :=
  fun _ => primrecPred_iff_primrec_decide.mpr (Primrec.const _)

theorem thin (hx : Term x) (hy : Term y) (hn : Primrec n) (hd : d.e ∈ pts) (b : Bool) :
    Test (fun z p => thinField (n z) d b (x z p) (y z p)) := by
  have v : Term (fun a p => if b then y a p - 2*x a p - 1 else y a p) := by
    cases b
    · exact hy
    exact (hy.sub (Term.two.mul hx)).sub Term.one
  exact queries hx ((v.sub (Term.one.div Term.hundred)).add (Term.q hd)) hn (uniformBool true) true

theorem finite (hx : Term x) (hy : Term y) (hn : Primrec n) (hd : d.e ∈ pts)
    {c : α → ℕ → T} (hc : Colours c) (t : T)
    {a b : ℝ} (ha : Term (fun _ : α => fun _ => a)) (hb : Term (fun _ : α => fun _ => b)) :
    Test (fun z p => finiteField (n z) d a b (c z) t (x z p) (y z p)) :=
  queries (hx.div ha) (((hy.div hb).sub (Term.one.div Term.hundred)).add (Term.q hd)) hn hc t

theorem exception (hx : Term x) (hy : Term y) :
    Test (fun z p => Exceptional (x z p) (y z p)) :=
  (Term.zero.lt hx).and (hx.sq.lt hy)

theorem base (hx : Term x) (hy : Term y) (hn : Primrec n)
    {s : Size k} (hd : s.d.e ∈ pts) {c : α → ℕ → T} (hc : Colours c) (l : Name J T) :
    Test (fun z p => baseCheck s (n z) (c z) l (x z p) (y z p)) := by
  have v (j : J) := Term.nat (α := α) (Primrec.const (k j))
  rcases l with ((b | (_|j)) | ⟨t,_ | ⟨j,b⟩⟩)
  · exact thin hx hy hn hd b
  · exact exception hx hy
  · exact exception (hx.div (v j)) hy
  · exact finite hx hy hn hd hc t Term.one Term.one
  cases b
  · exact finite hx hy hn hd hc t Term.one (v j).sq
  exact finite hx hy hn hd hc t (v j) (v j).sq

theorem flags (i : J) {e : α → ℕ} (he : Primrec e) :
    Colours (fun z => flag k i (e z)) := by
  intro t
  have h : PrimrecPred (fun z : α × ℕ => z.2 = k i ^ e z.1) :=
    primrecPred_iff_primrec_decide.mpr (Primrec.eq.decide.comp
      Primrec.snd (Tape.Effective.power.comp (Primrec.const _)
        (he.comp Primrec.fst)))
  cases t
  · simpa [flag] using h.not
  simpa [flag] using h

theorem slot (hx : Term x) (hy : Term y) (hn : Primrec n)
    {s : Size k} (hd : s.d.e ∈ pts) (i : J) {e : α → ℕ} (he : Primrec e) (l : Option Bool) :
    Test (fun z p => flagCheck s i (n z) (e z) l (x z p) (y z p)) := by
  have v := Term.nat (α := α) (Primrec.const (k i))
  have a := flags (k := k) i he
  rcases l with _ | (_|_)
  · exact finite hx hy hn hd a true Term.one Term.one
  · exact finite hx hy hn hd a true Term.one v.sq
  exact finite hx hy hn hd a true v v.sq


end BoundedField
end
#print axioms BoundedField.queries
#print axioms BoundedField.base
#print axioms BoundedField.slot

