import JointExterior
import ComputedTable

/-! # Compiling samples with a real progression parameter -/
open GridCode GridCode.Board GridCode.Model GridCode.Pen GridCode.Board.Slice
open LocalReadout LastTest Set RationalSetup FieldProgram FullImage
open scoped Classical
noncomputable section
namespace ExteriorGeometry
variable {α : Type} [Primcodable α] {J T : Type} {k : J → ℕ}
  {D : Dirs} {R : ℝ} {s : Size k} {S : TestSet} {d : Width}
  {x y m : α → Point → ℝ}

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
  obtain ⟨a,b,c⟩ := axes (α := α) hd hr l.2
  exact ⟨(a.div c).div (Term.nat (Computable.const (ax k l.1))),
    (b.div c).div (Term.nat (Computable.const (dy k l.1))).sq,c⟩

theorem active_test (hd : D ∈ pts) (hr : R ∈ pts) (k : J → ℕ) (l : Probe J) :
    Test (fun (_ : α) p => active k (FieldProgram.loc D R p) l) := by
  obtain ⟨a,b,c⟩ := coords (α := α) hd hr k l
  exact (Term.zero.lt c).and (strip_test a b)

variable {M : α → Point → Probe J → ℝ}

theorem probe_test (hd : D ∈ pts) (hr : R ∈ pts) (e : s.d.e ∈ pts)
    (u : ∀ l, Term (fun z p => M z p l)) (l : Probe J) (b : Bool) (v : Prop) :
    Test (fun z p => test s (FieldProgram.loc D R p) (M z p) l b v) := by
  obtain ⟨x0,y0,w⟩ := coords (α := α) hd hr k l
  exact (Term.zero.lt w).and (check_test x0 y0 (u l) e b v)

theorem viewed_main (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) (i : J)
    (u : ∀ l, Term (fun z p => M z p l)) (v : Probe J → T → Prop) (l : B J T S) :
    Test (fun z p => (viewed s S i (M z p) v (clip D R p.2)).1 l) := by
  rcases l with _|⟨h,b⟩|⟨a,j⟩
  · simpa only [viewed,roof,cut,FieldProgram.loc,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,Nat.cast_zero] using (UniformCodes.fixed_roof (α := α) hd hr)
  · exact FieldProgram.sign hd hr (q.tests h.val h.property) b
  obtain ⟨x0,y0,w⟩ := axes (α := α) hd hr j
  rcases a with (b|_|z)|⟨t,f⟩
  · exact probe_test hd hr q.width u (none,j) b True
  · exact (Term.zero.lt w).and (FieldProgram.exception (x0.div w) (y0.div w))
  · exact (Term.zero.lt w).and (FieldProgram.exception
      ((x0.div w).div (Term.nat (Computable.const (k z)))) (y0.div w))
  exact probe_test hd hr q.width u (f,j) false (v (f,j) t)

theorem viewed_test [Finite J] [Finite T] (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (i : J) (u : ∀ l, Term (fun z p => M z p l)) (v : Probe J → T → Prop)
    (w : Outer J T S) :
    Test (fun z p => viewed s S i (M z p) v (clip D R p.2) = w) := by
  simp only [Prod.ext_iff,funext_iff,eq_iff_iff]
  apply Test.and
  · exact Test.all (fun l => (viewed_main q hd hr i u v l).iff (Test.const _))
  exact Test.all (fun l => (probe_test hd hr q.width u
    (l.1.map (fun b => (i,b)),l.2) false False).iff (Test.const _))

theorem witness_test [Finite J] [Finite T] (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (i : J) (U : Set (Probe J)) {F : α → Point → U → ℝ}
    (u : ∀ l, Term (fun z p => F z p l)) (x : U → T) (w : Outer J T S) :
    Test (fun z p => witness s S i U (F z p) x w (clip D R p.2)) := by
  unfold witness
  refine Test.and (Test.all (fun l => (active_test hd hr k l).iff (Test.const _))) (Test.and ?_ ?_)
  · exact Test.all (fun l => center_test (coords hd hr k l.val).1 (u l))
  apply viewed_test q hd hr i _ _ _
  intro l
  by_cases t : l ∈ U
  · simpa only [extendNum,dif_pos t] using u ⟨l,t⟩
  simpa only [extendNum,dif_neg t] using (Term.zero (α := α))

end ExteriorGeometry
end

#print axioms ExteriorGeometry.witness_test

