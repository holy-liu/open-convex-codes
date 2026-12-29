import ExteriorRows

/-! # Computing the entire finite table before any path is supplied

The fixed threshold is zero. A computable mock replaces all path data
within the window and the common exterior supplies the remaining words. -/
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
open scoped Classical
noncomputable section
namespace UniformCodes
variable {U : Family} {Z : Data} {A : ℕ → Prop} {e : ℕ}

open RealDec LocalReadout FullImage GridCode.Board.Slice
theorem plain_re {P : ℕ → Prop} (h : Pos (fun _ => True) P) : REPred P := by
  obtain ⟨r,a,b⟩ := Pos.certificates.mp h
  have v := a.comp (Primrec.fst.pair (parseN_pr.comp (Primrec.snd (α := ℕ))))
  apply (ConvexRecognition.semi v.computablePred).of_eq
  intro n
  rw [b]
  exact ⟨fun ⟨m,t⟩ => ⟨parseN m,fun _ _ => trivial,t⟩,
    fun ⟨s,_,t⟩ => ⟨packN s,by simpa only [parse_pack] using t⟩⟩

theorem plain_comp {L : Type} [Finite L] {v : ℕ → L} (h : Palette (fun _ => True) v) (t : L) :
    ComputablePred (fun n => v n = t) := by
  have f := (h.map (fun i => i ≠ t)) True
  exact ComputablePred.computable_iff_re_compl_re'.mpr ⟨plain_re (h t),
    plain_re (f.congr fun _ => by simp)⟩

theorem low_val (m i : ℕ) : point m i ≤ m := by
  rcases eq_or_ne m 0 with rfl|ne
  · simp [point_at]
  exact (Nat.lt_pow_self (prime i).one_lt).le.trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ne)
      (((prime i).pow_dvd_iff_le_factorization ne).mpr le_rfl))

def dummy (B : Background U) (e i j : ℕ) : Letter :=
  if i = e then (j < e,j ≤ e,blankR) else rows B.val i j

theorem dummy_prefix {p q : Hist U} {C : ℕ → Record}
    (b : ∀ i ≤ budget (Indexed.radius e), q.B.val i = p.B.val i)
    (h : ∀ j ≤ e, (line e C j).2.1) {m : ℕ} (w : m ≤ budget (Indexed.radius e)) (j : ℕ) :
    rows (patch q.B.val e C) (point m 0) (point m j) =
      dummy p.B e (point m 0) (point m j) := by
  have v := (low_val m j).trans w
  have t := (low_val m 0).trans w
  unfold rows dummy patch
  by_cases l : point m 0 = e
  · rw [l,if_pos rfl,if_pos rfl]
    have k : ¬delay e ≤ point m j := by unfold delay; omega
    refine Prod.ext rfl (Prod.ext (propext ⟨fun g => g.1,h _⟩) ?_)
    simp only [line,if_neg k]
  rw [if_neg l,if_neg l,b _ t]
  rfl

variable (u : Device (Indexed.tests U))

def mock (B : Background U) (e m : ℕ) : u.T :=
  let x := point m
  (fun z => (u.p z).scan x,m = 1 ∨ lit e m,True,x 0 = 0,
    dummy B e (x 0) (x 1),dummy B e (x 0) (x 2))

theorem matches_mock {p q : Hist U} {C : ℕ → Record}
    (b : ∀ i ≤ budget (Indexed.radius e), q.B.val i = p.B.val i)
    (h : ∀ j ≤ e, (line e C j).2.1) (m : ℕ) (w : m ≤ budget (Indexed.radius e)) :
    cells u e (patch q.B.val e C) m = mock u p.B e m := by
  simp only [mock,cells,dummy_prefix b h w]

theorem dummy_visible (B : Background U) {i j k : ℕ → ℕ} (p : Primrec i) (q : Primrec j)
    (r : Primrec k) : Palette A (fun n => dummy B (i n) (j n) (k n)) := by
  have v := Palette.decides (A := A) (Primrec.nat_lt.comp r p).computablePred
  have t := Palette.decides (A := A) (Primrec.nat_le.comp r p).computablePred
  exact Palette.select (Primrec.eq.comp q p) (v.prod (t.prod (Palette.const _ blankR)))
    (B.property.2 A _ _ q r)

theorem mock_comp (B : Background U) : FieldProgram.Colours (mock u B) := by
  have i := Primrec.fst.comp Primrec.unpair
  have j := Primrec.snd.comp Primrec.unpair
  let A := fun _ : ℕ => True
  have probe : Palette A (fun m z => (u.p z).scan (point m)) := by
    intro t
    have z (w : Letter × Letter) : Pos A (fun m => (u.p w).scan (point m) = t w) :=
      Pos.prim ((u.p w).fast _ valuation (t w))
    exact (Pos.all z).congr fun _ => funext_iff.symm
  have w := (Primrec.eq.comp j (Primrec.const 1)).or (lit_pr i j)
  have b := Primrec.eq.comp ((valuation 0).comp j) (Primrec.const 0)
  have a k := dummy_visible (A := A) B i ((valuation 0).comp j) ((valuation k).comp j)
  have c : Palette A (fun m => mock u B m.unpair.1 m.unpair.2) :=
    (probe.pre j).prod ((Palette.decides w.computablePred).prod ((Palette.const A True).prod
      ((Palette.decides b.computablePred).prod ((a 1).prod (a 2)))))
  intro t
  apply (FieldProgram.cpPre (plain_comp c t) (pair_pr.comp Primrec.fst Primrec.snd).to_comp).of_eq
  intro z
  simp

open Set LastTest FieldProgram RationalSetup ExactRequest
variable (s : Size u.k) (S : TestSet) (f : Tri → Large)
def table (p : Hist U) (e : ℕ) : Set (Joint u.J u.T S e) :=
  finiteWord s S 0 f e (Indexed.radius e) (mock u p.B e) 0 '' box f (Indexed.radius e) ∪
    FullImage.lift S e '' alphabet u s S f p

theorem exact_table (p : Hist U) (b : Run u.k u.indexed)
    (h : ∀ m ≤ budget (Indexed.radius e), b.val m = mock u p.B e m)
    (out : small s S 0 f b 0 '' (box f (Indexed.radius e))ᶜ = alphabet u s S f p)
    (l : CrossReadout.span (u.k 0) e ≤ Indexed.radius e) :
    range (whole s S 0 f e b 0) = table u s S f p e := by
  have same (x : Tri) (hx : x ∈ box f (Indexed.radius e)) :
      whole s S 0 f e b 0 x = finiteWord s S 0 f e (Indexed.radius e) (mock u p.B e) 0 x :=
    (LastTest.agrees s S 0 f e b 0 0 x (by simp)).symm.trans
      (finite_eq s S 0 f e _ b _ h 0 hx)
  unfold table
  rw [← out]
  have k : 1 ≤ u.k 0 := (prime _).one_le
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    by_cases a : x ∈ box f (Indexed.radius e)
    · exact Or.inl ⟨x,a,(same x a).symm⟩
    exact Or.inr ⟨_,⟨x,a,rfl⟩,(lift_eq s S 0 f k l b 0 a).symm⟩
  rintro (⟨x,hx,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
  · exact ⟨x,same x hx⟩
  exact ⟨x,lift_eq s S 0 f k l b 0 hx⟩

variable {s S} {D : Dirs} {R : ℝ}

theorem fixed_roof {α : Type} [Primcodable α] (hd : D ∈ pts) (hr : R ∈ pts) :
    Test (fun (_ : α) p => cut (FieldProgram.loc D R p) 0) := by
  have a := Term.two.mul (reading (α := α) hd hr pinY.testQ)
  have b := reading (α := α) hd hr pinZ.testQ
  have w := reading (α := α) hd hr pinW.testQ
  exact Term.zero.lt ((a.add b).sub ((Term.two.mul (Term.zero.add Term.one).sq).mul w))

variable [Fintype u.T]

theorem fixed_test (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) (p : Hist U) :
    Test (fun z : Job => fun y =>
      finiteWord s S 0 (clip D R) z.1 (Indexed.radius z.1) (mock u p.B z.1) 0 y.2 =
        parse (B u.J u.T S) Slot z.1 z.2) := by
  have a : Computable (fun z : Job => z.1) := Computable.fst
  have n := Indexed.radius_pr.to_comp.comp a
  have c := onJobs (mock_comp u p.B)
  refine compareWord a Primrec.snd
    (b := fun z y => (finiteWord s S 0 (clip D R) z.1 (Indexed.radius z.1)
      (mock u p.B z.1) 0 y.2).1)
    (g := fun z y j t => shade (flagCheck s 0 (Indexed.radius z.1) j t.1) t.2 (FieldProgram.loc D R y))
    ?_ (slotLabel q hd hr (n.comp Computable.fst) 0 Computable.snd)
  rintro (_|j)
  · exact fixed_roof hd hr
  cases j with
  | inl j => exact mainLabel q hd hr n c 0 Prod.fst (some (.inl j))
  | inr j => exact mainLabel q hd hr n c 0 Prod.fst (some (.inr j))

def output (s : Size u.k) (S : TestSet) (D : Dirs) (R : ℝ) (p : Hist U) (e : ℕ) :=
  emit (u.board s S) e (table u s S (clip D R) p e)

theorem algorithm (q : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) (p : Hist U) :
    Computable (output u s S D R p) := by
  apply machine (j := id) Computable.id
  have a : Computable (fun z : Job => z.1) := Computable.fst
  obtain ⟨c,k,t⟩ := (((inside hd hr (Indexed.radius_pr.to_comp.comp a)).and
    (fixed_test u q hd hr p)).or (exterior a Primrec.snd (alphabet u s S (clip D R) p))).reduce
  apply pull unbounded_computable
  refine ⟨c,k,fun z => ?_⟩
  rw [← t]
  constructor
  · rintro (⟨x,hx,b⟩|h) M
    · exact ⟨(M,x),le_rfl,Or.inl ⟨hx,b⟩⟩
    exact ⟨(M,0),le_rfl,Or.inr h⟩
  intro h
  obtain ⟨y,_,b|b⟩ := h 0
  · exact Or.inl ⟨_,b.1,b.2⟩
  exact Or.inr b

#print axioms exact_table
#print axioms algorithm
end UniformCodes
end

