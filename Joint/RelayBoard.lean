import FinitePalette

/-! # Forcing data on one horizontal sheet of a multiplicative board

A start signal travels three steps in the new direction. The top signal
spreads horizontally, then two return signals force data wherever they
meet the bottom sheet. The intermediate signals have no horizontal law.
-/
open GridCode.Board
namespace RelayBoard
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {q : ℕ}

structure Cell (T : Type) where
  root : Prop
  first : Prop
  second : Prop
  base : Prop
  low : Prop
  high : Prop
  top : Prop
  data : Option T

instance [Finite T] : Finite (Cell T) :=
  Finite.of_injective (fun x : Cell T =>
    (x.root,x.first,x.second,x.base,x.low,x.high,x.top,x.data)) (by
    rintro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩
    simp only [Prod.mk.injEq, Cell.mk.injEq, imp_self])

def axis (q : ℕ) (k : J → ℕ) : Option J → ℕ
  | none => q
  | some i => k i

def horiz (r : Rules J T) (i : J) (x y : Cell T) : Prop :=
  (x.base → y.base) ∧ (x.top → y.top) ∧
    ∀ a b, x.data = some a → y.data = some b → r.edge i a b

def up (x y : Cell T) : Prop :=
  (x.root → y.first) ∧ (x.first → y.second) ∧ (x.second → y.top) ∧
  (y.top → x.high) ∧ (y.high → x.low) ∧
  (x.base → y.low → ∃ a, x.data = some a)

def rules (r : Rules J T) : Rules (Option J) (Cell T) where
  start x := x.root ∧ x.base ∧ ∃ t, x.data = some t ∧ r.start t
  edge
    | none => up
    | some j => horiz r j
  goal x := ∃ t, x.data = some t ∧ r.goal t

theorem reach {n : ℕ} (a : Reach k n) : Reach (axis q k) n := by
  induction a with
  | start => exact .start
  | step i _ ih => exact .step (some i) ih

theorem vertical {n : ℕ} (a : Reach (axis q k) n) : Reach (axis q k) (q * n) :=
  .step none a

variable (v : PartialRun (axis q k) (rules r))

theorem upward {n : ℕ} (a : Reach (axis q k) n) : up (v.val n) (v.val (q*n)) :=
  v.next none n a

theorem sheets {n : ℕ} (a : Reach k n) :
    (v.val n).base ∧ (v.val (q*(q*(q*n)))).top := by
  induction a with
  | start =>
    have s := (upward v .start).1 v.init.1
    have u := (upward v (vertical .start)).2.1 s
    exact ⟨v.init.2.1,(upward v (vertical (vertical .start))).2.2.1 u⟩
  | @step i n a ih =>
    refine ⟨(v.next (some i) n (reach a)).1 ih.1,?_⟩
    have g := (v.next (some i) _ (vertical (vertical (vertical (reach a))))).2.1 ih.2
    change (v.val (k i * (q * (q * (q*n))))).top at g
    rwa [mul_left_comm q (k i),mul_left_comm q (k i),mul_left_comm q (k i)]

theorem forced {n : ℕ} (a : Reach k n) : ∃ t, (v.val n).data = some t := by
  obtain ⟨x,y⟩ := sheets v a
  have h := (upward v (vertical (vertical (reach a)))).2.2.2.1 y
  have l := (upward v (vertical (reach a))).2.2.2.2.1 h
  exact (upward v (reach a)).2.2.2.2.2 x l

def decode (t : T) (x : Cell T) : T := x.data.getD t

theorem valid (t : T) {n : ℕ} (a : Reach k n) :
    (v.val n).data = some (decode t (v.val n)) := by
  obtain ⟨u,hu⟩ := forced v a
  simp [decode,hu]

def project (t : T) : PartialRun k r where
  val n := decode t (v.val n)
  init := by
    obtain ⟨u,h,g⟩ := v.init.2.2
    simpa [decode,h] using g
  next i n a := (v.next (some i) n (reach a)).2.2 _ _ (valid v t a)
    (valid v t (.step i a))

theorem project_goal (t : T) {n : ℕ} (g : (rules r).goal (v.val n)) :
    r.goal ((project v t).val n) := by
  obtain ⟨u,h,g⟩ := g
  simpa [project,decode,h] using g

end RelayBoard

#print axioms RelayBoard.forced
#print axioms RelayBoard.project
#print axioms RelayBoard.project_goal

