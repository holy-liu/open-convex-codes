import ExecutableRay

/-! # Eliminating a real parameter at positive infinity -/
open Filter RealDec
namespace RealEngine
namespace DoubleLimit

variable {D E A : Type}

def simulate (f : D → Tree E ℤ) : Tree D A → Tree E A
  | .done a => .done a
  | .ask d p => f d >>= fun x => simulate f (p x)

theorem simulate_run (f : D → Tree E ℤ) (e : E → ℤ) (p : Tree D A) :
    Tree.run e (simulate f p) = Tree.run (fun d => Tree.run e (f d)) p := by
  induction p with
  | done => rfl
  | ask d p ih => rw [simulate,Tree.run_bind,ih,Tree.run]

def atTopTree (M : Ops D) (p : Tree (List D) A) : Tree D A :=
  simulate (fun d => M.infinity d true) p

variable {Ω : Type} [Primcodable D] (M : RingData D Ω) (w : Ω)

theorem constant_sign (p : List D) :
    ∀ᶠ n : ℕ in atTop,
      sign M.up (w,n) p = Tree.run (sign M w) ((ops M).infinity p true) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (topSign (M.pol w p))
  filter_upwards [h] with n v
  rw [infinity_ok,if_pos rfl]
  exact v

theorem atTopTree_ok (p : Tree (List D) A) :
    ∀ᶠ n : ℕ in atTop,
      Tree.run (sign M.up (w,n)) p = Tree.run (sign M w) (atTopTree (ops M) p) := by
  induction p with
  | done => exact Eventually.of_forall fun _ => rfl
  | ask d p ih =>
    let v := Tree.run (sign M w) ((ops M).infinity d true)
    filter_upwards [constant_sign M w d,ih v] with n h g
    rw [Tree.run,h,atTopTree,simulate,Tree.run_bind]
    exact g

end DoubleLimit
end RealEngine
#print axioms RealEngine.DoubleLimit.atTopTree_ok

/-! # Combining two four-variable tests with shared spatial coordinates -/
open Filter RealDec
namespace RealEngine
namespace DoubleLimit

variable {D E Ω Λ : Type} [Primcodable D] [Primcodable E]
    {M : RingData D Ω} {N : RingData E Λ} {w : Ω} {v : Λ}

theorem lift_eval {f : D → E} (h : ∀ d, N.ev v (f d) = M.ev w d)
    (x : ℝ) (p : List D) :
    N.up.ev (v,x) (p.map f) = M.up.ev (w,x) p := by
  rw [RingData.up_ev,RingData.up_ev]
  apply congrArg (Polynomial.eval x)
  induction p with
  | nil => rfl
  | cons d p ih => rw [List.map_cons,RingData.pol_cons,RingData.pol_cons,h,ih]

abbrev P5 := List P4

def reindex (f : P1 → P2) (p : Program) : Tree P5 Bool :=
  simulate (fun c => Tree.read (c.map (List.map (List.map f)))) p

theorem reindex_ok (f : P1 → P2) (p : Program) (i t u x y z : ℝ)
    (h : ∀ d, RealDec.ground.up.up.ev (((),i),t) (f d) = RealDec.ground.up.ev ((),u) d) :
    Tree.run (sign RealDec.ground.up.up.up.up.up ((((((),i),t),x),y),z)) (reindex f p) = true ↔
      holds p u x y z := by
  have h1 := lift_eval h x
  have h2 := lift_eval (f := List.map f) h1 y
  have h3 := lift_eval (f := List.map (List.map f)) h2 z
  simp only [holds,reindex,simulate_run,Tree.run_read,sign,h3]
  rfl

def joint (p q : Program) : Tree P5 Bool :=
  (reindex (fun c => [c]) p).both fun _ => reindex (List.map (fun a => [a])) q

def project3 (p q : Program) : Tree P2 Bool :=
  Ops.ints.up.up.project (Ops.ints.up.up.up.project
    (Ops.ints.up.up.up.up.project (joint p q)))

def Meets (p q : Program) (i t : ℝ) :=
  ∃ x y z, holds p i x y z ∧ holds q t x y z

theorem joint_ok (p q : Program) (i t x y z : ℝ) :
    Tree.run (sign RealDec.ground.up.up.up.up.up ((((((),i),t),x),y),z)) (joint p q) = true ↔
      holds p i x y z ∧ holds q t x y z := by
  have h (d : P1) : RealDec.ground.up.up.ev (((),i),t) [d] = RealDec.ground.up.ev ((),i) d :=
    by rw [RingData.up_ev,RingData.pol_single,Polynomial.eval_C]
  have u (a : ℤ) : RealDec.ground.up.ev ((),i) [a] = RealDec.ground.ev () a := by
    rw [RingData.up_ev,RingData.pol_single,Polynomial.eval_C]
  have k := lift_eval (f := fun d => [d]) u t
  rw [joint,Tree.run_both,Bool.and_eq_true]
  exact and_congr (reindex_ok _ _ _ _ _ _ _ _ h) (reindex_ok _ _ _ _ _ _ _ _ k)

theorem project_ok3 (p q : Program) (i t : ℝ) :
    Tree.run (sign RealDec.ground.up.up (((),i),t)) (project3 p q) = true ↔ Meets p q i t := by
  rw [project3,← ops_ground,← ops_up,← ops_up,← ops_up,← ops_up,project_ok]
  exact exists_congr fun x => (project_ok _ _ _).trans
    (exists_congr fun y => (project_ok _ _ _).trans (exists_congr fun z => joint_ok p q i t x y z))

end DoubleLimit
end RealEngine
#print axioms RealEngine.DoubleLimit.project_ok3

/-! # Executable cutoffs for the two possible orders of limits -/
open Filter RealDec
namespace RealEngine
namespace DoubleLimit

def tailRay (p q : Program) := atTopTree Ops.ints.up (project3 p q)
def report (p q : Program) := future (tailRay p q)

def run (p q : Program) (i t : ℕ) := Meets p q i t

theorem reflected (p q : Program) (i t : ℕ) : run p q i t ↔ run q p t i := by
  unfold run Meets
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_comm

theorem inner (p q : Program) (i : ℕ) :
    ∀ᶠ t in atTop, (run p q i t ↔ atNat (tailRay p q) i = true) := by
  have v := atTopTree_ok RealDec.ground.up ((),(i:ℝ)) (project3 p q)
  filter_upwards [v] with t u
  rw [run,← project_ok3,u,atNat_ok,tailRay,← ops_ground,← ops_up]

theorem inner_iff (p q : Program) (i : ℕ) :
    (∀ᶠ t in atTop, run p q i t) ↔ atNat (tailRay p q) i = true := by
  constructor
  · intro v
    obtain ⟨_,a,b⟩ := (v.and (inner p q i)).exists
    exact b.mp a
  exact fun u => (inner p q i).mono fun _ h => h.mpr u

theorem stable (p q : Program) (i : ℕ) (h : (report p q).1 ≤ i) :
    (∀ᶠ t in atTop, run p q i t) ↔ (report p q).2 = true := by
  rw [inner_iff,atNat_ok,report,future_ok]
  exact_mod_cast h

theorem report_ok (p q : Program) :
    (report p q).2 = true ↔ ∀ᶠ i in atTop, ∀ᶠ t in atTop, run p q i t := by
  constructor
  · intro h
    exact (eventually_ge_atTop (report p q).1).mono fun i u => (stable p q i u).mpr h
  intro e
  obtain ⟨i,u,v⟩ := (e.and (eventually_ge_atTop (report p q).1)).exists
  exact (stable p q i v).mp u

theorem reverse_ok (p q : Program) :
    (report q p).2 = true ↔ ∀ᶠ t in atTop, ∀ᶠ i in atTop, run p q i t := by
  rw [report_ok]
  exact eventually_congr (Eventually.of_forall fun _ =>
    eventually_congr (Eventually.of_forall fun _ => reflected ..))

end DoubleLimit
end RealEngine
#print axioms RealEngine.DoubleLimit.stable
#print axioms RealEngine.DoubleLimit.report_ok
#print axioms RealEngine.DoubleLimit.reverse_ok

