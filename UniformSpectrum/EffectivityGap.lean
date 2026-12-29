import Simultaneous
import Promise

/-! # Three-dimensional realizability as a promise

Every reduction in the main promise theorem lands inside the ordinary
three-dimensional class, including on negative inputs. A negative input
rules out a c.e. open realization in every finite dimension. -/
open GridCode GridCode.Board
open OpenConvexCodes (realizable)
open scoped Classical
noncomputable section
namespace ConvexRecognition

theorem raise_dim {p : Input} {m d : ℕ} (h : m ≤ d) (v : realizable m p) : realizable d p := by
  let π : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => x (Fin.castLE h i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have surj : Function.Surjective π := by
    intro x
    refine ⟨WithLp.toLp 2 (fun i : Fin d => if r : i.val < m then x ⟨i.val,r⟩ else 0),?_⟩
    ext i
    change (if r : i.val < m then x ⟨i.val,r⟩ else 0) = x i
    rw [dif_pos i.isLt]
  obtain ⟨U,⟨op,eq⟩,cv⟩ := v
  refine ⟨fun i => π ⁻¹' (U i),⟨fun i => (op i).preimage π.continuous_of_finiteDimensional,
    ?_⟩,fun i => (cv i).linear_preimage π⟩
  intro w
  apply (eq w).trans
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨y,rfl⟩ := surj x
    exact ⟨y,e⟩
  rintro ⟨x,e⟩
  exact ⟨π x,e⟩

theorem promised {P : ℕ → Prop} (p : Three P) :
    ∃ F : ℕ → Input, Computable F ∧ ∀ x,
      realizable 3 (F x) ∧
      (P x → ∀ d ≥ 3, CEBalls.effective d (F x)) ∧
      (¬P x → ∀ d, ¬CEBalls.effective d (F x)) := by
  obtain ⟨f,c,h⟩ := uniform_effective universal_three
  have a : Two (realizable 3) := RatTest.upper_fixed 3
  obtain ⟨i,t⟩ := restrict (a.pre c) (fun z e => forget ((h z).1 e 3 le_rfl)) p
  refine ⟨_,c.comp (slice_pr i).to_comp,fun x => ?_⟩
  obtain ⟨v,b⟩ := t x
  exact ⟨v,fun e => (h _).1 (b.mpr e),fun e d w => e (b.mp ((h _).2 ⟨d,w⟩))⟩

/-- A single exact code is ordinarily realizable in dimension three but
has no realization by c.e. open convex sets in any finite dimension. -/
theorem separation : ∃ p : Input, realizable 3 p ∧ ∀ d, ¬CEBalls.effective d p := by
  have p : Three (fun _ : ℕ => False) := by
    refine ⟨fun _ => False,?_,by simp⟩
    exact computablePred_iff_computable_decide.mpr (Computable.const false)
  obtain ⟨F,_,h⟩ := promised p
  exact ⟨F 0,(h 0).1,(h 0).2.2 id⟩

#print axioms promised
#print axioms separation

/-- Membership and hardness use the same computable-matrix convention. -/
def PiThreeComplete (R : Input → Prop) : Prop :=
  Three (fun p => ¬R p) ∧ ∀ P : ℕ → Prop, Three (fun x => ¬ P x) →
    ∃ F : ℕ → Input, Computable F ∧ ∀ x, P x ↔ R (F x)

theorem gap_general {O E : Input → Prop} (o : Two O) (e : Three E)
    (a : ∀ p, realizable 3 p → O p)
    (b : ∀ p, (∀ d ≥ 3, CEBalls.effective d p) → E p)
    (c : ∀ p, E p → AnyEffective p) :
    PiThreeComplete (fun p => O p ∧ ¬E p) := by
  constructor
  · have u := e.or_compl o
    have eq : (fun p => ¬(O p ∧ ¬E p)) = (fun p => E p ∨ ¬O p) := by
      funext p
      apply propext
      tauto
    exact eq.symm ▸ u
  intro P h
  obtain ⟨F,t,r⟩ := promised h
  refine ⟨F,t,?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨a _ (r x).1,fun he => ?_⟩
    obtain ⟨d,hd⟩ := c _ he
    exact (r x).2.2 (not_not.mpr hx) d hd
  rintro ⟨_,no⟩
  by_contra n
  exact no (b _ ((r x).2.1 n))

theorem gap_three : PiThreeComplete (fun p => realizable 3 p ∧ ¬AnyEffective p) :=
  gap_general (RatTest.upper_fixed 3) (normal.mpr CEBalls.unrestricted)
    (fun _ h => h) (fun _ h => ⟨3,h 3 le_rfl⟩) (fun _ h => h)

theorem gap_fixed (d : ℕ) (hd : 3 ≤ d) :
    PiThreeComplete (fun p => realizable d p ∧ ¬CEBalls.effective d p) :=
  gap_general (RatTest.upper_fixed d) (normal.mpr (CEBalls.fixed d))
    (fun _ h => raise_dim hd h) (fun _ h => h d hd) (fun _ h => ⟨d,h⟩)

theorem gap_unrestricted :
    PiThreeComplete (fun p => (∃ d, realizable d p) ∧ ¬AnyEffective p) :=
  gap_general RatTest.upper_unrestricted (normal.mpr CEBalls.unrestricted)
    (fun _ h => ⟨3,h⟩) (fun _ h => ⟨3,h 3 le_rfl⟩) (fun _ h => h)

/-- No Σ⁰₂ predicate can recognize effective realizability correctly on
all ordinarily three-dimensional inputs, even with arbitrary behaviour off
the promise. -/
theorem no_two_extension (T : Input → Prop) (ht : Two T) :
    ¬(∀ p, realizable 3 p → (T p ↔ AnyEffective p)) := by
  intro correct
  obtain ⟨F,t,h⟩ := promised diag_three
  apply diag_not_two
  have eq : diag = (fun x => T (F x)) := by
    funext x
    apply propext
    rw [correct _ (h x).1]
    refine ⟨fun e => ⟨3,(h x).2.1 e 3 le_rfl⟩,?_⟩
    rintro ⟨d,y⟩
    by_contra e
    exact (h x).2.2 e d y
  rw [eq]
  exact ht.pre t

#print axioms gap_three
#print axioms gap_fixed
#print axioms gap_unrestricted
#print axioms no_two_extension
end ConvexRecognition
end
