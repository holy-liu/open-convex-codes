import Mathlib.Computability.Reduce
import SampleEquiv

/-! # Definitions for the main theorems

These public predicates use only standard Mathlib types. A word is a set
of valid label indices. Duplicates are immaterial, invalid entries are
ignored and the empty word is always included. All points, including
boundary points, contribute to the incidence condition.
-/
open scoped Classical
noncomputable section
namespace NeuralCode

abbrev Instance := ℕ × List (List ℕ)
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Realizes {d : ℕ} (p : Instance) (U : Fin p.1 → Set (Point d)) : Prop :=
  (∀ i, IsOpen (U i)) ∧ (∀ i, Convex ℝ (U i)) ∧
  ∀ W : Set (Fin p.1), (∃ l ∈ [] :: p.2, {i : Fin p.1 | i.val ∈ l} = W) ↔
    ∃ x, ∀ i, i ∈ W ↔ x ∈ U i

def Ordinary (d : ℕ) (p : Instance) : Prop := ∃ U : Fin p.1 → Set (Point d), Realizes p U

/-- A denominator index, a list of signed numerators, a radius index. -/
abbrev Ball := ℕ × List (ℕ × ℕ) × ℕ

def center (d : ℕ) (b : Ball) : Point d :=
  WithLp.toLp 2 fun i : Fin d =>
    let z := b.2.1.getD i.val (0,0)
    (z.1:ℝ) * (1/((b.1:ℝ)+1)) - (z.2:ℝ) * (1/((b.1:ℝ)+1))

def region (c : Nat.Partrec.Code) (d i : ℕ) : Set (Point d) :=
  {x | ∃ b : Ball, (c.eval (Encodable.encode (i,b))).Dom ∧
    dist x (center d b) < 1 / ((b.2.2:ℝ)+1)}

/-- One partial recursive program, shared by all labels. -/
def Effective (d : ℕ) (p : Instance) : Prop :=
  ∃ c, Realizes p (fun i => region c d i.val)

abbrev SomeDimension (Q : ℕ → Instance → Prop) (p : Instance) := ∃ d, Q d p

def Sigma2 {α : Type} [Primcodable α] (P : α → Prop) :=
  ∃ R : (α × ℕ) × ℕ → Prop, ComputablePred R ∧ ∀ x, P x ↔ ∃ i, ∀ j, R ((x,i),j)

def Sigma3 {α : Type} [Primcodable α] (P : α → Prop) :=
  ∃ R : ((α × ℕ) × ℕ) × ℕ → Prop, ComputablePred R ∧ ∀ x, P x ↔ ∃ i, ∀ j, ∃ k, R (((x,i),j),k)

def Complete2 (Q : Instance → Prop) :=
  Sigma2 Q ∧ ∀ {α : Type} [Primcodable α] (P : α → Prop), Sigma2 P → ManyOneReducible P Q

def Complete3 (Q : Instance → Prop) :=
  Sigma3 Q ∧ ∀ {α : Type} [Primcodable α] (P : α → Prop), Sigma3 P → ManyOneReducible P Q

def PiComplete3 (Q : Instance → Prop) :=
  Sigma3 (fun p => ¬Q p) ∧ ∀ {α : Type} [Primcodable α] (P : α → Prop),
    Sigma3 (fun x => ¬P x) → ManyOneReducible P Q

theorem ordinary_eq : Ordinary = OpenConvexCodes.realizable := by
  funext d p
  exact propext (SampleAccess.family_iff p).symm

theorem effective_eq : Effective = CEBalls.effective := by
  funext d p
  apply propext
  constructor
  · rintro ⟨c,_,a,e⟩
    exact ⟨c,a,e⟩
  rintro ⟨c,a,e⟩
  exact ⟨c,fun _ => CEBalls.opened _ _ _,a,e⟩

#print axioms ordinary_eq
#print axioms effective_eq
end NeuralCode
end
