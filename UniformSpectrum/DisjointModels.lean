import DisjointWords

/-! # Projection and synthesis of disjoint exact realizations -/
open Set SampleAccess
open scoped Classical
noncomputable section
namespace NeuralCode
variable {m n d : ℕ} {p q : Instance}

def seen (U : Fin n → Set (Point d)) (x : Point d) := {i | x ∈ U i}

theorem exact_iff {U : Fin p.1 → Set (Point d)} :
    Realizes p U ↔ (∀ i, IsOpen (U i)) ∧ (∀ i, Convex ℝ (U i)) ∧
      (∀ x, Allowed p (seen U x)) ∧ ∀ W, Allowed p W → ∃ x, seen U x = W := by
  constructor
  · rintro ⟨o,c,h⟩
    exact ⟨o,c,fun x => (h _).mpr ⟨x,fun _ => Iff.rfl⟩,
      fun W w => (h W).mp w |>.imp fun _ t => Set.ext fun i => (t i).symm⟩
  rintro ⟨o,c,h,t⟩
  refine ⟨o,c,fun W => ⟨?_,?_⟩⟩
  · intro w
    obtain ⟨x,rfl⟩ := t W w
    exact ⟨x,fun _ => Iff.rfl⟩
  rintro ⟨x,z⟩
  have e : W = seen U x := Set.ext z
  exact e.symm ▸ h x

def bothParts (A : Set (Fin m)) (B : Set (Fin n)) : Set (Fin (m+n)) :=
  {i | Fin.addCases (· ∈ A) (· ∈ B) i}

@[simp] theorem left_parts (A : Set (Fin m)) (B : Set (Fin n)) :
    L n (bothParts A B) = A := by
  ext i
  change Fin.addCases (motive := fun _ => Prop) (· ∈ A) (· ∈ B) (Fin.castAdd n i) ↔ i ∈ A
  rw [Fin.addCases_left]

@[simp] theorem right_parts (A : Set (Fin m)) (B : Set (Fin n)) :
    R m (bothParts A B) = B := by
  ext i
  change Fin.addCases (motive := fun _ => Prop) (· ∈ A) (· ∈ B) (Fin.natAdd m i) ↔ i ∈ B
  rw [Fin.addCases_right]

def separated (U : Fin m → Set (Point d)) (V : Fin n → Set (Point d)) :=
  ∀ x, seen U x = ∅ ∨ seen V x = ∅

theorem project {T : Fin (p.1+q.1) → Set (Point d)} (s : Realizes (joinCodes p q) T) :
    Realizes p (T ∘ Fin.castAdd q.1) ∧ Realizes q (T ∘ Fin.natAdd p.1) ∧
      separated (T ∘ Fin.castAdd q.1) (T ∘ Fin.natAdd p.1) := by
  obtain ⟨o,c,h,t⟩ := exact_iff.mp s
  have a x := allowed_join.mp (h x)
  refine ⟨exact_iff.mpr ⟨fun _ => o _,fun _ => c _,fun x => ?_,?_⟩,
    exact_iff.mpr ⟨fun _ => o _,fun _ => c _,fun x => ?_,?_⟩,fun x => ?_⟩
  · rcases a x with b|b
    · exact b.1
    change Allowed p (L q.1 (seen T x))
    exact (congrArg (Allowed p) b.1).mpr (empty_allowed _)
  · intro W w
    obtain ⟨x,e⟩ := t (bothParts W ∅) (allowed_join.mpr (Or.inl (by simp [w])))
    exact ⟨x,(congrArg (L q.1) e).trans (left_parts _ _)⟩
  · rcases a x with b|b
    · change Allowed q (R p.1 (seen T x))
      exact (congrArg (Allowed q) b.2).mpr (empty_allowed _)
    exact b.2
  · intro W w
    obtain ⟨x,e⟩ := t (bothParts ∅ W) (allowed_join.mpr (Or.inr (by simp [w])))
    exact ⟨x,(congrArg (R p.1) e).trans (right_parts _ _)⟩
  exact (a x).elim (fun b => Or.inr b.2) (fun b => Or.inl b.1)

variable {U : Fin p.1 → Set (Point d)} {V : Fin q.1 → Set (Point d)}

def merge (A : Fin m → Set (Point d)) (B : Fin n → Set (Point d)) :
    Fin (m+n) → Set (Point d) := Fin.addCases A B

theorem merge_prop {A : Fin m → Set (Point d)} {B : Fin n → Set (Point d)}
    {C : Set (Point d) → Prop} (u : ∀ i, C (A i)) (v : ∀ j, C (B j)) :
    ∀ i, C (merge A B i) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa [merge] using u i
  | right i => simpa [merge] using v i

theorem pack (a : Realizes p U) (b : Realizes q V) (s : separated U V)
    (z : ∃ x, seen U x = ∅ ∧ seen V x = ∅) : Realizes (joinCodes p q) (merge U V) := by
  obtain ⟨o,c,h,t⟩ := exact_iff.mp a
  obtain ⟨w,v,g,r⟩ := exact_iff.mp b
  have l (x) : L q.1 (seen (merge U V) x) = seen U x := by
    ext i
    change x ∈ merge U V (Fin.castAdd q.1 i) ↔ x ∈ U i
    simp [merge]
  have k (x) : R p.1 (seen (merge U V) x) = seen V x := by
    ext i
    change x ∈ merge U V (Fin.natAdd p.1 i) ↔ x ∈ V i
    simp [merge]
  refine exact_iff.mpr ⟨merge_prop o w,merge_prop c v,fun x => ?_,fun W u => ?_⟩
  · apply allowed_join.mpr
    rcases s x with e|e
    · exact Or.inr ⟨(l x).trans e,(congrArg (Allowed q) (k x)).mpr (g x)⟩
    exact Or.inl ⟨(congrArg (Allowed p) (l x)).mpr (h x),(k x).trans e⟩
  have nil (a : L q.1 W = ∅) (b : R p.1 W = ∅) : ∃ x, seen (merge U V) x = W := by
    obtain ⟨x,e,f⟩ := z
    exact ⟨x,split_eq ((l x).trans (e.trans a.symm)) ((k x).trans (f.trans b.symm))⟩
  rcases allowed_join.mp u with ⟨y,e⟩|⟨e,y⟩
  · obtain ⟨x,hx⟩ := t _ y
    rcases s x with j|j
    · exact nil (hx.symm.trans j) e
    exact ⟨x,split_eq ((l x).trans hx) ((k x).trans (j.trans e.symm))⟩
  obtain ⟨x,hx⟩ := r _ y
  rcases s x with j|j
  · exact ⟨x,split_eq ((l x).trans (j.trans e.symm)) ((k x).trans hx)⟩
  exact nil e (hx.symm.trans j)

#print axioms project
#print axioms pack
end NeuralCode
end
