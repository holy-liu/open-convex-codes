import BoardWorld

/-! # Finite word constraints shared by all input lengths -/
namespace GridCode.Board
open Pen Model Set
open scoped Classical
variable {J T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Instrument E} {k : J → ℕ} {s : Size k} {r : Rules J T} {S : TestSet}
    {U : Panel (Name J T) E}

abbrev Word (B : Type) := B → Prop

def blank (B : Type) : Word B := fun _ => False

structure Template (B H : Type) where
  first : Word B → Word H → Prop
  follows : Word B → Word H → Word H → Prop
  last : Word B → Word H → Prop
  cover : Set (Word B) → Prop

variable {B H : Type} {e : ℕ}

def Template.Legal (A : Template B H) (e : ℕ) (b : Word B)
    (g : Fin (e+1) → Word H) : Prop :=
  A.first b (g 0) ∧ (∀ i : Fin e, A.follows b (g i.castSucc) (g i.succ)) ∧
    A.last b (g (Fin.last e))

structure Drawing (A : Template B H) (e : ℕ) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  b : E → Word B
  g : E → Fin (e+1) → Word H
  reg : ∀ t, Region (fun x => b x t)
  reg' : ∀ j t, Region (fun x => g x j t)
  outside : ∃ x, b x = blank B ∧ g x = fun _ => blank H
  legal : ∀ x, A.Legal e (b x) (g x)
  all : A.cover (Set.range b)

abbrev Base (J T : Type) (S : TestSet) := (↥S × Bool) ⊕ (Name J T × Shift)
abbrev Slot := Option Bool × Shift

def mainWord (s : Size k) (S : TestSet) (a : Run k r) (p : Large) : Word (Base J T S)
  | .inl (h,u) => Sign u (h.val p)
  | .inr (l,u) => shade (mainField s a l) u p.1.1

def slotWord (s : Size k) (i : J) (j : ℕ) (p : Large) : Word Slot :=
  fun l => shade (slotField s i j l.1) l.2 p.1.1

def covers (s : Size k) (S : TestSet) (bs : Set (Word (Base J T S))) : Prop :=
  ∀ p : Large, ∃ b ∈ bs, (∀ h : ↥S, ∀ u, b (.inl (h,u)) ↔ Sign u (h.val p)) ∧
    (b (.inr (carrier,.base)) ↔ shade (Thin s.d) .base p.1.1)

def spec (s : Size k) (S : TestSet) (r : Rules J T) (i : J) : Template (Base J T S) Slot where
  first b u := ∃ (p : Large) (a : Run k r), b = mainWord s S a p ∧ u = slotWord s i 0 p
  follows b u v := ∃ (p : Large) (a : Run k r) (j : ℕ), b = mainWord s S a p ∧
    u = slotWord s i j p ∧ v = slotWord s i (j+1) p
  last b u := ∃ (p : Large) (a : Run k r) (j : ℕ), b = mainWord s S a p ∧
    u = slotWord s i j p ∧ r.goal (a.val (k i ^ j))
  cover := covers s S

theorem Template.Legal.slot {i : J} {b : Word (Base J T S)} {g : Fin (e+1) → Word Slot}
    (h : (spec s S r i).Legal e b g) (l : Fin (e+1)) :
    ∃ (p : Large) (a : Run k r) (j : ℕ), b = mainWord s S a p ∧ g l = slotWord s i j p := by
  induction l using Fin.cases with
  | zero =>
    obtain ⟨v,a,c,d⟩ := h.1
    exact ⟨v,a,0,c,d⟩
  | succ t =>
    obtain ⟨v,a,j,c,_,d⟩ := h.2.1 t
    exact ⟨v,a,j+1,c,d⟩

theorem region_sign (h : Dual Large) (b : Bool) : Region (fun p => Sign b (h p)) := by
  have c := h.continuous_of_finiteDimensional
  cases b
  · exact ⟨isOpen_lt c continuous_const,convex_halfSpace_lt h.isLinear _⟩
  · exact ⟨isOpen_lt continuous_const c,convex_halfSpace_gt h.isLinear _⟩

noncomputable def root : Large →ₗ[ℝ] Space :=
  (LinearMap.fst ℝ Space ℝ).comp (LinearMap.fst ℝ (Space × ℝ) ℝ)

theorem shade_zero (Q : Field) (u : Shift) : ¬ shade Q u 0 := by
  intro a
  have g := a.1
  rw [map_zero] at g
  exact lt_irrefl _ g

theorem draw {i : J} (h : Good k r i e) (s : Size k) (S : TestSet) :
    Nonempty (Drawing (spec s S r i) e Large) := by
  obtain ⟨a,ok⟩ := h
  refine ⟨⟨mainWord s S a,fun p t => slotWord s i t.val p,?_,?_,?_,?_,?_⟩⟩
  · rintro (⟨h,b⟩|⟨t,u⟩)
    · exact region_sign h.val b
    · exact (shade_geom (main_geom s a t) u).pull root
  · rintro l ⟨b,t⟩
    exact (shade_geom (slot_geom s i l b) t).pull root
  · refine ⟨0,?_,?_⟩
    · funext t
      apply eq_false
      rcases t with ⟨h,b⟩|⟨l,u⟩
      · cases b <;> simp [mainWord,Sign]
      · exact shade_zero _ _
    · funext t l
      exact eq_false (shade_zero _ _)
  · intro p
    exact ⟨⟨p,a,rfl,rfl⟩,fun t => ⟨p,a,t.val,rfl,rfl,rfl⟩,⟨p,a,e,rfl,rfl,ok⟩⟩
  · intro p
    exact ⟨_,⟨p,rfl⟩,fun _ _ => Iff.rfl,Iff.rfl⟩

#print axioms draw
end GridCode.Board
