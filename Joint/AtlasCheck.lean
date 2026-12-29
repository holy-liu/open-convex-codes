import LiftSegment

/-! # Recovering all geometric tests without a global solution

Each word is read from some freely coloured board. Different points may
use different boards, since the tests in the coverage axiom do not see
the colours. This does not assert that the patchwork is a convex drawing.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open TransferCE ExactRequest UniformCodes Set
open scoped Classical
noncomputable section
namespace LocalGuard
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {s : Size k} {S : TestSet} {i : J}
  {e : ℕ} {D : Dirs} {R : ℝ} {C : Set (Joint J T S e)}

abbrev template (T : Type) (s : Size k) (S : TestSet) (i : J) :=
  tailSpec s S (freeRules J T) i (fun _ => False)

structure Atlas (s : Size k) (i : J) (f : Tri → Large) (r : Rules J T)
    (C : Set (Joint J T S e)) : Prop where
  realize : ∀ w ∈ C, ∃ (a : Run k (freeRules J T)), ∃ x, whole s S i f e a 0 x = w
  cover : ∀ x, ∃ a : Run k (freeRules J T), whole s S i f e a 0 x ∈ C
  safe : ∀ w ∈ C, Guards r w

theorem Atlas.covers (v : Atlas s i (clip D R) r C)
    (g : Chart (freeRules J T) s S i (fun _ => False) D R) :
    (template T s S i).cover (Prod.fst '' C) := by
  obtain ⟨a,_⟩ := v.cover 0
  obtain ⟨b,bx,_⟩ := g e a 0 trivial (fun _ _ h => h)
  have h : Board.covers s S (strip '' range b.b) := b.all
  have switch (p : Large) (l : coverPoint s S (strip '' range b.b) p) :
      coverPoint s S (strip '' (Prod.fst '' C)) p := by
    obtain ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,sign,car⟩ := l
    rw [bx] at sign car
    obtain ⟨c,m⟩ := v.cover x
    exact ⟨_,⟨_,⟨_,m,rfl⟩,rfl⟩,sign,car⟩
  constructor
  · intro u a l b k c x
    obtain ⟨p,t,w⟩ := h.triple u a l b k c x
    exact ⟨p,switch p t,w⟩
  intro u a
  obtain ⟨p,t,w⟩ := h.sun u a
  exact ⟨p,switch p t,w⟩

variable [Fintype J] [Fintype T]

theorem Atlas.blank (v : Atlas s i (clip D R) r C) :
    parse (B J T S) Slot e [] ∈ C := by
  obtain ⟨a,m⟩ := v.cover (R,0,0)
  have z : clip D R (R,0,0) = 0 := by simp [clip]
  convert m using 1
  refine Prod.ext ?_ ?_
  · funext t
    simp only [parse,baseList,List.not_mem_nil,whole,z]
    symm
    apply eq_false
    rcases t with _|⟨h,b⟩|⟨l,u⟩
    · simp [raised]
    · cases b <;> simp [raised,mainWord,Sign]
    · exact shade_zero _ _
  funext t l
  simp only [parse,unitList,List.not_mem_nil,whole,slots,z]
  exact (eq_false (shade_zero _ _)).symm

structure Checked (s : Size k) (i : J) (r : Rules J T) (C : Set (Joint J T S e)) : Prop where
  legal : (template T s S i).Valid e (serial C)
  guard : ∀ l ∈ [] :: serial C, Guards r (parse (B J T S) Slot e l)

theorem Atlas.check (v : Atlas s i (clip D R) r C)
    (g : Chart (freeRules J T) s S i (fun _ => False) D R) : Checked s i r C := by
  have rev (l) (h : l ∈ [] :: serial C) : parse (B J T S) Slot e l ∈ C := by
    rcases List.mem_cons.mp h with rfl|m
    · exact v.blank
    exact of_decide_eq_true (List.mem_filter.mp m).2
  refine ⟨⟨?_,?_⟩,fun l h => v.safe _ (rev l h)⟩
  · intro l h
    obtain ⟨a,x,hx⟩ := v.realize _ (rev l h)
    change (template T s S i).Legal e (parse (B J T S) Slot e l).1 (parse (B J T S) Slot e l).2
    rw [← hx]
    exact ⟨⟨_,a,0,rfl,rfl,fun _ _ h => h⟩,fun j => ⟨_,a,j.val,rfl,rfl,rfl⟩,
      ⟨_,a,e,rfl,rfl,trivial⟩⟩
  suffices {b | ∃ l ∈ ([] :: serial C), baseList (B J T S) l = b} = Prod.fst '' C from
    this.symm ▸ v.covers g
  ext b
  constructor
  · rintro ⟨l,h,rfl⟩
    exact ⟨_,rev l h,rfl⟩
  rintro ⟨w,m,rfl⟩
  obtain ⟨l,h,t⟩ := rep w
  exact ⟨l,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h,decide_eq_true (t.symm ▸ m)⟩),
    congrArg Prod.fst t⟩

end LocalGuard
end
#print axioms LocalGuard.Atlas.check
