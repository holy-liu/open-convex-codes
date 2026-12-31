import FlankLand

/-! # Sending, carrying and replacing a support label -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}

abbrev Point (I : Type) := Finset I × ℝ
abbrev Box (I : Type) := (Finset I × ℝ) × Bool
def single (a : Point I) := ∃ i, a.1 = {i}

def mails (F : Family I) (s : Finset ℝ) (E : Finset I)
    (a : Point I) (b : Box I) :=
  valid F s b.1.1 b.1.2 ∧ ∃ j, Passage F s a.2 j b.1.1 b.1.2 b.2 ∧
    content F s E a.2 j b.2 a.1 b.1.1

theorem mails.unique {a b : Point I} {z : Box I}
    (f : mails F s E a z) (g : mails F s E b z) : a = b := by
  obtain ⟨_,j,d,h⟩ := f
  obtain ⟨_,k,e,w⟩ := g
  obtain ⟨rfl,m⟩ := d.unique e
  rw [←m] at w
  exact Prod.ext (h.unique w) m

theorem mails.large {a : Point I} {b : Box I} (f : mails F s E a b) :
    b.1 ∈ graph F s ∧ ¬single b.1 := by
  obtain ⟨v,j,d,h⟩ := f
  refine ⟨graph_iff.mpr v,?_⟩
  rintro ⟨l,k⟩
  have w := d.origin.1
  rw [flat_used,Finset.mem_coe,k,Finset.mem_singleton] at w
  obtain ⟨i,a,n,_⟩ := d.contact
  rw [k,Finset.mem_singleton] at a
  exact n (a.trans w.symm)

structure Source (F : Family I) (s : Finset ℝ) (A : Finset I) (x p : ℝ) (i : I) : Prop where
  reg : regular F s p
  win : Wins F s A x p i
  uniq : Origin F s (flat A) x i

def calm (F : Family I) (s : Finset ℝ) (E : Finset I) (x p : ℝ) (i : I) :=
  ¬∃ j ∈ E, escape F s x p i j

omit [Fintype I] in
theorem Source.claim (a : Source F s A x p i) (e : calm F s E x p i) :
    eligible F s E x (F.f i x) i := by
  refine ⟨rfl,p,a.reg,⟨rfl,a.win.2.1,?_⟩,e⟩
  rintro j (rfl : j = i) y q
  exact a.win.2.2 _ a.win.1 _ q

omit [Fintype I] in
theorem Source.only (a : Source F s A x p i) (m : k ∈ A)
    (t : tied F s x (F.f i x) k) : k = i := by
  have z := a.uniq
  rw [Origin,flat_used] at z
  exact of_not_not fun n => (z.2.2 k m n t.1).ne t.2.symm

omit [Fintype I] in
theorem eligible.contact (a : eligible F s E x t k) : tied F s x t k := by
  obtain ⟨d,p,_,w,_⟩ := a
  exact ⟨w.2.1,d⟩

theorem Source.read (a : Source F s A x p i) (e : calm F s E x p i)
    (l : Landing F s x p i j y r)
    (support : ∀ k, ¬tied F s x (F.f i x) k → (k ∈ A ↔ k ∈ B))
    (u : i ∉ B → ∀ k, eligible F s E x (F.f i x) k → k = i)
    (o : ∀ k ∈ B, k ≠ j → eligible F s E x (F.f i x) k → earlier r i k) :
    content F s E x j r A B := by
  have h := l.falls.to_escape
  have n := omitted a.win h
  rw [content,if_neg (show j ∉ E from fun a => e ⟨j,a,h⟩),l.falls.2.1]
  refine ⟨i,⟨fun w => n (w ▸ (show i ∈ A from a.win.1)),a.claim e,u,o⟩,?_⟩
  intro k
  constructor
  · intro m
    by_cases eq : k = i
    · exact .inl eq
    have t := fun z => eq (a.only m z)
    exact .inr ⟨(support k t).mp m,t⟩
  rintro (rfl|⟨v,t⟩)
  · exact a.win.1
  exact (support _ t).mpr v

theorem Source.send (a : Source F s A x p i) (e : calm F s E x p i ∨ j ∈ E)
    (l : Landing F s x p i j y r) :
    mails F s E (A,x) ((insert j A,y),r) := by
  have n := omitted a.win l.falls.to_escape
  have h : i ≠ j := fun w => n (w ▸ (show i ∈ A from a.win.1))
  have m := l.arrive a.reg (Finset.mem_insert_self _ A)
    ⟨i,Finset.mem_insert_of_mem a.win.1,h,a.win.2.1,l.falls.2.1.symm⟩
    (fun k b c => l.respects a.win ((Finset.mem_insert.mp b).resolve_left c))
  refine ⟨m.1,j,m.2,?_⟩
  rcases e with d|d
  · apply a.read d l
    · intro k z
      refine ⟨fun b => Finset.mem_insert_of_mem b,fun b =>
        (Finset.mem_insert.mp b).resolve_left ?_⟩
      rintro rfl
      exact z ⟨l.falls.1,l.falls.2.1⟩
    · exact fun b => (b (Finset.mem_insert_of_mem a.win.1)).elim
    intro k b g y
    rw [a.only ((Finset.mem_insert.mp b).resolve_left g) y.contact]
    exact earlier.self _ _
  change content F s E x j r A (insert j A)
  rw [content,if_pos d,Finset.erase_insert n]

/-- One extra label may be carried, provided its order in the eligible
part of the packet selects the correct source. -/
theorem Source.carry (a : Source F s A x p i) (e : calm F s E x p i)
    (l : Landing F s x p i j y r)
    (t : tied F s x (F.f i x) k) (w : safeFor F s x p j y r k)
    (u : eligible F s E x (F.f i x) k → earlier r i k) :
    mails F s E (A,x) ((insert j (insert k A),y),r) := by
  have n := omitted a.win l.falls.to_escape
  have h : i ≠ j := fun w => n (w ▸ (show i ∈ A from a.win.1))
  have m := l.arrive a.reg (Finset.mem_insert_self _ (insert k A))
    ⟨i,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem a.win.1),
      h,a.win.2.1,l.falls.2.1.symm⟩ (by
      intro z b c
      rcases Finset.mem_insert.mp ((Finset.mem_insert.mp b).resolve_left c) with rfl|h
      · exact w
      exact l.respects a.win h)
  refine ⟨m.1,j,m.2,a.read e l ?_ ?_ ?_⟩
  · intro z b
    refine ⟨fun m => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m),fun v => ?_⟩
    rcases Finset.mem_insert.mp v with rfl|v
    · exact (b ⟨l.falls.1,l.falls.2.1⟩).elim
    exact (Finset.mem_insert.mp v).resolve_left fun h => b (h.symm ▸ t)
  · exact fun n => (n (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem a.win.1))).elim
  intro z v b q
  rcases Finset.mem_insert.mp ((Finset.mem_insert.mp v).resolve_left b) with rfl|m
  · exact u q
  rw [a.only m q.contact]
  exact earlier.self _ _
end Flank
end

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}

/-- When the eligible label is unique, it need not be in the destination
support. The opposite obstruction takes its place. -/
theorem Source.swap (a : Source F s A x p i) (e : calm F s E x p i)
    (l : Landing F s x p i j y r) (n : k ≠ j)
    (t : tied F s x (F.f i x) k) (w : safeFor F s x p j y r k)
    (u : ∀ z, eligible F s E x (F.f i x) z → z = i) :
    mails F s E (A,x) ((insert j (insert k (A.erase i)),y),r) := by
  have m := l.arrive a.reg (Finset.mem_insert_self _ (insert k (A.erase i)))
    ⟨k,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      n,t.1,t.2.trans l.falls.2.1.symm⟩ (by
      intro z b c
      rcases Finset.mem_insert.mp ((Finset.mem_insert.mp b).resolve_left c) with rfl|h
      · exact w
      exact l.respects a.win (Finset.mem_erase.mp h).2)
  refine ⟨m.1,j,m.2,a.read e l ?_ (fun _ => u) ?_⟩
  · intro z b
    refine ⟨fun m => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨?_,m⟩)),fun v => ?_⟩
    · rintro rfl
      exact b ⟨a.win.2.1,rfl⟩
    rcases Finset.mem_insert.mp v with rfl|v
    · exact (b ⟨l.falls.1,l.falls.2.1⟩).elim
    rcases Finset.mem_insert.mp v with rfl|v
    · exact (b t).elim
    exact (Finset.mem_erase.mp v).2
  intro z _ _ q
  rw [u _ q]
  exact earlier.self _ _

omit [Fintype I] in
theorem Landing.distinct (a : Landing F s x p i j y r)
    (b : Landing F s x p i k z (!r)) : j ≠ k ∧ y ≠ z := by
  constructor
  · rintro rfl
    exact a.dir.disjoint (same_side b.dest.2 a.dest.2 b.lower a.lower b.dir)
  rintro rfl
  exact a.dir.disjoint b.dir

omit [Fintype I] in
theorem Landing.either (a : Landing F s x p i j y false)
    (b : Landing F s x p i k z true) (u : regular F s p) :
    value F p j y < value F p k z ∨ value F p k z < value F p j y :=
  lt_or_gt_of_ne (u _ _ _ _ a.dest b.dest (a.distinct b).2)
end Flank
end

#print axioms Flank.mails.unique
#print axioms Flank.mails.large
#print axioms Flank.Source.claim
#print axioms Flank.Source.only
#print axioms Flank.eligible.contact
#print axioms Flank.Source.read
#print axioms Flank.Source.send
#print axioms Flank.Source.carry
#print axioms Flank.Source.swap
#print axioms Flank.Landing.distinct
#print axioms Flank.Landing.either
