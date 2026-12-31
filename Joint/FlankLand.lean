import FlankRead

/-! # Landing at a strictly exposed sample -/

open Set Filter Topology SweepAxis ExpSweep Width Outlet TraceCut
open scoped Classical
noncomputable section
namespace Flank

variable {I : Type} [Fintype I] {F : Family I} {s D R : Finset ℝ} {E : Finset I}
variable {x y z t p q : ℝ} {i j k l : I} {r : Bool} {A B H : Finset I}

/-- A node has a unique minimizing label at its exposed sample. This
restriction is preserved by all four moves and includes every corner. -/
def valid (F : Family I) (s : Finset ℝ) (A : Finset I) (x : ℝ) :=
  ∃ p i, regular F s p ∧ Wins F s A x p i ∧ Origin F s (flat A) x i

def graph (F : Family I) (s : Finset ℝ) :=
  (bare F s).filter fun a => valid F s a.1 a.2

theorem graph_iff : (A,x) ∈ graph F s ↔ valid F s A x := by
  refine ⟨fun w => (Finset.mem_filter.mp w).2,fun v => Finset.mem_filter.mpr ⟨?_,v⟩⟩
  obtain ⟨p,i,g,w,_⟩ := v
  exact bare_iff.mpr ⟨p,i,g,w⟩

structure Landing (F : Family I) (s : Finset ℝ) (x p : ℝ)
    (i j : I) (y : ℝ) (r : Bool) : Prop where
  falls : dip F s x p i j r
  dest : F.atK s j y
  lower : value F p j y < value F p j x
  dir : side r x y
  best : ∀ z, F.atK s j z → value F p j y ≤ value F p j z

omit [Fintype I] in
theorem dip.land (e : dip F s x p i j r) : ∃ y, Landing F s x p i j y r := by
  obtain ⟨z,g,o,w⟩ := e.2.2
  obtain ⟨y,t,b⟩ := Finset.exists_min_image (s.filter (· ∈ F.dom j)) (value F p j)
    ⟨z,Finset.mem_filter.mpr g⟩
  have yt : F.atK s j y := Finset.mem_filter.mp t
  have l := (b z (Finset.mem_filter.mpr g)).trans_lt o
  exact ⟨y,e,yt,l,same_side g.2 yt.2 o l w,fun z m => b z (Finset.mem_filter.mpr m)⟩

def safeFor (F : Family I) (s : Finset ℝ) (x p : ℝ) (j : I) (y : ℝ)
    (r : Bool) (k : I) :=
  ∀ z, F.atK s k z → value F p j y < value F p k z ∧
    (side r x z → value F p j x ≤ value F p k z)

omit [Fintype I] in
theorem Landing.equal (a : Landing F s x p i j y r) :
    value F p j x = value F p i x := by simp [value,a.falls.2.1]

omit [Fintype I] in
theorem Landing.respects (a : Landing F s x p i j y r)
    (w : Wins F s A x p i) (h : k ∈ A) : safeFor F s x p j y r k := by
  intro z q
  have l := a.equal.trans_le (w.2.2 k h z q)
  exact ⟨a.lower.trans_le l,fun _ => l⟩

omit [Fintype I] in
theorem Landing.stays (a : Landing F s x p i j y r)
    (e : tied F s x (F.f i x) k) (none : ¬escape F s x p i k) :
    safeFor F s x p j y r k := by
  intro z q
  have h : value F p j x ≤ value F p k z := by
    rw [a.equal,show value F p i x = value F p k x by simp [value,e.2]]
    exact le_of_not_gt fun v => none ⟨e.1,e.2,z,q,v⟩
  exact ⟨a.lower.trans_le h,fun _ => h⟩

omit [Fintype I] in
theorem Landing.opposite (a : Landing F s x p i j y r)
    (b : Landing F s x p i k z (!r)) (d : value F p j y < value F p k z) :
    safeFor F s x p j y r k := by
  intro t q
  refine ⟨d.trans_le (b.best _ q),fun g => ?_⟩
  rw [a.equal,←b.equal]
  exact b.falls.excludes (by simpa using g) q.2


omit [Fintype I] in
theorem between_side (d : side r x y) (u : z ∈ Ioo x y ∨ z ∈ Ioo y x) : side r x z := by
  cases r
  · rcases u with l|l
    · exact ((show y < x from d).not_ge (l.1.trans l.2).le).elim
    exact l.2
  rcases u with l|l
  · exact l.1
  exact ((show x < y from d).not_ge (l.1.trans l.2).le).elim

omit [Fintype I] in
theorem Landing.arrive (a : Landing F s x p i j y r)
    (u : regular F s p) (m : j ∈ B)
    (t : ∃ k ∈ B, k ≠ j ∧ tied F s x (F.f j x) k)
    (safe : ∀ k ∈ B, k ≠ j → safeFor F s x p j y r k) :
    valid F s B y ∧ Passage F s x j B y r := by
  have win : Wins F s B y p j := by
    refine ⟨m,a.dest,?_⟩
    intro k l z g
    rcases eq_or_ne k j with rfl|n
    · exact a.best z g
    exact (safe k l n z g).1.le
  have origin : Origin F s (flat B) y j := by
    rw [Origin,flat_used]
    exact ⟨m,a.dest,fun k h d g => (sub_lt_sub_iff_right _).mp (safe k h d y g).1⟩
  refine ⟨⟨p,j,u,win,origin⟩,a.falls.1,a.dir,origin,t,?_⟩
  intro z l g k b n q
  have w := closer a.falls.1 a.dest a.lower g
  exact (sub_lt_sub_iff_right _).mp (w.trans_le ((safe _ b n _ ⟨l,q⟩).2 (between_side a.dir g)))
end Flank
end

#print axioms Flank.graph_iff
#print axioms Flank.dip.land
#print axioms Flank.Landing.equal
#print axioms Flank.Landing.respects
#print axioms Flank.Landing.stays
#print axioms Flank.Landing.opposite
#print axioms Flank.between_side
#print axioms Flank.Landing.arrive
