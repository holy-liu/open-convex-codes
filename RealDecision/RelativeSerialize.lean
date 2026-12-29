import RelativePanels

/-! # Lifting relative enumerations through the exact serializer -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice
open LocalReadout LastTest FullImage RationalSetup EffectiveBoard TransferCE
open FieldProgram PositiveInfo Filter Set Topology
open scoped Classical
noncomputable section
namespace RealizationDegrees
variable {A : ℕ → Prop} {J T : Type} {k : J → ℕ} {r : Rules J T} {s : Size k} {S : TestSet}
  {D : Dirs} {R : ℝ}

open ExactRequest

theorem serialize {B H : Type} [Fintype B] [Fintype H] {e d : ℕ} {K : Template B H}
    {C : Set (Both B H e)} (b : Drawing K e Tri)
    (eq : range (fun x => (b.b x,b.g x)) = C) (h : 3 ≤ d)
    (localize : ∀ i, LocalBalls A (fun x => unpack e (b.b x) (b.g x) i)) :
    ModelIn A d (emit K e C) := by
  rw [emit,if_pos (positive b eq).1]
  let π := project3 h
  let V := fun i => {x | unpack e (b.b (π x)) (b.g (π x)) i}
  have reg (i) : Region (fun y => unpack e (b.b y) (b.g y) i) := by
    unfold unpack
    rcases (ord B H e).symm i with t|⟨j,t⟩
    · exact b.reg t
    exact b.reg' j t
  refine ⟨V,⟨fun i => (reg i).1.preimage π.continuous_of_finiteDimensional,
    fun i => (reg i).2.linear_preimage π,?_⟩,fun i => open_in (localize i) h⟩
  intro w
  constructor
  · rintro ⟨l,hl,rfl⟩
    have a : parse B H e l ∈ C := by
      rcases List.mem_cons.mp hl with rfl|m
      · rw [← eq]
        obtain ⟨x,hx,gx⟩ := b.outside
        refine ⟨x,?_⟩
        change (b.b x,b.g x) = _
        rw [hx,gx]
        apply Prod.ext
        · funext z; simp [parse,baseList,blank]
        funext j z; simp [parse,unitList,blank]
      exact of_decide_eq_true (List.mem_filter.mp m).2
    rw [← eq] at a
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,rfl⟩ := FieldProgram.onto h x
    exact ⟨y,fun i => (agrees _ hx.symm i).symm⟩
  rintro ⟨x,hx⟩
  obtain ⟨l,m,t⟩ := rep (b.b (π x),b.g (π x))
  have hmem : parse B H e l ∈ C := by rw [← eq]; exact ⟨π x,t.symm⟩
  exact ⟨l,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨m,decide_eq_true hmem⟩),
    Set.ext fun i => (agrees _ t i).symm.trans (hx i).symm⟩

theorem relative_chart [Fintype J] [Fintype T] (q : Prepared s S) (hd : D ∈ pts)
    (hr : R ∈ pts) (a : Run k r) (ce : Palette A a.val) (i : J) (e N : ℕ) :
    ∀ l, LocalBalls A (fun y => unpack e (raised s S a N (clip D R y))
      (slots s i (clip D R) e y) l) := by
  intro l
  unfold unpack
  rcases (ord (B J T S) Slot e).symm l with b|⟨m,t⟩
  · exact all_base q hd hr a ce N b
  exact of_patch (patchesSlot q hd hr i m.val t)

#print axioms serialize
#print axioms relative_chart
end RealizationDegrees
end
