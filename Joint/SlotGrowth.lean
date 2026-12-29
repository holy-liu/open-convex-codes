import IdentityBlock

/-! # Column equality can be checked on the abstract atlas -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice ExteriorGeometry FullImage Stencil RationalSetup
open NeuralCode Incidence Set
noncomputable section
namespace SlotCount
variable {S : TestSet} {e C : ℕ} {D : Dirs} {R : ℝ} {s : Size ExactBoard.k}

theorem same_card {ι A B : Type} {f : ι → A} {g : ι → B}
    (h : ∀ i j, f i = f j ↔ g i = g j) :
    (Set.range f).ncard = (Set.range g).ncard := by
  classical
  choose r k using (show ∀ a : Set.range f, ∃ i, f i = a.val from fun a => a.property)
  apply Set.ncard_congr (fun a v => g (r ⟨a,v⟩))
  · exact fun a v => ⟨r ⟨a,v⟩,rfl⟩
  · intro a b ha hb t
    exact (k ⟨a,ha⟩).symm.trans (((h _ _).mpr t).trans (k ⟨b,hb⟩))
  · rintro _ ⟨i,rfl⟩
    exact ⟨f i,⟨i,rfl⟩,(h _ _).mp (k ⟨f i,⟨i,rfl⟩⟩)⟩

theorem cap_range {ι B : Type} [Finite ι] (g : ι → B) :
    (Set.range g).ncard ≤ Nat.card ι := by
  rw [← Set.image_univ,← Set.ncard_univ]
  exact Set.ncard_image_le

variable {p : Instance} {U : Set (ExactBoard.Pattern S e)}

def act (w : ExactBoard.Print U p) (l : ExactBoard.Label S e) :=
  incidence p (w.pick l)

theorem equal_on (w : ExactBoard.Print U p) (i j : Fin p.1) :
    incidence p i = incidence p j ↔
    ∀ u ∈ U, ExactBoard.has u (w.label i) ↔ ExactBoard.has u (w.label j) := by
  rw [distinguish,Incidence.same]
  constructor
  · intro f u h
    obtain ⟨L,g,t⟩ := w.full u h
    rw [← t,← t]
    rcases List.mem_cons.mp g with rfl|m
    · simp
    exact f L m
  intro f L m
  obtain ⟨u,g,t⟩ := w.sound L (List.mem_cons_of_mem _ m)
  exact (t i).trans ((f u g).trans (t j).symm)

theorem act_eq (w : ExactBoard.Print U p) (a b : ExactBoard.Label S e) :
    act w a = act w b ↔ ∀ u ∈ U, ExactBoard.has u a ↔ ExactBoard.has u b := by
  rw [act,act,equal_on w,w.pick_ok,w.pick_ok]

theorem total (w : ExactBoard.Print U p) :
    Set.range (incidence p) = Set.range (act w) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    refine ⟨w.label i,(equal_on w _ _).mpr ?_⟩
    rw [w.pick_ok]
    intro u _
    exact Iff.rfl
  rintro _ ⟨a,rfl⟩
  exact ⟨w.pick a,rfl⟩

end SlotCount
end

/-! # Slot columns are independent of the chosen machine runs -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice ExteriorGeometry FullImage Stencil RationalSetup
open NeuralCode Incidence Set
noncomputable section
namespace SlotCount
variable {S : TestSet} {e C : ℕ} {D : Dirs} {R : ℝ} {s : Size ExactBoard.k}

def obs (s : Size ExactBoard.k) (D : Dirs) (R : ℝ) (n : ℕ) (l : Slot) :=
  fun x : Tri => slotWord s ExactBoard.i n (clip D R x) l

def history (s : Size ExactBoard.k) (D : Dirs) (R : ℝ) (e : ℕ) :=
  Set.range (fun a : Fin (e+1) × Slot => obs s D R a.1.val a.2)

variable {p : Instance}

theorem slot_eq (w : ExactBoard.Print (ExactBoard.words s S D R C e) p)
    (a : LocalGuard.Atlas s ExactBoard.i (clip D R) ExactBoard.r
        (ExactBoard.words s S D R C e)) (i j : Fin (e+1) × Slot) :
    act w (.inr i) = act w (.inr j) ↔
      obs s D R i.1.val i.2 = obs s D R j.1.val j.2 := by
  rw [act_eq]
  constructor
  · intro t
    funext x
    obtain ⟨_,g⟩ := a.cover x
    exact propext (t _ g)
  intro t u g
  obtain ⟨_,x,rfl⟩ := a.realize _ g
  exact Iff.of_eq (congrFun t x)

theorem range_bounds (w : ExactBoard.Print (ExactBoard.words s S D R C e) p)
    (a : LocalGuard.Atlas s ExactBoard.i (clip D R) ExactBoard.r
        (ExactBoard.words s S D R C e)) :
    (history s D R e).ncard ≤ columns p ∧
      columns p ≤ (history s D R e).ncard + Nat.card (ExactBoard.Main S) := by
  let f := fun i => act w (.inr i)
  let g := fun i => act w (.inl i)
  have h : (Set.range f).ncard = (history s D R e).ncard := same_card (slot_eq w a)
  rw [← h,columns,total w]
  constructor
  · exact Set.ncard_le_ncard (Set.range_subset_iff.mpr fun i => ⟨_,show act w (.inr i) = f i from rfl⟩)
  have u : Set.range (act w) ⊆ Set.range f ∪ Set.range g := by
    rintro _ ⟨i|i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
    exact Or.inl ⟨i,rfl⟩
  exact (Set.ncard_le_ncard u).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add le_rfl (cap_range g)))

end SlotCount
end
#print axioms SlotCount.range_bounds

/-! # At a late node all early columns agree with their common default -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice ExteriorGeometry FullImage Stencil RationalSetup
open NeuralCode Incidence Set
noncomputable section
namespace SlotCount
variable {S : TestSet} {e C : ℕ} {D : Dirs} {R : ℝ} {s : Size ExactBoard.k}

theorem node (h : Ready s S) (g : Rich S D) (v : Crop s S D R) (n : ℕ) :
    ∃ x : Tri, ∀ j, obs s D R j (none,.base) x ↔ j = n := by
  obtain ⟨x,p,a,b⟩ := see h g v ((2^n:ℕ):ℝ) (((2^n:ℕ):ℝ)^2)
  exact ⟨x,fun j => one_slot s _ _ j p a b⟩

theorem early {x : Tri} {n m : ℕ}
    (f : ∀ j, obs s D R j (none,.base) x ↔ j = n) (b : m + 7 ≤ n) (l : Slot) :
    obs s D R m l x = CrossReadout.dark s ExactBoard.i (clip D R x) l := by
  let u := fun j => slotWord s ExactBoard.i j (clip D R x)
  let a := CrossReadout.dark s ExactBoard.i (clip D R x)
  have v : u m = a := by
    by_contra k
    have eq (j : ℕ) (hj : n ≤ j) : u j = a := by
      by_contra z
      have t := (window s (i := ExactBoard.i) rfl z k).1
      omega
    have r := (f n).mpr rfl
    change u n _ at r
    rw [eq n le_rfl,← eq (n+1) (Nat.le_succ _)] at r
    exact Nat.succ_ne_self _ ((f (n+1)).mp r)
  exact congrFun v l

theorem overlap {N : ℕ} {e : ℕ} (x : Fin N → Tri)
    (f : ∀ i : Fin N, ∀ j, obs s D R j (none,.base) (x i) ↔ j = e+7+i.val) :
    let u := fun i : Fin N => obs s D R (e+7+i.val) (none,.base)
    (history s D R e ∩ Set.range u).ncard ≤ Nat.card Slot := by
  let u := fun i : Fin N => obs s D R (e+7+i.val) (none,.base)
  let restrict := fun H : Tri → Prop => fun i : Fin N => H (x i)
  let mask := fun l : Slot => fun i : Fin N => CrossReadout.dark s ExactBoard.i (clip D R (x i)) l
  have sub : ∀ H ∈ history s D R e ∩ Set.range u, restrict H ∈ Set.range mask := by
    rintro _ ⟨⟨⟨m,l⟩,rfl⟩,_⟩
    refine ⟨l,funext fun i => (early (m := m.val) (f i) ?_ l).symm⟩
    omega
  have inj : Set.InjOn restrict (history s D R e ∩ Set.range u) := by
    rintro _ ⟨_,⟨i,rfl⟩⟩ _ ⟨_,⟨j,rfl⟩⟩ t
    have v : u j (x i) := Eq.mp (congrFun t i) ((f i _).mpr rfl : u i (x i))
    have h := (f i _).mp v
    exact congrArg (fun n => obs s D R n (none,.base)) h.symm
  exact (Set.ncard_le_ncard_of_injOn _ sub inj).trans (cap_range mask)

end SlotCount
end

/-! # Adding positions increases the number of distinct slot columns up to a fixed loss -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice ExteriorGeometry FullImage Stencil RationalSetup
open NeuralCode Incidence Set
noncomputable section
namespace SlotCount
variable {S : TestSet} {e C : ℕ} {D : Dirs} {R : ℝ} {s : Size ExactBoard.k}

theorem twelve : Nat.card Slot ≤ 12 := by
  have t := Nat.card_le_card_of_surjective _ TraceComp.slotCatalogue.onto
  rw [Nat.card_fin] at t
  exact t

theorem more {a b : ℕ} (h : Ready s S) (g : Rich S D) (v : Crop s S D R)
    (le : a ≤ b) :
    (history s D R a).ncard + b ≤ (history s D R b).ncard + a + 18 := by
  let N := b-a-6
  let u := fun i : Fin N => obs s D R (a+7+i.val) (none,.base)
  choose x f using (fun i : Fin N => node h g v (a+7+i.val))
  have inj : Function.Injective u := by
    intro i j t
    have w : u j (x i) := Eq.mp (congrFun t (x i)) ((f i _).mpr rfl)
    have z := (f i _).mp w
    exact Fin.ext (Nat.add_left_cancel z.symm)
  have l : history s D R a ∪ Set.range u ⊆ history s D R b := by
    rintro _ (⟨⟨i,m⟩,rfl⟩|⟨j,rfl⟩)
    · exact ⟨(⟨i.val,by omega⟩,m),rfl⟩
    exact ⟨(⟨a+7+j.val,by omega⟩,none,.base),rfl⟩
  have z := Set.ncard_le_ncard l (Set.finite_range _)
  have c := Set.ncard_union_add_ncard_inter (history s D R a) (Set.range u) (Set.finite_range _)
  have i : (history s D R a ∩ Set.range u).ncard ≤ 12 :=
    (overlap (e := a) x f).trans twelve
  rw [Set.ncard_range_of_injective inj,Nat.card_fin] at c
  omega

end SlotCount
end
#print axioms SlotCount.early
#print axioms SlotCount.overlap
#print axioms SlotCount.more

