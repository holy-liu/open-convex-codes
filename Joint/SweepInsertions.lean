import SweepLimits

/-! # The first pass allows marked insertions -/
open GridCode.Board Set Filter TailLimits
open scoped Classical
noncomputable section
namespace RelayBoard
open Quiet
variable {P W J T : Type} {q H : ℕ} {k : J → ℕ} {r : Rules J T}
namespace Sweep
variable (a : Sweep P W q k r H)

def Early (N : ℕ) : Set W := {w |
  (∀ᶠ t in atTop, w ∈ (a.sys t).cold N) ∨
  ∃ (U : Set P) (_ : Nonempty U) (m d : U → ℕ) (x : U → Cell T),
    Regular q k H m d ∧ Feasible q k r m d x ∧ First (series a.sys m d x w) }

def Late (bad : T → Prop) : Set W := {w |
  ∃ (U : Set P) (_ : Nonempty U) (m d : U → ℕ) (x : U → Cell T),
    Regular q k H m d ∧ Fits bad q k r m d x ∧ Last (series a.sys m d x w) }

theorem split_table (bad : T → Prop) (N : ℕ) :
    a.TableAt bad N = a.Early N ∪ a.Late bad := by
  ext w
  constructor
  · rintro (u|⟨U,v,m,d,x,e,y⟩)
    · exact Or.inl (Or.inl u)
    rcases y with y|y
    · exact Or.inl (Or.inr ⟨U,v,m,d,x,e,y⟩)
    exact Or.inr ⟨U,v,m,d,x,e,y⟩
  rintro ((u|⟨U,v,m,d,x,e,y⟩)|⟨U,v,m,d,x,e,y⟩)
  · exact Or.inl u
  · exact Or.inr ⟨U,v,m,d,x,e,Or.inl y⟩
  exact Or.inr ⟨U,v,m,d,x,e,Or.inr y⟩

variable [Finite P] [Finite J]

theorem early_one (h : Separate q k) {N : ℕ} {w : W}
    (y : w ∈ a.Early N) (L : Layout q k r) (B : ℕ) :
    ∃ V D, Extension h L V ∧ Keeps L V B ∧
      ∀ᶠ t in atTop, ∀ Z, Keeps V Z D → w ∈ (a.sys t).seen N Z := by
  rcases y with y|⟨U,f,m,d,x,e,g,z⟩
  · exact ⟨L,0,.refl,fun _ _ => rfl,y.mono fun t j Z _ => (a.sys t).fixed _ Z j⟩
  obtain ⟨C,c⟩ := eventually_atTop.mp z
  obtain ⟨j,V,b,u,v,l⟩ := realise h L e.above e.pos g (B+C+(a.sys 0).limit N)
  obtain ⟨D,rD⟩ := uniform_bound (along m d j)
  refine ⟨V,D,u,fun n hn => v n (by omega),?_⟩
  filter_upwards [c j (by omega)] with t y
  intro Z p
  apply (a.sys t).sound N U f (along m d j) x w y _ Z
  · intro i
    exact (p.same h (rD i)).trans (l i)
  intro i
  rw [a.limits]
  exact lt_of_lt_of_le (by omega : (a.sys 0).limit N < j)
    ((Nat.le_mul_of_pos_right _ (e.pos i)).trans (Nat.le_add_left ..))

theorem early_many (h : Separate q k) {N : ℕ}
    (L : Layout q k r) (B : ℕ) (F : Finset W) (y : ∀ w ∈ F, w ∈ a.Early N) :
    ∃ V D, Extension h L V ∧ Keeps L V B ∧
      ∀ᶠ t in atTop, ∀ Z, Keeps V Z D → ∀ w ∈ F, w ∈ (a.sys t).seen N Z := by
  induction F using Finset.induction_on with
  | empty => exact ⟨L,0,.refl,fun _ _ => rfl,Eventually.of_forall fun _ => by simp⟩
  | @insert w F _ ih =>
    obtain ⟨V,D,u,v,z⟩ := ih (fun x i => y x (Finset.mem_insert_of_mem i))
    obtain ⟨A,E,p,g,b⟩ := a.early_one h (y _ (Finset.mem_insert_self ..)) V (B+D)
    refine ⟨A,D+E,u.trans p,v.trans g (by omega),?_⟩
    filter_upwards [z,b] with t first last
    intro U e x hx
    rcases Finset.mem_insert.mp hx with rfl|f
    · exact last U (fun n hn => e n (by omega))
    exact first U (fun n hn => (e n (by omega)).trans (g n (by omega))) x f

end Sweep
end RelayBoard
end
#print axioms RelayBoard.Sweep.early_many

/-! # The second pass preserves the threshold set after the first pass -/
open GridCode.Board Set Filter TailLimits
open scoped Classical
noncomputable section
namespace RelayBoard
open Quiet
variable {P W J T : Type} {q H : ℕ} {k : J → ℕ} {r : Rules J T}
namespace Sweep
variable (a : Sweep P W q k r H)

variable [Finite P] [Finite J]

theorem late_one (h : Separate q k) {bad : T → Prop} {w : W}
    (y : w ∈ a.Late bad) (N : ℕ) :
    ∀ᶠ t in atTop, ∀ (L : Layout q k r) (B M : ℕ), CleanFrom bad M L →
      ∃ V D, Extension h L V ∧ Keeps L V B ∧ CleanFrom bad M V ∧
        ∀ Z, Keeps V Z D → w ∈ (a.sys t).seen N Z := by
  obtain ⟨U,f,m,d,x,e,g,z⟩ := y
  filter_upwards [z] with t u
  intro L B M cl
  obtain ⟨C,c⟩ := eventually_atTop.mp u
  obtain ⟨j,V,b,w1,v,o,l⟩ :=
    insert_pattern h L cl e.above e.pos g (B+C+(a.sys t).limit N)
  obtain ⟨D,rD⟩ := uniform_bound (along m d j)
  refine ⟨V,D,w1,fun n hn => v n (by omega),o,?_⟩
  intro Z p
  apply (a.sys t).sound N U f (along m d j) x w (c j (by omega)) _ Z
  · intro i
    exact (p.same h (rD i)).trans (l i)
  intro i
  exact lt_of_lt_of_le (by omega : (a.sys t).limit N < j)
    ((Nat.le_mul_of_pos_right _ (e.pos i)).trans (Nat.le_add_left ..))

theorem late_many (h : Separate q k) {bad : T → Prop} (N : ℕ)
    (F : Finset W) (y : ∀ w ∈ F, w ∈ a.Late bad) :
    ∀ᶠ t in atTop, ∀ (L : Layout q k r) (B M : ℕ), CleanFrom bad M L →
      ∃ V D, Extension h L V ∧ Keeps L V B ∧ CleanFrom bad M V ∧
        ∀ Z, Keeps V Z D → ∀ w ∈ F, w ∈ (a.sys t).seen N Z := by
  induction F using Finset.induction_on with
  | empty =>
    exact Eventually.of_forall fun _ L _ _ cl => ⟨L,0,.refl,fun _ _ => rfl,cl,by simp⟩
  | @insert w F _ ih =>
    filter_upwards [ih (fun x i => y x (Finset.mem_insert_of_mem i)),
      a.late_one h (y _ (Finset.mem_insert_self ..)) N] with t first last
    intro L B M cl
    obtain ⟨V,D,u,v,o,z⟩ := first L B M cl
    obtain ⟨A,E,p,g,q,b⟩ := last V (B+D) M o
    refine ⟨A,D+E,u.trans p,v.trans g (by omega),q,?_⟩
    intro U e x hx
    rcases Finset.mem_insert.mp hx with rfl|f
    · exact b U (fun n hn => e n (by omega))
    exact z U (fun n hn => (e n (by omega)).trans (g n (by omega))) x f

variable [Finite W] [Finite T]

theorem saturate (h : Separate q k) {C N : ℕ} (s : a.Stable C)
    (l : (a.sys 0).capture (farBound q H C) ≤ N)
    (L : Layout q k r) (B : ℕ) {bad : T → Prop} {M : ℕ} (cl : CleanFrom bad M L) :
    ∃ R, ∀ᶠ t in atTop, ∃ V, Extension h L V ∧ Keeps L V B ∧ CleanFrom bad R V ∧
      (a.sys t).seen N V = a.TableAt bad N := by
  let f := (a.Early N).toFinite
  let g := (a.Late bad).toFinite
  obtain ⟨V,D,p,u,z⟩ := a.early_many (N := N) h L B f.toFinset
    (fun _ v => f.mem_toFinset.mp v)
  obtain ⟨R,r0⟩ := later cl p
  refine ⟨R,?_⟩
  filter_upwards [z,a.late_many (bad := bad) h N g.toFinset (fun _ v => g.mem_toFinset.mp v),
    a.upper h s l bad R] with t y a1 a2
  obtain ⟨Z,_,e,v,c,w⟩ := a1 V (B+D) R r0
  refine ⟨Z,p.trans e,u.trans v (by omega),c,Subset.antisymm (a2 Z c) ?_⟩
  rw [a.split_table]
  rintro j (x|x)
  · exact y Z (fun n hn => v n (by omega)) j (f.mem_toFinset.mpr x)
  exact w Z (fun _ _ => rfl) j (g.mem_toFinset.mpr x)

end Sweep
end RelayBoard
end
#print axioms RelayBoard.Sweep.late_many
#print axioms RelayBoard.Sweep.saturate

/-! # The discrete part of the test ranges over finite objects -/
open GridCode.Board Set Filter TailLimits
open scoped Classical
noncomputable section
namespace RelayBoard
open Quiet
variable {P W J T : Type} {q H : ℕ} {k : J → ℕ} {r : Rules J T}
namespace Sweep
variable (a : Sweep P W q k r H)

def Accepted (bad : T → Prop) (w : W) (y : Frames P W T q H) :=
  let m := fun i => (y.2.1 i).val
  let d := fun i => (y.2.2.1 i).val
  let x := y.2.2.2.1
  let p := series a.sys m d x w
  Nonempty y.1 ∧ y.2.2.2.2 = w ∧ Regular q k H m d ∧
  (((∀ i, ∃ t : Table k r (startBound q H),
      ∀ j, Parallel m d i j → t.sheet.draw q (m j) = x j) ∧ First p) ∨
    ((∀ i, ∃ t : Table k r (startBound q H), TableSafe bad t ∧
      ∀ j, Parallel m d i j → t.sheet.draw q (m j) = x j) ∧ Last p))

theorem bounded_formula (bad : T → Prop) (w : W) (N : ℕ) :
    w ∈ a.TableAt bad N ↔
      (∀ᶠ t in atTop, w ∈ (a.sys t).cold N) ∨ ∃ y, a.Accepted bad w y := by
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨U,f,m,d,x,e,v⟩
    refine ⟨⟨U,fun i => ⟨m i,Nat.lt_succ_of_le (e.small i)⟩,
      fun i => ⟨d i,Nat.lt_succ_of_le (e.step i)⟩,x,w⟩,f,rfl,e,?_⟩
    rcases v with ⟨g,y⟩|⟨g,y⟩
    · exact Or.inl ⟨(feasible_iff_tables e.small).mp g,y⟩
    exact Or.inr ⟨(fits_iff_tables e.small).mp g,y⟩
  rintro ⟨⟨U,m,d,x,w'⟩,f,_,e,v⟩
  refine ⟨U,f,fun i => (m i).val,fun i => (d i).val,x,e,?_⟩
  rcases v with ⟨g,y⟩|⟨g,y⟩
  · exact Or.inl ⟨(feasible_iff_tables e.small).mpr g,y⟩
  exact Or.inr ⟨(fits_iff_tables e.small).mpr g,y⟩

end Sweep
end RelayBoard
end
#print axioms RelayBoard.Sweep.bounded_formula

