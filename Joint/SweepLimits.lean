import QuietInsertions

/-! # The rectangle outside two iterated limits

The first variable is the distance along a progression. The second is
a threshold. The threshold acts monotonically in one of two directions.
-/
open Filter Set
open scoped Classical
namespace TailLimits

def Rising (p : ℕ → Prop) := ∀ m n, m ≤ n → p m → p n
def Falling (p : ℕ → Prop) := ∀ m n, m ≤ n → p n → p m

def Settles (p : ℕ → Prop) := (∀ᶠ i in atTop, p i) ∨ ∀ᶠ i in atTop, ¬p i

theorem settles_rising {p} (h : Rising p) : Settles p := by
  by_cases e : ∃ i, p i
  · obtain ⟨i,t⟩ := e
    exact .inl ((eventually_ge_atTop i).mono fun j v => h i j v t)
  exact .inr (Eventually.of_forall (not_exists.mp e))

theorem settles_falling {p} (h : Falling p) : Settles p := by
  by_cases e : ∃ i, ¬p i
  · obtain ⟨i,t⟩ := e
    exact .inr ((eventually_ge_atTop i).mono fun j v => mt (h i j v) t)
  exact .inl (Eventually.of_forall fun i => by_contra fun v => e ⟨i,v⟩)

theorem Settles.gives {p : ℕ → Prop} (h : Settles p) :
    ∀ᶠ i in atTop, p i → ∀ᶠ j in atTop, p j := by
  rcases h with h|h
  · exact Eventually.of_forall (fun _ _ => h)
  exact h.mono fun _ u v => (u v).elim

def First (p : ℕ → ℕ → Prop) := ∀ᶠ i in atTop, ∀ᶠ t in atTop, p i t
def Last (p : ℕ → ℕ → Prop) := ∀ᶠ t in atTop, ∀ᶠ i in atTop, p i t

def Direction (p : ℕ → ℕ → Prop) := (∀ i, Rising (p i)) ∨ ∀ i, Falling (p i)

theorem Direction.steady {p} (d : Direction p) (i : ℕ) : Settles (p i) := by
  rcases d with d|d
  · exact settles_rising (d i)
  exact settles_falling (d i)

theorem Direction.corner {p : ℕ → ℕ → Prop} (d : Direction p)
    (row : ∀ t, Settles (fun i => p i t)) {C : ℕ}
    (bound : ∀ i, C ≤ i → (∀ᶠ t in atTop, p i t) → First p) (M : ℕ) :
    ∀ᶠ t in atTop, ∀ i, C ≤ i → p i t → First p ∨ (M < i ∧ Last p) := by
  have small (n : ℕ) : ∀ᶠ t in atTop, ∀ i ∈ Iic n, p i t → ∀ᶠ j in atTop, p i j :=
    (eventually_all_finite (finite_Iic n)).mpr fun i _ => (d.steady i).gives
  rcases d with d|d
  · exact Eventually.of_forall fun t i c u => Or.inl (bound i c
      ((eventually_ge_atTop t).mono fun j v => d i t j v u))
  by_cases e : Last p
  · filter_upwards [small M] with t h
    intro i c a
    obtain l|l := le_or_gt i M
    · exact .inl (bound i c (h i l a))
    exact .inr ⟨l,e⟩
  obtain ⟨t,z⟩ : ∃ t, ¬(∀ᶠ i in atTop, p i t) := by
    by_contra! w
    exact e (Eventually.of_forall w)
  obtain ⟨n,f⟩ := eventually_atTop.mp ((row t).resolve_left z)
  filter_upwards [small n,eventually_ge_atTop t] with u g h
  intro i c a
  obtain l|l := le_or_gt i n
  · exact .inl (bound i c (g i l a))
  exact (f i l.le (d i t u h a)).elim

end TailLimits
#print axioms TailLimits.Direction.corner

/-! # One observation system at each threshold -/
open GridCode.Board Set Filter TailLimits
open scoped Classical
noncomputable section
namespace RelayBoard
open Quiet
variable {P W J T : Type} {q H : ℕ} {k : J → ℕ} {r : Rules J T}

abbrev series (a : ℕ → Observation P W q k r H)
    {U : Set P} (m d : U → ℕ) (x : U → Cell T) (w : W) (j t : ℕ) :=
  (a t).accepts U (along m d j) x w

structure Sweep (P W : Type) (q : ℕ) (k : J → ℕ) (r : Rules J T) (H : ℕ) where
  sys : ℕ → Observation P W q k r H
  captures : ∀ t, (sys t).capture = (sys 0).capture
  limits : ∀ t, (sys t).limit = (sys 0).limit
  ice : ∀ N w, Settles (fun t => w ∈ (sys t).cold N)
  direction : ∀ (U : Set P) (m d : U → ℕ) x w, Direction (series sys m d x w)
  row : ∀ (U : Set P) (m d : U → ℕ) x w t, Settles (fun j => series sys m d x w j t)
  edge : ∀ (U : Set P) (m d : U → ℕ) x w,
    Settles (fun j => ∀ᶠ t in atTop, series sys m d x w j t)

namespace Sweep
variable (a : Sweep P W q k r H)

def Stable (C : ℕ) :=
  ∀ (U : Set P) (m d : U → ℕ) x w, Regular q k H m d →
    ∀ j, C ≤ j → (∀ᶠ t in atTop, series a.sys m d x w j t) → First (series a.sys m d x w)

def TableAt (bad : T → Prop) (N : ℕ) : Set W := { w |
  (∀ᶠ t in atTop, w ∈ (a.sys t).cold N) ∨
  ∃ (U : Set P) (_ : Nonempty U) (m d : U → ℕ) (x : U → Cell T),
    Regular q k H m d ∧
    ((Feasible q k r m d x ∧ First (series a.sys m d x w)) ∨
     (Fits bad q k r m d x ∧ Last (series a.sys m d x w))) }

variable [Finite P] [Finite W] [Finite T]

theorem stable : ∃ C, a.Stable C := by
  let G (y : Frames P W T q H) (j : ℕ) :=
    ∀ᶠ t in atTop, series a.sys (fun i => (y.2.1 i).val)
      (fun i => (y.2.2.1 i).val) y.2.2.2.1 y.2.2.2.2 j t
  have l : ∀ᶠ j in atTop, ∀ y, G y j → ∀ᶠ i in atTop, G y i :=
    eventually_all.mpr fun y => (a.edge y.1 _ _ _ _).gives
  obtain ⟨C,h⟩ := eventually_atTop.mp l
  refine ⟨C,?_⟩
  intro U m d x w e j u
  exact h j u ⟨U,fun i => ⟨m i,Nat.lt_succ_of_le (e.small i)⟩,
    fun i => ⟨d i,Nat.lt_succ_of_le (e.step i)⟩,x,w⟩

theorem corners {C : ℕ} (s : a.Stable C) (M : ℕ) :
    ∀ᶠ t in atTop, ∀ (U : Set P) (m d : U → ℕ) x w, Regular q k H m d →
      ∀ j, C ≤ j → series a.sys m d x w j t →
      First (series a.sys m d x w) ∨ (M < j ∧ Last (series a.sys m d x w)) := by
  let G (y : Frames P W T q H) (t : ℕ) :=
    let m := fun i => (y.2.1 i).val
    let d := fun i => (y.2.2.1 i).val
    let p := series a.sys m d y.2.2.2.1 y.2.2.2.2
    Regular q k H m d →
      ∀ j, C ≤ j → p j t → First p ∨ (M < j ∧ Last p)
  have l : ∀ᶠ t in atTop, ∀ y, G y t := by
    apply eventually_all.mpr
    intro y
    by_cases e : Regular q k H (fun i => (y.2.1 i).val) (fun i => (y.2.2.1 i).val)
    · exact ((a.direction y.1 _ _ _ _).corner (a.row y.1 _ _ _ _) (s y.1 _ _ _ _ e) M).mono
        fun _ v _ => v
    exact Eventually.of_forall fun _ h => (e h).elim
  filter_upwards [l] with t h
  intro U m d x w e
  exact h ⟨U,fun i => ⟨m i,Nat.lt_succ_of_le (e.small i)⟩,
    fun i => ⟨d i,Nat.lt_succ_of_le (e.step i)⟩,x,w⟩ e

end Sweep
end RelayBoard
end
#print axioms RelayBoard.Sweep.stable
#print axioms RelayBoard.Sweep.corners

/-! # A uniform upper bound for layouts quiet beyond a common address -/
open GridCode.Board Set Filter TailLimits
open scoped Classical
noncomputable section
namespace RelayBoard
open Quiet
variable {P W J T : Type} {q H : ℕ} {k : J → ℕ} {r : Rules J T}
namespace Sweep
variable (a : Sweep P W q k r H)
variable [Finite P] [Finite W] [Finite T]

theorem upper (h : Separate q k) {C N : ℕ} (s : a.Stable C)
    (l : (a.sys 0).capture (farBound q H C) ≤ N) (bad : T → Prop) (M : ℕ) :
    ∀ᶠ t in atTop, ∀ L, CleanFrom bad M L → (a.sys t).seen N L ⊆ a.TableAt bad N := by
  have c : ∀ᶠ t in atTop, ∀ w, w ∈ (a.sys t).cold N → ∀ᶠ u in atTop, w ∈ (a.sys u).cold N :=
    eventually_all.mpr fun w => (a.ice N w).gives
  filter_upwards [a.corners s (M*q^2),c] with t z i
  intro L clean w hw
  by_cases u : w ∈ (a.sys t).cold N
  · exact Or.inl (i w u)
  have le : (a.sys t).capture (farBound q H C) ≤ N := by rwa [a.captures]
  obtain ⟨U,v,n,b,p,g⟩ := (a.sys t).cover _ _ le L w hw u
  have big (i) : threshold q H < n i := by have y := b i; unfold farBound at y; omega
  obtain ⟨m,d,j,e,eq⟩ := progression_cover h p big
  have cj : C ≤ j := by
    by_contra! y
    obtain ⟨i⟩ := v
    have f : n i ≤ startBound q H + C*strideBound q H := by
      rw [eq]
      exact Nat.add_le_add (e.small i) (Nat.mul_le_mul y.le (e.step i))
    have r0 := b i
    unfold farBound at r0
    omega
  let x := fun i => (L.run h).val (n i)
  have links (i j) (f : Parallel n d i j) : Linked q k (n i) (n j) :=
    (e.link i j).parallel (e.pos i) f
  have g1 : (a.sys t).accepts U n x w := g
  rw [eq] at g1
  refine Or.inr ⟨U,v,m,d,x,e,?_⟩
  rcases z U m d x w e j cj g1 with y|⟨late,y⟩
  · have f : Feasible q k r n d x :=
      feasible_of_links h L n d (fun i => Nat.zero_lt_of_lt (big i)) links
    rw [eq] at f
    exact Or.inl ⟨(feasible_progression h e.above e.period j).mp f,y⟩
  have large (i) : M*q^2 < n i := by
    rw [eq]
    exact late.trans_le ((Nat.le_mul_of_pos_right _ (e.pos i)).trans (Nat.le_add_left ..))
  have f : Fits bad q k r n d x := quiet_links h L clean n d large links
  rw [eq] at f
  exact Or.inr ⟨Fits.pull h e.above e.period j f,y⟩

end Sweep
end RelayBoard
end
#print axioms RelayBoard.Sweep.upper

