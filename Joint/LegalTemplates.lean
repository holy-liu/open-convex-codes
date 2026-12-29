import ParallelPaint
import RelayCover

/-! # The decidable constraints on a system of integer progressions -/
open GridCode.Board RelayBoard
namespace FiniteBoard
variable {I J : Type} {k : J → ℕ} {js : List J} {m d : I → ℕ} {q H : ℕ}

def scales (js : List J) (q : ℕ) (k : J → ℕ) :=
  let a := q :: js.map k
  1 :: (a ++ a.map (fun n => n^2))
def linked (js : List J) (q : ℕ) (k : J → ℕ) (m n : ℕ) :=
  let a := scales js q k
  a.any (fun u => a.any fun v => decide (u*m = v*n))

theorem mem_scales (h : ∀ i, i ∈ js) {n : ℕ} : n ∈ scales js q k ↔ scale q k n := by
  simp only [scales,List.mem_cons,List.mem_append,List.mem_map]
  constructor
  · rintro (e|(e|⟨i,_,e⟩)|⟨u,e|⟨i,_,rfl⟩,p⟩)
    · exact Or.inl e
    · exact Or.inr ⟨none,Or.inl e⟩
    · exact Or.inr ⟨some i,Or.inl e.symm⟩
    · subst u
      exact Or.inr ⟨none,Or.inr p.symm⟩
    exact Or.inr ⟨some i,Or.inr p.symm⟩
  rintro (e|⟨_|i,e|e⟩)
  · exact Or.inl e
  · exact Or.inr (Or.inl (Or.inl e))
  · exact Or.inr (Or.inr ⟨q,Or.inl rfl,e.symm⟩)
  · exact Or.inr (Or.inl (Or.inr ⟨i,h i,e.symm⟩))
  exact Or.inr (Or.inr ⟨k i,Or.inr ⟨i,h i,rfl⟩,e.symm⟩)

theorem linked_ok (h : ∀ i, i ∈ js) {a b : ℕ} :
    linked js q k a b = true ↔ Linked q k a b := by
  simp only [linked,List.any_eq_true,mem_scales h,decide_eq_true_eq,Linked]
  exact ⟨fun ⟨u,f,v,g,e⟩ => ⟨u,v,f,g,e⟩,fun ⟨u,v,f,g,e⟩ => ⟨u,f,v,g,e⟩⟩

def regular (js : List J) (q : ℕ) (k : J → ℕ) (H : ℕ)
    (m d : I → ℕ) (l : List I) : Bool :=
  l.all fun i => decide (q*q < m i ∧ m i ≤ startBound q H ∧
    0 < d i ∧ d i ≤ strideBound q H ∧ q^4 ∣ d i) &&
    l.all fun j => linked js q k (d i) (d j)

theorem regular_ok (h : ∀ i, i ∈ js) {l : List I} {U : Set I}
    (e : ∀ i, i ∈ l ↔ i ∈ U) :
    regular js q k H m d l = true ↔ Regular q k H (sub (U := U) m) (sub d) := by
  simp only [regular,List.all_eq_true,e,Bool.and_eq_true,decide_eq_true_eq,linked_ok h]
  constructor
  · intro p
    have f (i : U) := (p i.val i.property).1
    exact ⟨fun i => (f i).1,fun i => (f i).2.1,fun i => (f i).2.2.1,
      fun i => (f i).2.2.2.1,fun i => (f i).2.2.2.2,fun i j => (p i.val i.property).2 _ j.property⟩
  intro f i b
  let v : U := ⟨i,b⟩
  exact ⟨⟨f.above v,f.small v,f.pos v,f.step v,f.period v⟩,fun j y => f.link v ⟨j,y⟩⟩

end FiniteBoard
#print axioms FiniteBoard.regular_ok

/-! # Finite generation of legal initial addresses, strides and colours -/
open GridCode.Board RelayBoard
namespace FiniteBoard

structure Seed (I T : Type) where
  use : I → Bool
  initial : I → ℕ
  step : I → ℕ
  color : I → Shade T

variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {q H : ℕ} {c : Catalogue T} {is : List I}

def mask (u : I → Bool) := {i | u i = true}
def Seed.U (z : Seed I T) := mask z.use
def Seed.m (z : Seed I T) : z.U → ℕ := sub z.initial
def Seed.d (z : Seed I T) : z.U → ℕ := sub z.step
def Seed.x (z : Seed I T) : z.U → Cell T := sub (Shade.read ∘ z.color)

def templates [DecidableEq I] (js : List J) (k : J → ℕ) (edge : J → T → T → Bool)
    (c : Catalogue T) (q H : ℕ) (is : List I) : Sweep (Seed I T) :=
  (Sweep.subsets is).bind fun u =>
    let l := is.filter u
    Sweep.guard (!l.isEmpty) fun _ =>
      (Sweep.tables 0 (Sweep.through (startBound q H)) l).bind fun m =>
      (Sweep.tables 0 (Sweep.through (strideBound q H)) l).bind fun d =>
        Sweep.guard (regular js q k H m d l) fun _ =>
          (assign js k edge c q m d l).map (Seed.mk u m d)

theorem filter_eq (v : ∀ i, i ∈ is) (u : I → Bool) (i : I) :
    i ∈ is.filter u ↔ i ∈ mask u := by
  rw [List.mem_filter,and_iff_right (v i)]
  rfl

theorem used (v : ∀ i, i ∈ is) (u : I → Bool) :
    (!(is.filter u).isEmpty) = true ↔ Nonempty (mask u) := by
  have ne (l : List I) : l ≠ [] ↔ ∃ i, i ∈ l := by cases l <;> simp
  rw [Bool.not_eq_true',List.isEmpty_eq_false_iff,ne]
  exact ⟨fun ⟨i,w⟩ => ⟨⟨i,(filter_eq v u i).mp w⟩⟩,
    fun ⟨i,w⟩ => ⟨i,(filter_eq v u i).mpr w⟩⟩

variable [DecidableEq I]
theorem valid (h : Law js edge r) (v : ∀ i, i ∈ is) {z : Seed I T}
    (g : z ∈ templates js k edge c q H is) :
    Nonempty z.U ∧ Regular q k H z.m z.d ∧ Feasible q k r z.m z.d z.x := by
  obtain ⟨u,_,b⟩ := Sweep.mem_bind.mp g
  obtain ⟨n,w⟩ := (Sweep.mem_guard ..).mp b
  obtain ⟨m,_,a'⟩ := Sweep.mem_bind.mp w
  obtain ⟨d,_,y⟩ := Sweep.mem_bind.mp a'
  obtain ⟨p,t⟩ := (Sweep.mem_guard ..).mp y
  obtain ⟨a,o,rfl⟩ := Sweep.mem_map.mp t
  have e := filter_eq v u
  have f := (regular_ok h.all e).mp p
  exact ⟨(used v u).mp n,f,(feasible_iff e).mpr
    (assign_sound h (fun i d => Nat.zero_lt_of_lt (f.above ⟨i,(e i).mp d⟩)) o)⟩

theorem lift_values {U : Set I} {l : List I} (e : ∀ i, i ∈ l ↔ i ∈ U)
    (f : U → ℕ) {N : ℕ} (b : ∀ i, f i ≤ N) :
    ∃ g ∈ Sweep.tables 0 (Sweep.through N) l, sub (U := U) g = f := by
  classical
  let y := fun i => if p : i ∈ U then f ⟨i,p⟩ else 0
  have ok (i) (t : i ∈ l) : y i ∈ Sweep.through N := by
    rw [Sweep.mem_through]
    dsimp [y]
    rw [dif_pos ((e i).mp t)]
    exact b _
  obtain ⟨g,w,t⟩ := Sweep.tables_full 0 y ok
  refine ⟨g,w,funext fun i => ?_⟩
  rw [sub,t _ ((e i.val).mpr i.property)]
  exact dif_pos i.property

end FiniteBoard
#print axioms FiniteBoard.valid
#print axioms FiniteBoard.lift_values

/-! # A specification independent of the choice of representatives -/
open GridCode.Board RelayBoard
namespace FiniteBoard
variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {q H : ℕ} {is : List I}

theorem express (U : Set I) : ∃ u, U = mask u := by
  classical
  exact ⟨fun i => decide (i ∈ U),Set.ext fun _ => decide_eq_true_iff.symm⟩

theorem colors (h : Law js edge r) (c : Catalogue T) {l : List I} {U : Set I}
    (e : ∀ i, i ∈ l ↔ i ∈ U) (m d : I → ℕ) (x : U → Cell T)
    (g : Feasible q k r (sub m) (sub d) x) :
    ∃ y ∈ assign js k edge c q m d l, sub (U := U) (Shade.read ∘ y) = x := by
  classical
  let f := fun i => if t : i ∈ U then x ⟨i,t⟩ else (default : Shade T).read
  have z : sub (U := U) f = x := funext fun i => dif_pos i.property
  rw [← z] at g
  obtain ⟨y,a,b⟩ := assign_full h c ((feasible_iff e).mp g)
  exact ⟨y,a,funext fun i => (b i.val ((e _).mpr i.property)).trans (dif_pos i.property)⟩

theorem enumerates [DecidableEq I] (h : Law js edge r) (c : Catalogue T)
    (v : ∀ i, i ∈ is)
    (P : ∀ U : Set I, (U → ℕ) → (U → ℕ) → (U → Cell T) → Prop) :
    (∃ z ∈ templates js k edge c q H is, P z.U z.m z.d z.x) ↔
      ∃ (U : Set I) (_ : Nonempty U) (m d : U → ℕ) (x : U → Cell T),
        Regular q k H m d ∧ Feasible q k r m d x ∧ P U m d x := by
  constructor
  · rintro ⟨z,b,t⟩
    obtain ⟨u,f,a⟩ := valid h v b
    exact ⟨z.U,u,z.m,z.d,z.x,f,a,t⟩
  rintro ⟨U,u,m,d,x,b,g,t⟩
  obtain ⟨w,rfl⟩ := express U
  have e := filter_eq v w
  obtain ⟨m',hm,rfl⟩ := lift_values e m b.small
  obtain ⟨d',hd,rfl⟩ := lift_values e d b.step
  obtain ⟨y,a,rfl⟩ := colors h c e m' d' x g
  refine ⟨⟨w,m',d',y⟩,?_,t⟩
  exact Sweep.mem_bind.mpr ⟨w,Sweep.subsets_ok v w,(Sweep.mem_guard ..).mpr
    ⟨(used v w).mpr u,Sweep.mem_bind.mpr ⟨m',hm,Sweep.mem_bind.mpr ⟨d',hd,
      (Sweep.mem_guard ..).mpr ⟨(regular_ok h.all e).mpr b,Sweep.mem_map.mpr ⟨y,a,rfl⟩⟩⟩⟩⟩⟩

end FiniteBoard
#print axioms FiniteBoard.enumerates

