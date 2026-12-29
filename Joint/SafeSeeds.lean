import LegalTemplates
import QuietInsertions

/-! # Checking safe paint on a finite list of sparse keys -/
open GridCode.Board RelayBoard Quiet
namespace FiniteBoard
variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {q H : ℕ} {c : Catalogue T} {is : List I}
    {bad : T → Prop} {mark : T → Bool}

def cleanAt (mark : T → Bool) : Option T → Bool
  | none => true
  | some t => !mark t

def Layer.clear (mark : T → Bool) (a : Layer T) (l : List ℕ) :=
  l.all fun n => cleanAt mark (a.paint n)

theorem clear_ok (h : ∀ t, mark t = true ↔ bad t) {a : Layer T} {l : List ℕ} :
    a.clear mark l = true ↔ ∀ n ∈ l, ∀ t, a.paint n = some t → ¬ bad t := by
  rw [Layer.clear,List.all_eq_true]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro _
  cases a.paint n <;> simp [cleanAt,Bool.eq_false_iff,h]

def checkSeed [DecidableEq T] (js : List J) (k : J → ℕ) (edge : J → T → T → Bool)
    (c : Catalogue T) (q : ℕ) (is : List I) (mark : T → Bool) (z : Seed I T) :=
  let l := is.filter z.use
  let key := Layer.keys q z.initial l
  l.all fun i =>
    (Layer.candidates js k edge c key).any fun a =>
      a.clear mark key && l.all fun j => !tied z.initial z.step i j ||
        decide (a.draw q (z.initial j) = z.color j)

theorem seed_ok [DecidableEq T] (h : Law js edge r) (v : ∀ i, i ∈ is)
    (b : ∀ t, mark t = true ↔ bad t) (z : Seed I T) :
    checkSeed js k edge c q is mark z = true ↔ Fits bad q k r z.m z.d z.x := by
  let key := Layer.keys q z.initial (is.filter z.use)
  have f := filter_eq v z.use
  simp only [checkSeed,List.all_eq_true,Sweep.any_ok,Bool.and_eq_true,
    Stencil.bool_imp,tied_ok,decide_eq_true_eq,clear_ok b]
  constructor
  · intro p i
    obtain ⟨a,t,g,w⟩ := p _ ((f _).mpr i.property)
    obtain ⟨s,d,u,e⟩ := Layer.sound h t
    refine ⟨s,d,u,?_,?_⟩
    · intro n x y
      rw [← (e n).2.2] at y
      by_cases o : n ∈ key
      · exact g n o x y
      rw [Layer.outside (Sweep.mem_keep.mp t).1 o] at y
      contradiction
    intro j l
    have eq : a.draw q (z.initial j) = z.color j := w _ ((f _).mpr j.property) l
    exact (Layer.drawn (e _) (e _) (e _)).symm.trans (congrArg Shade.read eq)
  intro p i y
  obtain ⟨s,d,_,g,w⟩ := p ⟨i,(f i).mp y⟩
  obtain ⟨a,t,u,l,e⟩ := Layer.full h c key s d
  refine ⟨a,t,?_,?_⟩
  · intro n hn x o
    rw [e n hn] at o
    exact g n x o
  intro j hj z0
  apply Shade.injective
  have eq : (a.draw q (z.initial j)).read = s.draw q (z.initial j) :=
    Layer.reads u l (fun n hn => e n (List.mem_eraseDups.mpr
      (List.mem_flatMap.mpr ⟨j,hj,hn⟩)))
  exact eq.trans (w ⟨j,(f j).mp hj⟩ z0)

end FiniteBoard
#print axioms FiniteBoard.seed_ok

/-! # Complete enumeration subject to the late insertion constraint -/
open GridCode.Board RelayBoard Quiet
namespace FiniteBoard
variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {q H : ℕ} {c : Catalogue T} {is : List I}
    {bad : T → Prop} {mark : T → Bool}

def quietTemplates [DecidableEq I] [DecidableEq T] (js : List J)
    (k : J → ℕ) (edge : J → T → T → Bool)
    (c : Catalogue T) (q H : ℕ) (is : List I) (mark : T → Bool) :=
  (templates js k edge c q H is).keep (checkSeed js k edge c q is mark)

theorem enumerate_quiet [DecidableEq I] [DecidableEq T] (h : Law js edge r)
    (c : Catalogue T) (v : ∀ i, i ∈ is) (b : ∀ t, mark t = true ↔ bad t)
    (P : ∀ U : Set I, (U → ℕ) → (U → ℕ) → (U → Cell T) → Prop) :
    (∃ z ∈ quietTemplates js k edge c q H is mark, P z.U z.m z.d z.x) ↔
      ∃ (U : Set I) (_ : Nonempty U) (m d : U → ℕ) (x : U → Cell T),
        Regular q k H m d ∧ Fits bad q k r m d x ∧ P U m d x := by
  have z := enumerates (k := k) (q := q) (H := H) h c v
    (fun U m d x => Fits bad q k r m d x ∧ P U m d x)
  constructor
  · rintro ⟨y,u,w⟩
    obtain ⟨t,g⟩ := Sweep.mem_keep.mp u
    obtain ⟨U,n,m,d,x,e,_,a⟩ := z.mp ⟨y,t,(seed_ok h v b y).mp g,w⟩
    exact ⟨U,n,m,d,x,e,a⟩
  rintro ⟨U,n,m,d,x,e,t,w⟩
  have f : Feasible q k r m d x := by
    intro i
    obtain ⟨s,a,g,_,o⟩ := t i
    exact ⟨s,a,g,o⟩
  obtain ⟨y,o,g,u⟩ := z.mpr ⟨U,n,m,d,x,e,f,t,w⟩
  exact ⟨y,Sweep.mem_keep.mpr ⟨o,(seed_ok h v b y).mpr g⟩,u⟩

end FiniteBoard
#print axioms FiniteBoard.enumerate_quiet

