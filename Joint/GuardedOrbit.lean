import AtlasCheck

/-! # Recovering the local constraints on every orbit of any realization -/
open GridCode GridCode.Board GridCode.Pen FullImage
open ExactRequest UniformCodes Set QuantCover.Lattice
open scoped Classical
noncomputable section
namespace LocalGuard
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {s : Size k} {S : TestSet} {i : J}
  {d : ℕ}

theorem track {e : ℕ} {B H : Type} [Fintype B] [Fintype H] {A : Template B H}
    {L : Board.Lists} {P : Both B H e → Prop} (hp : ∀ l ∈ [] :: L, P (parse B H e l)) (ok : A.Valid e L) (f : Space d → Fin (width B H e) → Prop)
    (reg : ∀ t, Region (fun x => f x t)) (m : ListsMatch f L) :
    ∃ u : Drawing A e (Space d), (∀ x, P (u.b x,u.g x)) ∧ ∀ x z, u.b x z = f x (ord B H e (.inl z)) := by
  obtain ⟨h,t⟩ := ok
  let b (x : Space d) (a : B) := f x (ord B H e (.inl a))
  let g (x : Space d) (j : Fin (e+1)) (a : H) := f x (ord B H e (.inr (j,a)))
  have rd {x l} (v : ∀ j, f x j ↔ j.val ∈ l) :
      b x = baseList B l ∧ g x = fun j => unitList B H j.val l :=
    ⟨funext fun a => propext (v _),funext fun j => funext fun a => propext (v _)⟩
  refine ⟨⟨b,g,fun _ => reg _,fun _ _ => reg _,?_,?_,?_⟩,?_,fun _ _ => rfl⟩
  · obtain ⟨x,p⟩ := m.2 [] (List.mem_cons_self ..)
    obtain ⟨bx,gx⟩ := rd p
    refine ⟨x,?_,?_⟩
    · funext a; simp [bx,baseList,blank]
    · funext j a; simp [gx,unitList,blank]
  · intro x
    obtain ⟨l,hl,v⟩ := m.1 x
    rw [(rd v).1,(rd v).2]
    exact h l hl
  · suffices range b = {y | ∃ l ∈ ([] :: L), baseList B l = y} from this.symm ▸ t
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨l,hl,v⟩ := m.1 x
      exact ⟨l,hl,(rd v).1.symm⟩
    · rintro ⟨l,hl,rfl⟩
      obtain ⟨x,v⟩ := m.2 l hl
      exact ⟨x,(rd v).1⟩
  intro x
  obtain ⟨l,hl,v⟩ := m.1 x
  change P (b x,g x)
  rw [(rd v).1,(rd v).2]
  exact hp l hl

variable {e : ℕ} {b : Drawing (template T s S i) e (Space d)}
  (z : ∀ x, Guards r (b.b x,b.g x))
  (w : World s S (freeRules J T) b.plain.dev b.plain.pane)

include z in
theorem laws {n : ℕ} (h : Reach k n) :
    (w.a.X n ∈ b.plain.flagPane 0 none .base → r.start (w.tile n)) ∧
    (w.a.X n ∈ b.plain.flagPane (Fin.last e) none .base → r.goal (w.tile n)) ∧
    ∀ j t, w.a.X n ∈ b.plain.pane (incoming t j) .base → r.edge j t (w.tile n) := by
  have good := w.inside h
  have no : w.a.X n ∉ b.plain.pane exceptional .base := by
    intro p
    apply w.avoid h 1 one_pos _ p <;> simp
  have g := z (Drawing.down (w.a.X n)) good.2 (fun v => no ⟨good.1,v⟩) _ (w.carries h).2
  exact ⟨fun a => g.1 a.2,fun a => g.2.1 a.2,fun j t p => g.2.2 j t p.2⟩

def readRun (z : ∀ x, Guards r (b.b x,b.g x))
    (w : World s S (freeRules J T) b.plain.dev b.plain.pane) : PartialRun k r where
  val := w.tile
  init := by
    apply (laws z w .start).1
    simpa only [Fin.val_zero,pow_zero] using b.plain.hit w 0
  next := by
    intro j n h
    apply (laws z w (.step j h)).2.2 j
    have u := w.v.forward w.R w.l (b := color (w.tile n)) (c := colorMid (w.tile n) j)
      (e := incoming (w.tile n) j) j (fun _ => rfl) (fun _ => rfl)
    rw [Nat.cast_mul]
    exact w.a.dilation u.fy u.fx (s.lo j) n (by positivity) (w.carries h)

theorem output : r.goal ((readRun z w).val (k i ^ e)) :=
  (laws z w (Reach.pow i e)).2.1 (b.plain.hit w (Fin.last e))

end LocalGuard
end
#print axioms LocalGuard.track
#print axioms LocalGuard.output
