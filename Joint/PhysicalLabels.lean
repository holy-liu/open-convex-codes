import ExplicitAtlas

/-! # A numbering-independent specification of the emitted neural code

The emitter may duplicate labels and change the order of the words.
Every abstract label must be represented, and each word must occur
precisely with the memberships specified by the finite tests.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open NeuralCode RealizationDegrees PositiveInfo Set TransferCE RationalSetup
open RelayBoard LocalReadout ExactRequest LocalGuard ExteriorGeometry
open scoped Classical
noncomputable section
namespace ExactBoard
open PrefixMachine

variable {s : Size k} {S : TestSet} {D : Dirs} {R : ℝ} {e C d : ℕ}

abbrev Main (S : TestSet) := B Axes Ink S
abbrev Label (S : TestSet) (e : ℕ) := Main S ⊕ (Fin (e+1) × Slot)
abbrev Pattern (S : TestSet) (e : ℕ) := Joint Axes Ink S e

def has (w : Pattern S e) : Label S e → Prop
  | .inl l => w.1 l
  | .inr t => w.2 t.1 t.2

structure Print (W : Set (Pattern S e)) (p : Instance) where
  label : Fin p.1 → Label S e
  onto : Function.Surjective label
  sound : ∀ l ∈ [] :: p.2, ∃ w ∈ W, ∀ j : Fin p.1, j.val ∈ l ↔ has w (label j)
  full : ∀ w ∈ W, ∃ l ∈ [] :: p.2, ∀ j : Fin p.1, j.val ∈ l ↔ has w (label j)

namespace Print
variable {p : Instance} {W : Set (Pattern S e)} (z : Print W p)

def pick (l : Label S e) := (z.onto l).choose
theorem pick_ok (l) : z.label (z.pick l) = l := (z.onto l).choose_spec
theorem injective : Function.Injective z.pick := Function.LeftInverse.injective z.pick_ok

def wordAt (U : Fin p.1 → Set (Point d)) (x : Point d) : Pattern S e :=
  (fun l => x ∈ U (z.pick (.inl l)),fun j l => x ∈ U (z.pick (.inr (j,l))))

theorem agrees (U : Fin p.1 → Set (Point d)) (x : Point d) (l : List ℕ)
    (h : ∀ j : Fin p.1, x ∈ U j ↔ j.val ∈ l) (w : Pattern S e)
    (k : ∀ j : Fin p.1, j.val ∈ l ↔ has w (z.label j)) : z.wordAt U x = w := by
  have t (n : Label S e) : x ∈ U (z.pick n) ↔ has w n := by
    rw [h,k,pick_ok]
  refine Prod.ext (funext fun l => propext (t (.inl l))) ?_
  exact funext fun j => funext fun l => propext (t (.inr (j,l)))

theorem all_words {U : Fin p.1 → Set (Point d)} (v : OrbitRead.family p.2 U) :
    range (z.wordAt U) = W := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨l,h,t⟩ := v.2.1 x
    obtain ⟨s,m,j⟩ := z.sound l h
    rwa [z.agrees U x l t s j]
  intro m
  obtain ⟨l,h,t⟩ := z.full w m
  obtain ⟨x,j⟩ := v.2.2 l h
  exact ⟨x,z.agrees U x l j w t⟩

theorem drawing (a : Atlas s i (clip D R) r W) (g : chart s S D R)
    {U : Fin p.1 → Set (Point d)} (v : OrbitRead.family p.2 U) :
    ∃ b : Drawing (template Ink s S i) e (Point d),
      (∀ x, Guards r (b.b x,b.g x)) ∧
      ∀ x l, b.b x l = (x ∈ U (z.pick (.inl l))) := by
  let b := fun x => (z.wordAt U x).1
  let t := fun x => (z.wordAt U x).2
  have w (x) : z.wordAt U x ∈ W := (Set.ext_iff.mp (z.all_words v) _).mp (mem_range_self _)
  refine ⟨⟨b,t,fun _ => v.1 _,fun _ _ => v.1 _,?_,?_,?_⟩,fun x => a.safe _ (w x),fun _ _ => rfl⟩
  · obtain ⟨x,hx⟩ := v.2.2 [] (List.mem_cons_self ..)
    have m (j) : (x ∈ U j) = False := eq_false (fun t => List.not_mem_nil ((hx j).mp t))
    exact ⟨x,funext fun l => m _,funext fun j => funext fun l => m _⟩
  · intro x
    obtain ⟨u,y,l⟩ := a.realize _ (w x)
    change (template Ink s S i).Legal e (z.wordAt U x).1 (z.wordAt U x).2
    rw [← l]
    exact ⟨⟨_,u,0,rfl,rfl,fun _ _ h => h⟩,fun j => ⟨_,u,j.val,rfl,rfl,rfl⟩,
      ⟨_,u,e,rfl,rfl,trivial⟩⟩
  have m : range b = Prod.fst '' W := by rw [← z.all_words v,← range_comp]; rfl
  rw [m]
  exact a.covers g

include z in
theorem rigid (a : Atlas s i (clip D R) r W) (g : Calibrated s S D R) :
    CurveSplit.Rigid p := by
  have t (d) (U : Fin p.1 → Set (Point d)) (h : OrbitRead.family p.2 U) :
      CurveSplit.Split U ∧ CurveSplit.ManyPieces U := by
    obtain ⟨b,l,hb⟩ := z.drawing a g.chart_ok h
    apply LocalGuard.Paths.guarded_obstructions signs g.prepared.ready g.prepared.anchors b l U
      (fun c j => z.pick (.inl (some (.inr (color c,j)))))
    · intro x y v
      have t := z.injective v
      simpa [color] using t
    exact fun x c j => hb x (some (.inr (color c,j)))
  exact ⟨fun d U h => (t d U h).1,fun d U h => (t d U h).2⟩

include z in
theorem necessary {A : ℕ → Prop} (a : Atlas s i (clip D R) r W) (g : Calibrated s S D R)
    (v : ModelIn A d p) : ∃ f, Branch (allowedAt e.unpair.1) f ∧ Palette A f := by
  obtain ⟨U,reg,o⟩ := v
  obtain ⟨b,t,l⟩ := z.drawing a g.chart_ok (CurveSplit.as_lists (p := p) (U := U) reg)
  apply required (b := b) g.prepared t
  intro j
  have eq : {x | b.b x j} = U (z.pick (.inl j)) := Set.ext (fun x => Iff.of_eq (l x j))
  rw [eq]
  exact o _

end Print
end ExactBoard
end
#print axioms ExactBoard.Print.rigid
#print axioms ExactBoard.Print.necessary
