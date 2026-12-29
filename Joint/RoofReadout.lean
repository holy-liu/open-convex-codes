import RoofAtlas
import ExplicitSpectrum

/-! # Local certificates force an eventual condition on the same orbit -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open Set TransferCE LocalGuard UniformCodes Filter
open scoped Classical
noncomputable section
namespace RoofObservation
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {bad : T → Prop} {s : Size k}
  {S : TestSet} {i : J} {e t d : ℕ} {D : Dirs} {R : ℝ} {C : Set (Joint J T S e)}

theorem AtHeight.covers (v : AtHeight s i (clip D R) r bad C t)
    (g : Chart (freeRules J T) s S i (fun _ => False) D R) :
    (template T s S i).cover (Prod.fst '' C) := by
  obtain ⟨a,_⟩ := v.cover 0
  obtain ⟨b,bx,_⟩ := g e a t trivial (fun _ _ h => h)
  have h : Board.covers s S (strip '' range b.b) := b.all
  have switch (p : Large) (l : coverPoint s S (strip '' range b.b) p) :
      coverPoint s S (strip '' (Prod.fst '' C)) p := by
    obtain ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,sign,car⟩ := l
    rw [bx] at sign car
    obtain ⟨c,m⟩ := v.cover x
    exact ⟨_,⟨_,⟨_,m,rfl⟩,rfl⟩,sign,car⟩
  constructor
  · intro u a l b k c x
    obtain ⟨p,t,w⟩ := h.triple u a l b k c x
    exact ⟨p,switch p t,w⟩
  intro u a
  obtain ⟨p,t,w⟩ := h.sun u a
  exact ⟨p,switch p t,w⟩

def Acceptable (s : Size k) (S : TestSet) (bad : T → Prop) (w : Word (B J T S)) :=
  ∃ (p : Large) (a : Run k (freeRules J T)) (N : ℕ),
    w = raised s S a N p ∧ ∀ n ≥ N, ¬bad (a.val n)

theorem AtHeight.accept (v : AtHeight s i (clip D R) r bad C t) (w) (m : w ∈ C) :
    Acceptable s S bad w.1 := by
  obtain ⟨a,x,rfl,h⟩ := v.localWord w m
  exact ⟨_,a,t,rfl,h⟩

theorem AtHeight.legal (v : AtHeight s i (clip D R) r bad C t) (w) (m : w ∈ C) :
    (template T s S i).Legal e w.1 w.2 := by
  obtain ⟨a,x,rfl,_⟩ := v.localWord w m
  exact ⟨⟨_,a,t,rfl,rfl,fun _ _ h => h⟩,fun j => ⟨_,a,j.val,rfl,rfl,rfl⟩,
    ⟨_,a,e,rfl,rfl,trivial⟩⟩

open QuantCover.Lattice
theorem eventually_safe {b : Drawing (template T s S i) e (Space d)} (R : Ready s S)
    (ok : ∀ x, Acceptable s S bad (b.b x))
    (z : ∀ x, Guards r (b.b x,b.g x))
    (w : World s S (freeRules J T) b.plain.dev b.plain.pane)
    (m : w.l.frame.vy ∈ b.zone) :
    ∀ᶠ n in atTop, Reach k n → ¬bad ((readRun z w).val n) := by
  filter_upwards [w.a.tail b.openZone m] with n hn
  intro reach
  have hx := b.plain.present.inside _ _ (w.inside reach)
  obtain ⟨p,u,N,h,few⟩ := ok (Drawing.down (w.a.X n))
  have g : b.plain.b (Drawing.down (w.a.X n)) = mainWord s S u p := by
    change strip (b.b _) = _
    rw [h]
    rfl
  have zero := R.z.zero b.plain.profiles (b.plain.matchWord hx g) (w.a.zX n)
  have hot : b.b (Drawing.down (w.a.X n)) none := hn.2
  rw [h] at hot
  have l := b.plain.reads hx g
  exact high (w.clean reach l) zero hot ((l _ _).mp (w.carries reach)) few

end RoofObservation
end
#print axioms RoofObservation.AtHeight.covers
#print axioms RoofObservation.eventually_safe

/-! # Drawing and rigidity for a changing half-space -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open NeuralCode RealizationDegrees PositiveInfo Set TransferCE RationalSetup
open RelayBoard LocalReadout ExactRequest LocalGuard ExteriorGeometry
open scoped Classical
noncomputable section
namespace ExactBoard
open PrefixMachine RoofObservation

variable {s : Size k} {S : TestSet} {D : Dirs} {R : ℝ} {e C d : ℕ}
variable {p : Instance} {W : Set (Pattern S e)} {bad : Tile → Prop} {t : ℕ}


def fromLiteral (z : Literal W p) : Print W p where
  label := z.label
  onto := z.onto
  sound := by
    intro l h
    obtain ⟨w,t,f⟩ := z.sound l h
    refine ⟨w,t,fun j => (f j).trans ?_⟩
    rcases z.label j with _|⟨_,_⟩ <;> rfl
  full := by
    intro w h
    obtain ⟨l,t,f⟩ := z.full w h
    refine ⟨l,t,fun j => (f j).trans ?_⟩
    rcases z.label j with _|⟨_,_⟩ <;> rfl

namespace Print
variable (z : Print W p)

theorem drawing_at (a : AtHeight s i (clip D R) r (marked bad) W t) (g : chart s S D R)
    {U : Fin p.1 → Set (Point d)} (v : OrbitRead.family p.2 U) :
    ∃ b : Drawing (template Ink s S i) e (Point d),
      (∀ x, Guards r (b.b x,b.g x)) ∧
      (∀ x, Acceptable s S (marked bad) (b.b x)) ∧
      ∀ x l, b.b x l = (x ∈ U (z.pick (.inl l))) := by
  let b := fun x => (z.wordAt U x).1
  let t := fun x => (z.wordAt U x).2
  have w (x) : z.wordAt U x ∈ W := (Set.ext_iff.mp (z.all_words v) _).mp (mem_range_self _)
  refine ⟨⟨b,t,fun _ => v.1 _,fun _ _ => v.1 _,?_,?_,?_⟩,fun x => a.safe _ (w x),
    fun x => a.accept _ (w x),fun _ _ => rfl⟩
  · obtain ⟨x,hx⟩ := v.2.2 [] (List.mem_cons_self ..)
    have m (j) : (x ∈ U j) = False := eq_false (fun t => List.not_mem_nil ((hx j).mp t))
    exact ⟨x,funext fun l => m _,funext fun j => funext fun l => m _⟩
  · exact fun x => a.legal _ (w x)
  have m : range b = Prod.fst '' W := by rw [← z.all_words v,← range_comp]; rfl
  rw [m]
  exact a.covers g

include z in
theorem rigid_at (a : AtHeight s i (clip D R) r (marked bad) W t) (g : Calibrated s S D R) :
    CurveSplit.Rigid p := by
  have t (d) (U : Fin p.1 → Set (Point d)) (h : OrbitRead.family p.2 U) :
      CurveSplit.Split U ∧ CurveSplit.ManyPieces U := by
    obtain ⟨b,l,_,hb⟩ := z.drawing_at a g.chart_ok h
    apply LocalGuard.Paths.guarded_obstructions signs g.prepared.ready g.prepared.anchors b l U
      (fun c j => z.pick (.inl (some (.inr (color c,j)))))
    · intro x y v
      have t := z.injective v
      simpa [color] using t
    exact fun x c j => hb x (some (.inr (color c,j)))
  exact ⟨fun d U h => (t d U h).1,fun d U h => (t d U h).2⟩


end Print
end ExactBoard
end
#print axioms ExactBoard.Print.drawing_at
#print axioms ExactBoard.Print.rigid_at

/-! # Extracting an oracle path with a finite marked tail -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open NeuralCode RealizationDegrees PositiveInfo Set TransferCE RationalSetup
open RelayBoard LocalReadout ExactRequest LocalGuard ExteriorGeometry
open scoped Classical
noncomputable section
namespace ExactBoard
open PrefixMachine RoofObservation

variable {s : Size k} {S : TestSet} {D : Dirs} {R : ℝ} {e C d : ℕ}
variable {p : Instance} {W : Set (Pattern S e)} {bad : Tile → Prop} {t : ℕ}

open Filter
variable {A : ℕ → Prop}

def Success (bad : Tile → Prop) (A : ℕ → Prop) (e : ℕ) :=
  ∃ a : PartialRun scale law, law.goal (a.val (scale row ^ e)) ∧
    Palette A (readPath a e) ∧ ∀ᶠ n in atTop, Reach scale n → ¬bad (a.val n)

theorem required_at {b : Drawing (template Ink s S i) e (QuantCover.Lattice.Space d)}
    (pr : Prepared s S) (g : ∀ x, Guards r (b.b x,b.g x))
    (u : ∀ x, Acceptable s S (marked bad) (b.b x))
    (o : SheetReadout.Presented A b) : Success bad A e := by
  obtain ⟨w,center,v⟩ := OrbitSequence.orbit pr o
  let a := readRun g w
  have goal : law.goal ((read a).val (scale row ^ e)) :=
    project_goal a (idle 0) (LocalGuard.output g w)
  have z : Palette A (fun j => a.val (PrefixMachine.track e j e)) := by
    intro c
    apply ((o (some (.inr (color c,.base)))).trace (v _ (track_fast e e)
      (fun j => reach e j e))).congr
    intro j
    exact (OrbitRead.identifies b w _ (reach e j e) c).symm
  refine ⟨read a,goal,z.map (fun t => (RelayBoard.decode (idle 0) t).localBits bitPort),?_⟩
  filter_upwards [eventually_safe pr.ready u g w center] with n hn
  exact fun x y => hn (RelayBoard.reach x) ⟨_,RelayBoard.valid a (idle 0) x,y⟩

namespace Print
variable (z : Print W p)
include z in
theorem necessary_at (a : AtHeight s i (clip D R) r (marked bad) W t)
    (g : Calibrated s S D R) (v : ModelIn A d p) : Success bad A e := by
  obtain ⟨U,reg,o⟩ := v
  obtain ⟨b,q,f,l⟩ := z.drawing_at a g.chart_ok (CurveSplit.as_lists (p := p) (U := U) reg)
  apply required_at (b := b) g.prepared q f
  intro j
  have eq : {x | b.b x j} = U (z.pick (.inl j)) := Set.ext (fun x => Iff.of_eq (l x j))
  rw [eq]
  exact o _

open FieldProgram OracleLevel
include z in
theorem present_at (t : ℕ) (g : Calibrated s S D R) (big : 3 ≤ d)
    (u : Run k (UniformCodes.freeRules Axes Ink)) (v : Palette A u.val)
    (m : range (whole s S i (clip D R) e u t) = W) : ModelIn A d p := by
  obtain ⟨Y,bx,gx⟩ := g.chart_ok e u t trivial (fun _ _ h => h)
  let f := whole s S i (clip D R) e u t
  let π := project3 big
  let V := fun j => {x | has (f (π x)) (z.label j)}
  have loc (j : Label S e) : LocalBalls A (fun y => has (f y) j) := by
    rcases j with l|⟨n,l⟩
    · exact all_base g.prepared g.rational g.bound u v t l
    exact of_patch (patchesSlot g.prepared g.rational g.bound i n.val l)
  have reg (j : Label S e) : Region (fun y => has (f y) j) := by
    rcases j with l|⟨n,l⟩
    · have q := Y.reg l
      rw [bx] at q
      exact q
    have q := Y.reg' n l
    rw [gx] at q
    exact q
  refine ⟨V,⟨fun j => (reg (z.label j)).1.preimage π.continuous_of_finiteDimensional,
    fun j => (reg (z.label j)).2.linear_preimage π,?_⟩,fun j => open_in (loc (z.label j)) big⟩
  intro w
  constructor
  · rintro ⟨l,h,rfl⟩
    obtain ⟨c,v,t⟩ := z.sound l h
    obtain ⟨x,rfl⟩ := (Set.ext_iff.mp m c).mpr v
    obtain ⟨y,rfl⟩ := FieldProgram.onto big x
    exact ⟨y,t⟩
  rintro ⟨x,hx⟩
  obtain ⟨l,hl,t⟩ := z.full (f (π x)) ((Set.ext_iff.mp m _).mp ⟨_,rfl⟩)
  exact ⟨l,hl,Set.ext fun j => (t j).trans (hx j).symm⟩

end Print
end ExactBoard
end
#print axioms ExactBoard.required_at
#print axioms ExactBoard.Print.necessary_at
#print axioms ExactBoard.Print.present_at

