import JointExterior
import SweepInsertions
import DoubleLimit

/-! # The two additional readings for a moving half-space -/
open GridCode GridCode.Board GridCode.Model GridCode.Pen FullImage
open ExteriorGeometry RelayBoard Set Filter TailLimits
open scoped Classical
noncomputable section
namespace RoofObservation
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {K q : ℕ}

abbrev Cue := Prop × Prop
abbrev Decorated (J T : Type) (S : TestSet) := Outer J T S × Cue

def cue (f : Slice.Tri → Large) (t : ℕ) (z : Slice.Tri) : Cue :=
  (0 ≤ W (f z).1.1,z ∈ MultipleRows.Plan.threshold f t)

def highBit (u : Cue) := u.1 ↔ u.2

theorem bit_ok (f : Slice.Tri → Large) (t : ℕ) (z : Slice.Tri) :
    highBit (cue f t z) ↔ 0 < roof t (f z).1.1 := by
  change (_ ↔ (_ ↔ 0 < roof t (f z).1.1)) ↔ _
  tauto

def decode {S : TestSet} (w : Decorated J T S) : Outer J T S :=
  (fun
    | none => highBit w.2
    | some b => w.1.1 (some b),w.1.2)

def read (s : Size k) (S : TestSet) (i : J) (f : Slice.Tri → Large) (a : Run k r)
    (t : ℕ) (z : Slice.Tri) : Decorated J T S :=
  (small s S i f a 0 z,cue f t z)

theorem read_ok (s : Size k) (S : TestSet) (i : J) (f : Slice.Tri → Large) (a : Run k r)
    (t : ℕ) : decode ∘ read s S i f a t = small s S i f a t := by
  funext z
  refine Prod.ext ?_ rfl
  funext l
  cases l with
  | none => exact propext (bit_ok ..)
  | some => rfl

def Trial (f : Slice.Tri → Large) (u : Cue) (P : Slice.Tri → Prop) (t : ℕ) :=
  ∃ z, P z ∧ cue f t z = u

theorem trial_fall (f : Slice.Tri → Large) (u : Cue) (h : u.2) (P : Slice.Tri → Prop) :
    Falling (Trial f u P) := by
  rintro m n l ⟨z,v,b⟩
  have w : z ∈ MultipleRows.Plan.threshold f n := by
    change (cue f n z).2
    rwa [b]
  have eq := congrArg Prod.fst b
  refine ⟨z,v,Prod.ext eq (propext ?_)⟩
  exact iff_of_true (MultipleRows.Plan.falls f l w) h

theorem trial_rise (f : Slice.Tri → Large) (u : Cue) (h : ¬u.2) (P : Slice.Tri → Prop) :
    Rising (Trial f u P) := by
  rintro m n l ⟨z,v,b⟩
  have eq := congrArg Prod.fst b
  refine ⟨z,v,Prod.ext eq (propext (iff_of_false ?_ h))⟩
  intro x
  have w : (cue f m z).2 := MultipleRows.Plan.falls f l x
  exact h (b ▸ w)

theorem trial_steady (f : Slice.Tri → Large) (u : Cue) (P : Slice.Tri → Prop) :
    Settles (Trial f u P) := by
  by_cases h : u.2
  · exact settles_falling (trial_fall f u h P)
  exact settles_rising (trial_rise f u h P)

end RoofObservation
end
#print axioms RoofObservation.read_ok
#print axioms RoofObservation.trial_steady

/-! # A bounded observation system for every height of the roof -/
open GridCode GridCode.Board GridCode.Model GridCode.Pen FullImage
open ExteriorGeometry RelayBoard Set Filter TailLimits
open scoped Classical
noncomputable section
namespace RoofObservation
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {K q : ℕ}

def cold (s : Size k) (S : TestSet) (i : J) (f : Slice.Tri → Large) (N t : ℕ) :
    Set (Decorated J T S) :=
  {w | Trial f w.2 (fun z => z ∉ box f N ∧
    witness s S i ∅ (fun _ => 0) (emptyCells J T) w.1 (f z)) t}

theorem ice_ok (s : Size k) (S : TestSet) (i : J) (f : Slice.Tri → Large)
    (N t : ℕ) (a : Run k r) (w : Decorated J T S) :
    w ∈ cold s S i f N t ↔
      ∃ z ∉ box f N, (∀ l, ¬active k (f z).1.1 l) ∧ read s S i f a t z = w := by
  apply exists_congr
  intro z
  have v := witness_iff s S i ∅ (fun _ => 0) (emptyCells J T) w.1 (f z) a
    (fun l => (notMem_empty _ l.property).elim)
  simp only [Nat.cast_zero,mem_empty_iff_false,iff_false] at v
  dsimp only
  rw [v]
  constructor
  · rintro ⟨⟨o,s0,_,p⟩,q⟩
    exact ⟨o,s0,Prod.ext p q⟩
  rintro ⟨o,s0,e⟩
  have p := congrArg Prod.fst e
  exact ⟨⟨o,s0,fun l => (notMem_empty _ l.property).elim,p⟩,congrArg Prod.snd e⟩

def systemAt (h : Separate q k) (b : Bounds (axis q k) K) (s : Size (axis q k))
    (S : TestSet) (i : Option J) (f : Slice.Tri → Large) (r : Rules J T) (t : ℕ) :
    Observation (Probe (Option J)) (Decorated (Option J) (Cell T) S) q k r (20*K) where
  seen N L := read s S i f (L.run h) t '' (box f N)ᶜ
  cold N := cold s S i f N t
  accepts U n x w := Trial f w.2 (fun z => witness s S i U (fun l => n l) x w.1 (f z)) t
  capture := cap K
  limit := lim
  fixed := by
    intro N L w y
    obtain ⟨z,o,_,e⟩ := (ice_ok s S i f N t (L.run h) w).mp y
    exact ⟨z,o,e⟩
  cover := by
    intro B N bn L w y no
    obtain ⟨z,o,e⟩ := y
    let p := (f z).1.1
    let U : Set (Probe (Option J)) := {l | active (axis q k) p l}
    let n := fun l : U => addr (axis q k) p l.val
    have liveU : Nonempty U := by
      by_contra g
      apply no
      exact (ice_ok s S i f N t (L.run h) w).mpr ⟨z,o,fun l u => g ⟨⟨l,u⟩⟩,e⟩
    refine ⟨U,liveU,n,?_,?_,z,?_,congrArg Prod.snd e⟩
    · intro l
      exact lt_of_not_ge fun v => o (CrossReadout.grows bn (active.capture b l.property v))
    · exact fun l u => compare_active b l.property u.property
    apply (witness_iff s S i U n _ w.1 (f z) (L.run h) (fun _ => rfl)).mpr
    have a := congrArg Prod.fst e
    exact ⟨fun _ => Iff.rfl,fun _ => rfl,a⟩
  sound := by
    intro N U a n x w y big L g
    obtain ⟨z,o,m⟩ := y
    obtain ⟨d,e,y⟩ := (witness_iff s S i U n x w.1 (f z) (L.run h) g).mp o
    refine ⟨z,?_,Prod.ext y m⟩
    obtain ⟨l⟩ := a
    intro v
    have g0 := ((d _).mpr l.property).limit b v
    rw [e l] at g0
    exact (big l).not_ge g0

end RoofObservation
end
#print axioms RoofObservation.ice_ok
#print axioms RoofObservation.systemAt

/-! # Certified signs for an observation along a ray -/
open Set Filter TailLimits RealEngine
noncomputable section
namespace RealEngine.DoubleLimit

def Implements (P : ℕ → ℕ → Prop) (p q : Program) :=
  ∀ i t, run p q i t ↔ P i t

variable {P : ℕ → ℕ → Prop} {p q : Program}

theorem Implements.flip (h : Implements P p q) :
    Implements (fun i t => P t i) q p :=
  fun i t => (reflected q p i t).trans (h t i)

theorem Implements.inner_ok (h : Implements P p q) (i : ℕ) :
    (∀ᶠ t in atTop, P i t) ↔ atNat (tailRay p q) i = true :=
  (eventually_congr (Eventually.of_forall fun t => (h i t).symm)).trans (inner_iff p q i)

theorem Implements.first (h : Implements P p q) : (report p q).2 = true ↔ First P :=
  (report_ok p q).trans (eventually_congr (Eventually.of_forall fun i =>
    eventually_congr (Eventually.of_forall (h i))))

theorem Implements.last (h : Implements P p q) : (report q p).2 = true ↔ Last P :=
  h.flip.first

theorem Implements.cut (h : Implements P p q) (i : ℕ) (z : (report p q).1 ≤ i) :
    (∀ᶠ t in atTop, P i t) ↔ First P :=
  (eventually_congr (Eventually.of_forall fun t => (h i t).symm)).trans
    ((stable p q i z).trans h.first)

theorem Implements.fixed (h : Implements P p q) (i) : Settles (P i) := by
  by_cases e : atNat (tailRay p q) i = true
  · exact Or.inl ((h.inner_ok i).mpr e)
  exact Or.inr ((inner p q i).mono fun t v u => e (v.mp ((h i t).mpr u)))

theorem Implements.outer (h : Implements P p q) :
    Settles (fun i => ∀ᶠ t in atTop, P i t) := by
  by_cases e : First P
  · exact .inl e
  exact .inr ((eventually_ge_atTop _).mono fun i v u => e ((h.cut i v).mp u))

end RealEngine.DoubleLimit
end
#print axioms RealEngine.DoubleLimit.Implements.first
#print axioms RealEngine.DoubleLimit.Implements.last
#print axioms RealEngine.DoubleLimit.Implements.cut

/-! # Exact simultaneous exterior for a variable roof -/
open GridCode GridCode.Board GridCode.Model GridCode.Pen FullImage
open ExteriorGeometry RelayBoard Set Filter TailLimits
open scoped Classical
noncomputable section
namespace RoofObservation
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {K q : ℕ}
open RealEngine DoubleLimit

variable (h : Separate q k) (b : Bounds (axis q k) K) (s : Size (axis q k))
  (S : TestSet) (i : Option J) (f : Slice.Tri → Large) (r : Rules J T)

def Compiled :=
  ∀ (U : Set (Probe (Option J))) (m d : U → ℕ) x w, ∃ p u : Program,
    Implements (series (systemAt h b s S i f r) m d x w) p u

def sweep (g : Compiled h b s S i f r) :
    RelayBoard.Sweep (Probe (Option J)) (Decorated (Option J) (Cell T) S) q k r (20*K) where
  sys := systemAt h b s S i f r
  captures _ := rfl
  limits _ := rfl
  ice _ w := trial_steady f w.2 _
  direction := by
    intro U m d x w
    by_cases e : w.2.2
    · exact Or.inr fun _ => trial_fall f w.2 e _
    exact Or.inl fun _ => trial_rise f w.2 e _
  row := by
    intro U m d x w t
    obtain ⟨_,_,e⟩ := g U m d x w
    exact e.flip.fixed t
  edge := by
    intro U m d x w
    obtain ⟨_,_,e⟩ := g U m d x w
    exact e.outer

def outside (g : Compiled h b s S i f r) (bad : T → Prop) (N : ℕ) :=
  decode '' (sweep h b s S i f r g).TableAt bad N

theorem exact_exterior [Finite J] [Finite T] (g : Compiled h b s S i f r)
    {C N : ℕ} (v : (sweep h b s S i f r g).Stable C)
    (l : cap K (farBound q (20*K) C) ≤ N) (L : Layout q k r) (B : ℕ)
    {bad : T → Prop} {M : ℕ} (u : Quiet.CleanFrom bad M L) :
    ∃ R, ∀ᶠ t in atTop, ∃ V, Extension h L V ∧ Keeps L V B ∧ Quiet.CleanFrom bad R V ∧
      small s S i f (V.run h) t '' (box f N)ᶜ = outside h b s S i f r g bad N := by
  obtain ⟨R,z⟩ := (sweep h b s S i f r g).saturate h v l L B u
  refine ⟨R,z.mono fun t y => ?_⟩
  obtain ⟨V,o,m,c,e⟩ := y
  refine ⟨V,o,m,c,?_⟩
  unfold outside
  rw [← e]
  change _ = decode '' (read s S i f (V.run h) t '' (box f N)ᶜ)
  rw [← image_comp,read_ok]

end RoofObservation
end
#print axioms RoofObservation.sweep
#print axioms RoofObservation.exact_exterior

