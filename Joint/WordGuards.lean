import JointSpectrum

/-! # Local rules on the words of the unfiltered code

Adding an address to the current colour turns the geometric relay lemma
into a bounded one. Only edges ending inside the budget need be checked.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open GridCode.Model LocalReadout LocalSamples UniformCodes Set
open scoped Classical
noncomputable section
namespace LocalGuard
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {s : Size k} {S : TestSet} {i : J}
  {e N : ℕ}

def loose (k : J → ℕ) (a : ℕ → T) : Run k (freeRules J T) :=
  ⟨a,trivial,fun _ _ _ => trivial⟩

def Guards (r : Rules J T) (w : Joint J T S e) : Prop :=
  w.1 (some (.inr (carrier,.base))) → ¬ w.1 (some (.inr (exceptional,.base))) →
    ∀ t, w.1 (some (.inr (color t,.base))) →
      (w.2 0 (none,.base) → r.start t) ∧
      (w.2 (Fin.last e) (none,.base) → r.goal t) ∧
      ∀ j b, w.1 (some (.inr (incoming b j,.base))) → r.edge j b t

structure Segment (k : J → ℕ) (r : Rules J T) (i : J) (e M : ℕ) (a : ℕ → T) : Prop where
  first : r.start (a 1)
  last : r.goal (a (k i ^ e))
  edge : ∀ j n, 1 ≤ n → k j*n ≤ M → r.edge j (a n) (a (k j*n))

theorem retag {d : Width} {a : ℕ → T} {t : T} {x y : ℝ} (h : Hue d a t x y) :
    Hue d (fun n => (a n,n)) (t,nearest x) x y := by
  simpa only [Hue,colour_floor,ne_eq,Prod.mk.injEq,and_true] using h

theorem near_bound {p : Space} (box : CrossReadout.Box N p) (c : Clean s p) :
    nearest (X p / W p) ≤ budget N := by
  have z := CrossReadout.limit box .base c.active.1 (a := 1) (b := 1) le_rfl le_rfl
    (div_one _) (y := Y p / W p - 1/100 + s.d.e) (by rw [div_one]; change _ ≤ Y p / W p; linarith [s.d.small]) c.active.2
  have d := (ExteriorGeometry.rounding c.active.2.1).2.1
  change X p / W p ≤ _ at z
  change (nearest (X p / W p) : ℝ) ≤ X p / W p + 1/2 at d
  apply Nat.cast_le (α := ℝ) |>.mp
  unfold budget
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) N]

theorem at_flag {p : Space} (c : Clean s p) (a : ℕ → T) (P : T → Prop)
    (h : P (a (k i ^ e))) (t : T) (on : shade (slotField s i e none) .base p)
    (col : shade (Hue s.d a t) .base p) : P t :=
  c.last i e (r := {freeRules J T with goal := P}) ⟨a,trivial,fun _ _ _ => trivial⟩ h t on col

theorem interior (s : Size k) (S : TestSet) (f : Tri → Large) {a : ℕ → T}
    (v : Segment k r i e (budget N) a) {x : Tri} (hx : x ∈ box f N) :
    Guards r (whole s S i f e (loose k a) 0 x) := by
  intro h l t m
  have c : Clean s (f x).1.1 := ⟨h,l⟩
  refine ⟨fun z => at_flag (i := i) (e := 0) c a r.start (by simpa using v.first) t z m,
    fun z => at_flag (i := i) (e := e) c a r.goal v.last t z m,?_⟩
  intro j b inc
  exact thin_mixed s.d (R := fun x (y : T × ℕ) => y.2 ≤ budget N → r.edge j x y.1)
    (a := a) (a' := fun n => (a n,n)) (k := k j) (b := b)
    (by exact_mod_cast s.lo j) (s.fine j) (v.edge j)
    (retag (a := a) (t := t) m.2) c.safe inc.2 (near_bound hx c)

theorem exterior (s : Size k) (S : TestSet) (i : J) (f : Tri → Large)
    (a : Run k r) (x : Tri) : Guards r (FullImage.lift S e (small s S i f a 0 x)) := by
  intro h l t m
  have c : Clean s (f x).1.1 := ⟨h,l⟩
  have off : ¬ CrossReadout.dark s i (f x) (none,.base) := by
    intro v
    obtain ⟨n,_,_,z⟩ := thin_color s.d (fun _ => false) c.active.2 c.safe
    have q : true = false := (z true).mp v.2
    contradiction
  exact ⟨fun z => (off z).elim,fun z => (off z).elim,fun j b y => c.edge a j b t y m⟩

end LocalGuard
end

#print axioms LocalGuard.interior
#print axioms LocalGuard.exterior
