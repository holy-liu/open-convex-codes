import MovingImage

/-! # A local certificate at a common height, including negative instances -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open Stencil FullImage ExteriorGeometry FaceProgram FiniteBoard
open RelayBoard Filter Set
namespace RoofObservation
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {q K : ℕ} {c : Catalogue T}
    {l : List Six} {w : ℚ} {s : Size (axis q k)} {e N : ℕ} {v : Candidate}
    {i : Option J} {bad : T → Prop} {mark : T → Bool}

open LocalReadout LocalGuard UniformCodes
noncomputable section

def marked (bad : T → Prop) (u : Cell T) := ∃ a, u.data = some a ∧ bad a

theorem tail_safe {M : ℕ} {V : Layout q k r} (h : Separate q k)
    (c : Quiet.CleanFrom bad M V) :
    ∀ n ≥ M, ¬marked bad ((V.run h).val n) := by
  rintro n f ⟨a,y,b⟩
  simp only [Layout.run,Sheet.draw] at y
  split at y
  · exact c n f a y b
  contradiction

structure AtHeight {I U : Type} {d : I → ℕ} {S : TestSet}
    (s : Size d) (i : I) (f : Tri → Large) (r : Rules I U) (bad : U → Prop)
    (C : Set (Joint I U S e)) (t : ℕ) : Prop where
  localWord : ∀ w ∈ C, ∃ (a : Run d (freeRules I U)) (x : Tri),
    whole s S i f e a t x = w ∧ ∀ n ≥ t, ¬bad (a.val n)
  cover : ∀ x, ∃ a : Run d (freeRules I U), whole s S i f e a t x ∈ C
  safe : ∀ w ∈ C, Guards r w

theorem patch {J U : Type} {k : J → ℕ} {r : Rules J U} {i : J} {S : TestSet}
    {s : Size k} {f : Tri → Large} {t : ℕ} {u : ℕ → U} (a : Run k r) {bad : U → Prop}
    (b : ∀ j, 1 ≤ k j) (span : CrossReadout.span (k i) e ≤ N)
    (seg : Segment k r i e (budget N) u) (big : budget N < t)
    (safe : ∀ n ≥ t, ¬bad (a.val n)) :
    AtHeight s i f r bad (whole s S i f e (loose k u) t '' box f N ∪
      FullImage.lift S e '' (small s S i f a t '' (box f N)ᶜ)) t := by
  let c := loose k (fun n => if n ≤ budget N then u n else a.val n)
  have g (n) (hn : n ≤ budget N) : c.val n = u n := if_pos hn
  have inner (x) (hx : x ∈ box f N) :
      whole s S i f e c t x = whole s S i f e (loose k u) t x := by
    refine Prod.ext ?_ rfl
    funext l
    cases l with
    | none => rfl
    | some l => exact congrFun (freeze s S f b (a := c) (b := loose k u) g hx) l
  have outer (x) (hx : x ∉ box f N) :
      whole s S i f e (loose k a.val) t x = FullImage.lift S e (small s S i f a t x) :=
    lift_eq s S i f (b i) span a t hx
  constructor
  · rintro _ (⟨x,hx,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
    · refine ⟨c,x,inner x hx,?_⟩
      intro n hn
      simpa only [c,loose,if_neg (show ¬n ≤ budget N by omega)] using safe n hn
    exact ⟨_,x,outer x hx,safe⟩
  · intro x
    by_cases hx : x ∈ box f N
    · exact ⟨_,Or.inl ⟨x,hx,rfl⟩⟩
    exact ⟨_,Or.inr ⟨_,⟨x,hx,rfl⟩,(outer x hx).symm⟩⟩
  rintro _ (⟨x,hx,rfl⟩|⟨_,⟨x,_,rfl⟩,rfl⟩)
  · exact LocalGuard.interior s S f seg hx
  exact LocalGuard.exterior (e := e) s S i f a x

end
end RoofObservation
#print axioms RoofObservation.patch

/-! # No extension of the initial segment is assumed -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open Stencil FullImage ExteriorGeometry FaceProgram FiniteBoard
open RelayBoard Filter Set
namespace RoofObservation
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {q K : ℕ} {c : Catalogue T}
    {l : List Six} {w : ℚ} {s : Size (axis q k)} {e N : ℕ} {v : Candidate}
    {i : Option J} {bad : T → Prop} {mark : T → Bool}

open LocalReadout LocalGuard UniformCodes
noncomputable section

variable [Finite J] [Finite T] [DecidableEq J]
theorem patches (h : Separate q k) (b : Bounds (axis q k) K)
    (y : Listed js) (a : (w:ℝ) = s.d.e) (l : List Six)
    (p : margin l js q k w v K ≤ N) (span : CrossReadout.span (axis q k i) e ≤ N)
    (L : Layout q k r) {M : ℕ} (cl : Quiet.CleanFrom bad M L) (z : ℕ → Shade T)
    (seg : Segment (axis q k) (rules r) i e (budget N) (fun n => (z n).read)) :
    ∀ᶠ t in atTop, AtHeight s i (sectionAt v) (rules r) (marked bad)
      (blueprint s l v i e N K r bad z) t := by
  let u := loose (axis q k) (fun n => (z n).read)
  obtain ⟨R,d⟩ := table_exact (e := e) (i := i) h b y a l p L 0 cl
  filter_upwards [d,eventually_ge_atTop R,eventually_gt_atTop (budget N),
    FullImage.steady s (tests l) i (sectionAt v) e N u] with t j ht big g
  obtain ⟨V,_,_,f,m⟩ := j
  unfold blueprint
  rw [g,← m]
  exact patch (V.run h) h.all span seg big (tail_safe h (f.mono ht))

end
end RoofObservation
#print axioms RoofObservation.patches

/-! # Literal numeric rows, with the conventional empty row -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open Stencil FullImage ExteriorGeometry FaceProgram FiniteBoard
open RelayBoard Filter Set
namespace RoofObservation
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool} {q K : ℕ} {c : Catalogue T}
    {l : List Six} {w : ℚ} {s : Size (axis q k)} {e N : ℕ} {v : Candidate}
    {i : Option J} {bad : T → Prop} {mark : T → Bool}

open LocalReadout LocalGuard
noncomputable section

theorem AtHeight.empty {I U : Type} {d : I → ℕ} {S : TestSet}
    {s : Size d} {i : I} {D : Dirs} {R : ℝ} {r : Rules I U} {bad : U → Prop}
    {C : Set (Joint I U S e)} {t : ℕ} (p : AtHeight s i (clip D R) r bad C t) :
    ∃ w ∈ C, ∀ a, ¬lit w a := by
  obtain ⟨a,m⟩ := p.cover (R,0,0)
  refine ⟨_,m,?_⟩
  have z : clip D R (R,0,0) = 0 := by simp [clip]
  rintro (l|⟨j,u⟩)
  · simp only [lit,whole,z]
    rcases l with _|⟨h,b⟩|⟨l,u⟩
    · simp [raised]
    · cases b <;> simp [raised,mainWord,Sign]
    exact shade_zero _ _
  simp only [lit,whole,slots,z]
  exact shade_zero _ _

structure Literal {I U : Type} {S : TestSet} (C : Set (Joint I U S e))
    (p : ℕ × List (List ℕ)) where
  label : Fin p.1 → Target I U S e
  onto : Function.Surjective label
  sound : ∀ L ∈ [] :: p.2, ∃ w ∈ C, ∀ i : Fin p.1, i.val ∈ L ↔ lit w (label i)
  full : ∀ w ∈ C, ∃ L ∈ [] :: p.2, ∀ i : Fin p.1, i.val ∈ L ↔ lit w (label i)

variable [Finite J] [Finite T] [DecidableEq J] [DecidableEq T]

def printed (y : Law js edge r) (b : Bounds (axis q k) K) (a : (w:ℝ) = s.d.e)
    (o : ∀ t, mark t = true ↔ bad t) (z : ℕ → Shade T) {t : ℕ}
    (P : AtHeight s i (sectionAt v) (rules r) (marked bad)
      (blueprint s l v i e N K r bad z) t) :
    Literal (blueprint s l v i e N K r bad z)
      (emitCode l js q k w v i e N K edge c mark z y.all) where
  label i := FaceProgram.decode Shade.read
    ((numbering l e (Catalogue.fromList js y.all) c).read i)
  onto := (FaceProgram.onto Shade.onto).comp (numbering l e (Catalogue.fromList js y.all) c).onto
  sound := (canvas_ok y b a o z).rows _ P.empty
  full := (canvas_ok y b a o z).covers _

omit [Finite J] [Finite T] in
theorem bounded (z : ℕ → Shade T) (h : Listed js)
    {L : List ℕ} (p : L ∈ (emitCode l js q k w v i e N K edge c mark z h).2) :
    ∀ n ∈ L, n < (emitCode l js q k w v i e N K edge c mark z h).1 :=
  Catalogue.bounded _ _ p

end
end RoofObservation
#print axioms RoofObservation.printed
#print axioms RoofObservation.bounded

