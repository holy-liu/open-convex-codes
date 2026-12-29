import ExplicitReadout

/-! # Word sets with an arbitrary certified cutoff -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open NeuralCode RealizationDegrees PositiveInfo Set TransferCE RationalSetup
open RelayBoard LocalReadout ExactRequest LocalGuard ExteriorGeometry
open scoped Classical
noncomputable section
namespace ExactBoard
open PrefixMachine

variable {s : Size k} {S : TestSet} {D : Dirs} {R : ℝ} {e C d : ℕ}


def shape (s : Size k) (S : TestSet) (D : Dirs) (R : ℝ) :=
  ExteriorGeometry.system sep limits s S i (clip D R) law

def out (s : Size k) (S : TestSet) (D : Dirs) (R : ℝ) (C e : ℕ) :=
  (shape s S D R).table C (radius e)

def words (s : Size k) (S : TestSet) (D : Dirs) (R : ℝ) (C e : ℕ) : Set (Joint Axes Ink S e) :=
  whole s S i (clip D R) e (loose k (known e)) 0 '' box (clip D R) (radius e) ∪
    FullImage.lift S e '' out s S D R C e

def padding (C : ℕ) := ExteriorGeometry.cap K (farBound q (20*K) C)
def request (C j : ℕ) := Nat.pair j (padding C + 4)

theorem request_ok (C j : ℕ) :
    4 ≤ request C j ∧ padding C ≤ radius (request C j) := by
  have b : padding C+4 ≤ request C j := Nat.right_le_pair ..
  exact ⟨by omega,le_trans (by omega) (room _)⟩

def chart (s : Size k) (S : TestSet) (D : Dirs) (R : ℝ) :=
  Chart (UniformCodes.freeRules Axes Ink) s S i (fun _ => False) D R

structure Calibrated (s : Size k) (S : TestSet) (D : Dirs) (R : ℝ) : Prop where
  prepared : Prepared s S
  rational : D ∈ pts
  bound : R ∈ pts
  chart_ok : chart s S D R

theorem calibrated : ∃ s S D R, Calibrated s S D R := by
  obtain ⟨s,S,pr⟩ := prepare k sep.all
  obtain ⟨D,R,hd,hr,h⟩ := RationalSetup.chart (r := UniformCodes.freeRules Axes Ink)
    s S i (fun _ => False)
  exact ⟨s,S,D,R,pr,hd,hr,h⟩

variable (stable : (shape s S D R).Stable C) (good : 4 ≤ e) (pad : padding C ≤ radius e)
include stable pad in
theorem fill (L : Layout q scale law) :
    ∃ V, Extension sep L V ∧ Keeps L V (budget (radius e)) ∧
      FullImage.small s S i (clip D R) (V.run sep) 0 '' (box (clip D R) (radius e))ᶜ =
        out s S D R C e :=
  single_exterior sep limits s S i (clip D R) law stable pad L _

theorem exterior (a : Run k r) {x : Tri} (hx : x ∉ box (clip D R) (radius e)) :
    whole s S i (clip D R) e (loose k a.val) 0 x =
      FullImage.lift S e (FullImage.small s S i (clip D R) a 0 x) :=
  lift_eq s S i _ (by exact (prime row).one_le) (span_le e) a 0 hx

include stable good pad in
theorem atlas : Atlas s i (clip D R) r (words s S D R C e) := by
  obtain ⟨V,_,_,m⟩ := fill stable pad (RelayBoard.main q rest)
  unfold words
  rw [← m]
  constructor
  · rintro _ (⟨x,_,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
    · exact ⟨_,x,rfl⟩
    exact ⟨_,x,exterior (V.run sep) hx⟩
  · intro x
    by_cases hx : x ∈ box (clip D R) (radius e)
    · exact ⟨_,Or.inl ⟨x,hx,rfl⟩⟩
    exact ⟨_,Or.inr ⟨_,⟨x,hx,rfl⟩,(exterior (V.run sep) hx).symm⟩⟩
  rintro _ (⟨x,hx,rfl⟩|⟨_,⟨x,_,rfl⟩,rfl⟩)
  · exact LocalGuard.interior s S (clip D R) (segment good) hx
  exact LocalGuard.exterior s S i (clip D R) (V.run sep) x

theorem interior {g : ℕ → Bool} (a : Branch (allowedAt e.unpair.1) g) (good : 4 ≤ e)
    {V : Layout q scale law}
    (eq : Keeps (RelayBoard.main q (solved (e := e) a)) V (budget (radius e)))
    {x : Tri} (hx : x ∈ box (clip D R) (radius e)) :
    whole s S i (clip D R) e (loose k (V.run sep).val) 0 x =
      whole s S i (clip D R) e (loose k (known e)) 0 x := by
  have equ (n) (b : n ≤ budget (radius e)) : (V.run sep).val n = known e n := by
    rw [eq.same sep b]
    have t : (solved (e := e) a).val n = mock e n := conceal good b g
    simp only [Layout.run,RelayBoard.main,Sheet.draw,Sheet.signal,live,t,known,
      RelayReduction.wrap,true_or,and_true]
  refine Prod.ext ?_ rfl
  funext o
  cases o with
  | none => rfl
  | some o =>
    exact congrFun (freeze s S (clip D R) sep.all (a := loose k (V.run sep).val)
      (b := loose k (known e)) equ hx) o

include stable good pad in
theorem realize {A : ℕ → Prop} {g : ℕ → Bool} (a : Branch (allowedAt e.unpair.1) g)
    (v : Palette A g) :
    ∃ u : Run k (UniformCodes.freeRules Axes Ink), Palette A u.val ∧
      range (whole s S i (clip D R) e u 0) = words s S D R C e := by
  let L := RelayBoard.main q (solved (e := e) a)
  obtain ⟨V,y,z,m⟩ := fill stable pad L
  have f := Visible.forward v e
  refine ⟨loose k (V.run sep).val,y.visible (main_visible sep f),?_⟩
  unfold words
  rw [← m]
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    by_cases b : x ∈ box (clip D R) (radius e)
    · exact Or.inl ⟨x,b,(interior (s := s) (S := S) a good z b).symm⟩
    exact Or.inr ⟨_,⟨x,b,rfl⟩,(exterior (V.run sep) b).symm⟩
  rintro (⟨x,hx,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
  · exact ⟨x,interior a good z hx⟩
  exact ⟨x,exterior (V.run sep) hx⟩

end ExactBoard
end
#print axioms ExactBoard.atlas
#print axioms ExactBoard.realize
