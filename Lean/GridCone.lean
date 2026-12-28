import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Open cones for the word construction

Homogenization, addition of a vector from the closure, and the two
successive zero tests effecting a coordinate update.
-/

namespace GridCode
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure OpenCone (A : Set E) : Prop where
  op : IsOpen A
  add : ∀ {x y}, x ∈ A → y ∈ A → x + y ∈ A
  mul : ∀ {x : E} {r : ℝ}, x ∈ A → 0 < r → r • x ∈ A

def hom (A : Set E) : Set (E × ℝ) :=
  {p | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ A}

theorem mk_hom {A : Set E} (x : E) : (x, (1 : ℝ)) ∈ hom A ↔ x ∈ A := by
  simp [hom]

theorem cone_hom {A : Set E} (op : IsOpen A) (cv : Convex ℝ A) :
    OpenCone (hom A) where
  op := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,ha⟩
    have hd : ContinuousAt (fun y : E × ℝ => y.2⁻¹ • y.1) x :=
      (continuous_snd.continuousAt.inv₀ hx.ne').smul continuous_fst.continuousAt
    have hp : ∀ᶠ y : E × ℝ in 𝓝 x, 0 < y.2 :=
      (continuous_snd.tendsto x).eventually (lt_mem_nhds hx)
    exact Filter.inter_mem hp (hd (op.mem_nhds ha))
  add := by
    rintro ⟨x,r⟩ ⟨y,s⟩ ⟨(hr : 0 < r),(hx : r⁻¹ • x ∈ A)⟩
      ⟨(hs : 0 < s),(hy : s⁻¹ • y ∈ A)⟩
    have h := add_pos hr hs
    refine ⟨h,?_⟩
    have t := cv hx hy (div_nonneg hr.le h.le) (div_nonneg hs.le h.le)
      (show r / (r+s) + s / (r+s) = 1 by rw [← add_div, div_self h.ne'])
    rw [smul_smul, smul_smul, show r/(r+s) * r⁻¹ = (r+s)⁻¹ by field_simp,
      show s/(r+s) * s⁻¹ = (r+s)⁻¹ by field_simp, ← smul_add] at t
    exact t
  mul := by
    rintro ⟨x,r⟩ s ⟨(hr : 0 < r),(hx : r⁻¹ • x ∈ A)⟩ hs
    refine ⟨mul_pos hs hr,?_⟩
    change (s*r)⁻¹ • s • x ∈ A
    rwa [smul_smul, show (s*r)⁻¹*s = r⁻¹ by field_simp]

theorem OpenCone.add_closure {A : Set E} (c : OpenCone A)
    {x y : E} (hx : x ∈ A) (hy : y ∈ closure A) : x+y ∈ A := by
  have op : IsOpen ((fun p : E => x+y-p) ⁻¹' A) :=
    c.op.preimage (by fun_prop)
  have t : y ∈ (fun p : E => x+y-p) ⁻¹' A := by simpa using hx
  obtain ⟨z,hz,hza⟩ := mem_closure_iff.mp hy _ op t
  change x+y-z ∈ A at hz
  simpa using c.add hz hza

theorem OpenCone.inc {A : Set E} (c : OpenCone A)
    {x y : E} {r : ℝ} (hx : x ∈ A) (hy : y ∈ closure A)
    (hr : 0 ≤ r) : x+r • y ∈ A := by
  rcases hr.eq_or_lt with h|h
  · simp [← h,hx]
  apply c.add_closure hx
  have cont : Continuous (fun p : E => r • p) := by fun_prop
  exact (show Set.MapsTo (fun p : E => r • p) A A from fun _ hu => c.mul hu h).closure cont hy

/-- The actual coordinates of a homogenized realization. -/
structure Frame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E →ₗ[ℝ] ℝ
  y : E →ₗ[ℝ] ℝ
  w : E →ₗ[ℝ] ℝ
  z : E →ₗ[ℝ] ℝ
  a : E
  bx : E
  byy : E
  bw : E
  za : z a = 1
  xa : x a = 0
  ya : y a = 0
  wa : w a = 0
  zbx : z bx = -1
  xbx : x bx = 1
  ybx : y bx = 0
  wbx : w bx = 0
  zby : z byy = -1
  xby : x byy = 0
  yby : y byy = 1
  wby : w byy = 0
  zbw : z bw = -1
  xbw : x bw = 0
  ybw : y bw = 0
  wbw : w bw = 1

namespace Frame
def vx (f : Frame E) := f.a + f.bx
def vy (f : Frame E) := f.a + f.byy
def vw (f : Frame E) := f.a + f.bw
variable (f : Frame E)
@[simp] theorem x_vx : f.x f.vx = 1 := by simp [vx,f.xa,f.xbx]
@[simp] theorem y_vx : f.y f.vx = 0 := by simp [vx,f.ya,f.ybx]
@[simp] theorem w_vx : f.w f.vx = 0 := by simp [vx,f.wa,f.wbx]
@[simp] theorem z_vx : f.z f.vx = 0 := by simp [vx,f.za,f.zbx]
@[simp] theorem x_vy : f.x f.vy = 0 := by simp [vy,f.xa,f.xby]
@[simp] theorem y_vy : f.y f.vy = 1 := by simp [vy,f.ya,f.yby]
@[simp] theorem w_vy : f.w f.vy = 0 := by simp [vy,f.wa,f.wby]
@[simp] theorem z_vy : f.z f.vy = 0 := by simp [vy,f.za,f.zby]
@[simp] theorem x_vw : f.x f.vw = 0 := by simp [vw,f.xa,f.xbw]
@[simp] theorem y_vw : f.y f.vw = 0 := by simp [vw,f.ya,f.ybw]
@[simp] theorem w_vw : f.w f.vw = 1 := by simp [vw,f.wa,f.wbw]
@[simp] theorem z_vw : f.z f.vw = 0 := by simp [vw,f.za,f.zbw]
end Frame

/-- A pair of implications on two zero slices, with the prescribed centers. -/
structure Pass (f : Frame E) (A B : Set E) (b : E) (L : ℝ → ℝ → ℝ → ℝ) where
  middle : Set E
  src : OpenCone A
  mid : OpenCone middle
  sourceCenter : f.a ∈ closure A
  targetCenter : b ∈ closure middle
  first : ∀ p ∈ A, f.z p = L (f.x p) (f.y p) (f.w p) → p ∈ middle
  second : ∀ p ∈ middle, f.z p = 0 → p ∈ B

theorem Pass.run {f : Frame E} {A B : Set E} {b : E} {L : ℝ → ℝ → ℝ → ℝ}
    (e : Pass f A B b L) (hb : f.z b = -1) {p : E} {t : ℝ}
    (hp : p ∈ A) (hz : f.z p = 0) (ht : 0 ≤ t)
    (hc : t = L (f.x p) (f.y p) (f.w p)) :
    p + t • (f.a + b) ∈ B := by
  have h1 : p + t • f.a ∈ e.middle := by
    apply e.first _ (e.src.inc hp e.sourceCenter ht)
    simp [f.za,f.xa,f.ya,f.wa,hz,hc]
  rw [smul_add,← add_assoc]
  apply e.second _ (e.mid.inc h1 e.targetCenter ht)
  simp [hb,f.za,hz]
#print axioms cone_hom
#print axioms Pass.run
end GridCode
