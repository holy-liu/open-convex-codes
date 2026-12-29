import Mathlib.Analysis.Convex.Gauge
import OrbitRead

/-! # Radial normalization around a common interior point -/
open Filter Topology Set QuantCover.Lattice
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d : ℕ} {w z : Space d} {A B : Set (Space d)}

structure Based (w : Space d) (A : Set (Space d)) : Prop where
  cv : Convex ℝ A
  op : IsOpen A
  base : w ∈ A

def shift (w : Space d) (A : Set (Space d)) := (fun u => u + w) ⁻¹' A

def cost (w : Space d) (A : Set (Space d)) (z : Space d) := gauge (shift w A) (z-w)

namespace Based
variable (h : Based w A)
include h

theorem convex : Convex ℝ (shift w A) := h.cv.translate_preimage_left w

theorem opened : IsOpen (shift w A) := h.op.preimage (continuous_id.add continuous_const)

theorem nh : shift w A ∈ 𝓝 0 := h.opened.mem_nhds (by simpa [shift] using h.base)

theorem cont : Continuous (cost w A) :=
  (continuous_gauge h.convex h.nh).comp (continuous_id.sub continuous_const)

theorem inside : cost w A z < 1 ↔ z ∈ A := by
  rw [cost,gauge_lt_one_iff_mem_interior h.convex h.nh,h.opened.interior_eq]
  simp [shift]

theorem front : cost w A z = 1 ↔ z ∈ frontier A := by
  rw [cost,gauge_eq_one_iff_mem_frontier h.convex h.nh]
  have e : shift w A = (Homeomorph.addRight w) ⁻¹' A := rfl
  rw [e,← Homeomorph.preimage_frontier]
  change z-w+w ∈ frontier A ↔ z ∈ frontier A
  rw [sub_add_cancel]

omit h in
theorem radial {r : ℝ} (hr : 0 ≤ r) :
    cost w A (r • (z-w)+w) = r * cost w A z := by
  rw [cost,cost,add_sub_cancel_right,gauge_smul_of_nonneg hr]
  rfl

theorem normal {r : ℝ} (hr : 0 < r) (e : cost w A z = r) :
    r⁻¹ • (z-w) + w ∈ frontier A :=
  h.front.mp (by rw [radial (inv_pos.mpr hr).le,e,inv_mul_cancel₀ hr.ne'])

theorem less (k : Based w B) (p : z ∈ A \ B) : cost w A z < cost w B z :=
  lt_of_lt_of_le (h.inside.mpr p.1) (not_lt.mp (fun t => p.2 (k.inside.mp t)))
end Based
#print axioms Based.normal
end CurveSplit
end
