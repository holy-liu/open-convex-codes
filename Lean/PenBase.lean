import GridCone
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic.FinCases

/-!
# A six-line certificate for a pencil

The planar proof uses the two endpoints of a diameter of the zero sets on
six compact chords. A sign region contains one selected ray together
with suitable rays of any two other lines of equal index parity.
-/
namespace GridCode.Pen
open Set

abbrev I := Fin 6

def Same (j k : I) : Prop := j.val % 2 = k.val % 2
instance (j k : I) : Decidable (Same j k) := inferInstanceAs (Decidable (j.val % 2 = k.val % 2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem on_segment {x y p : E} {f : E →ₗ[ℝ] ℝ} (hx : f x = 0) (hy : f y = 0)
    (hp : p ∈ segment ℝ x y) : f p = 0 := by
  obtain ⟨a,b,_,_,_,rfl⟩ := hp
  simp [hx,hy]

theorem crossing {x y : E} (f : E →ₗ[ℝ] ℝ) (h : f x * f y < 0) :
    ∃ p ∈ segment ℝ x y, f p = 0 := by
  have hh : f y - f x ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e] at h; nlinarith [sq_nonneg (f x)])
  refine ⟨(f y / (f y - f x)) • x + (-f x / (f y - f x)) • y, ?_, ?_⟩
  · refine ⟨_,_,?_,?_,?_,rfl⟩
    · rcases mul_neg_iff.mp h with ⟨a,b⟩|⟨a,b⟩
      · exact div_nonneg_of_nonpos b.le (by linarith)
      · exact div_nonneg b.le (by linarith)
    · rcases mul_neg_iff.mp h with ⟨a,b⟩|⟨a,b⟩
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · exact div_nonneg (by linarith) (by linarith)
    · field_simp
      ring
  · simp only [map_add,map_smul,smul_eq_mul]
    field_simp
    ring

theorem toward {x y p : E} {f : E →ₗ[ℝ] ℝ}
    (hx : f x = 0) (hy : f y ≠ 0) (hp : p ∈ segment ℝ x y) (ne : p ≠ x) :
    0 < f p * f y := by
  obtain ⟨a,b,_,hb,hab,rfl⟩ := hp
  have bp : 0 < b := hb.lt_of_ne (by rintro rfl; simp at hab; simp [hab] at ne)
  simp only [map_add,map_smul,smul_eq_mul,hx]
  nlinarith [mul_pos bp (sq_pos_of_ne_zero hy)]

theorem lower_open {x y p : E} {f : E →ₗ[ℝ] ℝ}
    (h : f x < f y) (hp : p ∈ openSegment ℝ x y) : f p < f y := by
  obtain ⟨a,b,ha,_,hab,rfl⟩ := hp
  simp only [map_add,map_smul,smul_eq_mul]
  nlinarith [mul_lt_mul_of_pos_left h ha,congrArg (fun t => t * f y) hab]

theorem in_between {x y z : E} {f : E →ₗ[ℝ] ℝ}
    (col : ∃ t : ℝ, z = (1-t) • x + t • y)
    (h : f x < f z) (h' : f z < f y) : z ∈ segment ℝ x y := by
  obtain ⟨t,rfl⟩ := col
  have hh := h.trans h'
  simp only [map_add,map_smul,smul_eq_mul] at h h'
  refine ⟨_,_,?_,?_,by ring,rfl⟩
  · by_contra! hn
    nlinarith [mul_neg_of_neg_of_pos hn (sub_pos.mpr hh)]
  · by_contra! hn
    nlinarith [mul_neg_of_neg_of_pos hn (sub_pos.mpr hh)]

theorem above {x y z q : E} {f : E →ₗ[ℝ] ℝ}
    (g : z ∈ segment ℝ x y) (gx : z ≠ x) (gy : z ≠ y)
    (h : q ∈ segment ℝ x y) (hl : f q < f z) : f z < f x ∨ f z < f y := by
  obtain ⟨a,b,ha,hb,he,rfl⟩ := g
  have ap : 0 < a := ha.lt_of_ne (by rintro rfl; simp at he; simp [he] at gy)
  have bp : 0 < b := hb.lt_of_ne (by rintro rfl; simp at he; simp [he] at gx)
  obtain ⟨c,d,hc,hd,he',rfl⟩ := h
  simp only [map_add,map_smul,smul_eq_mul] at *
  rcases lt_trichotomy (f x) (f y) with xy|xy|xy
  · right
    nlinarith [mul_lt_mul_of_pos_left xy ap,congrArg (fun t => t * f y) he]
  · rw [xy] at hl
    nlinarith [congrArg (fun t => t * f y) he,congrArg (fun t => t * f y) he']
  · left
    nlinarith [mul_lt_mul_of_pos_left xy bp,congrArg (fun t => t * f x) he]

end GridCode.Pen
