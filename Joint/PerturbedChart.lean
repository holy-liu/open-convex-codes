import RadixDirections

/-! # Pruned enumeration of only the visible faces of a section -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

open RealEngine
set_option synthInstance.maxSize 512

def faces (l : List Six) (q : ℚ) (v : Triple) :=
  scan quickSome (inspect q v) (marks l) (floorTest (xx v))
def subset (l : List Six) (f : Mark → Bool) := (marks l).filter f
def positive (l : List Six) (q : ℚ) (v : Triple) :=
  (faces l q normal).all fun f => seen q v l (subset l f) false none
def retained (l : List Six) (q : ℚ) (v : Triple) (n : ℕ) :=
  (faces l q v).all fun f => seen q v l (subset l f) true (some n)

attribute [local irreducible] marks scan
noncomputable section
variable {J : Type} {k : J → ℕ} {s : Size k} {q : ℚ}
variable {l : List Six} {v : Triple} {n : ℕ} {f : Mark → Bool}

theorem face_sound (a : (q:ℝ) = s.d.e) (h : f ∈ faces l q v) :
    ∃ x, ∀ i ∈ marks l, i ∈ subset l f ↔ bit s (pt v x) i := by
  rw [faces] at h
  obtain ⟨_,⟨n,rfl⟩,x,u,g⟩ := scan_sound exactQuickSome h
  refine ⟨x,fun i b => ?_⟩
  rw [subset,List.mem_filter,and_iff_right b,g i b,inspect_ok a u]

theorem face_full (a : (q:ℝ) = s.d.e) (l : List Six) (v : Triple) (x : XYZ) :
    ∃ f ∈ faces l q v, ∀ i ∈ marks l, i ∈ subset l f ↔ bit s (pt v x) i := by
  rw [faces]
  obtain ⟨n,u⟩ := floor_exists x v
  obtain ⟨f,g,r⟩ := scan_full (p := floorTest (xx v)) (t := n) (x := x) exactQuickSome (inspect q v) (marks l) ⟨n,rfl⟩ u
  refine ⟨f,g,fun i b => ?_⟩
  rw [subset,List.mem_filter,and_iff_right b,r i b,inspect_ok a u]

theorem positive_ok (a : (q:ℝ) = s.d.e) :
    positive l q v = true ↔ Trace s (tests l) (dirs v) := by
  simp only [positive,Sweep.all_ok,seen_ok a,below_none,true_and]
  unfold Trace
  rw [← normal_dirs]
  constructor
  · intro g x
    obtain ⟨f,h,e⟩ := face_full a l normal x
    obtain ⟨y,u⟩ := g f h
    exact ⟨y,(relay ..).mp (fun i hi t => (u i hi).1 ((e i hi).mpr t))⟩
  intro g f h
  obtain ⟨x,e⟩ := face_sound a h
  obtain ⟨y,u⟩ := g x
  exact ⟨y,fun i hi => ⟨fun z => (relay ..).mpr u i hi ((e i hi).mp z),by simp⟩⟩

theorem retained_ok (a : (q:ℝ) = s.d.e) :
    retained l q v n = true ↔ Crop s (tests l) (dirs v) n := by
  simp only [retained,Sweep.all_ok,seen_ok a,strict_at,below_some]
  unfold Crop
  constructor
  · intro g x
    obtain ⟨f,h,e⟩ := face_full a l v x
    obtain ⟨y,b,u⟩ := g f h
    exact ⟨y,b,(relay_eq ..).mp (fun i hi => (u i hi).symm.trans (e i hi))⟩
  intro g f h
  obtain ⟨x,e⟩ := face_sound a h
  obtain ⟨y,b,u⟩ := g x
  exact ⟨y,b,fun i hi => (e i hi).trans ((relay_eq ..).mpr u i hi).symm⟩

end
end Stencil
#print axioms Stencil.positive_ok
#print axioms Stencil.retained_ok

/-! # Two one-dimensional searches for a calibrated rational chart

No search through codes of arbitrary rational direction tuples.
The first search increases the radix without comparing triples.
The second doubles the truncation until all faces are retained.
-/
open Filter Topology
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

open Radix

structure Terminates (l : List Six) (q : ℚ) : Prop where
  trace : ∃ n : ℕ, positive l q (directions l n) = true
  crop : ∀ v, ∃ n : ℕ, retained l q v (2^n) = true

def make (l : List Six) (q : ℚ) (h : Terminates l q) : Candidate :=
  let v := directions l (Nat.find h.trace)
  (v,2 ^ Nat.find (h.crop v))

noncomputable section
variable {J : Type} {k : J → ℕ} {s : Size k} {q : ℚ} {l : List Six}

theorem termination (l : List Six) (a : (q:ℝ) = s.d.e) : Terminates l q := by
  constructor
  · obtain ⟨n,g⟩ := ((approaches l).eventually (near s (tests l))).exists
    exact ⟨n,(positive_ok a).mpr g⟩
  intro v
  obtain ⟨R,j⟩ := cutoff (fun x => Active s (tests l) (Slice.plane (dirs v) x))
  obtain ⟨n,g⟩ := exists_nat_gt R
  have v2 : n ≤ 2^n := (Nat.lt_pow_self (by decide : 1 < 2)).le
  refine ⟨n,(retained_ok a).mpr (fun x => ?_)⟩
  obtain ⟨y,b,t⟩ := j x
  exact ⟨y,(b.trans g).trans_le (by exact_mod_cast v2),t⟩

theorem built (h : Terminates l q) (a : (q:ℝ) = s.d.e) :
    accept l q (make l q h).1 (make l q h).2 = true := by
  rw [accept_ok a]
  exact ⟨(pivots_ok ..).mp (checked ..),(positive_ok a).mp (Nat.find_spec h.trace),
    (retained_ok a).mp (Nat.find_spec (h.crop _))⟩

end
end Stencil
#print axioms Stencil.termination
#print axioms Stencil.built

