import OutletContact

/-! # Two thin polygonal descriptions give the exact perturbed strip -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}
variable {G : Family I} {q : Bool} {B : Set I}
variable {R L : Finset ℝ}
variable {n : ℕ} {P : Fin n → Strip}
variable {C : Set (Fin n) → Prop} {P' : Fin n → Strip}
open Restore
variable {K J u v : Fin n → ℝ → ℝ} {δ ε : ℝ}
variable {r M : Finset ℝ} {S : Strip} {f g : ℝ → ℝ}
open CompactSweep

def joins (s : Finset ℝ) (S : Strip) (f g : ℝ → ℝ) :=
  ∀ a b, Gap s a b → ∀ x ∈ Ioo a b, x ∈ Icc S.l S.r →
    max (chord f a b x) (chord g a b x) = max (f x) (g x)

theorem join_lower (l : S.l ∈ s) (r : S.r ∈ s)
    (v : ConvexOn ℝ (Icc S.l S.r) f) (w : ConvexOn ℝ (Icc S.l S.r) g)
    (z : joins s S f g) (h : S.active x) (y : ℝ) :
    lower s S f x y ∧ lower s S g x y ↔ max (f x) (g x) < y := by
  by_cases p : x ∈ s
  · rw [lower_at v r p h,lower_at w r p h,max_lt_iff]
  obtain ⟨a,b,e,t,u⟩ := neighbours l r h.1 h.2 p
  obtain ⟨m,n⟩ := flank e ⟨t,u⟩ l r h.1.le h.2.le
  rw [lower_between v e m n t u,lower_between w e m n t u,←max_lt_iff,
    z _ _ e _ ⟨t,u⟩ ⟨h.1.le,h.2.le⟩]

theorem join_floor (l : S.l ∈ s) (r : S.r ∈ s)
    (v : ConvexOn ℝ (Icc S.l S.r) f) (w : ConvexOn ℝ (Icc S.l S.r) g)
    (z : joins s S f g) (h : x ∈ Icc S.l S.r) (y : ℝ) :
    floorAt s S f x y ∧ floorAt s S g x y ↔ max (f x) (g x) ≤ y := by
  by_cases p : x ∈ s
  · rw [at_sample v l r p h,at_sample w l r p h,max_le_iff]
  obtain ⟨a,b,e,t,u⟩ := neighbours l r (h.1.lt_of_ne (fun z => p (z ▸ l)))
    (h.2.lt_of_ne (fun z => p (z.symm ▸ r))) p
  obtain ⟨m,n⟩ := flank e ⟨t,u⟩ l r h.1 h.2
  rw [inside_floor v e m n t u,inside_floor w e m n t u,←max_le_iff,z _ _ e _ ⟨t,u⟩ h]

def shiftedStrips (f : Allowed (botF P) T D u) (g : Allowed (topF P) T D v)
    (k : Profile (botF P) T R K) (j : Profile (topF P) T R J)
    (d : 0 < δ) (b : 0 < ε) (i : Fin n) : Strip :=
  ⟨(P i).l,(P i).r,shift u K δ i,shift v J ε i,
    k.shift_cv f d i,j.shift_cv g b i,k.shift_ct f δ i,j.shift_ct g ε i⟩

def twoSides (P P' W : Fin n → Strip) (s : Finset ℝ) :=
  ∀ i x y, (polygon s (P i) x y ∧ polygon s (P' i) x y ↔ (W i).inside x y) ∧
    (CompactSweep.poly s (P i) x y ∧ CompactSweep.poly s (P' i) x y ↔ inside (W i) x y)


theorem apply_sides (f : Allowed (botF P) T D u) (g : Allowed (topF P) T D v)
    (k : Profile (botF P) T R K) (j : Profile (topF P) T R J)
    (d : 0 < δ) (b : 0 < ε)
    (ed : endsIn (botF P) R) (tr : T ⊆ R) (es : endsIn (botF P) s)
    (l : ∀ i, joins s (P i) (P i).f (shift u K δ i))
    (r : ∀ i, joins s (P i) (P i).g (shift v J ε i)) :
    twoSides P (shiftedStrips f g k j d b)
      (revise (k.moves ed tr f d) (j.moves ed tr g b)) s := by
  intro i x y
  let A := shiftedStrips f g k j d b
  obtain ⟨L,H⟩ := es i
  constructor
  · rw [site]
    have a := join_lower L H (P i).fg (A i).fg (l i) (x := x)
    have c := join_lower L H (P i).gg (A i).gg (r i) (x := x)
    constructor
    · rintro ⟨⟨m,h,u⟩,_,v,w⟩
      exact ⟨m,(a m y).mp ⟨h,v⟩,(c m (-y)).mp ⟨u,w⟩⟩
    rintro ⟨m,h,u⟩
    obtain ⟨p,q⟩ := (a m y).mpr h
    obtain ⟨v,w⟩ := (c m (-y)).mpr u
    exact ⟨⟨m,p,v⟩,m,q,w⟩
  have a := join_floor L H (P i).fg (A i).fg (l i) (x := x)
  have c := join_floor L H (P i).gg (A i).gg (r i) (x := x)
  constructor
  · rintro ⟨⟨m,h,u⟩,_,v,w⟩
    exact ⟨m,(a m y).mp ⟨h,v⟩,(c m (-y)).mp ⟨u,w⟩⟩
  rintro ⟨m,h,u⟩
  obtain ⟨p,q⟩ := (a m y).mpr h
  obtain ⟨v,w⟩ := (c m (-y)).mpr u
  exact ⟨⟨m,p,v⟩,m,q,w⟩


theorem coarse_side (es : endsIn F L) (er : endsIn F R)
    (ls : L ⊆ s) (rr : R ⊆ r) (rs : r ⊆ s)
    (l : straight F L F.f) (h : Allowed F T D w) (a : straight F s w)
    (cr : corners (change h) s ⊆ r)
    {Z : I → ℝ → ℝ} (k : Profile F T R Z)
    (m : ∀ i, ∀ x ∈ s, F.f i x < w i x → F.f i x ≤ shift w Z ε i x)
    (i : I) (S : Strip) (hl : S.l = F.l i) (hr : S.r = F.r i) :
    joins (enlarge s r) S (F.f i) (shift w Z ε i) := by
  have e := ends_mono er rr
  have c : straight F r w := compress_line (F := change h) a e cr rs
  have g : straight F R Z := fun a b v j x t _ => k.linear j a b v x t
  intro a b v x t d
  rw [hl,hr] at d
  exact contact_line e rs (straight.refine l es ls) h.ge c
    (straight.add_shift c (straight.refine g er rr)) m v t d
end Outlet
end

#print axioms Outlet.join_lower
#print axioms Outlet.join_floor
#print axioms Outlet.apply_sides
#print axioms Outlet.coarse_side
