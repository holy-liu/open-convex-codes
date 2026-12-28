import PenSigns

namespace GridCode.Pen
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev V := Fin 3

def corner (v : V) (i : I) : Bool :=
  if v = 0 then true else if v = 1 then decide (4 ≤ i.val) else decide (i.val < 2)

def Witness (D : Set E) (U : I → Bool → Set E) (q : V → E) : Prop :=
  ∀ v, q v ∈ D ∧ ∀ i, q v ∈ U i (corner v i)

private theorem hitCorner : ∀ i : I, ∀ b : Bool, ∃ v w : V, ∃ j : I,
    corner v i ≠ corner w i ∧ i ≠ j ∧
    corner v j = mark i j b ∧ corner w j = mark i j b := by
  decide +kernel

def through (D : Set E) (q : V → E) : Set E :=
  {x | x ∈ D ∧ x-q 2 ∈ flat (q 0) (q 1) (q 2)}

theorem through_cv {D : Set E} (h : Convex ℝ D) (q : V → E) :
    Convex ℝ (through D q) := by
  rintro x ⟨dx,px⟩ y ⟨dy,py⟩ a b ha hb hab
  refine ⟨h dx dy ha hb hab,?_⟩
  let S := flat (q 0) (q 1) (q 2)
  rw [show a • x + b • y - q 2 = a • (x-q 2) + b • (y-q 2) by
    rw [smul_sub,smul_sub]
    have t : a • q 2 + b • q 2 = q 2 := by rw [← add_smul,hab,one_smul]
    exact (show ∀ u v w d : E, v + d = q 2 → u+w-q 2 = (u-v)+(w-d) from
      fun u v w d e => by rw [← e]; abel) _ _ _ _ t]
  exact S.add_mem (S.smul_mem _ px) (S.smul_mem _ py)

theorem along {D : Set E} {q : V → E} {x y : E}
    (hx : x ∈ through D q) (hy : y ∈ through D q) : x-y ∈ flat (q 0) (q 1) (q 2) := by
  simpa only [sub_sub_sub_cancel_right] using
    (flat (q 0) (q 1) (q 2)).sub_mem hx.2 hy.2

theorem thru {D : Set E} {U : I → Bool → Set E} {q : V → E} (w : Witness D U q) :
    Witness (through D q) U q := by
  intro v
  refine ⟨⟨(w v).1,?_⟩,(w v).2⟩
  fin_cases v
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)
  · simp

namespace Signs
variable {D P : Set E} {U : I → Bool → Set E} {f : I → E →ₗ[ℝ] ℝ}
  {q : V → E} (l : Signs D U f)
include l

theorem point (cv : Convex ℝ P) (sub : P ⊆ D) (w : Witness P U q) (i : I) (b : Bool) :
    (Ray P U f i b).Nonempty := by
  obtain ⟨v,r,j,op,ij,ej,ej'⟩ := hitCorner i b
  obtain ⟨x,hx,fx⟩ := crossing (f i) (oppose op
    (l.strict ((w v).2 i)) (l.strict ((w r).2 i)))
  have mem := cv.segment_subset (w v).1 (w r).1 hx
  have sj := (l.sides j (mark i j b)).segment_subset (show q v ∈ _ from ej ▸ (w v).2 j)
    (show q r ∈ _ from ej' ▸ (w r).2 j) hx
  obtain ⟨c,hc⟩ := l.ray sub mem fx (fun nz => nz _ _ sj)
  have cb : c = b := by
    apply swap (i := i) (j := j)
    by_contra ne
    have h := oppose ne (l.strict (hc.2.2 _ ij)) (l.strict sj)
    exact (not_lt_of_ge (mul_self_nonneg _)) h
  exact ⟨x,cb ▸ hc⟩

theorem patch (w : Witness D U q) :
    Patch (through D q) (flat (q 0) (q 1) (q 2)) f := by
  refine ⟨small _ _ _,fun hx hy => along hx hy,?_⟩
  intro i j ij
  obtain ⟨x,hx⟩ := l.point (through_cv l.cv q) (fun _ h => h.1) (thru w) i false
  obtain ⟨y,hy⟩ := l.point (through_cv l.cv q) (fun _ h => h.1) (thru w) i true
  have neg := l.opposite ij (by decide : false ≠ true) hx hy
  refine ⟨x-y,along hx.1 hy.1,by simp [hx.2.1,hy.2.1],?_⟩
  rw [map_sub]
  rintro eq
  rw [sub_eq_zero.mp eq] at neg
  exact (not_lt_of_ge (mul_self_nonneg _)) neg

variable [FiniteDimensional ℝ E]

theorem triangle (w : Witness D U q) :
    ∃ x ∈ through D q, (∀ i, f i x = 0) ∧ ∀ i b, x ∈ closure (Ray (through D q) U f i b) := by
  have h := l.patch w
  have cv := through_cv l.cv q
  have sub : through D q ⊆ D := fun _ hx => hx.1
  choose p hp using fun i b => l.point cv sub (thru w) i b
  let L : Lines E := {
    P := through D q
    cv := cv
    f := f
    Z := Dark U
    cl := l.closed
    R := Ray (through D q) U f
    pt := p
    mem := hp
    data := by
      intro i b y hy
      obtain ⟨j,ij⟩ : ∃ j : I, i ≠ j := by
        by_cases e : i = 0
        · exact ⟨1,by rw [e]; decide⟩
        exact ⟨0,e⟩
      exact ⟨hy.1,hy.2.1,fun dark => dark _ _ (hy.2.2 _ ij)⟩
    ray := l.ray sub
    opposite := l.opposite
    bridge := l.bridge
    pin := h.pin
    col := h.col }
  exact L.pencil
end Signs

#print axioms Signs.triangle

end GridCode.Pen
