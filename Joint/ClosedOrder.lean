import ClosedTotal
import ExpSharp

/-! # The least total budget for the closed model -/
open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}
open NeuralCode PlaneCode
variable {p : Instance}
open ExpLower

def move (w : Wall) (d : ℝ) : Wall := ⟨w.a,w.b,w.c+d⟩

theorem loosen (w : Wall) (x y : ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), holds w x y ↔ (move w d).ok x y := by
  by_cases h : holds w x y
  · filter_upwards [self_mem_nhdsWithin] with d (b : 0 < d)
    exact iff_of_true h (lt_of_le_of_lt h (lt_add_of_pos_right _ b))
  have k : 0 < w.a*x+w.b*y-w.c := sub_pos.mpr (lt_of_not_ge h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds k)] with d t
  refine iff_of_false h (fun e => ?_)
  change d < w.a*x+w.b*y-w.c at t
  change w.a*x+w.b*y < w.c+d at e
  linarith only [t,e]

theorem tighten (w : Wall) (x y : ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), w.ok x y ↔ holds (move w (-d)) x y := by
  by_cases h : w.ok x y
  · have k : 0 < w.c-(w.a*x+w.b*y) := sub_pos.mpr h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds k)] with d t
    refine iff_of_true h ?_
    change d < w.c-(w.a*x+w.b*y) at t
    change w.a*x+w.b*y ≤ w.c + -d
    linarith only [t]
  filter_upwards [self_mem_nhdsWithin] with d (b : 0 < d)
  exact iff_of_false h fun k => h (lt_of_le_of_lt k (by change w.c + -d < w.c; linarith))

theorem full_open (n : ℕ) :
    ∃ H : Fin (full n).1 → Finset Wall, Realizes (full n) (fun i => facets (H i)) := by
  obtain ⟨H,h,_⟩ := total _ (exists_full n)
  exact ⟨H,h⟩

theorem full_closed (n : ℕ) : ∃ U, ClosedModel (full n) U := by
  obtain ⟨H,h⟩ := full_open n
  obtain ⟨z,t⟩ := choose_points (p := full n) h.2.2
  have all : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ A i, ∀ w ∈ H i,
      w.ok (X (z A)) (Y (z A)) ↔ holds (move w (-d)) (X (z A)) (Y (z A)) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun i =>
      (H i).eventually_all.mpr fun w _ => tighten w _ _
  obtain ⟨d,k⟩ := all.exists
  let B := fun i => (H i).image fun w => move w (-d)
  refine ⟨fun i => region (B i),fun i => (geometry _).1,fun i => (geometry _).2,
    fun A => ⟨fun a => ⟨z A,fun i => (t A a i).trans ?_⟩,fun _ => all_words n A⟩⟩
  constructor
  · intro q w hw
    obtain ⟨u,v,rfl⟩ := Finset.mem_image.mp hw
    exact (k A i u v).mp (q _ v)
  exact fun q w hw => (k A i w hw).mpr (q _ (Finset.mem_image_of_mem _ hw))

theorem lower_full {H : Fin (full n).1 → Finset Wall}
    (h : Exact (full n) (fun i => region (H i))) :
    2^n ≤ (2 * (∑ i, (H i).card) + 1) * (2*n+1) := by
  obtain ⟨z,t⟩ := choose_points h
  have all : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ A i, ∀ w ∈ H i,
      holds w (X (z A)) (Y (z A)) ↔ (move w d).ok (X (z A)) (Y (z A)) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun i =>
      (H i).eventually_all.mpr fun w _ => loosen w _ _
  obtain ⟨d,k⟩ := all.exists
  let B := fun i => (H i).image fun w => move w d
  have bd : (∑ i, (B i).card) ≤ ∑ i, (H i).card :=
    Finset.sum_le_sum fun i _ => Finset.card_image_le
  have c : Exact (full n) (fun i => facets (B i)) := by
    refine fun A => ⟨fun a => ⟨z A,fun i => (t A a i).trans ?_⟩,fun _ => all_words n A⟩
    constructor
    · intro q w hw
      obtain ⟨u,v,rfl⟩ := Finset.mem_image.mp hw
      exact (k A i u v).mp (q _ v)
    exact fun q w hw => (k A i w hw).mpr (q _ (Finset.mem_image_of_mem _ hw))
  have m : words (full n) = 2^n := by
    have a : ∀ i, Occurs (full n) i := all_words n
    simp only [words,a,Finset.filter_true,Finset.card_univ,Fintype.card_set,Fintype.card_fin]
    rfl
  have geom (S : Finset Wall) : IsOpen (facets S) ∧ Convex ℝ (facets S) := by
    have e : facets S = ⋂ w : S, {z | w.val.a * X z + w.val.b * Y z < w.val.c} := by
      ext z
      simp [facets,Wall.ok]
    rw [e]
    constructor
    · exact isOpen_iInter_of_finite (fun w => isOpen_lt (by fun_prop) continuous_const)
    apply convex_iInter
    intro w
    apply convex_halfSpace_lt
    constructor
    · intro x y; simp only [map_add]; ring
    intro r x; simp only [map_smul,smul_eq_mul]; ring
  have q := linear (p := full n) B ⟨fun i => (geom _).1,fun i => (geom _).2,c⟩
  exact m.symm.le.trans (q.trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 bd) _)))
end CompactSweep
end


open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}
open NeuralCode PlaneCode
variable {p : Instance}

def works (n k : ℕ) :=
  ∀ p : Instance, p.1 = n → (∃ U, ClosedModel p U) →
    ∃ H : Fin p.1 → Finset Wall, ClosedModel p (fun i => region (H i)) ∧
      (∀ i, IsCompact (region (H i))) ∧ (∑ i, (H i).card) ≤ k

theorem bound (n : ℕ) : works n (22*6^n) := by
  rintro p a ⟨U,h⟩
  subst n
  obtain ⟨H,t,g,_,b⟩ := total_closed h
  exact ⟨H,t,fun i => (g i).1,b⟩

def least (n : ℕ) := Nat.find (show ∃ k, works n k from ⟨_,bound n⟩)

theorem closed_order (n : ℕ) :
    2^n ≤ (2*least n+1)*(2*n+1) ∧ least n ≤ 22*6^n := by
  have ex : ∃ k, works n k := ⟨_,bound n⟩
  have u : works n (least n) := Nat.find_spec ex
  obtain ⟨H,h,_,b⟩ := u (ExpLower.full n) rfl (full_closed n)
  exact ⟨(lower_full (H := H) h.2.2).trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 b) _)),Nat.find_min' ex (bound n)⟩
end CompactSweep
end
#print axioms CompactSweep.full_closed
#print axioms CompactSweep.lower_full
#print axioms CompactSweep.closed_order
