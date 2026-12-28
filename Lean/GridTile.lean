import GridTrace
import GridPull

/-!
# Tiling extraction from the calibrated implications

The input consists of open cone states, a common frame, the seed, and
the precise zero-slice rules. The result includes the finite exception test.
-/
namespace GridCode
open Set Filter Topology
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Instance (T : Type*) where
  I : Set T
  J : Set T
  east : T → T → Prop
  north : T → T → Prop

structure Tiling (r : Instance T) where
  c : ℕ → ℕ → T
  origin : c 0 0 ∈ r.I
  east : ∀ i j, r.east (c i j) (c (i+1) j)
  north : ∀ i j, r.north (c i j) (c i (j+1))
  exceptions : {p : ℕ × ℕ | c p.1 p.2 ∈ r.J}.Finite

structure Forward (f : Frame E) (A P : Set E) (k : ℝ) where
  mid : Set E
  fy : Pass f A mid f.byy (fun _ y _ => (k^2-1)*y)
  fx : Pass f mid P f.bx (fun x _ _ => (k-1)*x)

structure Extract (f : Frame E) (r : Instance T) where
  G : Set E
  M : Set E
  B : Set E
  H : Set E
  C : T → Set E
  P : T → Set E
  Q : T → Set E
  s : Seed f G
  plusY : Pass f G M f.byy (fun x _ w => 2*x+w)
  plusX : Pass f M G f.bx (fun _ _ w => w)
  de : ∀ a, Forward f (C a) (P a) 2
  dn : ∀ a, Forward f (C a) (Q a) 3
  b2 : Back f B 2
  b3 : Back f B 3
  side : ∀ p ∈ B, 0 < f.y p + f.w p - 2 * f.x p
  choose : ∀ p ∈ G, f.z p = 0 → p ∉ B → ∃! a, p ∈ C a
  test : ∀ p ∈ G, f.z p = 0 → p ∉ B → ∀ a, p ∈ C a →
    (f.x p = f.w p → f.y p = f.w p → a ∈ r.I) ∧
    (∀ b, p ∈ P b → r.east b a) ∧ (∀ b, p ∈ Q b → r.north b a) ∧
    (p ∈ H → a ∉ r.J)
  openH : OpenCone H
  axis : f.vy ∈ H

def ind (i j : ℕ) := 2^i * 3^j
theorem ind_pos (i j : ℕ) : 0 < ind i j := by unfold ind; positivity

@[simp] theorem ind_cast (i j : ℕ) : (ind i j : ℝ) = 2^i * 3^j := by unfold ind; norm_cast

@[simp] theorem ind_east (i j : ℕ) : ind (i+1) j = 2*ind i j := by
  simp [ind,pow_succ',mul_assoc]
@[simp] theorem ind_north (i j : ℕ) : ind i (j+1) = 3*ind i j := by
  simp [ind,pow_succ',mul_left_comm]

theorem ind_bound (i j : ℕ) : i < ind i j ∧ j < ind i j := by
  have a : i < 2^i := Nat.lt_two_pow_self
  have b : j < 3^j := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) j)
  exact ⟨lt_of_lt_of_le a (Nat.le_mul_of_pos_right _ (by positivity)),
    lt_of_lt_of_le b (Nat.le_mul_of_pos_left _ (by positivity))⟩

variable {f : Frame E} {r : Instance T}

namespace Extract

variable (e : Extract f r)
def site (i j : ℕ) : E := e.s.X (ind i j)
theorem inside (i j : ℕ) : e.site i j ∈ e.G :=
  e.s.walk e.plusY e.plusX _ (ind_pos i j)
theorem outside (i j : ℕ) : e.site i j ∉ e.B := by
  intro hb
  apply Avoid.grid e.side e.b2 e.b3 i j 1 one_pos (e.site i j) hb <;> simp [site]

theorem pick (i j : ℕ) : ∃! a, e.site i j ∈ e.C a :=
  e.choose _ (e.inside i j) (e.s.zX _) (e.outside i j)

noncomputable def tile (i j : ℕ) : T := Classical.choose (e.pick i j)
theorem carries (i j : ℕ) : e.site i j ∈ e.C (e.tile i j) :=
  (Classical.choose_spec (e.pick i j)).1

theorem here (i j : ℕ) :
    (f.x (e.site i j) = f.w (e.site i j) → f.y (e.site i j) = f.w (e.site i j) →
       e.tile i j ∈ r.I) ∧
    (∀ b, e.site i j ∈ e.P b → r.east b (e.tile i j)) ∧
    (∀ b, e.site i j ∈ e.Q b → r.north b (e.tile i j)) ∧
    (e.site i j ∈ e.H → e.tile i j ∉ r.J) :=
  e.test _ (e.inside i j) (e.s.zX _) (e.outside i j) _ (e.carries i j)

noncomputable def tiling : Tiling r where
  c := e.tile
  origin := (e.here 0 0).1 (by simp [site,e.s.x,e.s.w]) (by simp [site,e.s.y,e.s.w])
  east i j := by
    apply (e.here (i+1) j).2.1
    have a := e.de (e.tile i j)
    have h := e.s.dilation a.fy a.fx (by norm_num) (ind i j)
      (by positivity) (e.carries i j)
    unfold site
    rw [ind_east,Nat.cast_mul,Nat.cast_ofNat]
    exact h
  north i j := by
    apply (e.here i (j+1)).2.2.1
    have a := e.dn (e.tile i j)
    have h := e.s.dilation a.fy a.fx (by norm_num) (ind i j)
      (by positivity) (e.carries i j)
    unfold site
    rw [ind_north,Nat.cast_mul,Nat.cast_ofNat]
    exact h
  exceptions := by
    obtain ⟨N,hn⟩ := eventually_atTop.1 (e.s.tail e.openH e.axis)
    apply ((Set.finite_Iio N).prod (Set.finite_Iio N)).subset
    rintro ⟨i,j⟩ (hij : e.tile i j ∈ r.J)
    have lt : ind i j < N := by
      by_contra! h
      exact (e.here i j).2.2.2 (hn _ h) hij
    exact ⟨(ind_bound i j).1.trans lt,(ind_bound i j).2.trans lt⟩

end Extract
#print axioms Extract.tiling
end GridCode
