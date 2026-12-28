import PenFrame
import WideModel

namespace GridCode.Board
open Set Filter Topology Pen Model
open scoped Classical

abbrev Field := ℝ → ℝ → Prop

def shade (Q : Field) (u : Shift) (p : Space) : Prop :=
  0 < u.ww p ∧ Q (u.xx p / u.ww p) (u.yy p / u.ww p)

def Region {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : E → Prop) : Prop :=
  IsOpen {x | P x} ∧ Convex ℝ {x | P x}

theorem Region.pull {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {P : F → Prop}
    (h : Region P) (f : E →ₗ[ℝ] F) : Region (fun x => P (f x)) :=
  ⟨h.1.preimage f.continuous_of_finiteDimensional,h.2.linear_preimage f⟩

theorem shade_geom {Q : Field} (h : Two Q) (u : Shift) : Region (shade Q u) := by
  let f := (u.xx.prod u.yy).prod u.ww
  have c := cone_hom h.1 h.2
  have s : Region (fun p => p ∈ hom {v : ℝ × ℝ | Q v.1 v.2}) := ⟨c.op,open_convex c⟩
  have e : shade Q u = fun p => f p ∈ hom {v : ℝ × ℝ | Q v.1 v.2} := by
    funext p
    change (0 < u.ww p ∧ Q _ _) =
      (0 < u.ww p ∧ Q ((u.ww p)⁻¹ * u.xx p) ((u.ww p)⁻¹ * u.yy p))
    rw [div_eq_inv_mul,div_eq_inv_mul]
  rw [e]
  exact s.pull f

def Tmid (d : Width) (x y : ℝ) : Prop := Thin d x (y-2*x-1)
def Emid (k x y : ℝ) : Prop := Exceptional (x/k) y
def rise (k : ℝ) (Q : Field) (x y : ℝ) : Prop := Q x (y/k^2)
def arrive (k : ℝ) (Q : Field) (x y : ℝ) : Prop := Q (x/k) (y/k^2)

theorem twoT (d : Width) : Two (Tmid d) := by
  refine ⟨(twoThin d).1.preimage (f := fun v : ℝ × ℝ => (v.1,v.2-2*v.1-1)) (by fun_prop),?_⟩
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu a b ha hb eq
  change Thin d (a*x+b*u) (a*y+b*v-2*(a*x+b*u)-1)
  rw [show a*y+b*v-2*(a*x+b*u)-1 = a*(y-2*x-1)+b*(v-2*u-1) by linarith only [eq]]
  exact (twoThin d).2 (x := (x,y-2*x-1)) (y := (u,v-2*u-1)) hx hu ha hb eq

theorem twoXY {Q : Field} (h : Two Q) (k l : ℝ) : Two (fun x y => Q (x/k) (y/l)) := by
  refine ⟨h.1.preimage (f := fun v : ℝ × ℝ => (v.1/k,v.2/l)) (by fun_prop),?_⟩
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu a b ha hb eq
  change Q ((a*x+b*u)/k) ((a*y+b*v)/l)
  rw [show (a*x+b*u)/k = a*(x/k)+b*(u/k) by ring,
      show (a*y+b*v)/l = a*(y/l)+b*(v/l) by ring]
  exact h.2 (x := (x/k,y/l)) (y := (u/k,v/l)) hx hu ha hb eq

theorem twoE (k : ℝ) : Two (Emid k) := by simpa [Emid] using! twoXY twoExc k 1
theorem twoRise {Q : Field} (h : Two Q) (k : ℝ) : Two (rise k Q) := by
  simpa [rise] using! twoXY h 1 (k^2)
theorem twoArrive {Q : Field} (h : Two Q) (k : ℝ) : Two (arrive k Q) :=
  twoXY h k (k^2)

variable {J T : Type}

/-- A common slope, height and tolerance for a finite family of dilations. -/
structure Size (k : J → ℕ) where
  d : Width
  m : ℕ
  n : ℕ
  floor : 1 ≤ (m:ℝ)
  base : (m:ℝ)^2 + 2*m+2 < n
  fine : ∀ j, (1+(k j:ℝ))*(2*d.e) < 1
  left : ∀ j, 1/2 < (m:ℝ)/k j
  high : ∀ j, (m:ℝ)^2+1 < (n:ℝ)/(k j:ℝ)^2
  lo : ∀ j, 1 ≤ (k j:ℝ)

theorem size_exists [Finite J] (k : J → ℕ) (hk : ∀ j, 1 ≤ k j) :
    Nonempty (Size k) := by
  let _ := Fintype.ofFinite J
  let m := Finset.univ.sup k + 1
  have h (j : J) : (k j:ℝ) ≤ (m:ℝ) := by
    have v : k j ≤ m := (Finset.le_sup (f := k) (Finset.mem_univ j)).trans (Nat.le_succ _)
    exact_mod_cast v
  have kl (j : J) : (1:ℝ) ≤ k j := by exact_mod_cast hk j
  have km : (1:ℝ) ≤ m := by exact_mod_cast (Nat.succ_pos (Finset.univ.sup k))
  obtain ⟨n,hn⟩ := exists_nat_gt (((m:ℝ)^2+1)*(m:ℝ)^2 + ((m:ℝ)^2 +2*m + 2))
  let d : Width := ⟨1/(100*(1+(m:ℝ))),by positivity,
    (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))⟩
  refine ⟨⟨d,m,n,km,?_,?_,?_,?_,kl⟩⟩
  · linarith [show 0 ≤ ((m:ℝ)^2+1)*(m:ℝ)^2 by positivity]
  · intro j
    change (1+(k j:ℝ))*(2*(1/(100*(1+(m:ℝ))))) < 1
    rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith [h j]
  · intro j
    rw [lt_div_iff₀ (by linarith [kl j])]
    linarith [h j]
  · intro j
    rw [lt_div_iff₀ (sq_pos_of_pos (by linarith [kl j]))]
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (h j) 2)
      (show 0 ≤ (m:ℝ)^2 + 1 by positivity)
    linarith [sq_nonneg (m:ℝ)]

namespace Size
variable {k : J → ℕ} (s : Size k)

include s
theorem pos (j : J) : (0:ℝ) < k j := by linarith [s.lo j]

theorem short (j : J) : (s.m:ℝ)/(k j) ≤ s.m := by
  rw [div_le_iff₀ (s.pos j)]
  nlinarith [s.floor,s.lo j]

theorem commonX {Q : Field} (h : ∀ x y : ℝ, 1/2 < x → x^2+1 < y → Q x y)
    (j : J) : arrive (k j) Q s.m s.n := by
  apply h _ _ (s.left j)
  have a := pow_le_pow_left₀ (show 0 ≤ (s.m:ℝ)/k j by positivity) (s.short j) 2
  linarith [s.high j]
end Size
end GridCode.Board
