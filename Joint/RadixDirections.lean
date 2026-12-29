import ChartSearch
import JointPatterns
import Std.Data.HashSet.Lemmas

/-! # Deterministic avoidance of rational hyperplanes

A rational step in a basis direction is chosen small enough to keep
every nonzero reading nonzero. A reading which vanishes afterwards
must already have been zero and must annihilate the basis direction.
-/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

namespace Nudge

def gap (x i f : Six) : ℚ :=
  if dot f x = 0 then 1 else |dot f x| / (|dot f i|+1)
def small (x i : Six) (s : Sweep Six) (b : ℚ) :=
  s.fold (fun f z => min (gap x i f) z) b
def step (b : ℚ) (s : Sweep Six) (i x : Six) : Six := x + small x i s b • i

def offsetAll (b : ℚ) (s : Sweep Six) : List Six → Six → Six
  | [],x => x
  | i::l,x => step b s i (offsetAll b s l x)

def basis : List Six := [lift a,lift b,lift c,lift d,last fifth,sixth]
def epsilon (n : ℕ) := (1/2:ℚ)^n
def avoid (s : Sweep Six) (x : Six) (n : ℕ) := offsetAll (epsilon n) s basis x

theorem gap_pos (x i f : Six) : 0 < gap x i f := by
  unfold gap
  split
  · exact zero_lt_one
  next h => exact div_pos (abs_pos.mpr h) (by positivity)

theorem small_ok (x i : Six) (s : Sweep Six) {b : ℚ} (hb : 0 < b) :
    0 < small x i s b ∧ small x i s b ≤ b ∧ ∀ f ∈ s, small x i s b ≤ gap x i f := by
  induction s generalizing b with
  | nil => exact ⟨hb,le_rfl,fun _ h => (Sweep.mem_nil _ h).elim⟩
  | give f =>
    change 0 < min (gap x i f) b ∧ min (gap x i f) b ≤ b ∧ _
    refine ⟨lt_min (gap_pos ..) hb,min_le_right ..,fun g h => ?_⟩
    obtain rfl := (Sweep.mem_give ..).mp h
    exact min_le_left ..
  | split p q l r =>
    have h := r () hb
    have k := l () h.1
    refine ⟨k.1,k.2.1.trans h.2.1,fun g v => ?_⟩
    rcases (Sweep.mem_split ..).mp v with a|a
    · exact k.2.2 g a
    exact k.2.1.trans (h.2.2 g a)

theorem dot_add (f x i : Six) (r : ℚ) : dot f (x + r • i) = dot f x + r * dot f i := by
  simp [dot]
  ring

theorem step_zero {s : Sweep Six} {b : ℚ} (hb : 0 < b) {f : Six} (h : f ∈ s)
    {x i : Six} (e : dot f (step b s i x) = 0) : dot f x = 0 ∧ dot f i = 0 := by
  obtain ⟨p,_,k⟩ := small_ok x i s hb
  rw [step,dot_add] at e
  have z : dot f x = 0 := by
    by_contra ne
    have g := k f h
    rw [gap,if_neg ne,le_div_iff₀ (by positivity)] at g
    have v : small x i s b * |dot f i| = |dot f x| := by
      rw [← abs_of_pos p,← abs_mul,show small x i s b * dot f i = -dot f x by linarith,abs_neg]
    linarith
  rw [z,zero_add] at e
  exact ⟨z,(mul_eq_zero.mp e).resolve_left p.ne'⟩

theorem offset_zero {s : Sweep Six} {b : ℚ} (hb : 0 < b) {f : Six} (h : f ∈ s)
    {l : List Six} {x : Six} (e : dot f (offsetAll b s l x) = 0) :
    ∀ i ∈ l, dot f i = 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨a,t⟩ := step_zero hb h e
    exact fun j m => (List.mem_cons.mp m).elim (fun u => u.symm ▸ t) (ih a j)

theorem nonzero {s : Sweep Six} {f : Six} (h : f ∈ s) (x : Six) (n : ℕ) :
    dot f (avoid s x n) = 0 → f = 0 := by
  intro e
  have v := offset_zero (show 0 < epsilon n by unfold epsilon; positivity) h (l := basis) (x := x) e
  obtain ⟨⟨⟨p,q,r,t⟩,u⟩,w⟩ := f
  simp [basis,lift,first,last,fifth,sixth,dot,a,b,c,d] at v
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := v
  rfl

end Nudge
end Stencil
#print axioms Stencil.Nudge.nonzero

/-! # Three explicit pivot directions converging to the standard section -/
open Filter Topology
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
open RationalSetup
namespace Stencil

namespace Nudge
def nextTwo (v : List Six) (x : Six) :=
  let s := Sweep.ofList v
  s.bind fun h => s.map (fun k => residualQ x h k)

def nextThree (v : List Six) (x y : Six) :=
  let s := Sweep.ofList v
  s.bind fun h => s.bind fun k => s.map fun z =>
    residualQ y (residualQ x h k) (residualQ x h z)

def one (v : List Six) (n : ℕ) := avoid (Sweep.ofList v) normal.1 n
def two (v : List Six) (n : ℕ) := avoid (nextTwo v (one v n)) normal.2.1 n
def three (v : List Six) (n : ℕ) := avoid (nextThree v (one v n) (two v n)) normal.2.2 n
def directions (v : List Six) (n : ℕ) : Triple := (one v n,two v n,three v n)

theorem checked (v : List Six) (n : ℕ) : pivots v (directions v n) = true := by
  have ok {s : Sweep Six} {f : Six} (h : f ∈ s) (x : Six) : goodAt (avoid s x n) f = true := by
    rw [goodAt,decide_eq_true_eq]
    exact or_iff_not_imp_left.mpr fun g => nonzero h x n (not_not.mp g)
  simp only [pivots,List.all_eq_true,Bool.and_eq_true,directions]
  intro h a
  have ha := Sweep.mem_ofList.mpr a
  refine ⟨ok ha _,fun k b => ?_⟩
  have kb := Sweep.mem_ofList.mpr b
  refine ⟨ok (s := nextTwo v (one v n)) ?_ _,fun z c =>
    ok (s := nextThree v (one v n) (two v n)) ?_ _⟩
  · exact Sweep.mem_bind.mpr ⟨h,ha,Sweep.mem_map.mpr ⟨k,kb,rfl⟩⟩
  exact Sweep.mem_bind.mpr ⟨h,ha,Sweep.mem_bind.mpr ⟨k,kb,
    Sweep.mem_map.mpr ⟨z,Sweep.mem_ofList.mpr c,rfl⟩⟩⟩

noncomputable section
theorem real_step (b : ℚ) (s : Sweep Six) (i x : Six) :
    real (step b s i x) = real x + (small x i s b:ℝ) • real i := by
  simp [step,real]

theorem tiny (x : ℕ → Six) (s : ℕ → Sweep Six) (i : Six) :
    Tendsto (fun n => (small (x n) i (s n) (epsilon n):ℝ)) atTop (𝓝 0) := by
  have h (n) := small_ok (x n) i (s n) (show 0 < epsilon n by unfold epsilon; positivity)
  have e : Tendsto (fun n => (epsilon n:ℝ)) atTop (𝓝 0) := by
    simp only [epsilon,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
    (fun n => (Rat.cast_nonneg.mpr (h n).1.le)) (fun n => Rat.cast_le.mpr (h n).2.1)

theorem converges (l : List Six) (x : Six) (s : ℕ → Sweep Six) :
    Tendsto (fun n => real (offsetAll (epsilon n) (s n) l x)) atTop (𝓝 (real x)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons i l ih =>
    have w := (tiny (fun n => offsetAll (epsilon n) (s n) l x) s i).smul
      (tendsto_const_nhds (x := real i))
    simpa only [offsetAll,real_step,zero_smul,add_zero] using ih.add w

theorem approach (v : List Six) :
    Tendsto (fun n => dirs (directions v n)) atTop (𝓝 std) := by
  rw [← normal_dirs]
  exact (converges basis normal.1 (fun _ => Sweep.ofList v)).prodMk_nhds
    ((converges basis normal.2.1 (fun n => nextTwo v (one v n))).prodMk_nhds
      (converges basis normal.2.2 (fun n => nextThree v (one v n) (two v n))))

end
end Nudge
end Stencil
#print axioms Stencil.Nudge.checked
#print axioms Stencil.Nudge.approach

/-! # Deduplication of a rational stencil -/
namespace Stencil
def unique (l : List Six) : List Six := (Std.HashSet.ofList l).toList

theorem mem_unique {l : List Six} {v : Six} : v ∈ unique l ↔ v ∈ l := by
  rw [unique,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem]

end Stencil
#print axioms Stencil.mem_unique

/-! # Integral representatives of rational covectors

The bounds are projective. Clearing the six denominators at the beginning
suffices, and a cross product maintains the invariant under a pivot.
-/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
namespace Stencil.Radix
open Nudge

def Small (B : ℕ) (x : ℚ) := ∃ z : ℤ, x = z ∧ z.natAbs ≤ B
def Integral (B : ℕ) (f : Six) := ∀ i ∈ basis, Small B (dot f i)
def Bounded (B : ℕ) (f : Six) := ∃ r : ℚ, r ≠ 0 ∧ Integral B (r • f)

variable {A B : ℕ} {x y : ℚ} {f g : Six}
theorem Small.weaken (h : Small A x) (e : A ≤ B) : Small B x := by
  obtain ⟨z,w,t⟩ := h
  exact ⟨z,w,t.trans e⟩

theorem Small.mul (a : Small A x) (b : Small B y) : Small (A*B) (x*y) := by
  obtain ⟨s,rfl,p⟩ := a
  obtain ⟨t,rfl,q⟩ := b
  exact ⟨s*t,by simp,by rw [Int.natAbs_mul]; exact Nat.mul_le_mul p q⟩

theorem Small.sub (a : Small A x) (b : Small B y) : Small (A+B) (x-y) := by
  obtain ⟨s,rfl,p⟩ := a
  obtain ⟨t,rfl,q⟩ := b
  exact ⟨s-t,by simp,(Int.natAbs_sub_le ..).trans (Nat.add_le_add p q)⟩

theorem dot_scale (r : ℚ) (f i : Six) : dot (r • f) i = r * dot f i := by
  simp [dot]
  ring

theorem dot_sub (f g i : Six) : dot (f-g) i = dot f i - dot g i := by
  simp [dot]
  ring

theorem Bounded.weaken (h : Bounded A f) (e : A ≤ B) : Bounded B f := by
  obtain ⟨r,n,t⟩ := h
  exact ⟨r,n,fun i u => (t i u).weaken e⟩

def denom (f : Six) := (basis.map fun i => (dot f i).den).prod
def digits (f : Six) := (basis.map fun i => (dot f i).num.natAbs).sum
def magnitude (f : Six) := denom f * digits f
def height (l : List Six) := (l.map magnitude).foldr max 0

theorem denom_pos (f : Six) : 0 < denom f := by
  apply List.prod_pos
  intro n h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact Rat.den_pos _

theorem bound (f : Six) : Bounded (magnitude f) f := by
  refine ⟨denom f,by exact_mod_cast (denom_pos f).ne',fun i h => ?_⟩
  have v : (dot f i).den ∣ denom f :=
    List.dvd_prod (List.mem_map.mpr ⟨i,h,rfl⟩)
  obtain ⟨m,eq⟩ := v
  have le : m ≤ denom f := eq.symm ▸ Nat.le_mul_of_pos_left m (dot f i).den_pos
  have b : (dot f i).num.natAbs ≤ digits f :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨i,h,rfl⟩)
  refine ⟨m * (dot f i).num,?_,?_⟩
  · rw [dot_scale,eq,Nat.cast_mul,mul_comm (↑(dot f i).den : ℚ),mul_assoc,
      Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul le b

theorem height_ok {l : List Six} (h : f ∈ l) : Bounded (height l) f := by
  refine (bound f).weaken ?_
  induction l with
  | nil => contradiction
  | cons g l ih =>
    rw [height,List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|u
    · exact le_max_left ..
    exact (ih u).trans (le_max_right ..)

end Stencil.Radix
#print axioms Stencil.Radix.height_ok

/-! # A direction with six base-T digits

With T greater than the coordinate bound the last digit of a vanishing
pairing must be zero. Removing the six digits forces the covector to
vanish. Only six scalar additions are needed, for any number of tests.
-/
namespace Stencil.Radix
open Nudge

def shift (t : ℕ) : List Six → Six → Six
  | [],x => x
  | i::l,x => shift t l x + ((t:ℚ)^(l.length+1))⁻¹ • i

def limit (B t : ℕ) : ℕ → ℕ
  | 0 => B + 2*B
  | n+1 => t * limit B t n + B

def Start (x : Six) := ∃ i ∈ basis, x = i - (2:ℚ) • lift d

variable {B t : ℕ} {x f : Six}
theorem first : Start normal.1 := ⟨lift a,by simp [basis],by norm_num [normal,lift,last,a,d,Stencil.first]⟩
theorem second : Start normal.2.1 := ⟨lift b,by simp [basis],by norm_num [normal,lift,last,b,d,Stencil.first]⟩
theorem third : Start normal.2.2 := ⟨lift c,by simp [basis],by norm_num [normal,lift,last,c,d,Stencil.first]⟩

theorem base_case (u : Start x) (h : Integral B f) : Small (B + 2*B) (dot f x) := by
  obtain ⟨i,b,rfl⟩ := u
  have e : dot f (i - (2:ℚ) • lift d) = dot f i - (2:ℚ) * dot f (lift d) := by
    simp [dot]
    ring
  rw [e]
  exact (h i b).sub ((show Small 2 2 from ⟨2,by norm_num,by decide⟩).mul
    (h _ (by simp [basis])))

theorem scale_step (ht : 0 < t) (l : List Six) (i x f : Six) :
    (t:ℚ)^(i::l).length * dot f (shift t (i::l) x) =
      t * ((t:ℚ)^l.length * dot f (shift t l x)) + dot f i := by
  rw [shift,List.length_cons,dot_add,mul_add,← mul_assoc (_^_) (_⁻¹),
    mul_inv_cancel₀ (by positivity),one_mul,pow_succ',mul_assoc]

theorem digit_zero {p q : ℚ} {L : ℕ} (h : B < t) (a : Small L p) (b : Small B q)
    (e : (t:ℚ) * p + q = 0) : p = 0 ∧ q = 0 := by
  obtain ⟨u,rfl,_⟩ := a
  obtain ⟨v,rfl,m⟩ := b
  have c : (t:ℤ) * u + v = 0 := by exact_mod_cast e
  have j := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left c)
  rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at j
  have z : u = 0 := by
    by_contra ne
    have r := Nat.le_mul_of_pos_right t (Int.natAbs_pos.mpr ne)
    omega
  simp [z] at c
  simp [z,c]

theorem Small.add {A B : ℕ} {x y : ℚ} (a : Small A x) (b : Small B y) : Small (A+B) (x+y) := by
  obtain ⟨s,rfl,p⟩ := a
  obtain ⟨w,rfl,q⟩ := b
  exact ⟨s+w,by simp,(Int.natAbs_add_le ..).trans (Nat.add_le_add p q)⟩

theorem digits_ok (h : B < t) (u : Start x) (a : Integral B f) (l : List Six)
    (e : l ⊆ basis) : Small (limit B t l.length) ((t:ℚ)^l.length * dot f (shift t l x)) ∧
    (dot f (shift t l x) = 0 → ∀ i ∈ l, dot f i = 0) := by
  induction l with
  | nil => simpa [limit,shift] using base_case u a
  | cons i l ih =>
    obtain ⟨j,k⟩ := ih fun _ r => e (List.mem_cons_of_mem i r)
    have b := a i (e List.mem_cons_self)
    have tp : 0 < t := by omega
    rw [scale_step tp]
    constructor
    · exact ((show Small t t from ⟨t,by simp,by simp⟩).mul j).add b
    intro g
    have y := scale_step tp l i x f
    rw [g,mul_zero] at y
    obtain ⟨r,s⟩ := digit_zero h j b y.symm
    have w := (mul_eq_zero.mp r).resolve_left (by positivity)
    exact fun z v => (List.mem_cons.mp v).elim (fun p => p.symm ▸ s) (k w z)

theorem inject (h : B < t) (u : Start x) (coef : Bounded B f) :
    goodAt (shift t basis x) f = true := by
  obtain ⟨r,z,v⟩ := coef
  rw [goodAt,decide_eq_true_eq]
  by_cases p : dot f (shift t basis x) = 0
  · right
    have w := (digits_ok h u v basis (fun _ z => z)).2 (by rw [dot_scale,p,mul_zero])
    have d0 : r • f = 0 := by
      generalize r • f = g at *
      obtain ⟨⟨⟨a1,a2,a3,a4⟩,a5⟩,a6⟩ := g
      simp [basis,lift,Stencil.first,last,fifth,sixth,dot,a,b,c,d] at w
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := w
      rfl
    exact (smul_eq_zero.mp d0).resolve_left z
  exact Or.inl p

end Stencil.Radix
#print axioms Stencil.Radix.inject

/-! # Bounds survive successive elimination -/
namespace Stencil.Radix
open Nudge
variable {B t : ℕ} {x f g h k : Six}

def next (B t : ℕ) : ℕ :=
  let W := limit B t basis.length * B
  max B (W+W)

theorem cross_eq {u : Six} {p r s : ℚ} (e : dot h u ≠ 0) :
    (p * dot (r • h) u * s) • residualQ u h k =
      (p * dot (r • h) u) • (s • k) - (p * dot (s • k) u) • (r • h) := by
  rw [residualQ,smul_add,smul_smul,smul_smul,smul_smul,sub_eq_add_neg,
    ← neg_smul (p * dot (s • k) u * r) h]
  congr 2
  rw [dot_scale,dot_scale]
  field_simp

theorem cross_bound {L : ℕ} {a b : ℚ} (u : Integral B f) (v : Integral B g)
    (r : Small L a) (s : Small L b) : Integral (L*B+L*B) (a • g - b • f) := by
  intro i e
  rw [dot_sub,dot_scale,dot_scale]
  exact (r.mul (v i e)).sub (s.mul (u i e))

theorem eliminate (ht : B < t) (u : Start x) (a : Bounded B h) (b : Bounded B k) :
    Bounded (next B t) (residualQ (shift t basis x) h k) := by
  let y := shift t basis x
  by_cases z : dot h y = 0
  · have e : residualQ y h k = k := by simp [residualQ,z]
    rw [show shift t basis x = y from rfl,e]
    exact b.weaken (le_max_left ..)
  obtain ⟨r,r0,hr⟩ := a
  obtain ⟨s,s0,ks⟩ := b
  have t0 : 0 < t := by omega
  have h0 : dot (r • h) y ≠ 0 := by rw [dot_scale]; exact mul_ne_zero r0 z
  refine Bounded.weaken (B := next B t) ?_ (le_max_right ..)
  refine ⟨(t:ℚ)^basis.length * dot (r • h) y * s,
    mul_ne_zero (mul_ne_zero (by positivity) h0) s0,?_⟩
  rw [show shift t basis x = y from rfl,cross_eq z]
  exact cross_bound hr ks (digits_ok ht u hr basis (fun _ m => m)).1
    (digits_ok ht u ks basis (fun _ m => m)).1

def radix (B n : ℕ) := B + 2^n + 1
def nextBound (B n : ℕ) := next B (radix B n)
def move (B n : ℕ) (x : Six) := shift (radix B n) basis x
def triple (B n : ℕ) : Triple :=
  let C := nextBound B n
  let D := nextBound C n
  (move B n normal.1,move C n normal.2.1,move D n normal.2.2)

theorem large (B n : ℕ) : B < radix B n := Nat.lt_succ_of_le (Nat.le_add_right ..)

theorem checked (l : List Six) (n : ℕ) : pivots l (triple (height l) n) = true := by
  let B := height l
  let C := nextBound B n
  let D := nextBound C n
  simp only [pivots,List.all_eq_true,Bool.and_eq_true]
  intro f a
  have e := large B n
  have v := height_ok a
  refine ⟨inject e first v,fun g b => ?_⟩
  have r := eliminate e first v (height_ok b)
  have u := large C n
  refine ⟨inject u second r,fun j z => ?_⟩
  exact inject (large D n) third (eliminate u second r (eliminate e first v (height_ok z)))

end Stencil.Radix
#print axioms Stencil.Radix.eliminate
#print axioms Stencil.Radix.checked

/-! # Convergence of the radix perturbation -/
open Filter Topology
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice
namespace Stencil.Radix
open Nudge

def directions (l : List Six) (n : ℕ) := triple (height l) n

noncomputable section

theorem grows (B : ℕ → ℕ) (k : ℕ) :
    Tendsto (fun n => (radix (B n) n : ℝ)^(k+1)) atTop atTop := by
  have e (n) : 2^n ≤ radix (B n) n := (Nat.le_add_left _ _).trans (Nat.le_succ _)
  apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))
  intro n
  exact_mod_cast (e n).trans (Nat.le_self_pow (by omega : k+1 ≠ 0) _)

theorem motion (x i : Six) (r : ℚ) : real (x + r • i) = real x + (r:ℝ) • real i := by
  simp [real]

theorem tends (l : List Six) (B : ℕ → ℕ) (x : Six) :
    Tendsto (fun n => real (shift (radix (B n) n) l x)) atTop (𝓝 (real x)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons i l ih =>
    have w := (tendsto_inv_atTop_zero.comp (grows B l.length)).smul (tendsto_const_nhds (x := real i))
    simpa only [shift,motion,Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast,Function.comp_def,
      zero_smul,add_zero] using ih.add w

theorem approaches (l : List Six) :
    Tendsto (fun n => dirs (directions l n)) atTop (𝓝 std) := by
  rw [← normal_dirs]
  let B := height l
  let C := fun n => nextBound B n
  let D := fun n => nextBound (C n) n
  exact (tends basis (fun _ => B) normal.1).prodMk_nhds
    ((tends basis C normal.2.1).prodMk_nhds (tends basis D normal.2.2))

end
end Stencil.Radix
#print axioms Stencil.Radix.approaches

