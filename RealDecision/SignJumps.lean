import Mathlib.Analysis.Polynomial.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Topology.LocallyConstant.Basic

/-! # Telescoping the changes of sign of a real polynomial -/
open Polynomial Filter Topology Set
open scoped Classical
noncomputable section
namespace RealDec

def sg (a : ℝ) : ℤ := if 0 < a then 1 else if a < 0 then -1 else 0

@[simp] theorem sg_zero : sg 0 = 0 := by simp [sg]
@[simp] theorem sg_pos {x : ℝ} (h : 0 < x) : sg x = 1 := by simp [sg,h]
@[simp] theorem sg_negval {x : ℝ} (h : x < 0) : sg x = -1 := by simp [sg,h,not_lt.mpr h.le]
@[simp] theorem sg_one : sg 1 = 1 := sg_pos zero_lt_one

theorem sg_trichotomy (x : ℝ) : sg x = 0 ∨ sg x = 1 ∨ sg x = -1 := by
  rcases lt_trichotomy x 0 with h|h|h <;> simp [h]

@[simp] theorem sg_eq_zero {x : ℝ} : sg x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with h|h|h <;> simp [h] <;> linarith

theorem sg_mul (x y : ℝ) : sg (x*y) = sg x * sg y := by
  rcases lt_trichotomy x 0 with a|a|a <;> rcases lt_trichotomy y 0 with b|b|b <;>
    simp [a,b,mul_neg_of_neg_of_pos,mul_neg_of_pos_of_neg,mul_pos_of_neg_of_neg]

@[simp] theorem sg_neg (x : ℝ) : sg (-x) = -sg x := by
  simpa using (sg_mul (-1) x)

theorem sg_pow (x : ℝ) (n : ℕ) : sg (x^n) = sg x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,sg_mul,ih]

theorem sg_ne_sq {x : ℝ} (h : x ≠ 0) : sg x * sg x = 1 := by
  rw [← sg_mul]
  exact sg_pos (mul_self_pos.mpr h)

abbrev Pol := ℝ[X]
def atP (p : Pol) (x : ℝ) := sg (p.eval x)

theorem localSign {p : Pol} {x : ℝ} (h : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, atP p y = atP p x := by
  have c := p.continuous.continuousAt (x := x)
  rcases h.lt_or_gt with hx|hx
  · exact (c.tendsto.eventually_lt_const hx).mono fun _ hy => (sg_negval hy).trans (sg_negval hx).symm
  exact (c.tendsto.eventually_const_lt hx).mono fun _ hy => (sg_pos hy).trans (sg_pos hx).symm

theorem factor {p : Pol} (h : p ≠ 0) (x : ℝ) :
    ∃ n : ℕ, ∃ q : Pol, p = (X-C x)^n*q ∧ q.eval x ≠ 0 := by
  obtain ⟨q,e,g⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p h x
  exact ⟨_,q,e,fun a => g (dvd_iff_isRoot.mpr a)⟩

theorem sides (p : Pol) (x : ℝ) :
    (∃ s, ∀ᶠ y in 𝓝[>] x, atP p y = s) ∧ (∃ s, ∀ᶠ y in 𝓝[<] x, atP p y = s) := by
  by_cases z : p = 0
  · exact ⟨⟨0,Eventually.of_forall fun _ => by simp [atP,z]⟩,
      ⟨0,Eventually.of_forall fun _ => by simp [atP,z]⟩⟩
  obtain ⟨n,q,rfl,hq⟩ := factor z x
  constructor
  · refine ⟨atP q x,?_⟩
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (localSign hq),
      self_mem_nhdsWithin] with y h hy
    have v : x < y := hy
    simpa [atP,sg_mul,sg_pow,sub_pos.mpr v] using h
  refine ⟨(-1:ℤ)^n * atP q x,?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (localSign hq),
    self_mem_nhdsWithin] with y h hy
  have v : y < x := hy
  simp only [atP,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sg_mul,sg_pow,sg_negval (sub_neg.mpr v)]
  rw [show sg (eval y q) = sg (eval x q) from h]

def sr (p : Pol) (x : ℝ) := (sides p x).1.choose
def sl (p : Pol) (x : ℝ) := (sides p x).2.choose

theorem nearR (p : Pol) (x : ℝ) : ∀ᶠ y in 𝓝[>] x, atP p y = sr p x :=
  (sides p x).1.choose_spec
theorem nearL (p : Pol) (x : ℝ) : ∀ᶠ y in 𝓝[<] x, atP p y = sl p x :=
  (sides p x).2.choose_spec

theorem sameR {p : Pol} {x : ℝ} {a : ℤ} (h : ∀ᶠ y in 𝓝[>] x, atP p y = a) :
    sr p x = a := by
  obtain ⟨_,u,v⟩ := ((nearR p x).and h).exists
  exact u.symm.trans v

theorem sameL {p : Pol} {x : ℝ} {a : ℤ} (h : ∀ᶠ y in 𝓝[<] x, atP p y = a) :
    sl p x = a := by
  obtain ⟨_,u,v⟩ := ((nearL p x).and h).exists
  exact u.symm.trans v

def jump (p : Pol) (x : ℝ) : ℤ := sr p x - sl p x
def posEnd (p : Pol) := sg p.leadingCoeff
def negEnd (p : Pol) := posEnd p * (-1:ℤ)^p.natDegree

theorem topSign (p : Pol) : ∀ᶠ y in atTop, atP p y = posEnd p := by
  by_cases h : p.natDegree = 0
  · have e : p = C p.leadingCoeff := by
      simpa [← coeff_natDegree,h] using eq_C_of_natDegree_eq_zero h
    refine Eventually.of_forall fun y => ?_
    have a : eval y p = p.leadingCoeff := by conv => lhs; rw [e,eval_C]
    unfold atP posEnd
    rw [a]
  have g : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)
  rcases le_total 0 p.leadingCoeff with a|a
  · have v : 0 < p.leadingCoeff := a.lt_of_ne (fun e => h (by simp [leadingCoeff_eq_zero.mp e.symm]))
    exact ((p.tendsto_atTop_of_leadingCoeff_nonneg g a).eventually (eventually_gt_atTop 0)).mono
      fun _ b => (sg_pos b).trans (sg_pos v).symm
  have v : p.leadingCoeff < 0 := a.lt_of_ne (fun e => h (by simp [leadingCoeff_eq_zero.mp e]))
  have t := (-p).tendsto_atTop_of_leadingCoeff_nonneg (by simpa using g) (by simpa using a)
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with y b
  exact (sg_negval (show p.eval y < 0 by simpa using b)).trans (sg_negval v).symm

theorem botSign (p : Pol) : ∀ᶠ y in atBot, atP p y = negEnd p := by
  filter_upwards [tendsto_neg_atBot_atTop.eventually (topSign (p.comp (-X)))] with y h
  simpa [atP,posEnd,negEnd,leadingCoeff_comp,sg_mul,sg_pow,eval_comp] using h

def zeros (p : Pol) := p.roots.toFinset

theorem mem_zeros {p : Pol} {x : ℝ} : x ∈ zeros p ↔ p ≠ 0 ∧ p.eval x = 0 := by
  by_cases e : p = 0
  · simp [zeros,e]
  simp only [zeros,Multiset.mem_toFinset,mem_roots e,IsRoot,e,ne_eq,not_false_eq_true,true_and]

theorem noRoot {p : Pol} {x : ℝ} (h : x ∉ zeros p) :
    sr p x = atP p x ∧ sl p x = atP p x := by
  have s : ∀ᶠ y in 𝓝 x, atP p y = atP p x := by
    by_cases a : p = 0
    · exact Eventually.of_forall fun _ => by simp [atP,a]
    exact localSign (fun b => h (mem_zeros.mpr ⟨a,b⟩))
  exact ⟨sameR (eventually_nhdsWithin_of_eventually_nhds s),
    sameL (eventually_nhdsWithin_of_eventually_nhds s)⟩

theorem away (S : Finset ℝ) (x : ℝ) : ∀ᶠ y in 𝓝[≠] x, y ∉ S := by
  have h : ∀ᶠ y in 𝓝[≠] x, ∀ z ∈ S, y ≠ z := by
    refine (S.eventually_all).mpr fun z _ => ?_
    by_cases e : x = z
    · subst z
      exact self_mem_nhdsWithin
    exact eventually_ne_nhdsWithin e
  exact h.mono fun _ a b => a _ b rfl

def tally (S : Finset ℝ) (f : ℝ → ℤ) (x : ℝ) := ∑ z ∈ S, if z ≤ x then f z else 0

theorem tallyR (S : Finset ℝ) (f : ℝ → ℤ) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, tally S f y = tally S f x := by
  have h : ∀ᶠ y in 𝓝[>] x, ∀ z ∈ S, z ≤ y ↔ z ≤ x := by
    refine S.eventually_all.mpr fun z _ => ?_
    by_cases a : z ≤ x
    · exact (show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin).mono
        fun y h => iff_of_true (a.trans h.le) a
    exact (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_of_not_ge a))).mono
      fun y h => iff_of_false (not_le.mpr h) a
  filter_upwards [h] with y v
  exact Finset.sum_congr rfl fun z hz => by simp only [v z hz]

theorem tallyL (S : Finset ℝ) (f : ℝ → ℤ) (x : ℝ) (e : x ∉ S → f x = 0) :
    ∀ᶠ y in 𝓝[<] x, tally S f y + f x = tally S f x := by
  have h : ∀ᶠ y in 𝓝[<] x, ∀ z ∈ S, z ≤ y ↔ z < x := by
    refine S.eventually_all.mpr fun z _ => ?_
    by_cases a : z < x
    · exact (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds a)).mono
        fun y h => iff_of_true (le_of_lt h) a
    exact (show ∀ᶠ y in 𝓝[<] x, y < x from self_mem_nhdsWithin).mono
      fun y h => iff_of_false (fun z => a (z.trans_lt h)) a
  filter_upwards [h] with y v
  have a : (∑ z ∈ S, if x = z then f z else 0) = f x := by
    by_cases hx : x ∈ S
    · simp [hx]
    simp [hx,e hx]
  unfold tally
  rw [← a,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  simp only [v z hz]
  rcases lt_trichotomy z x with l|l|l
  · simp [l,l.le,l.ne']
  · simp [l]
  simp [not_lt.mpr l.le,not_le.mpr l,l.ne]

theorem jumps (p : Pol) (S : Finset ℝ) (sub : zeros p ⊆ S) :
    ∑ z ∈ S, jump p z = posEnd p - negEnd p := by
  let g := fun x => sr p x - tally S (jump p) x
  have constant : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).mpr fun x => ?_
    rw [← nhdsNE_sup_pure x,← nhdsLT_sup_nhdsGT x,eventually_sup,eventually_sup]
    have e : x ∉ S → jump p x = 0 := by
      intro hx
      obtain ⟨a,b⟩ := noRoot (p := p) (x := x) (fun t => hx (sub t))
      simp [jump,a,b]
    refine ⟨⟨?_,?_⟩,by simp⟩
    · filter_upwards [tallyL S (jump p) x e,nearL p x,(away (zeros p) x).filter_mono
        (nhdsLT_le_nhdsNE x)] with y ht v m
      unfold g
      rw [(noRoot m).1,v,← ht,jump]
      abel
    filter_upwards [tallyR S (jump p) x,nearR p x,(away (zeros p) x).filter_mono
      (nhdsGT_le_nhdsNE x)] with y ht v m
    unfold g
    rw [(noRoot m).1,v,ht]
  have high : ∀ᶠ y in atTop, ∀ z ∈ S, z < y :=
    S.eventually_all.mpr fun z _ => eventually_gt_atTop z
  have low : ∀ᶠ y in atBot, ∀ z ∈ S, y < z :=
    S.eventually_all.mpr fun z _ => eventually_lt_atBot z
  obtain ⟨x,tx,hx⟩ := ((topSign p).and high).exists
  obtain ⟨y,ty,hy⟩ := ((botSign p).and low).exists
  have xt : tally S (jump p) x = ∑ z ∈ S, jump p z :=
    Finset.sum_congr rfl fun z hz => if_pos (hx z hz).le
  have yt : tally S (jump p) y = 0 :=
    Finset.sum_eq_zero fun z hz => if_neg (hy z hz).not_ge
  have eq := constant.apply_eq_of_preconnectedSpace x y
  have nx : x ∉ zeros p := fun a => lt_irrefl x (hx x (sub a))
  have ny : y ∉ zeros p := fun a => lt_irrefl y (hy y (sub a))
  unfold g at eq
  rw [(noRoot nx).1,(noRoot ny).1,tx,ty,xt,yt] at eq
  omega

#print axioms jumps
end RealDec
end

