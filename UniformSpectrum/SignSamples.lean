import SignIndex
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Realization of a prescribed finite sign pattern -/
open Polynomial Filter Topology Set
open scoped Classical
noncomputable section
namespace RealDec

variable {A : Type} (f : A → Pol)

def meets (l : List (A × ℤ)) (x : ℝ) := ∀ z ∈ l, atP (f z.1) x = z.2

theorem constant_interval {a b : ℝ} (e : a ≤ b) {p : Pol}
    (h : ∀ x ∈ Icc a b, x ∉ zeros p) : atP p a = atP p b := by
  by_cases m : p = 0
  · simp [m,atP]
  have n : ∀ x ∈ Icc a b, eval x p ≠ 0 :=
    fun x u v => h x u (mem_zeros.mpr ⟨m,v⟩)
  have bad : (0:ℝ) ∉ (fun x => p.eval x) '' Icc a b :=
    fun ⟨x,hx,g⟩ => n _ hx g
  rcases (n a (left_mem_Icc.mpr e)).lt_or_gt with u|u <;>
    rcases (n b (right_mem_Icc.mpr e)).lt_or_gt with v|v
  · simp [atP,u,v]
  · exact (bad (intermediate_value_Icc e p.continuousOn ⟨u.le,v.le⟩)).elim
  · exact (bad (intermediate_value_Icc' e p.continuousOn ⟨v.le,u.le⟩)).elim
  simp [atP,u,v]

theorem same_cell {l : List (A × ℤ)} {p : Pol}
    (h : ∀ z ∈ l, zeros (f z.1) ⊆ zeros p)
    {a b : ℝ} (e : a ≤ b) (v : ∀ x ∈ Icc a b, x ∉ zeros p) :
    meets f l a ↔ meets f l b := by
  have w (z) (hz : z ∈ l) : atP (f z.1) a = atP (f z.1) b :=
    constant_interval e fun _ g y => v _ g (h z hz y)
  exact ⟨fun a z hz => (w z hz).symm.trans (a z hz),fun b z hz => (w z hz).trans (b z hz)⟩

theorem at_top (l : List (A × ℤ)) :
    ∀ᶠ y in atTop, (meets f l y ↔ ∀ z ∈ l, posEnd (f z.1) = z.2) := by
  have u : ∀ᶠ y in atTop, ∀ z ∈ l, atP (f z.1) y = posEnd (f z.1) := by
    induction l with
    | nil => simp
    | cons z l ih =>
      filter_upwards [topSign (f z.1),ih] with y a b
      simpa using And.intro a b
  filter_upwards [u] with y v
  exact ⟨fun a z hz => (v z hz).symm.trans (a z hz),fun b z hz => (v z hz).trans (b z hz)⟩

theorem at_bot (l : List (A × ℤ)) :
    ∀ᶠ y in atBot, (meets f l y ↔ ∀ z ∈ l, negEnd (f z.1) = z.2) := by
  have u : ∀ᶠ y in atBot, ∀ z ∈ l, atP (f z.1) y = negEnd (f z.1) := by
    induction l with
    | nil => simp
    | cons z l ih =>
      filter_upwards [botSign (f z.1),ih] with y a b
      simpa using And.intro a b
  filter_upwards [u] with y v
  exact ⟨fun a z hz => (v z hz).symm.trans (a z hz),fun b z hz => (v z hz).trans (b z hz)⟩

/-- Besides the two tails, it suffices to sample roots and critical points
of any nonzero product containing all the nonzero input polynomials. -/
theorem sample {l : List (A × ℤ)} {p : Pol}
    (h : ∀ z ∈ l, zeros (f z.1) ⊆ zeros p) :
    (∃ x, meets f l x) ↔ (∀ z ∈ l, posEnd (f z.1) = z.2) ∨
      (∀ z ∈ l, negEnd (f z.1) = z.2) ∨
      (∃ x ∈ zeros p, meets f l x) ∨ (∃ x ∈ zeros (derivative p), meets f l x) := by
  constructor
  · rintro ⟨x,m⟩
    by_cases ex : x ∈ zeros p
    · exact Or.inr (Or.inr (Or.inl ⟨x,ex,m⟩))
    let L := (zeros p).filter (· < x)
    let R := (zeros p).filter (x < ·)
    by_cases hr : R.Nonempty
    swap
    · obtain ⟨y,v,b⟩ := ((at_top f l).and (eventually_ge_atTop x)).exists
      refine Or.inl (v.mp ((same_cell f h b ?_).mp m))
      rintro z ⟨a,_⟩ t
      exact a.eq_or_lt.elim (fun e => ex (e.symm ▸ t)) fun u => hr ⟨z,Finset.mem_filter.mpr ⟨t,u⟩⟩
    refine Or.inr ?_
    by_cases hl : L.Nonempty
    swap
    · obtain ⟨y,v,b⟩ := ((at_bot f l).and (eventually_le_atBot x)).exists
      refine Or.inl (v.mp ((same_cell f h b ?_).mpr m))
      rintro z ⟨_,a⟩ t
      exact a.eq_or_lt.elim (fun e => ex (e ▸ t)) fun u => hl ⟨z,Finset.mem_filter.mpr ⟨t,u⟩⟩
    obtain ⟨a,ha,v⟩ := Finset.exists_max_image L id hl
    obtain ⟨b,hb,w⟩ := Finset.exists_min_image R id hr
    obtain ⟨ea,u⟩ := Finset.mem_filter.mp ha
    obtain ⟨eb,t⟩ := Finset.mem_filter.mp hb
    obtain ⟨np,va⟩ := mem_zeros.mp ea
    have vb := (mem_zeros.mp eb).2
    have nd : derivative p ≠ 0 := by
      intro z
      have e := eq_C_of_derivative_eq_zero z
      have r : p = C (p.coeff 0) := e
      have g : p.coeff 0 = 0 := by
        have y := congrArg (eval a) r
        rwa [va,eval_C,eq_comm] at y
      exact np (by rw [r,g,map_zero])
    obtain ⟨y,⟨ay,yb⟩,vy⟩ := exists_deriv_eq_zero (u.trans t) p.continuousOn (va.trans vb.symm)
    have off (z) (az : a < z) (zb : z < b) : z ∉ zeros p := by
      intro ez
      rcases lt_trichotomy z x with g|g|g
      · exact az.not_ge (v z (Finset.mem_filter.mpr ⟨ez,g⟩))
      · exact ex (g ▸ ez)
      exact zb.not_ge (w z (Finset.mem_filter.mpr ⟨ez,g⟩))
    refine Or.inr (Or.inr ⟨y,mem_zeros.mpr ⟨nd,by rwa [p.deriv] at vy⟩,?_⟩)
    rcases le_total x y with e|e
    · exact (same_cell f h e (fun _ s => off _ (u.trans_le s.1) (s.2.trans_lt yb))).mp m
    exact (same_cell f h e (fun _ s => off _ (ay.trans_le s.1) (s.2.trans_lt t))).mpr m
  rintro (a|a|⟨z,_,a⟩|⟨z,_,a⟩)
  · obtain ⟨x,e⟩ := (at_top f l).exists
    exact ⟨x,e.mpr a⟩
  · obtain ⟨x,e⟩ := (at_bot f l).exists
    exact ⟨x,e.mpr a⟩
  · exact ⟨z,a⟩
  exact ⟨z,a⟩

/-- An integer combination of signs. The first coordinate is a
polynomial name and the second coordinate is its weight. -/
abbrev Series (A : Type) := List (A × ℤ)

def val (v : Series A) (x : ℝ) := (v.map fun z => z.2 * atP (f z.1) x).sum

def atom (one : A) (mul : A → A → A) (z : A × ℤ) : Series A :=
  let square := mul z.1 z.1
  if z.2 = 0 then [(one,2),(square,-2)]
  else if z.2 = 1 ∨ z.2 = -1 then [(square,1),z] else []

def mix (mul : A → A → A) (v w : Series A) : Series A :=
  v.flatMap fun r => w.map fun s => (mul r.1 s.1,r.2*s.2)

def expand (one : A) (mul : A → A → A) (l : List (A × ℤ)) : Series A :=
  l.foldr (fun z w => mix mul (atom one mul z) w) [(one,1)]

def score (p : Pol) (v : Series A) := (v.map fun z => z.2 * query p (f z.1)).sum

variable {one : A} {mul : A → A → A}

theorem atom_eval (ho : f one = 1) (hm : ∀ i j, f (mul i j) = f i * f j)
    (z : A × ℤ) (x : ℝ) : val f (atom one mul z) x = if atP (f z.1) x = z.2 then 2 else 0 := by
  have e := sg_trichotomy ((f z.1).eval x)
  unfold atom val atP
  by_cases h : z.2 = 0
  · rcases e with v|v|v <;> simp [h,ho,hm,sg_mul,v]
  by_cases g : z.2 = 1 ∨ z.2 = -1
  · rcases e with v|v|v <;> rcases g with a|a <;> norm_num [a,hm,sg_mul,v]
  push Not at g
  rcases e with v|v|v <;> simp [v,h,Ne.symm h,g.1,g.2,g.1.symm,g.2.symm]

theorem mix_eval (hm : ∀ i j, f (mul i j) = f i * f j) (v w : Series A) (x : ℝ) :
    val f (mix mul v w) x = val f v x * val f w x := by
  have single (r : A × ℤ) :
      val f (w.map fun s => (mul r.1 s.1,r.2*s.2)) x = (r.2 * atP (f r.1) x) * val f w x := by
    induction w with
    | nil => simp [val]
    | cons a w ih =>
      unfold val at *
      simp only [List.map_cons,List.sum_cons,ih,mul_add]
      simp only [atP,hm,eval_mul,sg_mul]
      ring
  induction v with
  | nil => simp [mix,val]
  | cons a v ih =>
    specialize single a
    unfold val at *
    unfold mix at *
    simp only [List.flatMap_cons,List.map_append,List.sum_append,single,ih,List.map_cons,List.sum_cons]
    ring

theorem expand_eval (ho : f one = 1) (hm : ∀ i j, f (mul i j) = f i * f j)
    (l : List (A × ℤ)) (x : ℝ) :
    val f (expand one mul l) x = if meets f l x then (2:ℤ)^l.length else 0 := by
  induction l with
  | nil => simp [expand,meets,val,atP,ho]
  | cons z l ih =>
    change val f (mix mul (atom one mul z) (expand one mul l)) x = _
    rw [mix_eval f hm,atom_eval f ho hm,ih]
    have e : meets f (z::l) x ↔ atP (f z.1) x = z.2 ∧ meets f l x := by simp [meets]
    by_cases h : atP (f z.1) x = z.2 <;> by_cases u : meets f l x <;>
      simp [e,h,u,pow_succ,mul_comm]

theorem score_eval (v : Series A) (p : Pol) :
    score f p v = ∑ x ∈ zeros p, 2 * val f v x := by
  induction v with
  | nil => simp [score,val]
  | cons a v ih =>
    change a.2 * query p (f a.1) + score f p v =
      ∑ x ∈ zeros p, 2 * (a.2 * atP (f a.1) x + val f v x)
    rw [ih,query_eq,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem root_test (ho : f one = 1) (hm : ∀ i j, f (mul i j) = f i * f j)
    (l : List (A × ℤ)) (p : Pol) :
    0 < score f p (expand one mul l) ↔ ∃ x ∈ zeros p, meets f l x := by
  rw [score_eval]
  simp_rw [expand_eval f ho hm]
  rw [Finset.sum_pos_iff_of_nonneg (by intro x _; split <;> positivity)]
  apply exists_congr
  intro x
  by_cases h : meets f l x
  · simp [h,show 0 < (2:ℤ) * 2^l.length by positivity]
  simp [h]

#print axioms sample
#print axioms root_test
end RealDec
end

