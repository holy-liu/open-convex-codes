import GridModel

/-! # Openness and convexity of the normalized source regions. -/

namespace GridCode.Model
open Set Filter Topology

variable {T : Type*}

private theorem locally {P : ℕ → ℝ × ℝ → Prop}
    {p : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < p.2)
    (h : ∀ n, ∀ᶠ u in 𝓝 p, P n u)
    (large : ∀ (n : ℕ) (u : ℝ × ℝ), 0 < u.1 → 0 < u.2 → 2*u.1+3 < (n:ℝ) → P n u) :
    ∀ᶠ u in 𝓝 p, ∀ n, P n u := by
  obtain ⟨N,lt⟩ := exists_nat_gt (2*p.1+3)
  have r : ∀ᶠ u in 𝓝 p, 2*u.1+3 < (N:ℝ) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds lt
  have a : ∀ᶠ u in 𝓝 p, 0 < u.1 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hp
  have b : ∀ᶠ u in 𝓝 p, 0 < u.2 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hq
  have fin : ∀ᶠ u in 𝓝 p, ∀ n ∈ Set.Iio N, P n u :=
    (eventually_all_finite (Set.finite_Iio N)).mpr fun i _ => h i
  filter_upwards [a,b,r,fin] with u hu hv hl hf n
  rcases lt_or_ge n N with l|l
  · exact hf n l
  exact large n u hu hv (hl.trans_le (by exact_mod_cast l))

theorem openG : IsOpen {p : ℝ × ℝ | Carrier p.1 p.2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨hx,hy⟩ := pos hp
  have a : ∀ᶠ u in 𝓝 p, 1/2 < u.1 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hp.1
  refine a.and (locally (P:=fun n u => chord n u.1 < u.2) hx hy ?_ ?_)
  · intro n
    exact (isOpen_lt (f := fun u : ℝ × ℝ => chord n u.1)
      (g := fun u => u.2) (by unfold chord;fun_prop) continuous_snd).mem_nhds (hp.2 n)
  · intro n u hu hv h
    unfold chord
    nlinarith [mul_pos (show 0 < (n:ℝ) by linarith)
      (show 0 < (n:ℝ)-(2*u.1+3) by linarith)]

theorem openColor (a : ℕ → T) (s : T) : IsOpen {p : ℝ × ℝ | Color a s p.1 p.2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨hx,hy⟩ := pos hp.1
  refine Filter.inter_mem (openG.mem_nhds hp.1)
    (locally (P:=fun n u => 1 ≤ n → a n ≠ s → tangent n u.1 < u.2) hx hy ?_ ?_)
  · intro n
    by_cases hn : 1 ≤ n ∧ a n ≠ s
    · have q : ∀ᶠ u in 𝓝 p, tangent n u.1 < u.2 :=
        (isOpen_lt (by unfold tangent;fun_prop) (by fun_prop)).mem_nhds
          (hp.2 n hn.1 hn.2)
      exact q.mono (fun _ h _ _ => h)
    exact Eventually.of_forall (fun _ g h => (hn ⟨g,h⟩).elim)
  · intro n u hu hv h _ _
    unfold tangent
    nlinarith [mul_pos (show 0 < (n:ℝ) by linarith)
      (show 0 < (n:ℝ)-(2*u.1+3) by linarith)]

theorem openE : IsOpen {p : ℝ × ℝ | Exceptional p.1 p.2} :=
  (isOpen_lt (f:=fun _ : ℝ × ℝ => (0:ℝ)) (g:=Prod.fst)
    continuous_const continuous_fst).inter
    (isOpen_lt (f:=fun p : ℝ × ℝ => p.1^2) (g:=Prod.snd) (by fun_prop) continuous_snd)

private theorem avg {a b u v s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : a+b = 1) (h : u < v) (g : s < t) :
    a*u + b*s < a*v + b*t := by
  rcases ha.eq_or_lt with w|w
  · have := mul_lt_mul_of_pos_left g (show 0 < b by linarith)
    rwa [← w,zero_mul,zero_mul,zero_add,zero_add]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h w) (mul_le_mul_of_nonneg_left g.le hb)

theorem convexG : Convex ℝ {p : ℝ × ℝ | Carrier p.1 p.2} := by
  rintro ⟨x,y⟩ hx ⟨r,s⟩ hr a b ha hb e
  change Carrier (a*x+b*r) (a*y+b*s)
  constructor
  · have h := avg ha hb e hx.1 hr.1
    change a*(1/2)+b*(1/2) < a*x+b*r at h
    rwa [← add_mul,e,one_mul] at h
  intro n
  have h := avg ha hb e (hx.2 n) (hr.2 n)
  change a*chord n x + b*chord n r < a*y+b*s at h
  unfold chord at *
  linarith only [h,congrArg (fun t : ℝ => t*((n:ℝ)*(n+1)+1/100)) e]

theorem convexColor (t : ℕ → T) (c : T) :
    Convex ℝ {p : ℝ × ℝ | Color t c p.1 p.2} := by
  rintro ⟨x,y⟩ hx ⟨r,s⟩ hr a b ha hb e
  change Color t c (a*x+b*r) (a*y+b*s)
  refine ⟨convexG (x:=(x,y)) (y:=(r,s)) hx.1 hr.1 ha hb e,?_⟩
  intro n hn q
  have h := avg ha hb e (hx.2 n hn q) (hr.2 n hn q)
  change a*tangent n x + b*tangent n r < a*y+b*s at h
  unfold tangent at *
  linarith only [h,congrArg (fun u : ℝ => u*((n:ℝ)^2-1/10)) e]

theorem convexE : Convex ℝ {p : ℝ × ℝ | Exceptional p.1 p.2} := by
  rintro ⟨x,y⟩ hx ⟨r,s⟩ hr a b ha hb e
  change Exceptional (a*x+b*r) (a*y+b*s)
  constructor
  · have h := avg ha hb e hx.1 hr.1
    simpa using h
  have h := avg ha hb e hx.2 hr.2
  change a*x^2+b*r^2 < a*y+b*s at h
  linarith only [h, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-r)),
    congrArg (fun t : ℝ => t*(a*x^2+b*r^2)) e]

#print axioms openColor
#print axioms convexColor
#print axioms openE
#print axioms convexE
end GridCode.Model
