import BoardState

namespace GridCode.Board
open Pen Model Set
open scoped Classical

variable {J T B : Type} {k : J → ℕ} {r : Rules J T} {s : Size k}

theorem thin_mixed (d : Width) {a : ℕ → T} {a' : ℕ → B} {R : T → B → Prop} {x y : ℝ} {k : ℕ}
    (kk : 1 ≤ k) (hk : (1+(k:ℝ))*(2*d.e) < 1) (edge : ∀ n, 1 ≤ n → R (a n) (a' (k*n)))
    {b : T} {c : B} (h : Hue d a' c x y) (e : ¬ Exceptional x y)
    (v : Hue d a b (x/k) (y/(k:ℝ)^2)) : R b c := by
  have kp : (0 : ℝ) < k := by exact_mod_cast kk
  obtain ⟨n,_,hn,Hn⟩ := thin_color d a' h.1 e
  have eb : ¬ Exceptional (x/k) (y/(k:ℝ)^2) := by
    intro p
    have hl := p.2
    rw [div_pow,div_lt_div_iff_of_pos_right (sq_pos_of_pos kp)] at hl
    exact e ⟨(pos h.1).1,hl⟩
  obtain ⟨m,hm,near,Hm⟩ := thin_color d a v.1 eb
  have key : n = k*m := by
    rcases abs_lt.mp hn with ⟨u,l⟩
    rcases abs_lt.mp near with ⟨q,t⟩
    rw [lt_sub_iff_add_lt, lt_div_iff₀ kp] at q
    rw [sub_lt_iff_lt_add, div_lt_iff₀ kp] at t
    by_contra ne
    rcases lt_or_gt_of_ne ne with hlt|hlt
    · have p : (n:ℝ)+1 ≤ ↑(k*m) := by exact_mod_cast hlt
      rw [Nat.cast_mul] at p
      linarith
    · have p : (↑(k*m):ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hlt
      rw [Nat.cast_mul] at p
      linarith
  rw [(Hm b).mp v,(Hn c).mp h,key]
  exact edge m hm


variable {p : Space} {a : Run k r}

structure Clean (s : Size k) (p : Space) : Prop where
  active : shade (Thin s.d) .base p
  clear : ¬ shade Exceptional .base p

namespace Clean
variable (h : Clean s p)

include h in
theorem safe : ¬ Exceptional (X p / W p) (Y p / W p) :=
  fun g => h.clear ⟨h.active.1,g⟩

include h in
theorem unique (a : ℕ → T) : ∃ t, ∀ b, shade (Hue s.d a b) .base p ↔ b = t := by
  obtain ⟨n,_,_,c⟩ := thin_color s.d a h.active.2 h.safe
  exact ⟨a n,fun b => ⟨fun q => (c b).mp q.2, fun q => ⟨h.active.1,(c b).mpr q⟩⟩⟩

include h in
theorem one (a : ℕ → T) (e : (X-W) p = 0) (b : T) :
    shade (Hue s.d a b) .base p ↔ b = a 1 := by
  obtain ⟨n,hn,hx,c⟩ := thin_color s.d a h.active.2 h.safe
  change |X p / W p - (n:ℝ)| < _ at hx
  rw [show X p = W p from sub_eq_zero.mp e,div_self (show 0 < W p from h.active.1).ne'] at hx
  have n1 : n = 1 := by
    by_contra bad
    have big : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith [(abs_lt.mp hx).1,s.d.small]
  subst n
  exact ⟨fun q => (c b).mp q.2, fun q => ⟨h.active.1,(c b).mpr q⟩⟩

include h in
theorem edge (a : Run k r) (j : J) (b c : T)
    (arr : shade (mainField s a (incoming b j)) .base p)
    (col : shade (mainField s a (color c)) .base p) : r.edge j b c :=
  thin_relay s.d (by exact_mod_cast s.lo j) (s.fine j) (a.next j) col.2 h.safe arr.2

include h in
theorem succ (i : J) (e : ℕ) (arr : shade (slotField s i e (some true)) .base p) :
    shade (slotField s i (e+1) none) .base p := by
  obtain ⟨n,_,_,c⟩ := thin_color s.d (flag k i (e+1)) h.active.2 h.safe
  have H (n : ℕ) (_ : 1 ≤ n) : flag k i e n = true → flag k i (e+1) (k i*n) = true := by
    simp only [flag,decide_eq_true_eq,pow_succ']
    intro eq
    rw [eq]
  have q := thin_mixed s.d (R := fun x y => x = true → y = true)
    (b := true) (c := flag k i (e+1) n) (by exact_mod_cast s.lo i) (s.fine i) H
    ((c _).mpr rfl) h.safe arr.2 rfl
  exact ⟨h.active.1,(c _).mpr q.symm⟩

include h in
theorem last (i : J) (e : ℕ) (a : Run k r) (goal : r.goal (a.val (k i ^ e)))
    (b : T) (on : shade (slotField s i e none) .base p)
    (col : shade (mainField s a (color b)) .base p) : r.goal b := by
  have H (n : ℕ) (_ : 1 ≤ n) : flag k i e n = true → r.goal (a.val (1*n)) := by
    simp only [flag,decide_eq_true_eq,one_mul]
    rintro rfl
    exact goal
  have q : Hue s.d (flag k i e) true ((X p/W p)/1) ((Y p/W p)/(1:ℝ)^2) := by
    rw [one_pow,div_one,div_one]
    exact on.2
  exact thin_mixed s.d (R := fun v t => v = true → r.goal t) (k := 1) (b := true)
    (by decide) (by norm_num;linarith [s.d.small]) H col.2 h.safe (by simpa [Shift.xx,Shift.yy,Shift.ww] using q) rfl

end Clean
#print axioms Clean.succ
#print axioms Clean.last
end GridCode.Board
