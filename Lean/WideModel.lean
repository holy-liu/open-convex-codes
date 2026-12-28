import GridOpen

/-! # Carriers for finitely many positive integer dilations of any size. -/
namespace GridCode.Model
open Set

structure Width where
  e : ℝ
  pos : 0 < e
  small : e ≤ 1/100

variable {T : Type*} (d : Width)

def Thin (x y : ℝ) : Prop := Carrier x (y-1/100+d.e)
def Hue (a : ℕ → T) (s : T) (x y : ℝ) : Prop := Color a s x (y-1/100+d.e)

theorem thin_seed : Thin d 1 1 := by
  refine ⟨by norm_num,?_⟩
  rintro (_|n) <;> simp only [chord,Nat.cast_succ,Nat.cast_zero] <;> nlinarith [d.pos]

theorem thin_above {x y : ℝ} (hx : 1/2 < x) (hy : x^2+1 < y) : Thin d x y := by
  refine ⟨hx,?_⟩
  intro n
  unfold chord
  nlinarith [sq_nonneg (x-((n:ℝ)+1/2)),d.pos]

theorem hue_above (a : ℕ → T) (s : T) {x y : ℝ} (hx : 1/2 < x) (hy : x^2+1 < y) :
    Hue d a s x y := by
  refine ⟨thin_above d hx hy,?_⟩
  intro n _ _
  unfold tangent
  nlinarith [sq_nonneg (x-(n:ℝ)),d.pos]

theorem thin_step {x y : ℝ} (h : Thin d x y) : Thin d (x+1) (y+2*x+1) := by
  unfold Thin
  rw [show y+2*x+1-1/100+d.e = y-1/100+d.e + 2*x+1 by ring]
  exact translate h

theorem thin_center {x y : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : Thin d x y)
    (e : ¬ Exceptional x y) (near : |x-(n:ℝ)| < 1/50) :
    |x-(n:ℝ)| < 2*d.e := by
  have hy : y ≤ x^2 := le_of_not_gt (fun p => e ⟨(pos h).1,p⟩)
  rcases abs_lt.mp near with ⟨l,r⟩
  apply abs_lt.mpr
  constructor
  · have g := h.2 (n-1)
    rw [chord,Nat.cast_sub hn,Nat.cast_one] at g
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-x by linarith [d.pos])
      (show 0 ≤ x-(n:ℝ)+1/2 by linarith)]
  · have g := h.2 n
    rw [chord] at g
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ x-(n:ℝ) by linarith [d.pos])
      (show 0 ≤ (n:ℝ)-x+1/2 by linarith)]

theorem thin_color (a : ℕ → T) {x y : ℝ}
    (h : Thin d x y) (e : ¬ Exceptional x y) :
    ∃ n : ℕ, 1 ≤ n ∧ |x-(n:ℝ)| < 2*d.e ∧
      ∀ s : T, Hue d a s x y ↔ s = a n := by
  have no : ¬ Exceptional x (y-1/100+d.e) :=
    fun q => e ⟨q.1,by linarith [q.2,d.small]⟩
  obtain ⟨n,hn,b,c⟩ := one_color a h no
  exact ⟨n,hn,thin_center d hn h e b,c⟩

theorem thin_relay {a : ℕ → T} {R : T → T → Prop} {x y : ℝ} {k : ℕ}
    (kk : 1 ≤ k) (hk : (1+(k:ℝ))*(2*d.e) < 1) (edge : ∀ n, 1 ≤ n → R (a n) (a (k*n)))
    {b c : T} (h : Hue d a c x y) (e : ¬ Exceptional x y)
    (v : Hue d a b (x/k) (y/(k:ℝ)^2)) : R b c := by
  have kp : (0 : ℝ) < k := by exact_mod_cast kk
  obtain ⟨n,_,hn,Hn⟩ := thin_color d a h.1 e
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

def Two (P : ℝ → ℝ → Prop) : Prop :=
  IsOpen {p : ℝ × ℝ | P p.1 p.2} ∧ Convex ℝ {p : ℝ × ℝ | P p.1 p.2}

theorem shift {P : ℝ → ℝ → Prop} (h : Two P) : Two (fun x y => P x (y-1/100+d.e)) := by
  refine ⟨h.1.preimage (f := fun v : ℝ × ℝ => (v.1,v.2-1/100+d.e)) (by fun_prop),?_⟩
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu a b ha hb eq
  change P (a*x + b*u) (a*y + b*v-1/100+d.e)
  rw [show a*y + b*v-1/100+d.e = a*(y-1/100+d.e) + b*(v-1/100+d.e) by
    linarith only [eq,congrArg (fun t => t * d.e) eq]]
  exact h.2 (x := (x,y-1/100+d.e)) (y := (u,v-1/100+d.e)) hx hu ha hb eq

theorem twoThin : Two (Thin d) := shift d ⟨openG,convexG⟩
theorem twoHue (a : ℕ → T) (s : T) : Two (Hue d a s) :=
  shift d ⟨openColor a s,convexColor a s⟩
theorem twoExc : Two Exceptional := ⟨openE,convexE⟩

#print axioms thin_relay
end GridCode.Model
