import SignJumps
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

/-! # A Cauchy index and signed evaluation at distinct real roots

The index is doubled to keep all values integral. A denominator is
written first throughout. -/
open Polynomial Filter Topology Set
open scoped Classical
noncomputable section
namespace RealDec

variable {p q a b t : Pol} {x : ℝ}

def pole (p q : Pol) (x : ℝ) :=
  ∃ t a b : Pol, t ≠ 0 ∧ p = t*a ∧ q = t*b ∧ a.eval x = 0 ∧ b.eval x ≠ 0

theorem pole.zero (h : pole p q x) : p.eval x = 0 := by
  obtain ⟨_,_,_,_,rfl,_,e,_⟩ := h
  rw [eval_mul,e,mul_zero]

theorem notPole (ht : t ≠ 0) (ha : a.eval x ≠ 0) : ¬ pole (t*a) (t*b) x := by
  rintro ⟨u,c,d,_,e,f,g,h⟩
  have eq : a*d = b*c := by
    apply mul_left_cancel₀ ht
    rw [← mul_assoc,e,← mul_assoc t b c,f]
    ring
  have j := congrArg (eval x) eq
  simp only [eval_mul,g,mul_zero] at j
  exact (mul_ne_zero ha h) j

theorem pole.asymm (h : pole p q x) : ¬ pole q p x := by
  obtain ⟨t,a,b,k,rfl,rfl,_,v⟩ := h
  exact notPole k v

theorem pole.change (h : pole p q x) (r : Pol) : pole p (q+p*r) x := by
  obtain ⟨t,a,b,k,rfl,rfl,u,v⟩ := h
  exact ⟨t,a,b+a*r,k,rfl,by ring,u,by simpa [u] using v⟩

theorem jump_congr (h : ∀ᶠ y in 𝓝[≠] x, atP p y = atP q y) :
    jump p x = jump q x := by
  have a := sameR (((h.filter_mono (nhdsGT_le_nhdsNE x)).and (nearR q x)).mono
    (fun _ w => w.1.trans w.2))
  have b := sameL (((h.filter_mono (nhdsLT_le_nhdsNE x)).and (nearL q x)).mono
    (fun _ w => w.1.trans w.2))
  rw [jump,jump,a,b]

theorem jump_cancel (ht : t ≠ 0) :
    jump ((t*a)*(t*b)) x = jump (a*b) x := by
  apply jump_congr
  filter_upwards [away (zeros t) x] with y h
  have v : t.eval y ≠ 0 := fun e => h (mem_zeros.mpr ⟨ht,e⟩)
  rw [show t*a*(t*b) = t*t*(a*b) by ring]
  simp only [atP,eval_mul,sg_mul,sg_ne_sq v,one_mul]

theorem pole.jump_add (h : pole p q x) (r : Pol) :
    jump (p*(q+p*r)) x = jump (p*q) x := by
  obtain ⟨t,a,b,k,rfl,rfl,u,v⟩ := h
  rw [show t*b+t*a*r = t*(b+a*r) by ring,jump_cancel k,jump_cancel k]
  apply jump_congr
  have m : (b+a*r).eval x ≠ 0 := by simpa [u] using v
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (localSign m),
    eventually_nhdsWithin_of_eventually_nhds (localSign v)] with y s w
  change sg (eval y (a*(b+a*r))) = sg (eval y (a*b))
  rw [eval_mul,eval_mul,sg_mul,sg_mul]
  exact congrArg (_ * ·) (s.trans (by simpa [atP,u] using w.symm))

theorem common (hp : p ≠ 0) (hq : q ≠ 0) (x : ℝ) :
    ∃ t a b : Pol, t ≠ 0 ∧ p = t*a ∧ q = t*b ∧ (a.eval x ≠ 0 ∨ b.eval x ≠ 0) := by
  obtain ⟨m,a,rfl,ha⟩ := factor hp x
  obtain ⟨n,b,rfl,hb⟩ := factor hq x
  rcases le_total m n with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨_,a,(X-C x)^k*b,pow_ne_zero m (X_sub_C_ne_zero x),rfl,
      by rw [pow_add,mul_assoc],Or.inl ha⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_,(X-C x)^k*a,b,pow_ne_zero n (X_sub_C_ne_zero x),
    by rw [pow_add,mul_assoc],rfl,Or.inr hb⟩

def changeAt (p q : Pol) (x : ℝ) := if pole p q x then jump (p*q) x else 0

theorem change_add (p q r : Pol) (x : ℝ) : changeAt p (q+p*r) x = changeAt p q x := by
  by_cases h : pole p q x
  · simp only [changeAt,if_pos h,if_pos (h.change r),h.jump_add]
  have k : ¬ pole p (q+p*r) x := fun a => h (by simpa using a.change (-r))
  simp [changeAt,h,k]

@[simp] theorem jump_zero (x : ℝ) : jump 0 x = 0 := by
  have m : ∀ y, atP 0 y = 0 := fun _ => by simp [atP]
  rw [jump,sameR (Eventually.of_forall m),sameL (Eventually.of_forall m),sub_zero]

theorem change_pair (p q : Pol) (x : ℝ) :
    changeAt p q x + changeAt q p x = jump (p*q) x := by
  by_cases a : pole p q x
  · simp [changeAt,a,a.asymm]
  by_cases b : pole q p x
  · simp [changeAt,a,b,mul_comm]
  simp only [changeAt,if_neg a,if_neg b,add_zero]
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨t,c,d,k,rfl,rfl,v⟩ := common hp hq x
  have nc : c.eval x ≠ 0 := fun e => a ⟨t,c,d,k,rfl,rfl,e,v.resolve_left (not_not.mpr e)⟩
  have nd : d.eval x ≠ 0 := fun e => b ⟨t,d,c,k,rfl,rfl,e,nc⟩
  have g : x ∉ zeros (c*d) := fun e => mul_ne_zero nc nd (eval_mul.symm.trans (mem_zeros.mp e).2)
  rw [jump_cancel k,jump,(noRoot g).1,(noRoot g).2,sub_self]

def index (p q : Pol) : ℤ := ∑ x ∈ zeros p, changeAt p q x

theorem change_zero (x : ℝ) (p : Pol) : changeAt p 0 x = 0 := by simp [changeAt]
@[simp] theorem index_right (p : Pol) : index p 0 = 0 := by simp [index,change_zero]
@[simp] theorem index_left (q : Pol) : index 0 q = 0 := by simp [index,zeros]

theorem index_extend (p q : Pol) (S : Finset ℝ) (h : zeros p ⊆ S) :
    index p q = ∑ x ∈ S, changeAt p q x := by
  apply Finset.sum_subset h
  intro x _ hx
  by_cases e : p = 0
  · simp [changeAt,e]
  exact if_neg (fun a : pole p q x => hx (mem_zeros.mpr ⟨e,a.zero⟩))

theorem reciprocity (p q : Pol) :
    index p q + index q p = posEnd p * posEnd q - negEnd p * negEnd q := by
  let S := zeros p ∪ zeros q
  have sub : zeros (p*q) ⊆ S := by
    intro x h
    obtain ⟨n,r⟩ := mem_zeros.mp h
    rw [eval_mul] at r
    rcases mul_eq_zero.mp r with a|a
    · exact Finset.mem_union.mpr (Or.inl (mem_zeros.mpr ⟨left_ne_zero_of_mul n,a⟩))
    exact Finset.mem_union.mpr (Or.inr (mem_zeros.mpr ⟨right_ne_zero_of_mul n,a⟩))
  rw [index_extend p q S Finset.subset_union_left,
    index_extend q p S Finset.subset_union_right,← Finset.sum_add_distrib]
  simp only [change_pair,jumps _ _ sub]
  by_cases a : p = 0
  · simp [a,negEnd,posEnd]
  by_cases b : q = 0
  · simp [b,negEnd,posEnd]
  simp only [negEnd,posEnd,leadingCoeff_mul,sg_mul,natDegree_mul a b,pow_add]
  ring

theorem index_add (p q r : Pol) : index p (q+p*r) = index p q := by
  simp only [index,change_add]

theorem index_step (p q : Pol) :
    index p q = posEnd p * posEnd q - negEnd p * negEnd q - index q (p % q) := by
  have e := index_add q (p % q) (p / q)
  rw [EuclideanDomain.mod_add_div] at e
  have a := reciprocity p q
  omega

theorem simple_jump (a b : Pol) (x : ℝ) (ha : eval x a ≠ 0) (hb : eval x b ≠ 0) :
    jump (((X-C x)*a)*b) x = 2 * (atP a x * atP b x) := by
  let p := ((X-C x)*a)*b
  have h : ∀ᶠ y in 𝓝 x, atP p y = sg (y-x) * (atP a x * atP b x) := by
    filter_upwards [localSign ha,localSign hb] with y u v
    rw [← u,← v]
    simp only [atP,p,eval_mul,eval_sub,eval_X,eval_C,sg_mul,mul_assoc]
  have r : sr p x = atP a x * atP b x := by
    apply sameR
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,self_mem_nhdsWithin] with y e u
    rw [e,sg_pos (sub_pos.mpr u),one_mul]
  have l : sl p x = -(atP a x * atP b x) := by
    apply sameL
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,self_mem_nhdsWithin] with y e u
    rw [e,sg_negval (sub_neg.mpr u),neg_one_mul]
  change jump p x = _
  rw [jump,r,l]
  ring

theorem at_root (h : x ∈ zeros p) (q : Pol) :
    changeAt p (derivative p * q) x = 2 * atP q x := by
  obtain ⟨np,hp⟩ := mem_zeros.mp h
  obtain ⟨n,a,rfl,ha⟩ := factor np x
  cases n with
  | zero => simp [ha] at hp
  | succ n =>
    let t : Pol := (X-C x)^n
    have nt : t ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
    let b := (C ((n+1:ℕ):ℝ)*a + (X-C x)*derivative a)*q
    have db : derivative ((X-C x)^(n+1)*a) * q = t*b := by
      rw [derivative_mul,derivative_pow]
      simp only [derivative_sub,derivative_X,derivative_C,sub_zero,Nat.add_sub_cancel]
      unfold t b
      rw [pow_succ]
      ring
    have eb : eval x b = (n+1:ℕ) * (eval x a) * (eval x q) := by simp [b]
    rw [db,pow_succ,mul_assoc]
    change changeAt (t*((X-C x)*a)) (t*b) x = _
    by_cases v : eval x q = 0
    · have bz : X-C x ∣ b := dvd_iff_isRoot.mpr (show b.eval x = 0 by rw [eb,v,mul_zero])
      obtain ⟨c,bc⟩ := bz
      rw [bc,← mul_assoc,← mul_assoc]
      have w := notPole (b := c) (mul_ne_zero nt (X_sub_C_ne_zero x)) ha
      simp only [changeAt,if_neg w,atP,v,sg_zero,mul_zero]
    have pos : (0:ℝ) < (n+1:ℕ) := by positivity
    have hb : eval x b ≠ 0 := by rw [eb]; exact mul_ne_zero (mul_ne_zero pos.ne' ha) v
    have o : pole (t*((X-C x)*a)) (t*b) x :=
      ⟨_,_,_,nt,rfl,rfl,by simp,hb⟩
    rw [changeAt,if_pos o,jump_cancel nt,simple_jump a b x ha hb]
    simp only [atP,eb,sg_mul,sg_pos pos,one_mul,← mul_assoc,sg_ne_sq ha]

def query (p q : Pol) := index p (derivative p * q)
theorem query_eq (p q : Pol) : query p q = ∑ x ∈ zeros p, 2 * atP q x :=
  Finset.sum_congr rfl fun _ h => at_root h q

#print axioms index_step
#print axioms query_eq
end RealDec
end

