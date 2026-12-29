import PositiveNames

/-! # The relative field and strict inequalities -/
open Filter RealDec CEBalls
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {α β : Type} [Primcodable α] [Primcodable β]
variable {A : ℕ → Prop} {f t : α → ℝ}

namespace Named

theorem zero : Named A (fun _ : α => (0:ℝ)) := fast Fast.zero
theorem one : Named A (fun _ : α => (1:ℝ)) := fast Fast.one
theorem add (a : Named A f) (b : Named A t) : Named A (fun i => f i + t i) :=
  combine (g := fun x y => x+y) a b (fun M x y => (V.var M x).add (V.var M y))
    (fun _ => continuousAt_fst.add continuousAt_snd)

theorem sub (a : Named A f) (b : Named A t) : Named A (fun i => f i - t i) :=
  combine (g := fun x y => x-y) a b (fun M x y => (V.var M x).sub (V.var M y))
    (fun _ => continuousAt_fst.sub continuousAt_snd)

theorem neg (a : Named A f) : Named A (fun i => -f i) := by simpa using zero.sub a

theorem mul (a : Named A f) (b : Named A t) : Named A (fun i => f i * t i) :=
  combine (g := fun x y => x*y) a b (fun M x y => (V.var M x).mul (V.var M y))
    (fun _ => continuousAt_fst.mul continuousAt_snd)

theorem div (a : Named A f) (b : Named A t) (nz : ∀ i, t i ≠ 0) : Named A (fun i => f i / t i) :=
  combine (g := fun x y => x/y) a b (fun M x y => (V.var M x).div (V.var M y))
    (fun i => continuousAt_fst.div continuousAt_snd (nz i))

theorem inv (a : Named A f) (nz : ∀ i, f i ≠ 0) : Named A (fun i => (f i)⁻¹) := by
  simpa using one.div a nz

theorem positive (a : Named A f) : Pos A (fun x => 0 < f x) := by
  obtain ⟨r,h,t,e⟩ := a
  have q := Primrec.snd (α := α) (β := ℕ × RQ)
  have w := ((V.rad ground (Primrec.fst.comp q)).lt (V.rat ground (Primrec.snd.comp q))).closed
  apply (h.and (Pos.prim w)).ex.congr
  intro x
  constructor
  · rintro ⟨⟨n,v⟩,g,b⟩
    have c := e x n v g
    rw [Real.dist_eq] at c
    change rad n < valQ v at b
    linarith [(abs_lt.mp c).2]
  intro b
  obtain ⟨n,u⟩ := exists_nat_one_div_lt (half_pos b)
  change rad n < f x / 2 at u
  obtain ⟨v,g⟩ := t x n
  refine ⟨(n,v),g,?_⟩
  have c := e x n v g
  rw [Real.dist_eq] at c
  change rad n < valQ v
  linarith [(abs_lt.mp c).1]

theorem lt (a : Named A f) (b : Named A t) : Pos A (fun x => f x < t x) :=
  (b.sub a).positive.congr (fun _ => sub_pos)

theorem sum {I : Type} [Fintype I] {F : I → α → ℝ} (h : ∀ i, Named A (F i)) :
    Named A (fun x => ∑ i, F i x) := by
  suffices ∀ S : Finset I, Named A (fun x => ∑ i ∈ S, F i x) from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using zero (A := A) (α := α)
  | insert i s m ih => simpa only [Finset.sum_insert m] using (h i).add ih
end Named

def relativeField (A : ℕ → Prop) : Subfield ℝ where
  carrier := {x | Named A (fun _ : Unit => x)}
  zero_mem' := Named.zero
  one_mem' := Named.one
  add_mem' := fun a b => Named.add a b
  mul_mem' := fun a b => Named.mul a b
  neg_mem' := fun a => Named.neg a
  inv_mem' := by
    intro x a
    by_cases h : x = 0
    · rw [h,inv_zero]
      exact Named.zero
    exact Named.inv a (fun _ => h)

theorem scalar {x : ℝ} (v : x ∈ relativeField A) : Named A (fun _ : α => x) :=
  Named.pre (f := fun _ : Unit => x) v (Primrec.const ())

#print axioms relativeField
#print axioms Named.lt
end PositiveInfo
end
