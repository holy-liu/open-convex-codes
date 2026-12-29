import FastNames

/-! # The common subfield of computable real numbers -/
open scoped Classical
noncomputable section
namespace RealDec

variable {α : Type} [Primcodable α]
namespace Fast
variable {f t : α → ℝ}

theorem zero : Fast (fun _ : α => (0:ℝ)) := by
  simpa using nat (α := α) (Computable.const 0)

theorem one : Fast (fun _ : α => (1:ℝ)) := by
  simpa using nat (α := α) (Computable.const 1)

theorem add (a : Fast f) (b : Fast t) : Fast (fun i => f i + t i) :=
  combine (g := fun x y => x+y) a b (fun M x y => (V.var M x).add (V.var M y))
    (fun _ => continuousAt_fst.add continuousAt_snd)

theorem sub (a : Fast f) (b : Fast t) : Fast (fun i => f i - t i) :=
  combine (g := fun x y => x-y) a b (fun M x y => (V.var M x).sub (V.var M y))
    (fun _ => continuousAt_fst.sub continuousAt_snd)

theorem neg (a : Fast f) : Fast (fun i => -f i) := by simpa using zero.sub a

theorem mul (a : Fast f) (b : Fast t) : Fast (fun i => f i * t i) :=
  combine (g := fun x y => x*y) a b (fun M x y => (V.var M x).mul (V.var M y))
    (fun _ => continuousAt_fst.mul continuousAt_snd)

theorem div (a : Fast f) (b : Fast t) (nz : ∀ i, t i ≠ 0) : Fast (fun i => f i / t i) :=
  combine (g := fun x y => x/y) a b (fun M x y => (V.var M x).div (V.var M y))
    (fun i => continuousAt_fst.div continuousAt_snd (nz i))

theorem inv (a : Fast f) (nz : ∀ i, f i ≠ 0) : Fast (fun i => (f i)⁻¹) := by
  simpa using one.div a nz
end Fast

/-- Total inversion is valid for each single computable real. Uniform
inversion of a sequence above requires a nonvanishing hypothesis. -/
def field : Subfield ℝ where
  carrier := {x | Fast (fun _ : Unit => x)}
  zero_mem' := Fast.zero
  one_mem' := Fast.one
  add_mem' := fun a b => Fast.add a b
  mul_mem' := fun a b => Fast.mul a b
  neg_mem' := fun a => Fast.neg a
  inv_mem' := by
    intro x a
    by_cases h : x = 0
    · rw [h,inv_zero]
      exact Fast.zero
    exact Fast.inv a (fun _ => h)

theorem from_field {x : ℝ} (v : x ∈ field) : Fast (fun _ : α => x) :=
  Fast.pre (f := fun _ : Unit => x) v (Computable.const ())

theorem in_field {x : ℝ} (h : ∃ t : ℕ → RQ, Computable t ∧
    ∀ n, dist (valQ (t n)) x < CEBalls.rad n) : x ∈ field := by
  obtain ⟨t,u,e⟩ := h
  exact ⟨_,u.comp Computable.snd,fun _ n => e n⟩

#print axioms field
#print axioms from_field
end RealDec
end
