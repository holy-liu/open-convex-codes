import PenFlat

namespace GridCode.Pen
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Label b on a side of a separator. -/
def Sign (b : Bool) (u : ℝ) : Prop := if b then 0 < u else u < 0

def mark (i j : I) (b : Bool) := if i < j then b else !b

theorem oppose {a b : Bool} {x y : ℝ} (ne : a ≠ b) (sx : Sign a x) (sy : Sign b y) :
    x*y < 0 := by
  cases a <;> cases b <;> simp [Sign] at *
  · exact mul_neg_of_neg_of_pos sx sy
  · exact mul_neg_of_pos_of_neg sx sy

theorem swap {i j : I} {b c : Bool} (e : mark i j b = mark i j c) : b = c := by
  unfold mark at e
  split at e <;> simpa using e

set_option maxHeartbeats 1200000 in
private theorem halfCircle : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → Same j k →
    ∀ b : Bool, ∃ c d : Bool, ∃ l : I,
      l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ mark i l b = mark j l c ∧ mark i l b = mark k l d ∧
      mark j i c ≠ mark k i d := by
  decide +kernel

def Dark (U : I → Bool → Set E) : Set E := {x | ∀ j b, x ∉ U j b}

def Law (D : Set E) (U : I → Bool → Set E) : Prop :=
  ∀ p ∈ D, ∀ i, p ∉ U i true → p ∉ U i false →
    p ∈ Dark U ∨ ∃ b, ∀ j, i ≠ j → p ∈ U j (mark i j b)

structure Signs (D : Set E) (U : I → Bool → Set E) (f : I → E →ₗ[ℝ] ℝ) : Prop where
  cv : Convex ℝ D
  opens : ∀ i b, IsOpen (U i b)
  sides : ∀ i b, Convex ℝ (U i b)
  strict : ∀ {i b x}, x ∈ U i b → Sign b (f i x)
  law : Law D U

def Ray (P : Set E) (U : I → Bool → Set E) (f : I → E →ₗ[ℝ] ℝ) (i : I) (b : Bool) : Set E :=
  {x | x ∈ P ∧ f i x = 0 ∧ ∀ j, i ≠ j → x ∈ U j (mark i j b)}

namespace Signs
variable {D P : Set E} {U : I → Bool → Set E} {f : I → E →ₗ[ℝ] ℝ}
  (l : Signs D U f)
include l

theorem closed : IsClosed (Dark U) := by
  have eq : Dark U = ⋂ i, ⋂ b, (U i b)ᶜ := by ext; simp [Dark]
  rw [eq]
  exact isClosed_iInter fun i => isClosed_iInter fun b => (l.opens i b).isClosed_compl

theorem ray {i : I} {x : E} (sub : P ⊆ D)
    (px : x ∈ P) (fi : f i x = 0) (nz : x ∉ Dark U) : ∃ b, x ∈ Ray P U f i b := by
  have miss (b) : x ∉ U i b := by
    intro t
    have h := l.strict t
    cases b <;> simp [Sign,fi] at h
  obtain ⟨b,g⟩ := (l.law x (sub px) i (miss _) (miss _)).resolve_left nz
  exact ⟨b,px,fi,g⟩

theorem opposite {i j : I} {b c : Bool} {x y : E} (ij : i ≠ j) (bc : b ≠ c)
    (hx : x ∈ Ray P U f i b) (hy : y ∈ Ray P U f i c) : f j x * f j y < 0 :=
  oppose (fun e => bc (swap e)) (l.strict (hx.2.2 _ ij)) (l.strict (hy.2.2 _ ij))

theorem bridge {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (parity : Same j k)
    (b : Bool) : ∃ c d, ∃ W : Set E, Convex ℝ W ∧ Disjoint W (Dark U) ∧
      Ray P U f i b ⊆ W ∧ Ray P U f j c ⊆ W ∧ Ray P U f k d ⊆ W ∧
      ∀ x ∈ Ray P U f j c, ∀ y ∈ Ray P U f k d, f i x * f i y < 0 := by
  obtain ⟨c,d,r,ri,rj,rk,ej,ek,op⟩ := halfCircle i j k ij ik jk parity b
  refine ⟨c,d,U r (mark i r b),l.sides _ _,Set.disjoint_left.mpr
    (fun _ h hz => hz _ _ h),fun _ h => h.2.2 _ ri.symm,?_,?_,?_⟩
  · rw [ej]
    exact fun _ h => h.2.2 _ rj.symm
  · rw [ek]
    exact fun _ h => h.2.2 _ rk.symm
  · exact fun _ hx _ hy => oppose op (l.strict (hx.2.2 _ ij.symm)) (l.strict (hy.2.2 _ ik.symm))

end Signs

end GridCode.Pen
