import FullImage

/-! # Every label at a point queries at most one cell of the board

The number of relevant cells is bounded independently of their indices,
of the coefficient system and of the size of the protected square.
-/
open GridCode GridCode.Board GridCode.Model GridCode.Pen GridCode.Board.Slice FullImage
open scoped Classical
noncomputable section
namespace LocalSamples
variable {J T : Type} {k : J → ℕ} {r : Rules J T}

theorem tangent_order {x y : ℝ} (h : Carrier x y) {n m : ℕ}
    (a : y ≤ tangent n x) (b : y ≤ tangent m x) : m ≤ n := by
  by_contra! u
  have z := h.2 n
  cases m with
  | zero => omega
  | succ l =>
    have w := h.2 l
    have p : (n : ℝ) ≤ l := by exact_mod_cast Nat.le_of_lt_succ u
    simp only [tangent,chord,Nat.cast_succ] at z w a b
    linarith

theorem one {T : Type} (t : T) (x y : ℝ) :
    ∃ n, ∀ a b : ℕ → T, a n = b n → (Color a t x y ↔ Color b t x y) := by
  by_cases h : Carrier x y
  · by_cases v : ∃ n, y ≤ tangent n x
    · obtain ⟨n,w⟩ := v
      refine ⟨n,fun a b eq => and_congr_right fun _ => ?_⟩
      apply forall_congr'
      intro m
      by_cases s : y ≤ tangent m x
      · rw [Nat.le_antisymm (tangent_order h w s) (tangent_order h s w),eq]
      simp [lt_of_not_ge s]
    push Not at v
    exact ⟨0,by simp [Color,v]⟩
  exact ⟨0,by simp [Color,h]⟩

theorem panel (s : Size k) (j : Shift) (l : Name J T) (p : Space) :
    ∃ n, ∀ a b : Run k r, a.val n = b.val n →
      (shade (mainField s a l) j p ↔ shade (mainField s b l) j p) := by
  let x := j.xx p / j.ww p
  let y := j.yy p / j.ww p
  rcases l with v|⟨t,_|⟨i,_|_⟩⟩
  · rcases v with (_|_)|(_|_) <;> exact ⟨0,fun _ _ _ => Iff.rfl⟩
  · obtain ⟨n,h⟩ := one t x (y-1/100+s.d.e)
    exact ⟨n,fun a b m => and_congr_right fun _ => h _ _ m⟩
  · obtain ⟨n,h⟩ := one t x (y/(k i:ℝ)^2-1/100+s.d.e)
    exact ⟨n,fun a b m => and_congr_right fun _ => h _ _ m⟩
  obtain ⟨n,h⟩ := one t (x/(k i:ℝ)) (y/(k i:ℝ)^2-1/100+s.d.e)
  exact ⟨n,fun a b m => and_congr_right fun _ => h _ _ m⟩

theorem label (s : Size k) (S : TestSet) (N : ℕ) (l : B J T S) (p : Large) :
    ∃ n, ∀ a b : Run k r, a.val n = b.val n →
      raised s S a N p l = raised s S b N p l := by
  rcases l with _|⟨_,_⟩|⟨t,j⟩
  · exact ⟨0,fun _ _ _ => rfl⟩
  · exact ⟨0,fun _ _ _ => rfl⟩
  obtain ⟨n,h⟩ := panel (r := r) s j t p.1.1
  exact ⟨n,fun a b m => propext (h _ _ m)⟩

theorem point [Finite J] [Finite T] (s : Size k) (S : TestSet)
    (N : ℕ) (p : Large) :
    ∃ V : Finset ℕ, V.card ≤ Nat.card (B J T S) ∧
      ∀ a b : Run k r, (∀ n ∈ V, a.val n = b.val n) → raised s S a N p = raised s S b N p := by
  let _ := Fintype.ofFinite (B J T S)
  choose f g using fun l => label (r := r) s S N l p
  refine ⟨Finset.univ.image f,?_,fun a b h => funext fun l =>
    g l a b (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))⟩
  exact Finset.card_image_le.trans (by rw [Finset.card_univ,Nat.card_eq_fintype_card])

#print axioms one
#print axioms point
end LocalSamples
end
