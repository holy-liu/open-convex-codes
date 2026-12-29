import FinitePalette

/-! # Reading finite alphabets from positive information -/
open PositiveInfo
open scoped Classical
noncomputable section
namespace RealizationDegrees.Palette
variable {A : ℕ → Prop} {T J K : Type} {f : ℕ → T} {g : ℕ → J}

theorem const (A : ℕ → Prop) (v : T) : Palette A (fun _ => v) :=
  fun t => Pos.const A (v = t)

theorem congr (u : Palette A f) {q : ℕ → T} (h : ∀ n, f n = q n) : Palette A q :=
  fun t => (u t).congr (fun n => by rw [h])

theorem pre {p : ℕ → ℕ} (u : Palette A f) (h : Primrec p) :
    Palette A (fun n => f (p n)) := fun t => (u t).pre h

theorem map [Finite T] (u : Palette A f) (v : T → J) : Palette A (fun n => v (f n)) := by
  intro t
  exact (Pos.some (fun i => (u i).and (Pos.const A (v i = t)))).congr (by intro; simp)

theorem map₂ [Finite T] [Finite J] (u : Palette A f) (v : Palette A g) (b : T → J → K) :
    Palette A (fun n => b (f n) (g n)) := (u.prod v).map (Function.uncurry b)

theorem family [Finite J] {v : J → ℕ → T} (u : ∀ i, Palette A (v i)) :
    Palette A (fun n => fun i => v i n) := by
  intro t
  exact (Pos.all (fun i => u i (t i))).congr fun _ => funext_iff.symm

theorem select {p : ℕ → Prop} [DecidablePred p] {q : ℕ → T}
    (w : PrimrecPred p) (u : Palette A f) (v : Palette A q) :
    Palette A (fun n => if p n then f n else q n) := by
  intro t
  apply (((Pos.prim w).and (u t)).or ((Pos.prim w.not).and (v t))).congr
  intro n
  by_cases h : p n <;> simp [h]

theorem confined {V : ℕ → ℕ → T} {p : ℕ → ℕ} {m : ℕ}
    (b : ∀ j, Palette A (V j)) (a : Primrec p) (z : T) :
    Palette A (fun n => if p n < m then V (p n) n else z) := by
  have v (t : T) : Pos A (fun n => ∃ i : Fin m, p n = i.val ∧ V i n = t) :=
    Pos.some (fun i => (Pos.prim (Primrec.eq.comp a (Primrec.const i.val))).and (b i t))
  intro t
  apply ((v t).or ((Pos.prim (Primrec.nat_lt.comp a (Primrec.const m)).not).and
    (Pos.const A (z = t)))).congr
  intro n
  dsimp only
  by_cases g : p n < m
  · rw [if_pos g]
    exact ⟨fun h => h.elim (fun ⟨i,e,k⟩ => e.symm ▸ k) (fun k => (k.1 g).elim),
      fun k => Or.inl ⟨⟨_,g⟩,rfl,k⟩⟩
  rw [if_neg g]
  exact ⟨fun h => h.elim (fun ⟨i,e,_⟩ => (g (e.symm ▸ i.isLt)).elim) And.right,
    fun k => Or.inr ⟨g,k⟩⟩

theorem finite_change (u : Palette A f) {q : ℕ → T} (S : Finset ℕ)
    (b : ∀ n, n ∉ S → f n = q n) : Palette A q := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact u.congr fun n => b _ (by simp)
  | @insert a s _ ih =>
    have h := select (Primrec.eq.comp Primrec.id (Primrec.const a)) (const A (q a)) u
    apply ih h
    intro n v
    by_cases t : n = a
    · simp [t]
    simp [t,b n (by simp [v,t])]

end RealizationDegrees.Palette
end
