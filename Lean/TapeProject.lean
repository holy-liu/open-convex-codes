import TapeEquality

namespace GridCode.Tape
open Filter
open scoped Classical

variable {P : Event}

def Outside (S : Finset ℕ) (x y : Point) : Prop := ∀ i ∉ S, y i = x i

theorem paste (S : Finset ℕ) (x : Point) (f : ℕ → ℕ) :
    ∃ y : Point, Outside S x y ∧ ∀ i ∈ S, y i = f i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x,fun _ _ => rfl,by simp⟩
  | insert i S hi ih =>
    obtain ⟨y,e,u⟩ := ih
    refine ⟨y.update i (f i),?_,?_⟩
    · intro j hj
      rw [Finset.mem_insert,not_or] at hj
      exact (update_at hj.1 _ _).trans (e _ hj.2)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|m
      · simp
      exact (update_at (show j ≠ i by rintro rfl; contradiction) _ _).trans (u _ m)

namespace Force

theorem proj (h : Force P) (i : ℕ) : Force (fun x => ∃ n, P (x.update i n)) := by
  let p := fun x : Point => ∃ n, P (x.update i n)
  have m := h.small
  have u : Small p := by
    unfold Small at *
    filter_upwards [m,eventually_gt_atTop i] with j v e x
    simp only [p,bump_update e.ne',v]
  obtain ⟨A,_,r,o,s,g,v⟩ := h
  refine ⟨A × Prop,inferInstance,fun x => (r x,p x),Prod.snd,s.prod u,fun _ => Iff.rfl,?_⟩
  intro a c x
  rintro ⟨n,t⟩
  have stable (y : Point) : p (bump i y) = p y := by
    have eq (k : ℕ) : (bump i y).update i k = y.update i k := by
      ext j
      by_cases b : j = i
      · subst j; simp
      rw [update_at b,update_at b,away b]
    simp only [p,eq]
  rw [← c.independent Prod.snd stable x n]
  have b := v _ (c.map Prod.fst) _ t
  obtain ⟨y,h1⟩ := c.at (x.update i n)
  rw [h1] at b ⊢
  exact ⟨y i,by rw [Finsupp.update_self]; exact (g _).mp b⟩

theorem batch (h : Force P) (S : Finset ℕ) : Force (fun x => ∃ y, Outside S x y ∧ P y) := by
  induction S using Finset.induction_on with
  | empty =>
    apply h.of_iff
    intro x
    constructor
    · exact fun t => ⟨x,fun _ _ => rfl,t⟩
    · rintro ⟨y,c,g⟩
      rwa [← show y = x from Finsupp.ext fun j => c j (by simp)]
  | insert i S _ ih =>
    apply (ih.proj i).of_iff
    intro x
    constructor
    · rintro ⟨n,y,c,g⟩
      refine ⟨y,?_,g⟩
      intro j hj
      rw [Finset.mem_insert,not_or] at hj
      exact (c j hj.2).trans (update_at hj.1 _ _)
    · rintro ⟨y,c,g⟩
      refine ⟨y i,y,?_,g⟩
      intro j hj
      by_cases e : j = i
      · subst j; simp
      rw [update_at e]
      exact c _ (by simp [hj,e])

theorem subst (h : Force P) {i j : ℕ} (ne : j ≠ i) :
    Force (fun x => P (x.update i (x j))) := by
  apply ((h.and (equal i j)).proj i).of_iff
  intro x
  simp [update_at ne]

end Force

#print axioms Force.batch
end GridCode.Tape
