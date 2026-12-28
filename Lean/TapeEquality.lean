import TapeBasic

namespace GridCode.Tape
open Filter
open scoped Classical

theorem comm_bump (i j : ℕ) (x : Point) : bump i (bump j x) = bump j (bump i x) := by
  simp only [bump,add_right_comm]

theorem update_at {i j : ℕ} (hne : j ≠ i) (x : Point) (n : ℕ) :
    x.update i n j = x j := by simp [Finsupp.update_apply,hne]

theorem bump_update {i j : ℕ} (hne : j ≠ i) (x : Point) (n : ℕ) :
    (bump j x).update i n = bump j (x.update i n) := by
  ext a
  by_cases h : a = i
  · subst a; simp [away hne.symm]
  rw [update_at h,bump,bump,Finsupp.add_apply,Finsupp.add_apply,update_at h]

theorem Small.coord (i : ℕ) : Small (fun x => x i) :=
  (eventually_gt_atTop i).mono fun _ e x => away e.ne x

theorem Small.step {A : Type} {r : Point → A} (h : Small r) (i : ℕ) :
    Small (fun x => r (bump i x)) :=
  h.mono fun j t x => (congrArg r (comm_bump i j x)).trans (t _)

namespace Force
variable {P : Event}

theorem zero (i : ℕ) : Force (fun x => x i = 0) := by
  let r : Point → Prop := fun x => x i = 0
  refine ⟨Prop,inferInstance,r,id,(Small.coord i).map (· = 0),fun _ => Iff.rfl,?_⟩
  intro a c x
  apply walk (fun y => y i = 0 → a y) _ _ x
  · rw [c.start]
    exact id
  intro j y ih eq
  by_cases e : i = j
  · subst j; simp at eq
  have g := ih ((away e y).symm.trans eq)
  obtain ⟨z,h,k⟩ := c.pair j y
  rwa [k,show r (bump j z) = r z by simp [r,away e],← h]

theorem equal (i j : ℕ) : Force (fun x => x i = x j) := by
  by_cases ne : i = j
  · subst j; simpa using trivial
  let r := fun x : Point => (x i = x j,x i = x j + 1)
  have hs : Small r := ((Small.coord i).prod (Small.coord j)).map
    (fun p => (p.1 = p.2,p.1 = p.2+1))
  refine ⟨Prop × Prop,inferInstance,r,Prod.fst,hs,fun _ => Iff.rfl,?_⟩
  intro a c
  have base (x : Point) : x i = 0 → x j = 0 → (a x).1 := by
    apply walk (fun y => y i = 0 → y j = 0 → (a y).1) _ _ x
    · rw [c.start]
      simp [r]
    intro k y ih u v
    by_cases p : i = k
    · subst k; simp at u
    by_cases q : j = k
    · subst k; simp at v
    have g := ih ((away p y).symm.trans u) ((away q y).symm.trans v)
    obtain ⟨z,h,l⟩ := c.pair k y
    rwa [l,show r (bump k z) = r z by simp [r,away p,away q],← h]
  have step (x : Point) (v : (a x).1) : (a (bump j (bump i x))).1 := by
    obtain ⟨y,ey,hy⟩ := c.pair i x
    have q : (a (bump i x)).2 := by
      rw [hy]
      rw [ey] at v
      simpa [r,away (Ne.symm ne)] using v
    obtain ⟨z,ez,hz⟩ := c.pair j (bump i x)
    rw [hz]
    rw [ez] at q
    simpa [r,away ne] using q
  have diag (n : ℕ) : ∀ x : Point, x i = n → x j = n → (a x).1 := by
    induction n with
    | zero => exact base
    | succ n ih =>
      intro x u v
      let y := (x.update i n).update j n
      have eq : bump j (bump i y) = x := by
        ext k
        by_cases z : k = i
        · subst k; simp [y,away ne,update_at ne,u]
        by_cases l : k = j
        · subst k; simp [y,away (Ne.symm ne),v]
        simp [y,away z,away l,update_at z,update_at l]
      rw [← eq]
      exact step y (ih y (by simp [y,update_at ne]) (by simp [y]))
  exact fun x h => diag (x i) x rfl h.symm

theorem next (h : Force P) (i : ℕ) : Force (fun x => P (bump i x)) := by
  obtain ⟨A,_,r,o,s,e,v⟩ := h
  let g := fun x => (r x,r (bump i x))
  refine ⟨A × A,inferInstance,g,fun t => o t.2,s.prod (s.step i),fun x => e _,?_⟩
  intro a c x hx
  have w := v _ (c.map Prod.fst) _ hx
  obtain ⟨y,h1,h2⟩ := c.pair i x
  rw [h1]
  rw [h2] at w
  exact w

theorem succ (i j : ℕ) : Force (fun x => x i + 1 = x j) := by
  by_cases n : j = i
  · subst j
    have h := (equal i (i+1)).and ((equal i (i+1)).next i)
    apply h.of_iff
    intro x
    rw [here,away (show i+1 ≠ i by omega)]
    constructor
    · rintro ⟨p,q⟩; exact q.trans p.symm
    · intro p; omega
  apply ((equal i j).next i).of_iff
  intro x
  rw [here,away n]

end Force
#print axioms Force.succ
end GridCode.Tape
