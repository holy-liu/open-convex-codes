import TapeProject

/-! # A clock axis and two registers implement primitive recursion. -/
namespace GridCode.Tape
open Filter
open scoped Classical

theorem recover (i : ℕ) (x : Point) {n : ℕ} (h : x i = n+1) :
    bump i (x.update i n) = x := by
  ext j
  by_cases u : j = i
  · subst j; simp [h]
  rw [away u,update_at u]

namespace Force

theorem iterate (i j k : ℕ) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k)
    (F G : Point → ℕ) (s : Small F)
    (fj : ∀ x n, F (x.update j n) = F x) (fk : ∀ x n, F (x.update k n) = F x)
    (start : Force (fun x => x i = 0 ∧ F x = x j))
    (step : Force (fun x => G x = x j))
    (rule : ∀ x, F x = x k → F (bump i x) = G x) :
    Force (fun x => F x = x j) := by
  obtain ⟨A,_,r,o,h,e,u⟩ := start
  obtain ⟨B,_,t,p,g,d,v⟩ := step
  obtain ⟨C,_,w,l,f,a,m⟩ := equal j k
  let P (x : Point) := F x = x j
  let Q (x : Point) := F x = x k
  let gold (x : Point) := (r x,t x,w x,P x,Q x)
  have hp : Small P := (s.prod (Small.coord j)).map (fun q => q.1 = q.2)
  have hq : Small Q := (s.prod (Small.coord k)).map (fun q => q.1 = q.2)
  have HB (i : ℕ) (x : Point) : bump i x = x.update i (x i + 1) := by
    ext b
    by_cases z : b = i
    · subst b; simp
    rw [away z,update_at z]
  have indP (x : Point) : P (bump k x) = P x := by
    unfold P
    rw [away jk,HB,fk]
  have indQ (x : Point) : Q (bump j x) = Q x := by
    unfold Q
    rw [away jk.symm,HB,fj]
  refine ⟨A × B × C × Prop × Prop,inferInstance,gold,fun b => b.2.2.2.1,
    h.prod (g.prod (f.prod (hp.prod hq))),fun _ => Iff.rfl,?_⟩
  intro b c
  let out := fun x => (b x).2.2.2.1
  let aux := fun x => (b x).2.2.2.2
  have prev (x : Point) (z : x i = 0) (hx : P x) : out x := by
    have y := u _ (c.map Prod.fst) x ⟨z,hx⟩
    obtain ⟨t,eq⟩ := c.at x
    rw [eq] at y
    unfold out
    rw [eq]
    exact ((e t).mp y).2
  have copy (x : Point) (eq : x j = x k) (hx : out x) : aux x := by
    have y := m _ (c.map (fun z => z.2.2.1)) x eq
    obtain ⟨t,et⟩ := c.at x
    unfold out at hx
    unfold aux
    rw [et] at y hx ⊢
    exact Eq.trans (show F t = t j from hx) ((a t).mp y)
  have tick (x : Point) (eq : G x = x j) (hx : aux x) : out (bump i x) := by
    have y := v _ (c.map (fun z => z.2.1)) x eq
    obtain ⟨t,et,ez⟩ := c.pair i x
    unfold aux at hx
    unfold out
    rw [et] at y hx
    rw [ez]
    exact (rule t hx).trans (((d t).mp y).trans (away ji t).symm)
  have prog (n : ℕ) : ∀ x : Point, x i = n → P x → out x := by
    induction n with
    | zero => exact prev
    | succ n ih =>
      intro x ht hx
      let y := x.update i n
      let z := y.update k (F y)
      have hz : F z = z k := by simp [z,fk]
      have atZ : bump i z = x.update k (F y) := by
        rw [show z = y.update k (F y) from rfl,← bump_update ki.symm,
          show bump i y = x from recover i x ht]
      have q : aux z := by
        have eq := c.independent (fun b => b.2.2.2.2) indQ z (z k)
        change aux _ = aux _ at eq
        rw [← eq]
        apply copy
        · simp [update_at jk.symm]
        apply ih
        · simp [z,y,update_at ji.symm,update_at ki.symm]
        · simpa [P,fj] using hz
      have stepOK : G z = z j := by
        rw [← rule z hz,atZ,fk]
        exact (show F x = x j from hx).trans
          ((update_at ji x n).symm.trans (update_at jk y (F y)).symm)
      have r := tick z stepOK q
      rw [atZ] at r
      exact Eq.mp (c.independent (fun b => b.2.2.2.1) indP x (F y)) r
  exact fun x => prog (x i) x rfl

end Force
#print axioms Force.iterate
end GridCode.Tape
