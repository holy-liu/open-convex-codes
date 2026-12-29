import RationalTests
import OrdinaryComplete

/-! # Specializing real parameters with decidable signs

A nonempty univariate sign cell either contains a rational point or
contains a root isolated by a rational interval. Quantifying over this
singleton lets us compute all signs at the chosen point. -/
open RealDec Polynomial Set Filter Topology
open scoped Classical
noncomputable section
namespace RealDec

variable {D Ω α β : Type} [Primcodable D] [Primcodable α] [Primcodable β] {M : RingData D Ω}

def Signed (M : RingData D Ω) (w : Ω) := Primrec (fun i => sg (M.ev w i))

theorem Q.at_signed {P : α → Ω → Prop} (h : Q M P) {w : Ω} (s : Signed M w) :
    PrimrecPred (fun a => P a w) := by
  unfold Q at h
  exact ⟨_,h.discharge w s⟩

theorem Q.someReal {P : α → Ω × ℝ → Prop} (h : Q M.up P) :
    Q M (fun a w => ∃ t : ℝ, P a (w,t)) := Access.exists_real h

theorem V.last (M : RingData D Ω) : V M.up (fun _ : α => fun w => w.2) := by
  apply (V.var M.up M.variableX).congr
  rintro a ⟨w,x⟩
  exact M.eval_new _ _

theorem Signed.of_unique {w : Ω} (s : Signed M w) {R : Ω × ℝ → Prop}
    (h : Q M.up (fun _ : Unit => R)) {x : ℝ} (r : ∀ y, R (w,y) ↔ y = x) :
    Signed M.up (w,x) := by
  have k (n : ℤ) : PrimrecPred (fun i => sg (M.up.ev (w,x) i) = n) := by
    have a : Q M.up (fun i u => sg (M.up.ev u i) = n) := by
      apply ((Access.read M.up).eq (Access.const M.up n)).congr
      intros
      exact decide_eq_decide.mpr Iff.rfl
    apply (((h.pre (Primrec.const ())).and a).someReal.at_signed s).of_eq
    intro i
    simp [r]
  unfold Signed
  apply (Primrec.ite (k 0) (Primrec.const 0)
    (Primrec.ite (k 1) (Primrec.const 1) (Primrec.const (-1)))).of_eq
  intro i
  rcases sg_trichotomy (M.up.ev (w,x) i) with a|a|a <;> simp [a]

theorem Signed.rational {w : Ω} (s : Signed M w) (x : ℚ) : Signed M.up (w,(x:ℝ)) := by
  obtain ⟨r,e⟩ := RealDec.rational x
  have t := (V.last (α := Unit) M).eq (V.rat M.up (Primrec.const r))
  exact s.of_unique (R := fun u => u.2 = valQ r) t (fun _ => by rw [e])

theorem isolate {p : Pol} {x : ℝ} (h : x ∈ zeros p) :
    ∃ a b : ℚ, ∀ y : ℝ, ((a:ℝ) < y ∧ y < b) ∧ eval y p = 0 ↔ y = x := by
  let S := ((zeros p).erase x : Set ℝ)
  have hc : IsClosed S := (Finset.finite_toSet _).isClosed
  obtain ⟨ε,r,v⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x (by simp [S])
  obtain ⟨a,m,n⟩ := exists_rat_btwn (show x-ε < x by linarith)
  obtain ⟨b,u,t⟩ := exists_rat_btwn (show x < x+ε by linarith)
  refine ⟨a,b,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨⟨l,k⟩,e⟩
    by_contra e'
    have z : y ∈ S := Finset.mem_erase.mpr ⟨e',mem_zeros.mpr ⟨(mem_zeros.mp h).1,e⟩⟩
    apply v _ z
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  rintro rfl
  exact ⟨⟨n,u⟩,(mem_zeros.mp h).2⟩

theorem Signed.root {w : Ω} (s : Signed M w) {l : List D} {x : ℝ}
    (h : x ∈ zeros (M.pol w l)) : Signed M.up (w,x) := by
  obtain ⟨a,b,h⟩ := isolate h
  obtain ⟨r,hr⟩ := RealDec.rational a
  obtain ⟨t,ht⟩ := RealDec.rational b
  have y := V.last (α := Unit) M
  have test := (((V.rat M.up (Primrec.const r)).lt y).and
    (y.lt (V.rat M.up (Primrec.const t)))).and ((V.var M.up l).eq (V.zero M.up))
  exact s.of_unique (R := fun u => (valQ r < u.2 ∧ u.2 < valQ t) ∧ M.up.ev u l = 0)
    test (fun v => by rw [hr,ht]; exact h v)

theorem Signed.witness {w : Ω} (s : Signed M w) {P : Ω × ℝ → Prop}
    (t : Q M.up (fun _ : Unit => P)) (e : ∃ y, P (w,y)) :
    ∃ x, P (w,x) ∧ Signed M.up (w,x) := by
  obtain ⟨y,h⟩ := e
  by_cases m : ∃ l, y ∈ zeros (M.pol w l)
  · obtain ⟨l,r⟩ := m
    exact ⟨y,h,s.root r⟩
  obtain ⟨q,_,r,_,a⟩ := t
  have loc : ∀ᶠ z in 𝓝 y, ∀ i ∈ (q ()).toFinset,
      atP (M.pol w i) z = atP (M.pol w i) y := by
    apply Finset.eventually_all _ |>.mpr
    intro i _
    by_cases p : M.pol w i = 0
    · exact Eventually.of_forall (by intro; simp [atP,p])
    exact localSign fun v => m ⟨i,mem_zeros.mpr ⟨p,v⟩⟩
  obtain ⟨ε,rε,b⟩ := Metric.mem_nhds_iff.mp loc
  obtain ⟨u,lo,hu⟩ := exists_rat_btwn (show y < y+ε by linarith)
  have k := b (a := (u:ℝ)) (by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith)
  have l : report M.up (w,u) (q ()) = report M.up (w,y) (q ()) := by
    apply List.map_congr_left
    intro i hi
    exact Prod.ext rfl (k i (List.mem_toFinset.mpr hi))
  refine ⟨u,?_,s.rational u⟩
  have v := a () (w,(u:ℝ)) (q ()) (List.Subset.refl _)
  rw [l,a () (w,y) (q ()) (List.Subset.refl _)] at v
  exact (decide_eq_decide.mp v).mp h

#print axioms Signed.witness
end RealDec
end
