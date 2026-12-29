import Seven

/-! # Finite precision without an a priori coefficient bound -/
open GridCode GridCode.Pen Set Metric Filter Topology RigidRead Seven
open scoped Classical
noncomputable section
namespace FiniteSigns

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- A finite subfamily isolates the entire feasible set to any given
accuracy. Compactness is only applied to the boundary sphere. -/
theorem isolate {I : Type} (C : I → Set A) (H : Set A)
    (cl : ∀ i, IsClosed (C i)) (cv : ∀ i, Convex ℝ (C i))
    (ch : IsClosed H) (vh : Convex ℝ H)
    (q : A) (hq : q ∈ H) (sat : ∀ i, q ∈ C i)
    (uniq : ∀ x ∈ H, (∀ i, x ∈ C i) → x = q) {ε : ℝ} (pos : 0 < ε) :
    ∃ F : Finset I, ∀ x ∈ H, (∀ i ∈ F, x ∈ C i) → dist x q < ε := by
  have cover : sphere q ε ∩ H ⊆ ⋃ i, (C i)ᶜ := by
    intro x hx
    by_contra bad
    have e := uniq x hx.2 (fun i => by
      by_contra no
      exact bad (mem_iUnion.mpr ⟨i,no⟩))
    have z := Metric.mem_sphere.mp hx.1
    rw [e,dist_self] at z
    exact pos.ne z
  obtain ⟨F,hF⟩ := ((isCompact_sphere q ε).inter_right ch).elim_finite_subcover
    (fun i => (C i)ᶜ) (fun i => (cl i).isOpen_compl) cover
  refine ⟨F,fun x hx yes => ?_⟩
  by_contra! far
  let U := H ∩ ⋂ i ∈ F, C i
  have u : Convex ℝ U := vh.inter (convex_iInter fun i => convex_iInter fun _ => cv i)
  have a : q ∈ U := ⟨hq,mem_iInter₂.mpr fun i _ => sat i⟩
  have b : x ∈ U := ⟨hx,mem_iInter₂.mpr yes⟩
  have m : ε ∈ Icc (dist q q) (dist x q) := ⟨by simpa using pos.le,far⟩
  obtain ⟨y,hy,e⟩ := u.isPreconnected.intermediate_value a b
    (f := fun z => dist z q) (by fun_prop) m
  obtain ⟨i,g⟩ := mem_iUnion.mp (hF ⟨Metric.mem_sphere.mpr e,hy.1⟩)
  obtain ⟨hi,n⟩ := mem_iUnion.mp g
  exact n (mem_iInter₂.mp hy.2 i hi)

inductive Key where
  | w | x | y | z | xw | yw | zw

def axis : Key → Coord
  | .w => W
  | .x => X
  | .y => Y
  | .z => Z
  | .xw => X+W
  | .yw => Y+W
  | .zw => Z+W

abbrev Forms (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def row : Key → Forms E → E →L[ℝ] ℝ
  | .w => fun q => q.2.2.2
  | .x => fun q => q.1
  | .y => fun q => q.2.1
  | .z => fun q => q.2.2.1
  | .xw => fun q => q.1 + q.2.2.2
  | .yw => fun q => q.2.1 + q.2.2.2
  | .zw => fun q => q.2.2.1 + q.2.2.2

def lin (k : Key) (x : E) : Dual (Forms E) where
  toFun q := row k q x
  map_add' a b := by cases k <;> simp [row] <;> abel
  map_smul' t a := by cases k <;> simp [row,mul_add]

def erase (q : Forms E) : Quad E :=
  (q.1.toLinearMap,q.2.1.toLinearMap,q.2.2.1.toLinearMap,q.2.2.2.toLinearMap)

def promote (q : Quad E) [FiniteDimensional ℝ E] : Forms E :=
  (q.1.toContinuousLinearMap,q.2.1.toContinuousLinearMap,
    q.2.2.1.toContinuousLinearMap,q.2.2.2.toContinuousLinearMap)

theorem inject : Function.Injective (erase (E := E)) := by
  intro a b h
  simp only [erase,Prod.mk.injEq] at h
  exact Prod.ext (ContinuousLinearMap.coe_injective h.1)
    (Prod.ext (ContinuousLinearMap.coe_injective h.2.1)
      (Prod.ext (ContinuousLinearMap.coe_injective h.2.2.1)
        (ContinuousLinearMap.coe_injective h.2.2.2)))

variable {d : Instrument E} {Q : Set E}
abbrev Obs (d : Instrument E) (Q : Set E) := (k : Key) × Sample d (axis k) Q

def check (o : Obs d Q) (q : Forms E) :=
  RigidRead.pass o.2.val.1 (lin o.1 o.2.val.2 q)

theorem convexCheck (o : Obs d Q) : Convex ℝ {q | check o q} := by
  unfold check RigidRead.pass
  split
  · exact convex_halfSpace_ge (lin _ _).isLinear 0
  exact convex_halfSpace_le (lin _ _).isLinear 0

variable [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem weak (dense : Dense Q) (q : Forms E) (h : ∀ o : Obs d Q, check o q) (k : Key) :
    Weak d (test (axis k)) (row k q).toLinearMap := by
  intro b x hx
  have cl : x ∈ closure (d.U (test (axis k)) b ∩ Q) := by
    rw [_root_.mem_closure_iff]
    intro O oo ox
    obtain ⟨y,⟨yo,yu⟩,yq⟩ := dense.inter_open_nonempty _ (oo.inter (d.opens _ _)) ⟨x,ox,hx⟩
    exact ⟨y,yo,yu,yq⟩
  have sub : d.U (test (axis k)) b ∩ Q ⊆ {y | RigidRead.pass b (row k q y)} :=
    fun y hy => h ⟨k,⟨(b,y),hy⟩⟩
  exact closure_minimal sub (closed (row k q).continuous b) cl

omit [FiniteDimensional ℝ E] in
theorem checks {p : E} {q : Forms E} (h : constraints d p (erase q)) :
    ∀ o : Obs d Q, check o q := by
  rintro ⟨k,⟨⟨b,x⟩,hx,hq⟩⟩
  rcases h with ⟨_,w,⟨a,u⟩,⟨c,v⟩,e,f⟩
  cases k
  · exact w b x hx
  · exact a b x hx
  · exact c b x hx
  · exact e b x hx
  · exact u b x hx
  · exact v b x hx
  exact f b x hx

theorem finiteSeven (dense : Dense Q) {p : E} (uniq : ∃! g, constraints d p g)
    {q : Forms E} (h : constraints d p (erase q)) {ε : ℝ} (pos : 0 < ε) :
    ∃ F : Finset (Obs d Q), ∀ z : Forms E, z.2.2.2 p = 1 →
      (∀ o ∈ F, check o z) → dist z q < ε := by
  let H := {z | lin .w p z = 1}
  have hc : IsClosed H := isClosed_eq (lin .w p).continuous_of_finiteDimensional continuous_const
  have cv : Convex ℝ H := convex_hyperplane (lin .w p).isLinear 1
  have cl (o : Obs d Q) : IsClosed {z | check o z} :=
    closed (lin o.1 o.2.val.2).continuous_of_finiteDimensional _
  apply isolate (fun o : Obs d Q => {z | check o z}) H cl convexCheck hc cv q h.1 (checks h) _ pos
  intro z hz all
  have g := weak dense z all
  apply inject
  apply uniq.unique _ h
  exact ⟨hz,g .w,⟨g .x,g .xw⟩,⟨g .y,g .yw⟩,g .z,g .zw⟩


/-- A finite observed subsystem has small diameter amongst all normalized
solutions, even if the coefficient space was initially unbounded. -/
theorem diameter (dense : Dense Q) {p : E} (uniq : ∃! g, constraints d p g)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ F : Finset (Obs d Q),
      (∃ z : Forms E, z.2.2.2 p = 1 ∧ ∀ o ∈ F, check o z) ∧
      ∀ x y : Forms E, x.2.2.2 p = 1 → y.2.2.2 p = 1 →
      (∀ o ∈ F, check o x) → (∀ o ∈ F, check o y) → dist x y < ε := by
  obtain ⟨g,hg⟩ := uniq.exists
  let z := promote g
  have good : constraints d p (erase z) := hg
  obtain ⟨F,a⟩ := finiteSeven dense uniq good (half_pos pos)
  refine ⟨F,⟨z,hg.1,fun o _ => checks good o⟩,fun x y nx ny sx sy => ?_⟩
  linarith [dist_triangle_right x y z,a x nx sx,a y ny sy]

theorem observations {S : TestSet} (pr : d.Profiles S) (lay : Layout S)
    {m n : ℕ} (l : Lifts d S m n) {p : E} (hp : p ∈ d.U (test W) true)
    (dense : Dense Q) {ε : ℝ} (pos : 0 < ε) :
    ∃ F : Finset (Obs d Q),
      (∃ z : Forms E, z.2.2.2 p = 1 ∧ ∀ o ∈ F, check o z) ∧
      ∀ x y : Forms E, x.2.2.2 p = 1 → y.2.2.2 p = 1 →
      (∀ o ∈ F, check o x) → (∀ o ∈ F, check o y) → dist x y < ε :=
  diameter dense (Seven.seven pr lay l hp) pos

#print axioms observations
#print axioms isolate
#print axioms finiteSeven
end FiniteSigns
end

