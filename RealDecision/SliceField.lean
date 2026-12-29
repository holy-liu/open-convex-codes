import DenseOrbit

/-! # Dense affine slices over a common coefficient field -/
open GridCode GridCode.Pen GridCode.Board Set Filter Topology
open scoped Classical
noncomputable section
namespace SliceField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Subfield ℝ} {Q : Set E}

structure Stable (K : Subfield ℝ) (Q : Set E) : Prop where
  dense : Dense Q
  add : ∀ {x y}, x ∈ Q → y ∈ Q → x+y ∈ Q
  sub : ∀ {x y}, x ∈ Q → y ∈ Q → x-y ∈ Q
  scale : ∀ {c : ℝ} {x}, c ∈ K → x ∈ Q → c • x ∈ Q

structure Slice (Q : Set E) (U : E → Prop) : Prop where
  affine : ∀ x y, U x → U y → ∀ t : ℝ, U (x + t • (y - x))
  approx : ∀ x, U x → ∀ A ∈ 𝓝 x, ∃ y ∈ A, y ∈ Q ∧ U y

omit [FiniteDimensional ℝ E] in
theorem whole (v : Stable K Q) : Slice Q (fun _ => True) := by
  refine ⟨by simp,fun x _ A h => ?_⟩
  obtain ⟨y,m,k⟩ := v.dense.exists_mem_open isOpen_interior
    ⟨x,mem_interior_iff_mem_nhds.mpr h⟩
  exact ⟨y,interior_subset k,m,trivial⟩

def Known (K : Subfield ℝ) (Q : Set E) (f : Dual E) := ∀ x ∈ Q, f x ∈ K

/-- Intersect with an exact equation. A point off the new hyperplane serves
as a fixed centre of projection. At a target on the hyperplane the
projection is continuous and fixes that target. -/
theorem Slice.cut (v : Stable K Q) {U : E → Prop} (h : Slice Q U)
    {f : Dual E} (hf : Known K Q f) {b : ℝ} (hb : b ∈ K) :
    Slice Q (fun x => U x ∧ f x = b) := by
  constructor
  · rintro x y ⟨u,a⟩ ⟨w,c⟩ t
    exact ⟨h.affine x y u w t,by simp [a,c]⟩
  rintro x ⟨u,e⟩ A o
  by_cases same : ∀ y ∈ Q, U y → f y = b
  · obtain ⟨y,m,q,s⟩ := h.approx x u A o
    exact ⟨y,m,q,s,same y q s⟩
  push Not at same
  obtain ⟨z,qz,uz,hz⟩ := same
  have nz : f x - f z ≠ 0 := sub_ne_zero.mpr (e ▸ Ne.symm hz)
  let t := fun y => (b - f z)/(f y - f z)
  let g := fun y => z + t y • (y-z)
  have c : ContinuousAt (fun y => f y - f z) x :=
    f.continuous_of_finiteDimensional.continuousAt.sub continuousAt_const
  have ct : ContinuousAt t x := continuousAt_const.div c nz
  have cg : ContinuousAt g x := continuousAt_const.add (ct.smul (continuousAt_id.sub continuousAt_const))
  have fix : g x = x := by
    have k : t x = 1 := by unfold t; rw [← e,div_self nz]
    simp [g,k]
  have ok : ∀ᶠ y in 𝓝 x, g y ∈ A := cg.preimage_mem_nhds (by rwa [fix])
  obtain ⟨y,⟨m,n⟩,qy,uy⟩ := h.approx x u _ (ok.and (c.eventually_ne nz))
  have kt : t y ∈ K := K.div_mem (K.sub_mem hb (hf z qz))
    (K.sub_mem (hf y qy) (hf z qz))
  refine ⟨g y,m,v.add qz (v.scale kt (v.sub qy qz)),h.affine z y uz uy (t y),?_⟩
  rw [show g y = z + t y • (y-z) from rfl,map_add,map_smul,map_sub,smul_eq_mul]
  unfold t
  rw [div_mul_cancel₀ _ n]
  abel

omit [FiniteDimensional ℝ E] in
theorem triangle (v : Stable K Q) (a b c : E) (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) :
    Slice Q (fun x => x - c ∈ flat a b c) := by
  constructor
  · intro x y hx hy t
    rw [show x + t • (y-x) - c = (x-c) + t • ((y-c)-(x-c)) by rw [sub_sub_sub_cancel_right]; abel]
    exact (flat a b c).add_mem hx ((flat a b c).smul_mem t ((flat a b c).sub_mem hy hx))
  intro x hx A h
  obtain ⟨p,q,t⟩ := Submodule.mem_span_pair.mp hx
  let g := fun z : ℝ × ℝ => z.1 • (a-c) + z.2 • (b-c) + c
  have cg : Continuous g := by unfold g; fun_prop
  have d : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have r : g (p,q) = x := by unfold g; rw [show (p,q).1 = p by rfl,show (p,q).2 = q by rfl,t,sub_add_cancel]
  have o : g ⁻¹' A ∈ 𝓝 (p,q) := cg.continuousAt.preimage_mem_nhds (by rwa [r])
  obtain ⟨⟨u,w⟩,⟨⟨i,hi⟩,⟨j,hj⟩⟩,m⟩ := (d.prod d).exists_mem_open isOpen_interior
    ⟨(p,q),mem_interior_iff_mem_nhds.mpr o⟩
  change (i:ℝ) = u at hi
  change (j:ℝ) = w at hj
  have ku : u ∈ K := hi ▸ SubfieldClass.ratCast_mem K i
  have kw : w ∈ K := hj ▸ SubfieldClass.ratCast_mem K j
  refine ⟨g (u,w),show (u,w) ∈ g ⁻¹' A from interior_subset m,
    v.add (v.add (v.scale ku (v.sub ha hc)) (v.scale kw (v.sub hb hc))) hc,?_⟩
  exact Submodule.mem_span_pair.mpr ⟨u,w,(add_sub_cancel_right _ c).symm⟩

variable {d : Instrument E}

def linear (d : Instrument E) : E →ₗ[ℝ] Space :=
  (d.read X).prod ((d.read Y).prod ((d.read W).prod (d.read Z)))

theorem pairClosed (v : Stable K Q) {r s : Coord}
    (hr : Known K Q (r.comp (linear d))) (hs : Known K Q (s.comp (linear d))) :
    ClosedPair Q d r s := by
  rintro x ⟨z,a,b,h⟩ er es
  have u := triangle v _ _ _ (a 0) (a 1) (a 2)
  have p := ((u.cut v hr K.zero_mem).cut v hs K.zero_mem)
  obtain ⟨y,_,m,⟨c,e⟩,g⟩ := p.approx x ⟨⟨b,er⟩,es⟩ univ univ_mem
  have t : y-x ∈ flat (z 0) (z 1) (z 2) := by
    simpa only [sub_sub_sub_cancel_right] using (flat _ _ _).sub_mem c b
  have a1 : (r.comp (linear d)) x = 0 := er
  have a2 : (s.comp (linear d)) x = 0 := es
  have eq : y-x = 0 := by
    apply h _ t
    · change (r.comp (linear d)) (y-x) = 0
      rw [map_sub,e,a1,sub_zero]
    change (s.comp (linear d)) (y-x) = 0
    rw [map_sub,g,a2,sub_zero]
  exact sub_eq_zero.mp eq ▸ m

structure Axes (K : Subfield ℝ) (Q : Set E) (d : Instrument E) : Prop where
  x : Known K Q (d.read X)
  y : Known K Q (d.read Y)
  w : Known K Q (d.read W)
  z : Known K Q (d.read Z)

theorem start (v : Stable K Q) (a : Axes K Q d) (O : Set E) (op : IsOpen O)
    (x : E) (hx : x ∈ O) (e : project d x = (1,1,1,0)) :
    ∃ y ∈ O, y ∈ Q ∧ project d y = (1,1,1,0) := by
  have t := ((((whole v).cut v a.x K.one_mem).cut v a.y K.one_mem).cut v a.w K.one_mem).cut
    v a.z K.zero_mem
  obtain ⟨y,m,p,⟨⟨⟨_,c⟩,b⟩,w⟩,z⟩ := t.approx x
    ⟨⟨⟨⟨trivial,congrArg X e⟩,congrArg Y e⟩,congrArg W e⟩,congrArg Z e⟩ O (op.mem_nhds hx)
  exact ⟨y,m,p,Prod.ext c (Prod.ext b (Prod.ext w z))⟩

omit [FiniteDimensional ℝ E] in
theorem Axes.shifts (a : Axes K Q d) (i : Shift) (m n : ℕ) :
    Known K Q ((i.rr m).comp (linear d)) ∧ Known K Q (i.ww.comp (linear d)) ∧
    Known K Q ((i.qq n).comp (linear d)) ∧ Known K Q (i.tt.comp (linear d)) := by
  have nat (r : ℕ) : (r:ℝ) ∈ K := by simp
  have w : Known K Q (i.ww.comp (linear d)) := by
    intro x hx
    cases i <;> first | exact a.w x hx | exact K.add_mem (a.w x hx) (a.z x hx)
  have b : Known K Q (i.xx.comp (linear d)) := by
    intro x hx
    cases i <;> first | exact a.x x hx | exact K.add_mem (a.x x hx) (a.z x hx)
  have c : Known K Q (i.yy.comp (linear d)) := by
    intro x hx
    cases i <;> first | exact a.y x hx | exact K.add_mem (a.y x hx) (a.z x hx)
  refine ⟨fun x hx => K.sub_mem (b x hx) (K.mul_mem (nat m) (w x hx)),w,
    fun x hx => K.sub_mem (c x hx) (K.mul_mem (nat n) (w x hx)),?_⟩
  intro x hx
  cases i <;> first | exact a.z x hx | exact K.neg_mem (a.z x hx)

theorem denseOn (v : Stable K Q) {f : Dual E} (a : Known K Q f) : DenseOn Q f := by
  rintro O op ⟨x,hx,e⟩
  obtain ⟨y,hy,p,_,ey⟩ := ((whole v).cut v a K.zero_mem).approx x ⟨trivial,e⟩ _ (op.mem_nhds hx)
  exact ⟨y,hy,p,ey⟩

#print axioms pairClosed
#print axioms start

open DenseOrbit EffectiveBoard OrbitRead
open QuantCover.Lattice

variable {m e : ℕ}

def vectors (K : Subfield ℝ) (m : ℕ) : Set (Vect m) :=
  {v | (∀ i, v.1 i ∈ K) ∧ v.2 ∈ K}

theorem stable (K : Subfield ℝ) (m : ℕ) : Stable K (vectors K m) := by
  constructor
  · have a : Dense {x : QuantCover.Lattice.Space m | ∀ i, x i ∈ K} := by
      rw [Metric.dense_iff]
      intro x r hr
      obtain ⟨n,hn⟩ := ((CEBalls.shrinking m).eventually_lt_const hr).exists
      obtain ⟨s,hs⟩ := exists_nat_gt ‖x‖
      obtain ⟨v,_,_,g⟩ := CEBalls.sample hs.le n
      refine ⟨RatTest.point m n v,Metric.mem_ball.mpr (g.trans_lt hn),fun i => ?_⟩
      change RatTest.axisQ n v i.val ∈ K
      have g (a : ℕ) : RatTest.scaleQ n a ∈ K :=
        K.mul_mem (by simp) (K.div_mem K.one_mem (K.add_mem (by simp) K.one_mem))
      exact K.sub_mem (g _) (g _)
    have b : Dense (K : Set ℝ) :=
      (show Dense (range ((↑) : ℚ → ℝ)) from Rat.denseRange_cast).mono
        (by rintro _ ⟨t,rfl⟩; exact SubfieldClass.ratCast_mem K t)
    exact a.prod b
  · exact fun x y => ⟨fun i => K.add_mem (x.1 i) (y.1 i),K.add_mem x.2 y.2⟩
  · exact fun x y => ⟨fun i => K.sub_mem (x.1 i) (y.1 i),K.sub_mem x.2 y.2⟩
  exact fun a x => ⟨fun i => K.mul_mem a (x.1 i),K.mul_mem a x.2⟩

def scaled (K : Subfield ℝ) (m : ℕ) (t : ℝ) := (fun x => t • x) '' vectors K m

theorem scaledStable (K : Subfield ℝ) (m : ℕ) {t : ℝ} (ht : t ≠ 0) :
    Stable K (scaled K m t) := by
  have h := stable K m
  constructor
  · have g : Function.Surjective (fun x : Vect m => t • x) :=
      fun y => ⟨t⁻¹ • y,smul_inv_smul₀ ht y⟩
    exact g.denseRange.dense_image (by fun_prop) h.dense
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,h.add hx hy,smul_add _ _ _⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,h.sub hx hy,smul_sub _ _ _⟩
  rintro c _ hc ⟨x,hx,rfl⟩
  exact ⟨_,h.scale hc hx,smul_comm _ _ _⟩

/-- Only a polynomial in the prescribed integer index with three vector
coefficients over K occurs. There is no drawing or unknown scale here. -/
def curve (e l : ℕ) (p a b : Vect m) (j : ℕ) :=
  let n := (Kit.index e j l : ℝ)
  p + (n-1) • a + (n^2-1) • b

def Computes (K : Subfield ℝ) := ∀ m e l, ∀ p ∈ vectors K m, ∀ a ∈ vectors K m,
    ∀ b ∈ vectors K m, (∀ j, 0 < (curve e l p a b j).2) →
      computablePoints (fun j => Drawing.down (curve e l p a b j))

theorem unscale {t : ℝ} (ht : t ≠ 0) (p : Vect m) :
    Drawing.down (t • p) = Drawing.down p := by
  change (t * p.2)⁻¹ • (t • p.1) = p.2⁻¹ • p.1
  rw [mul_inv_rev,mul_smul,inv_smul_smul₀ ht]

variable {u : Kit} {s : Size u.k} {S : TestSet}
variable {b : Drawing (tailSpec s S u.law 0 u.bad) e (QuantCover.Lattice.Space m)}

theorem atlas {t : ℝ} (ht : 0 < t) (a : Axes K (scaled K m t) b.plain.dev)
    (compute : Computes K) : Atlas u b (scaled K m t) := by
  have v := scaledStable K m ht.ne'
  have h := fun i => a.shifts i s.m s.n
  refine ⟨fun i => denseOn v (h i).2.2.1,
    fun i => pairClosed v (h i).1 (h i).2.1,
    fun i x hx _ => v.scale (K.inv_mem ((h i).2.2.2 x hx)) hx,start v a,?_⟩
  rintro _ ⟨p,hp,rfl⟩ _ ⟨w,hw,rfl⟩ _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ l
  let q := curve e l p (w+x) (w+y)
  let r := fun j => let n := (Kit.index e j l : ℝ)
                    t • p + (n-1) • (t • w+t • x) + (n^2-1) • (t • w+t • y)
  have eq (j) : r j = t • q j := by
    simp only [r,q,curve,smul_add,smul_comm t]
  change (∀ j, 0 < (r j).2) → computablePoints (fun j => Drawing.down (r j))
  intro pos
  have good (j) : 0 < (q j).2 := by
    have z := pos j
    rw [eq] at z
    exact pos_of_mul_pos_right (show 0 < t*(q j).2 from z) ht.le
  have h0 := stable K m
  have z := compute m e l p hp _ (h0.add hw hx) _ (h0.add hw hy) good
  have down : (fun j => Drawing.down (r j)) = (fun j => Drawing.down (q j)) :=
    funext fun j => by rw [eq,unscale ht.ne']
  rw [down]
  exact z

#print axioms atlas
end SliceField
end

