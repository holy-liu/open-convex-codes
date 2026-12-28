import PenLines

namespace GridCode.Pen.Lines
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (L : Lines E)

/-- A uniquely exposed point lies on at least two lines in each parity class. -/
theorem many {a : E} {g : E →ₗ[ℝ] ℝ}
    (ha : a ∈ L.K) (max : ∀ q ∈ L.K, q ≠ a → g q < g a) :
    ∀ j k : I, j ≠ k → Same j k → L.f j a = 0 ∨ L.f k a = 0 := by
  intro j k jk parity
  by_contra! miss
  obtain ⟨i,hi,za⟩ := mem_iUnion.mp ha
  obtain ⟨pa,fa⟩ := L.trace hi
  have ij : i ≠ j := by rintro rfl; exact miss.1 fa
  have ik : i ≠ k := by rintro rfl; exact miss.2 fa
  obtain ⟨q,hq,hK,fq⟩ := L.cross ij
  have lq := max q hK (by rintro rfl;exact miss.1 fq)
  have diff : ∀ b, a ≠ L.pt i b := by
    rintro b rfl
    exact (L.data (L.mem i b)).2.2 za
  obtain ⟨b,hb⟩ : ∃ b, g a < g (L.pt i b) := by
    rcases above hi (diff false) (diff true) hq lq with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨c,d,W,cv,dis,ri,rj,rk,op⟩ := L.bridge ij ik jk parity b
  obtain ⟨x,hx,gx⟩ := L.low max miss.1 c
  obtain ⟨y,hy,gy⟩ := L.low max miss.2 d
  obtain ⟨z,hz,fz⟩ := crossing (L.f i) (op x hx y hy)
  have pz := L.cv.segment_subset (L.data hx).1 (L.data hy).1 hz
  have wz := cv.segment_subset (rj hx) (rk hy) hz
  have gz : g z < g a := by
    obtain ⟨r,s,hr,hs,he,rfl⟩ := hz
    simp only [map_add,map_smul,smul_eq_mul]
    rcases hr.eq_or_lt with h|h
    · subst r
      simp at he
      simpa [he] using gy
    nlinarith [mul_lt_mul_of_pos_left gx h,mul_le_mul_of_nonneg_left gy.le hs,
      congrArg (fun t => t * g a) he]
  have high := L.data (L.mem i b)
  have nz : z ≠ L.pt i b := fun h => (gz.trans hb).ne (congrArg g h)
  have s := in_between (L.col pz high.1 pa fz high.2.1 fa nz) gz hb
  exact Set.disjoint_left.mp dis (cv.segment_subset wz (ri (L.mem i b)) s) za

private theorem overlap {p q : I → Prop}
    (hp : ∀ i j, i ≠ j → Same i j → p i ∨ p j) (hq : ∀ i j, i ≠ j → Same i j → q i ∨ q j) :
    ∃ i j, i ≠ j ∧ p i ∧ p j ∧ q i ∧ q j := by
  have ok (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
      (a : Same i j) (b : Same j k) (c : Same i k) :
      ∃ u, (u = i ∨ u = j ∨ u = k) ∧ p u ∧ q u := by
    rcases hp i j ij a with pi|pj
    · rcases hq i j ij a with qi|qj
      · exact ⟨i,.inl rfl,pi,qi⟩
      rcases hp j k jk b with pj|pk
      · exact ⟨j,.inr (.inl rfl),pj,qj⟩
      rcases hq i k ik c with qi|qk
      · exact ⟨i,.inl rfl,pi,qi⟩
      exact ⟨k,.inr (.inr rfl),pk,qk⟩
    rcases hq i j ij a with qi|qj
    · rcases hp i k ik c with pi|pk
      · exact ⟨i,.inl rfl,pi,qi⟩
      rcases hq j k jk b with qj|qk
      · exact ⟨j,.inr (.inl rfl),pj,qj⟩
      exact ⟨k,.inr (.inr rfl),pk,qk⟩
    exact ⟨j,.inr (.inl rfl),pj,qj⟩
  obtain ⟨i,e,pi,qi⟩ := ok 0 2 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨j,h,pj,qj⟩ := ok 1 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have ne : i ≠ j := by rcases e with rfl|rfl|rfl <;> rcases h with rfl|rfl|rfl <;> decide
  exact ⟨i,j,ne,pi,pj,qi,qj⟩

noncomputable def dist2 (a b : E) : ℝ :=
  (L.f 0 a - L.f 0 b)^2 + (L.f 1 a - L.f 1 b)^2

noncomputable def height (a b : E) : E →ₗ[ℝ] ℝ :=
  (L.f 0 a - L.f 0 b) • L.f 0 + (L.f 1 a - L.f 1 b) • L.f 1

omit [FiniteDimensional ℝ E] in
theorem strict_height {a b x : E} (ap : a ∈ L.P) (xp : x ∈ L.P)
    (hx : x ≠ a) (h : L.dist2 x b ≤ L.dist2 a b) :
    L.height a b x < L.height a b a := by
  have hpos : 0 < L.dist2 x a := by
    unfold dist2
    by_cases e : L.f 0 x = L.f 0 a
    · have ne : L.f 1 x ≠ L.f 1 a := fun q => hx (L.pin (by decide : (0:I) ≠ 1) xp ap e q)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr e)) (sq_nonneg _)
  simp only [height,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  unfold dist2 at *
  linarith only [h,hpos]

theorem unique : L.K.Subsingleton := by
  have cont : Continuous (fun p : E × E => L.dist2 p.1 p.2) := by
    have c := (L.f 0).continuous_of_finiteDimensional
    have d := (L.f 1).continuous_of_finiteDimensional
    exact (((c.comp continuous_fst).sub (c.comp continuous_snd)).pow 2).add
      (((d.comp continuous_fst).sub (d.comp continuous_snd)).pow 2)
  obtain ⟨⟨a,b⟩,⟨ka,kb⟩,md⟩ := (L.compact.prod L.compact).exists_isMaxOn
    (L.ne.prod L.ne) cont.continuousOn
  have ea := L.many (g := L.height a b) ka (by
    intro x kx h
    exact L.strict_height (L.inside ka).1 (L.inside kx).1 h
      (md (show (x,b) ∈ L.K ×ˢ L.K from ⟨kx,kb⟩)))
  have symm (x y : E) : L.dist2 x y = L.dist2 y x := by unfold dist2; ring
  have eb := L.many (g := L.height b a) kb (by
    intro x kx h
    apply L.strict_height (L.inside kb).1 (L.inside kx).1 h
    rw [symm x a,symm b a]
    exact md (show (a,x) ∈ L.K ×ˢ L.K from ⟨ka,kx⟩))
  obtain ⟨i,j,ij,ai,aj,bi,bj⟩ := overlap (p := fun i => L.f i a = 0)
    (q := fun i => L.f i b = 0) ea eb
  have e : a = b := L.pin ij (L.inside ka).1 (L.inside kb).1 (ai.trans bi.symm) (aj.trans bj.symm)
  have all (x : E) (hx : x ∈ L.K) : x = a := by
    by_contra ne
    have h := L.strict_height (L.inside ka).1 (L.inside hx).1 ne
      (show L.dist2 x b ≤ L.dist2 a b from md (show (x,b) ∈ L.K ×ˢ L.K from ⟨hx,kb⟩))
    simp [e,height] at h
  intro x hx y hy
  exact (all x hx).trans (all y hy).symm


/-- All six lines occur at a common point of the triangle, approached along
    each of the twelve prescribed ray words. -/
theorem pencil : ∃ a ∈ L.P, (∀ i, L.f i a = 0) ∧ ∀ i b, a ∈ closure (L.R i b) := by
  obtain ⟨a,ha⟩ := L.ne
  have ht (i : I) : a ∈ L.track i := by
    obtain ⟨j,hj⟩ : ∃ j : I, i ≠ j := by
      by_cases e : i = 0
      · exact ⟨1,by rw [e]; decide⟩
      exact ⟨0,e⟩
    obtain ⟨q,t,k,_⟩ := L.cross hj
    exact L.unique k ha ▸ t
  have z (i : I) := (L.trace (ht i)).2
  refine ⟨a,(L.inside ha).1,z,?_⟩
  intro i b
  have l : a ∈ closure (openSegment ℝ a (L.pt i b)) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  apply closure_mono _ l
  intro q sq
  obtain ⟨j,hj⟩ : ∃ j : I, i ≠ j := by
    by_cases e : i = 0
    · exact ⟨1,by rw [e]; decide⟩
    exact ⟨0,e⟩
  have ts := openSegment_subset_segment _ _ _ sq
  apply L.side hj (ht i) (z j) ts
  intro qz
  have qt := (convex_segment (L.pt i false) (L.pt i true)).segment_subset (ht i) (L.point i b) ts
  have e : q = a := L.unique (mem_iUnion.mpr ⟨i,qt,qz⟩) ha
  obtain ⟨u,v,_,hv,_,he⟩ := sq
  have h := congrArg (L.f j) (he.trans e)
  simp only [map_add,map_smul,smul_eq_mul,z,mul_zero,zero_add] at h
  exact (mul_ne_zero hv.ne' (L.ray_ne hj (L.mem i b))) h

#print axioms pencil

end GridCode.Pen.Lines
