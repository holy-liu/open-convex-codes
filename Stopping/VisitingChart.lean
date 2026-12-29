import ExteriorRead

/-! # Rational charts with exterior samples at every large integer

The origin has vanishing X,Y,W and positive Z. Scale a point with
the prescribed first three coordinates towards that origin. The fourth
projection then has too much weight to enter the bounded box.
-/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice Filter Set Topology
open RationalSetup FullImage
open scoped Classical
noncomputable section
namespace ExteriorRead

def Onto (D : Dirs) :=
  ∀ m : ℕ, ∃ t, let p := (plane D t).1.1
                X p = (m:ℝ) ∧ Y p = (m:ℝ)^2 ∧ W p = 1

theorem scaled (D : Dirs) (c : ℝ) (t : Tri) :
    plane D (c • t) = origin + c • (plane D t - origin) := by
  simp only [plane,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul]
  module

theorem visits {D : Dirs} (o : Onto D) {R : ℝ} (pos : 0 < R) : Visits (clip D R) := by
  intro n m l
  obtain ⟨t,a,b,d⟩ := o m
  let z := Z (plane D t).1.1
  obtain ⟨c,h,g⟩ := exists_pos_mul_lt (lt_min pos zero_lt_one) (max t.1 (2*(m:ℝ)+1-z))
  have cut := (mul_le_mul_of_nonneg_right (le_max_left _ _) h.le).trans_lt (g.trans_le (min_le_left _ _))
  have small := (mul_le_mul_of_nonneg_right (le_max_right _ _) h.le).trans_lt (g.trans_le (min_le_right _ _))
  let p := (clip D R (c • t)).1.1
  have eq : p = origin.1.1 + c • ((plane D t).1.1 - origin.1.1) := by
    unfold p clip
    rw [if_pos (show (c • t).1 < R from (mul_comm c t.1).trans_lt cut),scaled]
    rfl
  have x : X p = c*m := by rw [eq,map_add,map_smul,map_sub,a]; change 0 + c*((m:ℝ)-0) = _; ring
  have y : Y p = c*(m:ℝ)^2 := by rw [eq,map_add,map_smul,map_sub,b]; change 0 + c*((m:ℝ)^2-0) = _; ring
  have w : W p = c := by rw [eq,map_add,map_smul,map_sub,d]; change 0 + c*(1-0) = _; ring
  have r : Z p = 1+c*(z-1) := by rw [eq,map_add,map_smul,map_sub]; rfl
  have e : 2*X p < Z p := by rw [x,r]; linarith
  have v : (n:ℝ)*W p < X p := by
    rw [w,x,mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast l) h
  have u : 0 < W p := w.symm ▸ h
  refine ⟨c • t,?_,u,?_,?_⟩
  · rintro ⟨i,_,k,j,_⟩
    change i.ww p ≤ 2*i.xx p at k
    change i.xx p ≤ (n:ℝ)*i.ww p at j
    have q := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) u.le
    cases i <;> simp only [Shift.ww,Shift.xx,LinearMap.add_apply] at k j <;> linarith
  · change X p / W p = _
    rw [x,w,mul_div_cancel_left₀ _ h.ne']
  change Y p / W p = _
  rw [y,w,mul_div_cancel_left₀ _ h.ne']

/-- Strengthening of RationalSetup.chart. Drawings use the same
calibration and rationality conditions as the spectrum theorem. -/
theorem visiting_chart {J T : Type} [Finite J] {k : J → ℕ} {r : Rules J T}
    (s : Size k) (S : TestSet) (i : J) (bad : T → Prop) :
    ∃ (D : Dirs) (R : ℝ), D ∈ pts ∧ R ∈ pts ∧ Visits (clip D R) ∧ TransferCE.Chart r s S i bad D R := by
  let L : TestSet := insert (test X) (insert (test Y) (insert (test W) S))
  obtain ⟨D,st,allD,qD⟩ := genericQ L (stable s S)
  have inc : S ⊆ L := by intro a ha; simp [L,ha]
  have rich : Rich S D := fun h hh k hk l hl => allD h (inc hh) k (inc hk) l (inc hl)
  have full : Onto D := by
    intro m
    exact allD (test X) (by simp [L]) (test Y) (by simp [L]) (test W) (by simp [L])
      ((((m:ℝ),(m:ℝ)^2,1,0),0),0)
  obtain ⟨B,jb⟩ := cutoff (fun x => Active s S (Slice.plane D x))
  obtain ⟨m,hm⟩ := exists_nat_gt (max B 0)
  let R := (m:ℝ)
  have qR : R ∈ pts := ⟨(m:ℚ),by simp [R]⟩
  have j (x : Tri) : ∃ y : Tri, y.1 < R ∧ Active s S (Slice.plane D y) = Active s S (Slice.plane D x) := by
    obtain ⟨y,a,h⟩ := jb x
    exact ⟨y,a.trans ((le_max_left _ _).trans_lt hm),h⟩
  let f := clip D R
  refine ⟨D,R,qD,qR,visits full ((le_max_right _ _).trans_lt hm),fun e a N ok few => ⟨⟨fun t => raised s S a N (f t),fun t l => slotWord s i l.val (f t),?_,?_,?_,?_,?_⟩,rfl,rfl⟩⟩
  · rintro (_|⟨h,b⟩|⟨t,u⟩)
    · exact region (region_sign (test (roof N)) true) (by simp [Sign]) D R
    · exact region (region_sign h.val b) (by cases b <;> simp [Sign]) D R
    · exact region ((shade_geom (main_geom s a t) u).pull root)
        (show ¬shade _ _ (root 0) by rw [map_zero]; exact shade_zero _ _) D R
  · rintro l ⟨b,t⟩
    exact region ((shade_geom (slot_geom s i l b) t).pull root)
      (show ¬shade _ _ (root 0) by rw [map_zero]; exact shade_zero _ _) D R
  · refine ⟨(R,0,0),?_,?_⟩
    · rw [show f (R,0,0) = 0 by simp [f,clip]]
      funext t
      apply eq_false
      rcases t with _|⟨h,b⟩|⟨l,u⟩
      · simp [raised]
      · cases b <;> simp [raised,mainWord,Sign]
      · exact shade_zero _ _
    · rw [show f (R,0,0) = 0 by simp [f,clip]]
      funext t l
      exact eq_false (shade_zero _ _)
  · intro t
    exact ⟨⟨f t,a,N,rfl,rfl,few⟩,fun l => ⟨f t,a,l.val,rfl,rfl,rfl⟩,⟨f t,a,e,rfl,rfl,ok⟩⟩
  · change covers s S (strip '' range (fun t => raised s S a N (f t)))
    rw [← range_comp]
    have cov (x : Tri) : coverPoint s S (range (fun t => mainWord s S a (f t))) (Slice.plane D x) := by
      obtain ⟨y,hy,m⟩ := j x
      refine ⟨mainWord s S a (f y),⟨y,rfl⟩,?_,?_⟩
      · rw [show f y = Slice.plane D y by simp [f,clip,hy]]
        exact fun h u => Iff.of_eq (congrFun m (some (h,u)))
      · rw [show f y = Slice.plane D y by simp [f,clip,hy]]
        exact Iff.of_eq (congrFun m none)
    constructor
    · intro h hh k hk l hl v
      obtain ⟨t,b⟩ := rich h hh k hk l hl v
      exact ⟨_,cov t,b⟩
    · intro v hv
      obtain ⟨t,b⟩ := st v hv
      exact ⟨_,cov t,b⟩

#print axioms visiting_chart
end ExteriorRead
end
