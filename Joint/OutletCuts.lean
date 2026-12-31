import OutletMeet

/-! # Recognizing a planar slice from its two boundary orders -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}
variable {G : Family I} {q : Bool} {C : Set I → Prop} {B : Set I}
variable {J : I → Prop} [DecidablePred J] {f g u₀ v₀ : I → ℝ}
theorem relate_drop_cut (y : ℝ) (sh : ∀ i, J i → g i ≤ v₀ i)
    (ord : ∀ i j, J i → J j → u₀ i < y → y ≤ u₀ j → f i < f j)
    (cross : ∀ i j, J i → J j → f i + g j < 0 → u₀ i + v₀ j < 0)
    (b : ∃ j, J j ∧ y ≤ u₀ j ∧ f j < y) :
    ∃ z, ∀ i, J i → (u₀ i < y ↔ f i < z) ∧ (v₀ i < -y ↔ g i < -z) := by
  obtain ⟨j,k,a,e⟩ := b
  obtain ⟨l,m,r⟩ := Finset.exists_min_image (Finset.univ.filter fun i => J i ∧ y ≤ u₀ i)
    f ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,a⟩⟩
  obtain ⟨_,d,t⟩ := Finset.mem_filter.mp m
  have h := (r j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,a⟩)).trans_lt e
  refine ⟨f l,fun i p => ⟨⟨fun w => ord _ _ p d w t,fun z => lt_of_not_ge fun n =>
    z.not_ge (r i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,n⟩))⟩,?_,?_⟩⟩
  · exact fun w => ((sh i p).trans_lt w).trans (neg_lt_neg h)
  intro w
  have o := cross _ _ d p (by linarith only [w])
  linarith only [o,t]

theorem relate_cut (y : ℝ) (lo : ∀ i, J i → f i ≤ u₀ i) (hi : ∀ i, J i → g i ≤ v₀ i)
    (a : ∀ i j, J i → J j → u₀ i < y → y ≤ u₀ j → f i < f j)
    (b : ∀ i j, J i → J j → v₀ i < -y → -y ≤ v₀ j → g i < g j)
    (cross : ∀ i j, J i → J j → f i + g j < 0 → u₀ i + v₀ j < 0) :
    ∃ z, ∀ i, J i → (u₀ i < y ↔ f i < z) ∧ (v₀ i < -y ↔ g i < -z) := by
  by_cases m : ∃ i, J i ∧ y ≤ u₀ i ∧ f i < y
  · exact relate_drop_cut y hi a cross m
  by_cases n : ∃ i, J i ∧ -y ≤ v₀ i ∧ g i < -y
  · obtain ⟨z,t⟩ := relate_drop_cut (-y) lo (by simpa using b) (fun i j c d h => by
      rw [add_comm]; exact cross j i d c ((add_comm _ _).trans_lt h)) n
    refine ⟨-z,fun i c => ?_⟩
    simpa only [neg_neg,and_comm] using t i c
  exact ⟨y,fun i c => ⟨⟨fun h => (lo i c).trans_lt h,fun h => lt_of_not_ge fun w =>
    m ⟨i,c,w,h⟩⟩,⟨fun h => (hi i c).trans_lt h,fun h => lt_of_not_ge fun w =>
    n ⟨i,c,w,h⟩⟩⟩⟩

theorem relate_drop (y : ℝ) (sh : ∀ i, J i → g i ≤ v₀ i)
    (ord : ∀ i j, J i → J j → u₀ i ≤ y → y < u₀ j → f i < f j)
    (cross : ∀ i j, J i → J j → f i + g j ≤ 0 → u₀ i + v₀ j ≤ 0)
    (b : ∃ j, J j ∧ y < u₀ j ∧ f j ≤ y) :
    ∃ z, ∀ i, J i → (u₀ i ≤ y ↔ f i ≤ z) ∧ (v₀ i ≤ -y ↔ g i ≤ -z) := by
  obtain ⟨j,k,a,e⟩ := b
  obtain ⟨l,m,r⟩ := Finset.exists_min_image (Finset.univ.filter fun i => J i ∧ y < u₀ i)
    f ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,a⟩⟩
  obtain ⟨_,d,t⟩ := Finset.mem_filter.mp m
  have h := (r j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,a⟩)).trans e
  have all : ∀ᶠ z in 𝓝[<] f l, ∀ i, J i → (u₀ i ≤ y ↔ f i ≤ z) ∧
      (v₀ i ≤ -y ↔ g i ≤ -z) := by
    refine eventually_all.mpr fun i => ?_
    have gt (w : ℝ) : ∀ᶠ z in 𝓝[<] f l, w < f l → w < z := by
      by_cases b : w < f l
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds b)] with z hz using fun _ => hz
      exact Eventually.of_forall fun _ p => (b p).elim
    filter_upwards [gt (f i),gt (-g i),self_mem_nhdsWithin] with z s w (q : z < f l)
    intro p
    refine ⟨⟨fun b => (s (ord _ _ p d b t)).le,
      fun b => le_of_not_gt fun n => q.not_ge
        ((r i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,n⟩)).trans b)⟩,
      fun b => (sh i p).trans (b.trans (neg_le_neg (q.le.trans h))),?_⟩
    intro b
    by_contra! n
    have a : -g i < f l := by
      by_contra! m
      have o := cross _ _ d p (by linarith only [m])
      linarith only [t,o,n]
    linarith only [w a,b]
  exact all.exists

theorem relate_close_cut (y : ℝ) (lo : ∀ i, J i → f i ≤ u₀ i) (hi : ∀ i, J i → g i ≤ v₀ i)
    (a : ∀ i j, J i → J j → u₀ i ≤ y → y < u₀ j → f i < f j)
    (b : ∀ i j, J i → J j → v₀ i ≤ -y → -y < v₀ j → g i < g j)
    (cross : ∀ i j, J i → J j → f i + g j ≤ 0 → u₀ i + v₀ j ≤ 0) :
    ∃ z, ∀ i, J i → (u₀ i ≤ y ↔ f i ≤ z) ∧ (v₀ i ≤ -y ↔ g i ≤ -z) := by
  by_cases m : ∃ i, J i ∧ y < u₀ i ∧ f i ≤ y
  · exact relate_drop y hi a cross m
  by_cases n : ∃ i, J i ∧ -y < v₀ i ∧ g i ≤ -y
  · obtain ⟨z,t⟩ := relate_drop (-y) lo (by simpa using b) (fun i j c d h => by
      rw [add_comm]; exact cross j i d c ((add_comm _ _).trans_le h)) n
    refine ⟨-z,fun i c => ?_⟩
    simpa only [neg_neg,and_comm] using t i c
  exact ⟨y,fun i c => ⟨⟨fun h => (lo i c).trans h,fun h => le_of_not_gt fun w =>
    m ⟨i,c,w,h⟩⟩,⟨fun h => (hi i c).trans h,fun h => le_of_not_gt fun w =>
    n ⟨i,c,w,h⟩⟩⟩⟩


omit [Fintype I] in
theorem simple (same : Same F G) (e : crossing F G u v x)
    (c : licensed q F G C x (passes q F u x y))
    (bad : ¬ C (passes q F u x y ∩ passes q G v x (-y))) :
    cut F F.f x (passes q F u x y) := by
  intro i hi j hj ix jx
  by_contra! n
  have eq : row q F G x i = row q F G x j := by
    apply Subset.antisymm _ (splits_row e (passes_cut _ _ _ _ _) i j ix jx hi hj)
    intro k r
    exact ⟨r.1,Width.monotone (add_le_add n (le_refl _)) r.2⟩
  apply bad
  rw [read_row same e jx hi hj eq]
  exact c i j ix jx hi hj eq

theorem combine (same : Same F G) (a : reads q F G C x)
    (lo : less F F.f u) (hi : less G G.f v) (e : crossing F G u v x)
    (c : licensed q F G C x (passes q F u x y))
    (d : licensed q G F C x (passes q G v x (-y))) :
    C (passes q F u x y ∩ passes q G v x (-y)) := by
  by_contra bad
  have r := simple same e c bad
  have t := simple (F := G) (G := F) (fun i => (same i).symm)
    (reverse_cross same e) d (by rw [neg_neg,inter_comm]; exact bad)
  apply bad
  let J := fun i => x ∈ F.dom i
  have lamp (i) (k : J i) : x ∈ G.dom i := (same _ ▸ k)
  have L (i) (k : J i) : F.f i x ≤ u i x := lo i x k
  have H (i) (k : J i) : G.f i x ≤ v i x := hi i x (lamp i k)
  have pair : ∃ z, ∀ i, J i → (signTest q (u i x - y) ↔ signTest q (F.f i x - z)) ∧
      (signTest q (v i x - -y) ↔ signTest q (G.f i x - -z)) := by
    cases q
    · simp only [signTest,Bool.false_eq_true,↓reduceIte,sub_nonpos]
      apply relate_close_cut y L H
      · exact fun i j b l g m => r _ ⟨b,sub_nonpos.mpr g⟩ _
          (fun q => m.not_ge (sub_nonpos.mp q.2)) b l
      · exact fun i j b l g m => t _ ⟨lamp i b,sub_nonpos.mpr g⟩ _
          (fun q => m.not_ge (sub_nonpos.mp q.2)) (lamp i b) (lamp j l)
      exact fun i j b l => (e i j b l false).mp
    simp only [signTest,↓reduceIte,sub_neg]
    apply relate_cut y L H
    · exact fun i j b l g m => r _ ⟨b,sub_neg.mpr g⟩ _
        (fun q => m.not_gt (sub_neg.mp q.2)) b l
    · exact fun i j b l g m => t _ ⟨lamp i b,sub_neg.mpr g⟩ _
        (fun q => m.not_gt (sub_neg.mp q.2)) (lamp i b) (lamp j l)
    exact fun i j b l => (e i j b l true).mp
  obtain ⟨z,w⟩ := pair
  convert a z using 1
  ext i
  exact ⟨fun s => ⟨⟨s.1.1,(w i s.1.1).1.mp s.1.2⟩,s.2.1,(w i s.1.1).2.mp s.2.2⟩,
    fun s => ⟨⟨s.1.1,(w i s.1.1).1.mpr s.1.2⟩,s.2.1,(w i s.1.1).2.mpr s.2.2⟩⟩

end Outlet
end

#print axioms Outlet.relate_cut
#print axioms Outlet.relate_close_cut
#print axioms Outlet.simple
#print axioms Outlet.combine
