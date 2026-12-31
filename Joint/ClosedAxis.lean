import ExpTotal

/-! # A sweep for compact convex sets, including isolated points and vertical segments -/
open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}

def inside (S : Strip) (x y : ℝ) := x ∈ Icc S.l S.r ∧ S.f x ≤ y ∧ S.g x ≤ -y

theorem describe_closed {U : Set Pt} (c : IsCompact U) (d : Convex ℝ U) :
    ∃ S : Strip, ∀ p, p ∈ U ↔ inside S (X p) (Y p) := by
  rcases U.eq_empty_or_nonempty with e|ne
  · refine ⟨⟨1,0,fun _ => 0,fun _ => 0,convexOn_const _ (convex_Icc _ _),
      convexOn_const _ (convex_Icc _ _),continuousOn_const,continuousOn_const⟩,?_⟩
    intro p
    simp [e,inside]
  obtain ⟨a,ha,minx⟩ := c.exists_isMinOn ne X.continuous.continuousOn
  obtain ⟨b,hb,maxx⟩ := c.exists_isMaxOn ne X.continuous.continuousOn
  have e : X '' U = Icc (X a) (X b) := by
    apply Subset.antisymm
    · rintro _ ⟨p,i,rfl⟩
      exact ⟨minx i,maxx i⟩
    exact (d.linear_image X.toLinearMap).ordConnected.out ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  obtain ⟨f,fg,fc,u,m⟩ := envelope c d e Y
  obtain ⟨g,gg,gc,v,r⟩ := envelope c d e (-Y)
  refine ⟨⟨X a,X b,f,g,fg,gg,fc,gc⟩,fun y =>
    ⟨fun i => ⟨⟨minx i,maxx i⟩,m _ i,r _ i⟩,?_⟩⟩
  rintro ⟨h,l,t⟩
  obtain ⟨i,hi,xi,yi⟩ := u _ h
  obtain ⟨j,hj,xj,yj⟩ := v _ h
  have x : Y i ≤ Y y := yi.trans_le l
  have y' : Y y ≤ Y j := neg_le_neg_iff.mp (yj.trans_le t)
  have a' := d.inter (convex_singleton (X y) |>.linear_preimage X.toLinearMap)
  have b' := (a'.linear_image Y.toLinearMap).ordConnected.out
    (x := Y i) (y := Y j) ⟨i,⟨hi,xi⟩,rfl⟩ ⟨j,⟨hj,xj⟩,rfl⟩
  obtain ⟨w,⟨hw,wx⟩,wy⟩ := b' (show Y y ∈ Icc (Y i) (Y j) from ⟨x,y'⟩)
  exact (unique_pt (p := w) (q := y) wx wy) ▸ hw

def directed (P : Fin n → Strip) (T : Finset ℝ) (a b : ℝ) :=
  clear T a b ∧ ((b ∉ T ∧ fine P a b a b) ∨ (a ∉ T ∧ fine P a b b a))

theorem local_directed (P : Fin n → Strip) (T : Finset ℝ) : Local (directed P T) := by
  intro x
  have k : ∀ᶠ y in 𝓝 x, ∀ z ∈ T, y = z → x = y := by
    refine T.eventually_all.mpr fun z _ => ?_
    by_cases h : x = z
    · exact Eventually.of_forall fun y r => h.trans r.symm
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({z} : Set ℝ)ᶜ from h)]
      with y n using fun r => (n r).elim
  have t : ∀ᶠ y in 𝓝 x, ∀ i, ((P i).l < x → (P i).l < y) ∧
      (x < (P i).r → y < (P i).r) := by
    refine eventually_all.mpr fun i => Eventually.and ?_ ?_
    · by_cases a : (P i).l < x
      · filter_upwards [lt_mem_nhds a] with _ h _ using h
      exact Eventually.of_forall fun _ v => (a v).elim
    by_cases a : x < (P i).r
    · filter_upwards [gt_mem_nhds a] with _ h _ using h
    exact Eventually.of_forall fun _ v => (a v).elim
  filter_upwards [local_edge P T x,refine_near P x,k,t] with y e p w v
  exact ⟨fun l => ⟨(e.1 l).1,.inl ⟨fun t => l.ne (w _ t rfl),
      ⟨fun i h => ⟨h.1,(v i).2 h.2⟩,p⟩⟩⟩,
    fun l => ⟨(e.2 l).1,.inr ⟨fun t => l.ne' (w _ t rfl),
      ⟨fun i h => ⟨(v i).1 h.1,h.2⟩,p⟩⟩⟩⟩

theorem subdivide (P : Fin n → Strip) (T : Finset ℝ) (ne : T.Nonempty) :
    ∃ s, T ⊆ s ∧ ∀ a b, Gap s a b → directed P T a b := by
  obtain ⟨u,a⟩ := T.finite_toSet.bddBelow
  obtain ⟨v,b⟩ := T.finite_toSet.bddAbove
  obtain ⟨x,h⟩ := ne
  obtain ⟨r,t⟩ := walk (local_directed P T) ((a h).trans (b h))
  refine ⟨r,?_,t.2.2.2⟩
  intro z hz
  by_contra m
  obtain ⟨p,q,g,i,j⟩ := neighbours t.1 t.2.1
    (lt_of_le_of_ne (a hz) (by rintro rfl; exact m t.1))
    (lt_of_le_of_ne (b hz) (by rintro rfl; exact m t.2.1)) m
  exact j.not_ge ((t.2.2.2 p q g).1 z hz i)
end CompactSweep
end


open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace CompactSweep

variable {n : ℕ} {P : Fin n → Strip} {s D T : Finset ℝ}
variable {a b x y : ℝ}

variable {J : Fin n → Prop} {f g u v : Fin n → ℝ}

theorem drop (y : ℝ) (sh : ∀ i, J i → g i ≤ v i)
    (ord : ∀ i j, J i → J j → f i ≤ f j → u i ≤ u j)
    (cross : ∀ i j, J i → J j → f i + g j ≤ 0 → u i + v j ≤ 0)
    (b : ∃ j, J j ∧ y < u j ∧ f j ≤ y) :
    ∃ z, ∀ i, J i → (u i ≤ y ↔ f i ≤ z) ∧ (v i ≤ -y ↔ g i ≤ -z) := by
  obtain ⟨j,k,a,e⟩ := b
  obtain ⟨l,m,r⟩ := Finset.exists_min_image (Finset.univ.filter fun i => J i ∧ y < u i)
    f ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,a⟩⟩
  obtain ⟨_,d,t⟩ := Finset.mem_filter.mp m
  have h := (r j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,a⟩)).trans e
  have all : ∀ᶠ z in 𝓝[<] f l, ∀ i, J i → (u i ≤ y ↔ f i ≤ z) ∧
      (v i ≤ -y ↔ g i ≤ -z) := by
    refine eventually_all.mpr fun i => ?_
    have gt (w : ℝ) : ∀ᶠ z in 𝓝[<] f l, w < f l → w < z := by
      by_cases b : w < f l
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds b)] with z hz using fun _ => hz
      exact Eventually.of_forall fun _ p => (b p).elim
    filter_upwards [gt (f i),gt (-g i),self_mem_nhdsWithin] with z s w (q : z < f l)
    intro p
    refine ⟨⟨fun b => (s (lt_of_not_ge fun n => t.not_ge ((ord _ _ d p n).trans b))).le,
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

theorem close_cut (y : ℝ) (lo : ∀ i, J i → f i ≤ u i) (hi : ∀ i, J i → g i ≤ v i)
    (a : ∀ i j, J i → J j → f i ≤ f j → u i ≤ u j)
    (b : ∀ i j, J i → J j → g i ≤ g j → v i ≤ v j)
    (cross : ∀ i j, J i → J j → f i + g j ≤ 0 → u i + v j ≤ 0) :
    ∃ z, ∀ i, J i → (u i ≤ y ↔ f i ≤ z) ∧ (v i ≤ -y ↔ g i ≤ -z) := by
  by_cases m : ∃ i, J i ∧ y < u i ∧ f i ≤ y
  · exact drop y hi a cross m
  by_cases n : ∃ i, J i ∧ -y < v i ∧ g i ≤ -y
  · obtain ⟨z,t⟩ := drop (-y) lo b (fun i j c d h => by
      rw [add_comm]; exact cross j i d c ((add_comm _ _).trans_le h)) n
    refine ⟨-z,fun i c => ?_⟩
    simpa only [neg_neg,and_comm] using t i c
  exact ⟨y,fun i c => ⟨⟨fun h => (lo i c).trans h,fun h => le_of_not_gt fun w =>
    m ⟨i,c,w,h⟩⟩,⟨fun h => (hi i c).trans h,fun h => le_of_not_gt fun w =>
    n ⟨i,c,w,h⟩⟩⟩⟩
end CompactSweep
end
#print axioms CompactSweep.describe_closed
#print axioms CompactSweep.subdivide
#print axioms CompactSweep.close_cut
