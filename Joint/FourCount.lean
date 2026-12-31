import ExpTotal

/-! # Charging only to labels outside a witness word -/
open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace Four

variable {I : Type} [Fintype I] {F : Family I} {s D : Finset ℝ}

structure Book (I : Type) where
  ok : Set I → Prop
  site : Set I → ℝ
  lim : Set I → ℝ

def Fits (F : Family I) (s : Finset ℝ) (B : Book I) :=
  ∀ A, B.ok A → ∀ i ∈ A, F.atK s i (B.site A) ∧ F.f i (B.site A) ≤ B.lim A

def respects (B : Book I) (u : I → ℝ → ℝ) :=
  ∀ A, B.ok A → ∀ i ∈ A, u i (B.site A) ≤ B.lim A

variable {B : Book I}

omit [Fintype I] in
theorem maximum (fit : Fits F s B) (edges : ∀ i, F.l i ∈ D ∧ F.r i ∈ D) :
    ∃ u, Allowed F s D u ∧ respects B u ∧ ∀ v, Allowed F s D v → respects B v → ∀ i x, x ∈ F.dom i → v i x ≤ u i x := by
  let E := fun i x => {z | ∃ v, Allowed F s D v ∧ respects B v ∧ v i x = z}
  let u := fun i x => sSup (E i x)
  have base : Allowed F s D F.f :=
    ⟨F.cv,F.ct,fun _ _ _ => le_rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ h => h⟩
  have safe : respects B F.f := fun A w i h => (fit _ w i h).2
  have ne (i : I) (x : ℝ) : (E i x).Nonempty := ⟨_,F.f,base,safe,rfl⟩
  have bd (i : I) (x : ℝ) (hx : x ∈ F.dom i) : BddAbove (E i x) := by
    refine ⟨max (F.f i (F.l i)) (F.f i (F.r i)),?_⟩
    rintro _ ⟨v,h,o,rfl⟩
    have lr := hx.1.trans hx.2
    have l : F.l i ∈ F.dom i := left_mem_Icc.mpr lr
    have r : F.r i ∈ F.dom i := right_mem_Icc.mpr lr
    rw [←h.fix i _ (edges i).1 l,←h.fix i _ (edges i).2 r]
    exact (h.cv i).le_on_segment l r (by rw [segment_eq_Icc lr]; exact hx)
  have hi (v) (h : Allowed F s D v) (o : respects B v) (i x) (hx : x ∈ F.dom i) : v i x ≤ u i x :=
    le_csSup (bd i x hx) ⟨v,h,o,rfl⟩
  have cv (i) : ConvexOn ℝ (F.dom i) (u i) := by
    refine ⟨(F.cv i).1,?_⟩
    intro x hx y hy a b ha hb hab
    apply csSup_le (ne i _)
    rintro _ ⟨v,h,o,rfl⟩
    exact ((h.cv i).2 hx hy ha hb hab).trans (add_le_add
      (smul_le_smul_of_nonneg_left (hi _ h o i x hx) ha)
      (smul_le_smul_of_nonneg_left (hi _ h o i y hy) hb))
  have cap : respects B u := by
    intro A l i a
    apply csSup_le (ne i _)
    rintro _ ⟨v,_,o,rfl⟩
    exact o A l i a
  refine ⟨u,⟨cv,?_,hi _ base safe,?_,?_⟩,cap,hi⟩
  · intro i x hx
    refine tendsto_order.mpr ⟨?_,fun _ hb => SweepAxis.from_above (cv i) hx hb⟩
    intro a ha
    obtain ⟨_,⟨v,h,o,rfl⟩,k⟩ := exists_lt_of_lt_csSup (ne i x) ha
    filter_upwards [(tendsto_order.mp (h.ct i x hx)).1 a k,self_mem_nhdsWithin]
      with y hy h' using hy.trans_le (hi _ h o i y h')
  · intro i x dx hx
    refine le_antisymm (csSup_le (ne i x) ?_) (hi _ base safe i x hx)
    rintro _ ⟨v,h,o,rfl⟩
    exact (h.fix i x dx hx).le
  intro i j x a b k
  apply csSup_le (ne i x)
  rintro _ ⟨v,h,o,rfl⟩
  exact (h.ord _ _ _ a b k).trans (hi _ h o _ _ b.2)
end Four
end


open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace Four

variable {I : Type} [Fintype I] {F : Family I} {s D : Finset ℝ}

variable {B : Book I} {u : I → ℝ → ℝ}

def funded (B : Book I) (D : Finset ℝ) (a : Paint I) (x : ℝ) :=
  x ∈ D ∨ ∃ A, x = B.site A ∧ ∃ j, ∀ i ∈ A, i ≠ j → a i = none

def FreeLink (F : Family I) (s D : Finset ℝ) (B : Book I) :=
  ∀ (a : Paint I) x p i, ¬funded B D a x → Origin F s a x i →
    regular F s p → Wins F s (used a) x p i →
    ∃ j y, F.atK s j x ∧ F.f j x = F.f i x ∧ F.atK s j y ∧
      value F p j y < value F p j x

theorem advance (ds : D ⊆ s) (fit : Fits F s B) (h : Allowed F s D u)
    (safe : respects B u)
    (top : ∀ v, Allowed F s D v → respects B v → ∀ i x, x ∈ F.dom i → v i x ≤ u i x) :
    FreeLink (change h) s D B := by
  intro A x p i outside orig reg win
  have nx : x ∉ D := fun k => outside (.inl k)
  by_contra! bad
  let t := u i x
  let tied := fun j => x ∈ F.dom j ∧ u j x = t
  let L := fun y => t + p * (y-x)
  have Lx : L x = t := by simp [L]
  have strict (j y) (a : tied j) (b : F.atK s j y) (n : y ≠ x) : L y < u j y := by
    have d : (change h).atK s j x := ⟨win.2.1.1,a.1⟩
    have e := (bad j y d a.2 b).lt_of_ne (reg _ _ _ _ d b n.symm)
    change u j x - p*x < u j y - p*y at e
    unfold L
    linarith only [e,a.2]
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, ∀ y ∈ s, L y < u j y → L y + δ < u j y := by
    refine eventually_all.mpr fun j => (s.eventually_all).mpr fun y _ => ?_
    by_cases b : L y < u j y
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr b))]
        with z hz
      exact fun _ => by rw [add_comm]; exact lt_sub_iff_add_lt.mp hz
    exact Eventually.of_forall fun _ a => (b a).elim
  have spare : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ W, t < B.lim W → t + δ < B.lim W := by
    refine eventually_all.mpr fun W => ?_
    by_cases b : t < B.lim W
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr b))]
        with z hz
      exact fun _ => by rw [add_comm]; exact lt_sub_iff_add_lt.mp hz
    exact Eventually.of_forall fun _ a => (b a).elim
  obtain ⟨δ,⟨d,margin⟩,k⟩ := ((small.and spare).and (show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin)).exists
  let v := fun j y => if tied j then max (u j y) (L y + δ) else u j y
  have ge (j y) : u j y ≤ v j y := by unfold v; split; exact le_max_left _ _; exact le_rfl
  have eq (j y) (b : F.atK s j y) (n : y ≠ x) : v j y = u j y := by
    unfold v
    split
    · rename_i hj
      exact max_eq_left (d _ _ b.1 (strict _ _ hj b n)).le
    rfl
  have ok : Allowed F s D v := by
    constructor
    · intro j
      by_cases a : tied j
      · simp only [v,if_pos a]
        apply (h.cv j).sup
        refine ⟨(h.cv j).1,?_⟩
        intro y _ z _ b c _ _ e
        simp only [L,smul_eq_mul]
        apply le_of_eq
        linear_combination -(t - p*x + δ) * e
      simpa only [v,if_neg a] using h.cv j
    · intro j
      by_cases a : tied j
      · simp only [v,if_pos a]
        exact (h.ct j).sup (by unfold L; fun_prop)
      simpa only [v,if_neg a] using h.ct j
    · exact fun j y b => (h.ge j y b).trans (ge j y)
    · intro j y b c
      exact (eq j y ⟨ds b,c⟩ (by rintro rfl; contradiction)).trans (h.fix _ _ b c)
    intro j m y b c o
    have le := h.ord _ _ _ b c o
    by_cases n : y = x
    · subst y
      by_cases a : tied j
      · rw [show v j x = max (u j x) (L x + δ) from if_pos a]
        refine max_le (le.trans (ge m x)) ?_
        rcases le.eq_or_lt with e|e
        · have f : tied m := ⟨c.2,e.symm.trans a.2⟩
          exact (le_max_right _ _).trans_eq (if_pos f).symm
        exact (d _ _ c.1 (Lx.trans_lt (a.2.symm.trans_lt e))).le.trans (ge m x)
      exact (show v j x = u j x from if_neg a).trans_le (le.trans (ge m x))
    rw [eq j y b n,eq m y c n]
    exact le
  have cap : respects B v := by
    intro W b j a
    have base := safe W b j a
    by_cases pos : x = B.site W
    · by_cases z : tied j
      · have gap : t < B.lim W := by
          by_contra! e
          apply outside
          refine .inr ⟨W,pos,i,fun m hm n => ?_⟩
          by_contra act
          have mk : F.atK s m x := pos.symm ▸ (fit W b m hm).1
          have g := orig.2.2 m act n mk
          change t < u m x at g
          rw [pos] at g
          exact g.not_ge ((safe W b m hm).trans e)
        rw [←pos]
        exact (show v j x = max (u j x) (L x + δ) from if_pos z).trans_le
          (max_le (by rwa [pos]) (by rw [Lx]; exact (margin W gap).le))
      exact (show v j _ = u j (B.site W) from if_neg z).trans_le base
    exact (eq _ _ (fit W b j a).1 (Ne.symm pos)).trans_le base
  have hit := top _ ok cap i x win.2.1.2
  have a : tied i := ⟨win.2.1.2,rfl⟩
  simp only [v,if_pos a,max_le_iff,Lx,t] at hit
  exact (lt_add_of_pos_right _ k).not_ge hit.2
end Four
end


open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace Four

variable {I : Type} [Fintype I] {F : Family I} {s D : Finset ℝ}

variable {B : Book I}

def strictNodes (F : Family I) (s : Finset ℝ) :=
  (nodes F s).filter fun p => ∃ i, Origin F s p.1 p.2 i

theorem lift_node (h : FreeLink F s D B) {a : Paint I} {x : ℝ}
    (k : ¬funded B D a x) (t : (a,x) ∈ strictNodes F s) :
    ∃ b y, (b,y) ∈ strictNodes F s ∧ Link F s a x b y := by
  obtain ⟨m',j',h'⟩ := Finset.mem_filter.mp t
  obtain ⟨p,i,u,r,w,m⟩ := mem_nodes.mp m'
  have ji : i = j' := by
    by_contra v
    have a' := h'.2.2 i r v w
    exact a'.not_ge (sub_le_sub_iff_right _ |>.mp (m j' h'.1 x h'.2.1))
  subst j'
  obtain ⟨j,z,e,d,g,o⟩ := h _ _ _ _ k h' u ⟨r,w,m⟩
  have v : value F p j x = value F p i x := by simp [value,d]
  have non : a j = none := by
    by_contra l
    exact o.not_ge (v.trans_le (m j l z g))
  obtain ⟨y,t,b⟩ := Finset.exists_min_image (s.filter (· ∈ F.dom j)) (value F p j)
    ⟨z,Finset.mem_filter.mpr g⟩
  have yt : F.atK s j y := Finset.mem_filter.mp t
  have l := (b z (Finset.mem_filter.mpr g)).trans_lt o
  let c := Function.update a j (some (decide (x < y)))
  have jc : j ∈ used c := by simp [used,c]
  have old {i' : I} (i'c : i' ∈ used c) (n : i' ≠ j) : i' ∈ used a := by
    simpa only [used,mem_ofPred,c,Function.update_of_ne n] using i'c
  have q : ∀ j' ∈ used a, ∀ z', F.atK s j' z' → value F p j x ≤ value F p j' z' :=
    fun i' a' y' g' => v.trans_le (m i' a' y' g')
  have origin : Origin F s c y j := by
    refine ⟨jc,yt,?_⟩
    intro i' hi n hz
    exact (sub_lt_sub_iff_right _).mp (l.trans_le (q _ (old hi n) _ hz))
  refine ⟨c,y,Finset.mem_filter.mpr ⟨mem_nodes.mpr ⟨p,j,u,jc,yt,?_⟩,j,origin⟩,
    j,p,origin,non,rfl,⟨i,r,w,d.symm⟩,e,l,q⟩
  intro i' hi z' hz
  by_cases n : i' = j
  · subst i'
    exact b _ (Finset.mem_filter.mpr hz)
  exact l.le.trans (q _ (old hi n) _ hz)

abbrev Entry (I : Type) := (I → Option (Option Bool)) × I × Option Bool

def decode (B : Book I) (c : Entry I) : Paint I × ℝ :=
  (fun i => if i = c.2.1 then c.2.2 else (c.1 i).getD none,
    B.site {i | c.1 i = none})

theorem funds :
    ((strictNodes F s).filter fun p => funded B D p.1 p.2).card ≤
      3 ^ Fintype.card I * D.card + 4 ^ Fintype.card I * (Fintype.card I * 3) := by
  let U := (Finset.univ : Finset (Paint I)) ×ˢ D
  let V := Finset.univ.image (decode B)
  have sub : ((strictNodes F s).filter fun p => funded B D p.1 p.2) ⊆ U ∪ V := by
    rintro ⟨a,x⟩ q
    rcases (Finset.mem_filter.mp q).2 with d|⟨A,e,j,k⟩
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,d⟩)
    let c := fun i => if i ∈ A then none else some (a i)
    refine Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(c,j,a j),Finset.mem_univ _,Prod.ext ?_ ?_⟩)
    · funext i
      by_cases l : i = j
      · simp [decode,l]
      by_cases r : i ∈ A
      · simp [decode,c,r,l]
        exact (k i r l).symm
      simp [decode,c,r,l]
    have v : {i | c i = none} = A := by ext i; simp [c]
    exact (congrArg B.site v).trans e.symm
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ?_ (Finset.card_image_le.trans ?_)))
  · simp [U,Paint]
  simp [Entry]
end Four
end


open Set Filter Topology SweepAxis ExpSweep
open scoped Classical
noncomputable section
namespace Four

variable {I : Type} [Fintype I] {F : Family I} {s D : Finset ℝ}

theorem aggregate {B : Book I} (h : FreeLink F s D B) :
    2 * (∑ i, (own F s i).card) ≤
      3 ^ Fintype.card I * D.card + 4 ^ Fintype.card I * (Fintype.card I * 3) := by
  let M := strictNodes F s
  let protectedAt := fun p : Paint I × ℝ => funded B D p.1 p.2
  let solo := fun p : Paint I × ℝ => ∃ i, used p.1 = {i}
  have ex (p : Paint I × ℝ) : ∃ q : Paint I × ℝ,
      p ∈ M → ¬protectedAt p → q ∈ M ∧ Link F s p.1 p.2 q.1 q.2 := by
    by_cases b : p ∈ M ∧ ¬protectedAt p
    · obtain ⟨a,x,e,l⟩ := lift_node h b.2 b.1
      exact ⟨(a,x),fun _ _ => ⟨e,l⟩⟩
    exact ⟨p,fun j k => (b ⟨j,k⟩).elim⟩
  choose f hf using ex
  have e : (M.filter (fun p => ¬protectedAt p)).card ≤
      (M.filter (fun p => ¬solo p)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p b
      obtain ⟨t,u⟩ := Finset.mem_filter.mp b
      obtain ⟨a,l⟩ := hf p t u
      exact Finset.mem_filter.mpr ⟨a,fun ⟨i,v⟩ => link_multiple l i v⟩
    intro p b q c v
    obtain ⟨t,u⟩ := Finset.mem_filter.mp b
    obtain ⟨w,z⟩ := Finset.mem_filter.mp c
    have l := (hf p t u).2
    rw [v] at l
    exact Prod.ext (link_unique l (hf q w z).2).1 (link_unique l (hf q w z).2).2
  have a := Finset.card_filter_add_card_filter_not (s := M) protectedAt
  have b := Finset.card_filter_add_card_filter_not (s := M) solo
  let U := (Finset.univ : Finset I).sigma (fun i => own F s i)
  let K := U ×ˢ (Finset.univ : Finset Bool)
  have z : K.card = 2 * (∑ i, (own F s i).card) := by
    simp [K,U,Finset.card_sigma,mul_comm]
  rw [←z]
  calc
    _ ≤ (M.filter solo).card := by
      apply Finset.card_le_card_of_injOn (fun p => (mark p.1.1 p.2,p.1.2))
      · rintro ⟨⟨i,x⟩,v⟩ t
        have o : x ∈ own F s i := (Finset.mem_sigma.mp (Finset.mem_product.mp t).1).2
        have O : Origin F s (mark i v) x i := by
          obtain ⟨_,j,_,r,z,_⟩ := lift_slope o
          have eq : j = i := r
          subst j
          unfold Origin
          rw [mark_used]
          exact ⟨rfl,z,fun _ k n => (n k).elim⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨mem_nodes.mpr (by rw [mark_used]; exact lift_slope o),i,O⟩,i,mark_used i v⟩
      rintro ⟨⟨i,x⟩,v⟩ _ ⟨⟨j,y⟩,w⟩ _ e'
      obtain ⟨d,rfl⟩ := Prod.mk.inj e'
      obtain ⟨rfl,rfl⟩ := mark_inj d
      rfl
    _ ≤ (M.filter protectedAt).card := by omega
    _ ≤ _ := funds
end Four
end
#print axioms Four.maximum
#print axioms Four.advance
#print axioms Four.aggregate
