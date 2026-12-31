import FourBound

/-! # Limiting the labels charged in a vertical slab -/
open Set Filter Topology SweepAxis ExpSweep Four
open scoped Classical
noncomputable section
namespace Width

variable {I : Type} [Fintype I] {F : Family I} {s D : Finset ℝ} {B : Book I}
variable {a b x y : ℝ}

def haltAt (F : Family I) (s D : Finset ℝ) (B : Book I) (a : Paint I) (x : ℝ) :=
  x ∈ D ∨ ∃ A, B.ok A ∧ x = B.site A ∧ ∃ j, Origin F s a x j ∧ F.f j x = B.lim A ∧
    ∀ i ∈ A, i ≠ j → a i = none

variable {u : I → ℝ → ℝ}

def Step (F : Family I) (s D : Finset ℝ) (B : Book I) :=
  ∀ (a : Paint I) x p i, ¬haltAt F s D B a x → Origin F s a x i →
    regular F s p → Wins F s (used a) x p i →
    ∃ j y, F.atK s j x ∧ F.f j x = F.f i x ∧ F.atK s j y ∧
      value F p j y < value F p j x

theorem sharp_step (ds : D ⊆ s) (fit : Fits F s B) (h : Allowed F s D u)
    (safe : respects B u)
    (top : ∀ v, Allowed F s D v → respects B v → ∀ i x, x ∈ F.dom i → v i x ≤ u i x) :
    Step (change h) s D B := by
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
          have capEq : t = B.lim W := le_antisymm
            (z.2.symm.trans_le (by rw [pos]; exact safe W b j a)) e
          refine .inr ⟨W,b,pos,i,orig,capEq,fun m hm n => ?_⟩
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
end Width
end


open Set Filter Topology SweepAxis ExpSweep Four
open scoped Classical
noncomputable section
namespace Width

variable {I : Type} [Fintype I] {F : Family I} {s D : Finset ℝ} {B : Book I}
variable {a b x y : ℝ}

def member (F : Family I) (s : Finset ℝ) (A : Set I) (a b : ℝ) :=
  (strictNodes F s).filter fun p => p.2 ∈ Ioo a b ∧ used p.1 ⊆ A

def Ends (F : Family I) (s : Finset ℝ) (A : Set I) (a b : ℝ) :=
  {q : Paint I × ℝ | q ∈ member F s A a b ∨
    ((q.2 = a ∨ q.2 = b) ∧ used q.1 ⊆ A)}

structure Group (F : Family I) (s : Finset ℝ) (a b : ℝ) (A : Set I) : Prop where
  left : ∀ i ∈ A, F.atK s i a
  right : ∀ i ∈ A, F.atK s i b
  tied : ∀ x ∈ s, x ∈ Ioo a b → ∀ i ∈ A, ∀ j, x ∈ F.dom j → F.f j x = F.f i x → j ∈ A

omit [Fintype I] in
theorem closer {j : I} {p : ℝ} {l : ℝ} (u : F.atK s j x) (v : F.atK s j y)
    (o : value F p j y < value F p j x) (t : l ∈ Ioo x y ∨ l ∈ Ioo y x) :
    value F p j l < value F p j x :=
  lt_of_not_ge fun h => no_between u.2 v.2 o h t

theorem descend {A : Set I} (H : Group F s a b A) (h : Step F s D B)
    {c : Paint I} (k : ¬haltAt F s D B c x) (t : (c,x) ∈ member F s A a b) :
    ∃ q : Paint I × ℝ, q ∈ Ends F s A a b ∧ Link F s c x q.1 q.2 := by
  obtain ⟨t,xb,ca⟩ := Finset.mem_filter.mp t
  change x ∈ Ioo a b at xb
  change used c ⊆ A at ca
  obtain ⟨m',j',h'⟩ := Finset.mem_filter.mp t
  obtain ⟨p,i,u,r,w,m⟩ := mem_nodes.mp m'
  have ji : i = j' := by
    by_contra v
    have a' := h'.2.2 i r v w
    exact a'.not_ge (sub_le_sub_iff_right _ |>.mp (m j' h'.1 x h'.2.1))
  subst j'
  obtain ⟨j,z,e,d,g,o⟩ := h _ _ _ _ k h' u ⟨r,w,m⟩
  have v : value F p j x = value F p i x := by simp [value,d]
  have non : c j = none := by
    by_contra l
    exact o.not_ge (v.trans_le (m j l z g))
  have jA := H.tied x w.1 xb i (ca r) j e.2 d
  have make (y : ℝ) (yt : F.atK s j y) (l : value F p j y < value F p j x)
      (either : y = a ∨ y = b ∨ (y ∈ Ioo a b ∧
        ∀ z, F.atK s j z → value F p j y ≤ value F p j z)) :
      ∃ q : Paint I × ℝ, q ∈ Ends F s A a b ∧ Link F s c x q.1 q.2 := by
    let C := Function.update c j (some (decide (x < y)))
    have jc : j ∈ used C := by simp [used,C]
    have old {i' : I} (i'c : i' ∈ used C) (n : i' ≠ j) : i' ∈ used c := by
      simpa only [used,mem_ofPred,C,Function.update_of_ne n] using i'c
    have sub : used C ⊆ A := by
      intro z zc
      by_cases n : z = j
      · exact n.symm ▸ jA
      exact ca (old zc n)
    have q : ∀ j' ∈ used c, ∀ z', F.atK s j' z' → value F p j x ≤ value F p j' z' :=
      fun i' a' y' g' => v.trans_le (m i' a' y' g')
    have origin : Origin F s C y j := by
      refine ⟨jc,yt,?_⟩
      intro i' hi n hz
      exact (sub_lt_sub_iff_right _).mp (l.trans_le (q _ (old hi n) _ hz))
    refine ⟨(C,y),?_,j,p,origin,non,rfl,⟨i,r,w,d.symm⟩,e,l,q⟩
    rcases either with d|d|⟨inside,minimal⟩
    · exact .inr ⟨.inl d,sub⟩
    · exact .inr ⟨.inr d,sub⟩
    refine .inl (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_nodes.mpr ⟨p,j,u,jc,yt,?_⟩,j,origin⟩,inside,sub⟩)
    intro i' hi z' hz
    by_cases n : i' = j
    · subst i'
      exact minimal _ hz
    exact l.le.trans (q _ (old hi n) _ hz)
  obtain ⟨y,t,M⟩ := Finset.exists_min_image (s.filter (· ∈ F.dom j)) (value F p j)
    ⟨z,Finset.mem_filter.mpr g⟩
  have yt : F.atK s j y := Finset.mem_filter.mp t
  have l := (M z (Finset.mem_filter.mpr g)).trans_lt o
  rcases lt_trichotomy y a with h|h|h
  · exact make a (H.left _ jA) (closer e yt l (.inr ⟨h,xb.1⟩)) (.inl rfl)
  · exact make y yt l (.inl h)
  rcases lt_trichotomy y b with k|k|k
  · exact make y yt l (.inr (.inr ⟨⟨h,k⟩,fun _ hz => M _ (Finset.mem_filter.mpr hz)⟩))
  · exact make y yt l (.inr (.inl k))
  exact make b (H.right _ jA) (closer e yt l (.inl ⟨xb.2,k⟩)) (.inr (.inl rfl))
end Width
end


open Set Filter Topology SweepAxis ExpSweep Four
open scoped Classical
noncomputable section
namespace Width

variable {I : Type} [Fintype I] {F : Family I} {s D : Finset ℝ} {B : Book I}
variable {a b x y : ℝ}

def recover (C : Set I) (B : Book I) (z : (C → Option (Option Bool)) × C × Option Bool) :
    Paint I × ℝ :=
  (fun i => if i = z.2.1.val then z.2.2 else if e : i ∈ C then (z.1 ⟨i,e⟩).getD none else none,
    B.site {i | ∃ e : i ∈ C, z.1 ⟨i,e⟩ = none})

def unpack (C : Set I) (z : C → Option Bool) : Paint I :=
  fun i => if e : i ∈ C then z ⟨i,e⟩ else none

variable {A C : Set I}

def block (B : Book I) (C : Set I) :=
  Finset.univ.image (recover C B)

def rim (C : Set I) (a b : ℝ) :=
  (Finset.univ.image (unpack C)) ×ˢ ({a,b} : Finset ℝ)

theorem pack_rim {c : Paint I} (m : used c ⊆ C) (d : x = a ∨ x = b) :
    (c,x) ∈ rim C a b := by
  refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr
    ⟨fun i => c i.val,Finset.mem_univ _,?_⟩,by simpa using d⟩
  funext i
  unfold unpack
  split
  · rfl
  rename_i h
  exact Eq.symm (by by_contra t; exact h (m t))

theorem pack_block {c : Paint I} (m : used c ⊆ C) {W : Set I} (p : W ⊆ C)
    (e : x = B.site W) (j : I) (jc : j ∈ C) (k : ∀ i ∈ W, i ≠ j → c i = none) :
    (c,x) ∈ block B C := by
  let u := fun i : C => if i.val ∈ W then none else some (c i.val)
  refine Finset.mem_image.mpr ⟨(u,⟨j,jc⟩,c j),Finset.mem_univ _,Prod.ext ?_ ?_⟩
  · funext i
    by_cases h : i = j
    · simp [recover,h]
    by_cases d : i ∈ C
    · by_cases t : i ∈ W
      · simp [recover,h,d,u,t,k i t h]
      simp [recover,h,d,u,t]
    have o : c i = none := by by_contra t; exact d (m t)
    simp [recover,h,d,o]
  have v : {i | ∃ e : i ∈ C, u ⟨i,e⟩ = none} = W := by
    ext i
    by_cases h : i ∈ W
    · simp [u,h,p h]
    simp [u,h]
  exact (congrArg B.site v).trans e.symm
end Width
end


open Set Filter Topology SweepAxis ExpSweep Four
open scoped Classical
noncomputable section
namespace Width

variable {I : Type} [Fintype I] {F : Family I} {s D : Finset ℝ} {B : Book I}
variable {a b x y : ℝ}

def piece (F : Family I) (s : Finset ℝ) (i : I) (a b : ℝ) :=
  (own F s i).filter (· ∈ Ioo a b)

def unitCost (d : ℕ) := 4^d * (d*3) + 3^d * 2

theorem slab {A C : Set I} (H : Group F s a b A) (h : Step F s D B) (i : I)
    (ia : i ∈ A) (sub : A ⊆ C) (gap : Gap D a b)
    (small : ∀ j ∈ A, ∀ x ∈ s, x ∈ Ioo a b → ∀ W, B.ok W → x = B.site W →
      F.f j x = B.lim W → W ⊆ C)
    {d : ℕ} (card : Fintype.card C ≤ d) :
    (piece F s i a b).card ≤ unitCost d := by
  let M := member F s A a b
  let protectedAt := fun p : Paint I × ℝ => haltAt F s D B p.1 p.2
  let solo := fun p : Paint I × ℝ => ∃ i, used p.1 = {i}
  have ex (p : Paint I × ℝ) : ∃ q : Paint I × ℝ,
      p ∈ M → ¬protectedAt p → q ∈ Ends F s A a b ∧ Link F s p.1 p.2 q.1 q.2 := by
    by_cases t : p ∈ M ∧ ¬protectedAt p
    · obtain ⟨q,e,l⟩ := descend H h t.2 t.1
      exact ⟨q,fun _ _ => ⟨e,l⟩⟩
    exact ⟨p,fun j k => (t ⟨j,k⟩).elim⟩
  choose f hf using ex
  have e : (M.filter (fun p => ¬protectedAt p)).card ≤
      ((M.filter (fun p => ¬solo p)) ∪ rim C a b).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p t
      obtain ⟨q,u⟩ := Finset.mem_filter.mp t
      obtain ⟨v,l⟩ := hf p q u
      rcases v with z|⟨w,n⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨z,fun ⟨i,v⟩ => link_multiple l i v⟩)
      exact Finset.mem_union_right _ (pack_rim (n.trans sub) w)
    intro p b q c v
    obtain ⟨t,u⟩ := Finset.mem_filter.mp b
    obtain ⟨w,z⟩ := Finset.mem_filter.mp c
    have l := (hf p t u).2
    rw [v] at l
    exact Prod.ext (link_unique l (hf q w z).2).1 (link_unique l (hf q w z).2).2
  have sum1 := Finset.card_filter_add_card_filter_not (s := M) protectedAt
  have sum2 := Finset.card_filter_add_card_filter_not (s := M) solo
  have cost : (M.filter protectedAt).card ≤ 4^d * (d*3) := by
    have t : M.filter protectedAt ⊆ block B C := by
      rintro ⟨c,x⟩ p
      obtain ⟨q,k⟩ := Finset.mem_filter.mp p
      obtain ⟨_,(l : x ∈ Ioo a b),u⟩ := Finset.mem_filter.mp q
      rcases k with z|⟨W,w,o,j,r,n,g⟩
      · exact (l.2.not_ge (gap.2.2.2 _ z l.1)).elim
      exact pack_block (u.trans sub) (small _ (u r.1) _ r.2.1.1 l _ w o n) o j (sub (u r.1)) g
    apply le_trans (Finset.card_le_card t)
    apply le_trans Finset.card_image_le
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_bool]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) card) (Nat.mul_le_mul_right 3 card)
  have ends : (rim C a b).card ≤ 3^d*2 := by
    rw [rim,Finset.card_product]
    apply Nat.mul_le_mul
    · apply le_trans Finset.card_image_le
      simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_option,Fintype.card_bool]
      exact Nat.pow_le_pow_right (by decide) card
    exact (Finset.card_insert_le _ _).trans (by simp)
  have soloBound : (M.filter solo).card ≤ unitCost d := by
    have top := e.trans (Finset.card_union_le _ _)
    unfold unitCost
    omega
  apply le_trans _ soloBound
  apply Finset.card_le_card_of_injOn (fun x => (mark i false,x))
  · intro x t
    obtain ⟨o,l⟩ := Finset.mem_filter.mp t
    have r : Origin F s (mark i false) x i := by
      obtain ⟨_,j,_,r,z,_⟩ := lift_slope o
      have eq : j = i := r
      subst j
      unfold Origin
      rw [mark_used]
      exact ⟨rfl,z,fun _ k n => (n k).elim⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_nodes.mpr (by rw [mark_used]; exact lift_slope o),i,r⟩,l,
      by rw [mark_used]; exact singleton_subset_iff.mpr ia⟩,i,mark_used i false⟩
  exact fun _ _ _ _ t => (Prod.mk.inj t).2
end Width
end

open Set Filter Topology SweepAxis ExpSweep Four
open scoped Classical
noncomputable section
namespace Width

variable {I : Type} [Fintype I] {F : Family I} {s D : Finset ℝ} {B : Book I}
variable {a b x y : ℝ}

variable {G : Family I} {q : Bool} {u v : I → ℝ → ℝ} {d : ℕ}

def row (q : Bool) (F G : Family I) (x : ℝ) (i : I) :=
  {j | x ∈ F.dom j ∧ signTest q (F.f i x + G.f j x)}

def pool (q : Bool) (F G : Family I) (x : ℝ) (i : I) :=
  {j | j ∈ row q F G x i ∧ row q F G x i ⊆ row q F G x j}

def band (q : Bool) (F G : Family I) (x : ℝ) (i : I) :=
  {j | x ∈ F.dom j ∧ row q F G x i = row q F G x j}

def Covers (q : Bool) (F G : Family I) (x : ℝ) (A : Set I) :=
  ∃ y, ∀ i ∈ A, signTest q (F.f i x - y) ∧ signTest q (G.f i x + y)

omit [Fintype I] in
theorem monotone {x y : ℝ} (h : x ≤ y) (t : signTest q y) : signTest q x := by
  cases q
  · exact h.trans t
  exact h.trans_lt t

theorem pool_cut (q : Bool) (F G : Family I) (x : ℝ) (i : I) :
    Covers q F G x (pool q F G x i) := by
  let A := pool q F G x i
  by_cases a : A.Nonempty
  · obtain ⟨j,w⟩ := a
    obtain ⟨k,b,t⟩ := Finset.exists_max_image (Finset.univ.filter (· ∈ A))
      (fun r => F.f r x) ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩⟩
    have m := (Finset.mem_filter.mp b).2
    have lo (j) (u : j ∈ A) : F.f j x ≤ F.f k x :=
      t j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩)
    have hi (j) (u : j ∈ A) : signTest q (G.f j x + F.f k x) := by
      rw [add_comm]
      exact (m.2 u.1).2
    cases q
    · exact ⟨F.f k x,fun j v => ⟨sub_nonpos.mpr (lo j v),hi j v⟩⟩
    have good : ∀ᶠ y in 𝓝[>] (F.f k x), ∀ j, j ∈ A → G.f j x + y < 0 := by
      refine eventually_all.mpr fun j => ?_
      by_cases w : j ∈ A
      · have b : F.f k x < -G.f j x := by
          have l : G.f j x + F.f k x < 0 := hi j w
          linarith
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds b)] with y h
        change y < -G.f j x at h
        exact fun _ => by linarith
      exact Eventually.of_forall fun _ u => (w u).elim
    obtain ⟨y,l,r⟩ := (good.and (show ∀ᶠ y in 𝓝[>] F.f k x, F.f k x < y from
      self_mem_nhdsWithin)).exists
    exact ⟨y,fun j v => ⟨sub_neg.mpr ((lo j v).trans_lt r),l j v⟩⟩
  exact ⟨0,fun j w => (a ⟨j,w⟩).elim⟩

def Same (F G : Family I) := ∀ i, F.dom i = G.dom i

def preserve (q : Bool) (F G : Family I) (s : Finset ℝ) (u v : I → ℝ → ℝ) :=
  ∀ i j x, F.atK s i x → F.atK s j x →
    (signTest q (F.f i x + G.f j x) ↔ signTest q (u i x + v j x))

omit [Fintype I] in
theorem antitone (p : preserve q F G s u v) {i j} (hi : F.atK s i x) (hj : F.atK s j x)
    (k : u i x ≤ u j x) : row q F G x j ⊆ row q F G x i := by
  rintro l ⟨b,t⟩
  have r : F.atK s l x := ⟨hi.1,b⟩
  exact ⟨b,(p _ _ _ hi r).mpr (monotone (add_le_add_left k _) ((p _ _ _ hj r).mp t))⟩
end Width
end

#print axioms Width.sharp_step
#print axioms Width.descend
#print axioms Width.slab
#print axioms Width.pool_cut
#print axioms Width.antitone
