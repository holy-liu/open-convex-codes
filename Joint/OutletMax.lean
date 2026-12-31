import OutletVolume

/-! # Maximal systems with prescribed families of cuts -/

open Set Filter Topology SweepAxis ExpSweep Width
open scoped Classical
noncomputable section
namespace Outlet

variable {I : Type} [Fintype I] {F : Family I} {s D T : Finset ℝ}
variable {a b x y p t : ℝ} {i j : I} {u v w : I → ℝ → ℝ}
variable {Q : ℝ → Set I → Prop} {A : Set I}

/-- We compare only labels with a nonempty closed fiber at this coordinate. -/
def cut (F : Family I) (u : I → ℝ → ℝ) (x : ℝ) (A : Set I) :=
  ∀ i ∈ A, ∀ j ∉ A, x ∈ F.dom i → x ∈ F.dom j → u i x < u j x

def agrees (F : Family I) (Q : ℝ → Set I → Prop) (u : I → ℝ → ℝ) :=
  ∀ x A, cut F u x A → Q x A

def less (F : Family I) (u v : I → ℝ → ℝ) :=
  ∀ i x, x ∈ F.dom i → u i x ≤ v i x

structure Good (F : Family I) (T D : Finset ℝ) (Q : ℝ → Set I → Prop)
    (u : I → ℝ → ℝ) : Prop where
  ok : Allowed F T D u
  cuts : agrees F Q u

def high (F : Family I) (T D : Finset ℝ) (Q : ℝ → Set I → Prop) (u : I → ℝ → ℝ) :=
  Good F T D Q u ∧ ∀ v, Good F T D Q v → less F u v → less F v u

omit [Fintype I] in
theorem refl_good (F : Family I) (T D : Finset ℝ) (h : agrees F Q F.f) :
    Good F T D Q F.f :=
  ⟨⟨F.cv,F.ct,fun _ _ _ => le_rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ e => e⟩,h⟩

omit [Fintype I] in
theorem less_trans (a : less F u v) (b : less F v w) : less F u w :=
  fun _ _ k => (a _ _ k).trans (b _ _ k)

omit [Fintype I] in
theorem simultaneous {J K : Type} {c : Set J} (e : c.Nonempty)
    {r : J → J → Prop} (chain : IsChain r c)
    {P : K → J → Prop} (inc : ∀ k, ∀ a ∈ c, ∀ b ∈ c, r a b → P k a → P k b)
    (real : ∀ k, ∃ a ∈ c, P k a) (s : Finset K) :
    ∃ a ∈ c, ∀ k ∈ s, P k a := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a,t⟩ := e
    exact ⟨a,t,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert k s _ ih =>
    obtain ⟨a,t,g⟩ := ih
    obtain ⟨b,f,l⟩ := real k
    by_cases h : a = b
    · subst b
      exact ⟨a,t,fun z w => (Finset.mem_insert.mp w).elim (fun q => q.symm ▸ l) (g z)⟩
    rcases chain t f h with m|m
    · exact ⟨b,f,fun z w => (Finset.mem_insert.mp w).elim (fun q => q.symm ▸ l)
        (fun y => inc z a t b f m (g z y))⟩
    exact ⟨a,t,fun z w => (Finset.mem_insert.mp w).elim
      (fun q => q.symm ▸ (inc k b f a t m l)) (g z)⟩



theorem attain (ed : endsIn F D) (T : Finset ℝ) (init : agrees F Q F.f) :
    ∃ u, high F T D Q u := by
  let V := {u : I → ℝ → ℝ // Good F T D Q u}
  let r := fun p q : V => less F p.val q.val
  have trans : ∀ {p q z : V}, r p q → r q z → r p z := fun a b => less_trans a b
  suffices ab : ∀ c : Set V, IsChain r c → ∃ z, ∀ a ∈ c, r a z by
    obtain ⟨m,j⟩ := exists_maximal_of_chains_bounded ab trans
    exact ⟨m.val,m.property,fun v h => j ⟨v,h⟩⟩
  intro c ch
  rcases c.eq_empty_or_nonempty with h|ne
  · exact ⟨⟨F.f,refl_good F T D init⟩,fun a m => (Set.notMem_empty _ (h ▸ m)).elim⟩
  obtain ⟨a,ha⟩ := ne
  let E := fun (i : I) (x : ℝ) => (fun b : V => b.val i x) '' c
  let u := fun i x => sSup (E i x)
  have n (i x) : (E i x).Nonempty := ⟨a.val i x,a,ha,rfl⟩
  have bd (i x) (k : x ∈ F.dom i) : BddAbove (E i x) := by
    refine ⟨max (F.f i (F.l i)) (F.f i (F.r i)),?_⟩
    rintro _ ⟨b,_,rfl⟩
    have h := b.property.ok
    have lr := k.1.trans k.2
    have l : F.l i ∈ F.dom i := left_mem_Icc.mpr lr
    have g : F.r i ∈ F.dom i := right_mem_Icc.mpr lr
    rw [←h.fix i _ (ed i).1 l,←h.fix i _ (ed i).2 g]
    exact (h.cv i).le_on_segment l g (by rw [segment_eq_Icc lr]; exact k)
  have hi (b : V) (h : b ∈ c) : less F b.val u :=
    fun i x k => le_csSup (bd i x k) ⟨b,h,rfl⟩
  have cv (i) : ConvexOn ℝ (F.dom i) (u i) := by
    refine ⟨(F.cv i).1,?_⟩
    intro x hx y hy v w gv gw sum
    apply csSup_le (n i _)
    rintro _ ⟨b,m,rfl⟩
    exact ((b.property.ok.cv i).2 hx hy gv gw sum).trans (add_le_add
      (smul_le_smul_of_nonneg_left (hi _ m _ _ hx) gv)
      (smul_le_smul_of_nonneg_left (hi _ m _ _ hy) gw))
  have g : Allowed F T D u := by
    refine ⟨cv,?_,fun i x m => (a.property.ok.ge i x m).trans (hi a ha i x m),?_,?_⟩
    · intro i x k
      refine tendsto_order.mpr ⟨?_,fun _ v => SweepAxis.from_above (cv i) k v⟩
      intro t ht
      obtain ⟨_,⟨b,m,rfl⟩,q⟩ := exists_lt_of_lt_csSup (n i x) ht
      filter_upwards [(tendsto_order.mp (b.property.ok.ct i x k)).1 t q,self_mem_nhdsWithin]
        with y hy hk using hy.trans_le (hi _ m _ _ hk)
    · intro i x dx hx
      refine le_antisymm (csSup_le (n i x) ?_)
        ((a.property.ok.ge i x hx).trans (hi _ ha i x hx))
      rintro _ ⟨b,_,rfl⟩
      exact (b.property.ok.fix i x dx hx).le
    intro i j x k l e
    apply csSup_le (n i x)
    rintro _ ⟨b,m,rfl⟩
    exact (b.property.ok.ord _ _ _ k l e).trans (hi _ m _ _ l.2)
  refine ⟨⟨u,g,?_⟩,fun b m => hi b m⟩
  intro x A t
  let P := fun (k : I × I) (b : V) => k.1 ∈ A → k.2 ∉ A → x ∈ F.dom k.1 →
    x ∈ F.dom k.2 → u k.1 x < b.val k.2 x
  have obtainP (k : I × I) : ∃ b ∈ c, P k b := by
    by_cases h : k.1 ∈ A ∧ k.2 ∉ A ∧ x ∈ F.dom k.1 ∧ x ∈ F.dom k.2
    · obtain ⟨_,⟨b,m,rfl⟩,q⟩ := exists_lt_of_lt_csSup (n k.2 x)
        (t _ h.1 _ h.2.1 h.2.2.1 h.2.2.2)
      exact ⟨b,m,fun _ _ _ _ => q⟩
    exact ⟨a,ha,fun f g l p => (h ⟨f,g,l,p⟩).elim⟩
  have inc (k) (b : V) (_ : b ∈ c) (d : V) (_ : d ∈ c) (h : r b d) (v : P k b) :
      P k d := fun q w i j => (v q w i j).trans_le (h _ _ j)
  obtain ⟨b,m,hb⟩ := simultaneous ⟨a,ha⟩ ch inc obtainP Finset.univ
  exact b.property.cuts x A fun i p j q l z =>
    (hi b m _ _ l).trans_lt (hb (i,j) (Finset.mem_univ _) p q l z)


def fill (F : Family I) (u : I → ℝ → ℝ) (a b : ℝ) (i : I) :=
  if F.l i ≤ a ∧ b ≤ F.r i then u i ⊔ chord (u i) a b else u i

omit [Fintype I] in
theorem fill_away (h : Allowed F T D u) (lt : a < b) (g : x ∉ Ioo a b) (m : x ∈ F.dom i) :
    fill F u a b i x = u i x := by
  unfold fill
  split
  next v =>
    obtain ⟨l,r⟩ := v
    apply max_eq_left
    rcases lt_trichotomy x a with z|z|z
    · have k := (h.cv i).secant_mono_aux1 m ⟨l.trans lt.le,r⟩ z lt
      apply (div_le_iff₀ (sub_pos.mpr lt)).mpr
      linarith only [k]
    · rw [z,chord_left _ lt]
    rcases (le_of_not_gt fun k => g ⟨z,k⟩).eq_or_lt with e|e
    · rw [←e,chord_right _ lt]
    have k := (h.cv i).secant_mono_aux1 ⟨l,lt.le.trans r⟩ m lt e
    apply (div_le_iff₀ (sub_pos.mpr lt)).mpr
    linarith only [k]
  rfl

omit [Fintype I] in
theorem fill_inside (h : Allowed F T D u) (ed : endsIn F s) (g : Gap s a b)
    (k : x ∈ Ioo a b) (m : x ∈ F.dom i) : fill F u a b i x = chord (u i) a b x := by
  have r := spans ed g k m
  rw [fill,if_pos r]
  have h' := Restore.from_convex (h.cv i) ⟨r.1,k.1.le.trans m.2⟩
    ⟨m.1.trans k.2.le,r.2⟩ k.1 k.2
  apply max_eq_right
  apply (le_div_iff₀ (sub_pos.mpr g.2.2.1)).mpr
  unfold Restore.bend at h'
  linarith only [h']

omit [Fintype I] in
theorem fill_good (h : Allowed F T D u) (ds : D ⊆ s) (ts : T ⊆ s) (g : Gap s a b) :
    Allowed F T D (fill F u a b) ∧ less F u (fill F u a b) := by
  have l : less F u (fill F u a b) := by
    intro i x _
    unfold fill
    split
    · exact le_max_left _ _
    exact le_rfl
  have k (x) (r : x ∈ s) : x ∉ Ioo a b := fun t => t.2.not_ge (g.2.2.2 x r t.1)
  refine ⟨⟨?_,?_,fun i x m => (h.ge i x m).trans (l i x m),?_,?_⟩,l⟩
  · intro i
    unfold fill
    split
    · exact (h.cv i).sup (Restore.chord_convex _ _ _ (h.cv i).1)
    exact h.cv i
  · intro i
    unfold fill
    split
    · apply (h.ct i).sup
      unfold chord mix
      fun_prop
    exact h.ct i
  · intro i x t m
    exact (fill_away h g.2.2.1 (k _ (ds t)) m).trans (h.fix _ _ t m)
  intro i j x t v e
  rw [fill_away h g.2.2.1 (k _ (ts t.1)) t.2,fill_away h g.2.2.1 (k _ (ts t.1)) v.2]
  exact h.ord _ _ _ t v e


def mesh_agrees (F : Family I) (Q : ℝ → Set I → Prop) (s : Finset ℝ) (u : I → ℝ → ℝ) :=
  ∀ a b, Gap s a b → ∀ x ∈ Ioo a b, ∃ d,
    (∀ i, x ∈ F.dom i ↔ d ∈ F.dom i) ∧ (∀ A, Q d A → Q x A) ∧
    ∀ i j, x ∈ F.dom i → x ∈ F.dom j → u i d ≤ u j d →
      u i a ≤ u j a ∧ u i b ≤ u j b

def straight (F : Family I) (s : Finset ℝ) (u : I → ℝ → ℝ) :=
  ∀ a b, Gap s a b → ∀ i x, x ∈ Ioo a b → x ∈ F.dom i → chord (u i) a b x = u i x

omit [Fintype I] in
theorem flat_high (ed : endsIn F s) (ds : D ⊆ s) (ts : T ⊆ s) (h : high F T D Q u)
    (compat : mesh_agrees F Q s u) : straight F s u := by
  intro a b g
  obtain ⟨w,l⟩ := fill_good h.1.ok ds ts g
  have z : agrees F Q (fill F u a b) := by
    intro x A r
    by_cases k : x ∈ Ioo a b
    · obtain ⟨d,dom,inheritQ,t⟩ := compat a b g x k
      apply inheritQ A
      apply h.1.cuts d A
      intro i p j v f e
      have m := (dom _).mpr f
      have n := (dom _).mpr e
      have n' := r _ p _ v m n
      rw [fill_inside h.1.ok ed g k m,fill_inside h.1.ok ed g k n] at n'
      by_contra! y
      exact n'.not_ge (mix_mono k.1 k.2 (t j i n m y).1 (t j i n m y).2)
    apply h.1.cuts x A
    intro i p j v m n
    have r' := r i p j v m n
    rwa [fill_away h.1.ok g.2.2.1 k m,fill_away h.1.ok g.2.2.1 k n] at r'
  intro i x k m
  exact (fill_inside h.1.ok ed g k m).symm.trans
    (le_antisymm (h.2 _ ⟨w,z⟩ l _ _ m) (l _ _ m))

end Outlet
end

#print axioms Outlet.attain
#print axioms Outlet.fill_good
#print axioms Outlet.flat_high
