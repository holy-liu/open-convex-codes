import CompareBooks

/-! # Two ways of counting reduced incidence structures

Either side of the matrix can be used as a coordinate set.
This avoids applying an exponential bound on the other side first.
-/
open Set NeuralCode
namespace Incidence
noncomputable section

theorem QuotientMap.row_count {p q : Instance} {f : Fin p.1 → Fin q.1}
    (h : QuotientMap p q f) : rows p = rows q := by
  have v : support p = Set.preimage f '' support q := by
    ext W
    constructor
    · rintro ⟨a,b⟩
      rw [h.2] at a
      obtain ⟨U,u,rfl⟩ := a
      exact ⟨U,⟨u,h.1.nonempty_preimage.mp b⟩,rfl⟩
    rintro ⟨U,⟨a,b⟩,rfl⟩
    exact ⟨by rw [h.2];exact ⟨U,a,rfl⟩,b.preimage h.1⟩
  rw [rows,rows,v,Set.ncard_image_of_injective _ (Set.preimage_injective.mpr h.1)]

abbrev Record (k : ℕ) := Σ i : Fin (k+1), Set (Set (Fin i.val))

def bound (k : ℕ) := (k+1) * 2 ^ (2 ^ k)

theorem record_bound (k : ℕ) : Nat.card (Record k) ≤ bound k := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  have t : ∀ i : Fin (k+1), Fintype.card (Set (Set (Fin i.val))) ≤ 2 ^ (2 ^ k) := by
    intro i
    rw [Fintype.card_set,Fintype.card_set,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_lt_succ i.isLt))
  simpa [bound] using Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => t i)

def byLabels {k : ℕ} (p : Instance) (h : p.1 ≤ k) : Record k :=
  ⟨⟨p.1,Nat.lt_succ_of_le h⟩,Codebook p⟩

theorem label_key {k : ℕ} {p q : Instance} (u : p.1 ≤ k) (v : q.1 ≤ k)
    (e : byLabels p u = byLabels q v) : ∃ f, QuotientMap p q f := by
  rcases p with ⟨m,L⟩
  rcases q with ⟨n,M⟩
  obtain ⟨a,b⟩ := Sigma.mk.inj e
  have r : m = n := congrArg Fin.val a
  subst n
  have w : Codebook (m,L) = Codebook (m,M) := eq_of_heq b
  exact ⟨id,Function.surjective_id,by simpa using w⟩

end
end Incidence
#print axioms Incidence.QuotientMap.row_count
#print axioms Incidence.record_bound
#print axioms Incidence.label_key

/-! # Recovering a reduced code up to relabeling from its transposed matrix -/
open Set NeuralCode
namespace Incidence
noncomputable section
variable {n k : ℕ} {p q : Instance}

def profile (p : Instance) (e : Fin n ≃ support p) (i : Fin p.1) : Set (Fin n) :=
  {j | i ∈ (e j).val}

theorem profile_inj (u : Function.Injective (incidence p)) (a : Fin n ≃ support p) :
    Function.Injective (profile p a) := by
  intro i j h
  apply u
  ext W
  obtain ⟨m,rfl⟩ := a.surjective W
  exact Set.ext_iff.mp h m

theorem transpose {a : Fin n ≃ support p} {b : Fin n ≃ support q}
    (u : Function.Injective (incidence q))
    (r : Set.range (profile p a) = Set.range (profile q b)) :
    ∃ f, QuotientMap p q f := by
  have z (i : Fin p.1) : ∃ j, profile q b j = profile p a i := by
    change profile p a i ∈ Set.range (profile q b)
    rw [← r]
    exact Set.mem_range_self _
  choose f e using z
  have v (m : Fin n) : f ⁻¹' (b m).val = (a m).val :=
    Set.ext fun i => Set.ext_iff.mp (e i) m
  refine ⟨f,?_,Set.ext fun W => ?_⟩
  · intro j
    have h : profile q b j ∈ Set.range (profile p a) := by rw [r];exact Set.mem_range_self _
    obtain ⟨i,y⟩ := h
    exact ⟨i,profile_inj u b ((e i).trans y)⟩
  have empty (t : Instance) : (∅ : Set (Fin t.1)) ∈ Codebook t :=
    ⟨[],List.mem_cons_self,Set.ext (by simp)⟩
  constructor
  · intro h
    rcases W.eq_empty_or_nonempty with rfl|g
    · exact ⟨∅,empty q,rfl⟩
    obtain ⟨m,t⟩ := a.surjective ⟨W,h,g⟩
    exact ⟨_,(b m).property.1,(v m).trans (congrArg Subtype.val t)⟩
  rintro ⟨U,h,rfl⟩
  rcases U.eq_empty_or_nonempty with rfl|g
  · exact empty p
  obtain ⟨m,t⟩ := b.surjective ⟨U,h,g⟩
  have l : (b m).val = U := congrArg Subtype.val t
  rw [← l,v]
  exact (a m).property.1

def records (p : Instance) : Fin (rows p) ≃ support p := by
  classical
  let _ := Fintype.ofFinite (support p)
  have h : Fintype.card (support p) = rows p := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    rfl
  exact (Fintype.equivFinOfCardEq h).symm

def byWords (p : Instance) (h : rows p ≤ k) : Record k :=
  ⟨⟨rows p,Nat.lt_succ_of_le h⟩,Set.range (profile p (records p))⟩

theorem transpose_eq {m : ℕ} (a : Fin n ≃ support p) (b : Fin m ≃ support q)
    (u : Function.Injective (incidence q)) (t : n = m)
    (h : HEq (Set.range (profile p a)) (Set.range (profile q b))) :
    ∃ f, QuotientMap p q f := by
  subst m
  exact transpose (a := a) (b := b) u (eq_of_heq h)

theorem word_key (u : Function.Injective (incidence q))
    (l : rows p ≤ k) (r : rows q ≤ k) (h : byWords p l = byWords q r) :
    ∃ f, QuotientMap p q f :=
  transpose_eq (records p) (records q) u (congrArg Fin.val (Sigma.mk.inj h).1)
    (Sigma.mk.inj h).2

end
end Incidence
#print axioms Incidence.transpose
#print axioms Incidence.word_key

/-! # A bound on all exceptions, valid for nondeterministic output relations -/
open Set NeuralCode
namespace Incidence
noncomputable section
variable {G : ℕ × Instance → Prop} {z : ℕ → ℕ}

def Apart (G : ℕ × Instance → Prop) (z : ℕ → ℕ) :=
  ∀ n m, n ≠ m → ∀ p q, G (z n,p) → G (z m,q) → ¬Similar p q

def exceptions (G : ℕ × Instance → Prop) (z : ℕ → ℕ) (k : ℕ) :=
  {n | ∃ p, G (z n,p) ∧ (columns p ≤ k ∨ rows p ≤ k)}

theorem count_side (a : Apart G z) (k : ℕ) (P : Instance → Prop)
    (key : ∀ p, P p → Record k)
    (faithful : ∀ p q u v, key p u = key q v → Similar p q) :
    let S := {n | ∃ p, G (z n,p) ∧ P p}
    S.Finite ∧ S.ncard ≤ bound k := by
  classical
  let S := {n | ∃ p, G (z n,p) ∧ P p}
  have r (n : S) : ∃ p, G (z n.val,p) ∧ P p := n.property
  choose f g using r
  let t (n : S) := key (f n) (g n).2
  have h : Function.Injective t := by
    intro n m e
    apply Subtype.ext
    by_contra w
    exact a n.val m.val w _ _ (g n).1 (g m).1 (faithful _ _ _ _ e)
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective t h),
    (Nat.card_coe_set_eq S) ▸ (Nat.card_le_card_of_injective t h).trans (record_bound k)⟩

theorem count_exceptions (a : Apart G z) (k : ℕ) :
    (exceptions G z k).Finite ∧ (exceptions G z k).ncard ≤ 2 * bound k := by
  have x := count_side a k (fun p => columns p ≤ k)
    (fun p h => byLabels (reduce p) (by rwa [minimal])) (fun _ _ _ _ => label_key _ _)
  have y := count_side a k (fun p => rows p ≤ k)
    (fun p h => byWords (reduce p) (by rwa [← (quotient p).row_count]))
    (fun _ _ _ _ => word_key (unique_columns _) _ _)
  have h : exceptions G z k = {n | ∃ p, G (z n,p) ∧ columns p ≤ k} ∪
      {n | ∃ p, G (z n,p) ∧ rows p ≤ k} := by
    ext n
    simp only [exceptions,Set.mem_ofPred_eq,Set.mem_union,and_or_left,exists_or]
  rw [h,two_mul]
  exact ⟨x.1.union y.1,(Set.ncard_union_le ..).trans (Nat.add_le_add x.2 y.2)⟩

theorem every_interval (a : Apart G z) (k b : ℕ) :
    ∃ n ∈ Set.Icc b (b + 2 * bound k), ∀ p, G (z n,p) → k < columns p ∧ k < rows p := by
  obtain ⟨f,l⟩ := count_exceptions a k
  by_contra! h
  have r : Set.Icc b (b + 2 * bound k) ⊆ exceptions G z k := by
    intro n g
    obtain ⟨p,u,v⟩ := h n g
    exact ⟨p,u,by omega⟩
  have q := (Set.ncard_le_ncard r f).trans l
  rw [Set.ncard_Icc_nat] at q
  omega

end
end Incidence
#print axioms Incidence.count_exceptions
#print axioms Incidence.every_interval

/-! # Effective separation and simultaneous escape to infinity -/
open NeuralCode PathSplice Set Filter
namespace Incidence

def Grows (G : ℕ × Instance → Prop) (z : ℕ → ℕ) :=
  (∀ n, ∃ p, G (z n,p)) ∧ Apart G z ∧
  (∀ k, (exceptions G z k).Finite ∧ (exceptions G z k).ncard ≤ 2 * bound k) ∧
  (∀ k b, ∃ n ∈ Set.Icc b (b + 2 * bound k), ∀ p, G (z n,p) → k < columns p ∧ k < rows p) ∧
  (∀ k, ∀ᶠ n in atTop, ∀ p, G (z n,p) → k < columns p ∧ k < rows p)

theorem quantitative {G : ℕ × Instance → Prop} (g : REPred G)
    (t : Certified G (Effective 3)) {i : ℕ} (a : Live i) :
    ∃ z : ℕ → ℕ, Primrec z ∧ Function.Injective z ∧
      (∀ n, allowedAt (z n) = allowedAt i) ∧ Grows G z := by
  obtain ⟨z,c,r,b⟩ := separated g t a
  have m (n : ℕ) : ∃ p, G (z n,p) :=
    (t _ (by unfold PathSplice.Live;rw [r];exact a)).1
  refine ⟨z,c,?_,r,m,b,count_exceptions b,every_interval b,?_⟩
  · intro x y h
    by_contra e
    obtain ⟨p,v⟩ := m x
    exact b x y e p p v (h ▸ v) (identical p)
  intro k
  obtain ⟨l,v⟩ := (count_exceptions b k).1.bddAbove
  refine eventually_atTop.mpr ⟨l+1,fun n u p w => ?_⟩
  by_contra! h
  exact (Nat.not_succ_le_self l) (u.trans (v (show n ∈ exceptions G z k from ⟨p,w,by omega⟩)))

theorem partial_growth {F : ℕ →. Instance} (c : Partrec F)
    (t : ∀ j, Live j → (F j).Dom ∧ ∀ p ∈ F j, (Effective 3 p ↔ Solvable j))
    {i : ℕ} (a : Live i) :
    ∃ z : ℕ → ℕ, Primrec z ∧ Function.Injective z ∧
      (∀ n, allowedAt (z n) = allowedAt i) ∧ Grows (fun u => u.2 ∈ F u.1) z :=
  quantitative (graph_re c) (fun j h =>
    ⟨Part.dom_iff_mem.mp (t j h).1,(t j h).2⟩) a

theorem escaping {F : ℕ → Instance} (c : Computable F) (t : Tests F)
    {i : ℕ} (a : Live i) :
    ∃ z : ℕ → ℕ, Primrec z ∧ Function.Injective z ∧
      (∀ n, allowedAt (z n) = allowedAt i) ∧
      (∀ n m, n ≠ m → ¬Similar (F (z n)) (F (z m))) ∧
      Tendsto (fun n => columns (F (z n))) atTop atTop ∧
      Tendsto (fun n => rows (F (z n))) atTop atTop := by
  have v : ∀ j, Live j → (Part.some (F j)).Dom ∧
      ∀ p ∈ Part.some (F j), (Effective 3 p ↔ Solvable j) := by
    intro j l
    refine ⟨trivial,fun p h => ?_⟩
    rw [Part.mem_some_iff.mp h]
    exact t j l
  obtain ⟨z,d,u,r,_,e,_,_,w⟩ := partial_growth c.partrec v a
  refine ⟨z,d,u,r,fun n m h => e n m h _ _ (Part.mem_some _) (Part.mem_some _),
    tendsto_atTop.mpr fun k => (w k).mono fun n y => ?_,
    tendsto_atTop.mpr fun k => (w k).mono fun n y => ?_⟩
  · exact (y _ (Part.mem_some _)).1.le
  exact (y _ (Part.mem_some _)).2.le

end Incidence
#print axioms Incidence.quantitative
#print axioms Incidence.partial_growth
#print axioms Incidence.escaping

