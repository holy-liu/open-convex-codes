import RationalVectors
import Promise

/-! # Positive access to an arbitrary information set

A finite computation may ask for finitely many positive facts. It need
not receive a negative answer. The numerical bound is ordinary time or
search space. Soundness holds at every valid finite stage. -/
open Filter RealDec
open scoped Classical
noncomputable section
theorem _root_.RealDec.Q.anyList {α β : Type} [Primcodable α] [Primcodable β] {D Ω : Type} [Primcodable D] {M : RingData D Ω}
    {l : α → List β} (v : Primrec l) {P : α × β → Ω → Prop} (h : RealDec.Q M P) :
    RealDec.Q M (fun a w => ∃ b ∈ l a, P (a,b) w) := by
  apply (RealDec.Q.allList v h.not).not.congr
  intro a w
  simp

namespace PositiveInfo
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {A : ℕ → Prop} {P Q' : α → Prop}

abbrev Stage := ℕ × List ℕ
def Good (A : ℕ → Prop) (s : Stage) := ∀ i ∈ s.2, A i

def feed (A : ℕ → Prop) : Filter Stage where
  sets := {S | ∃ n L, Good A (n,L) ∧ ∀ s, Good A s → n ≤ s.1 → L ⊆ s.2 → s ∈ S}
  univ_sets := ⟨0,[],by simp [Good],fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨n,L,h,f⟩ g
    exact ⟨n,L,h,fun k a b c => g (f k a b c)⟩
  inter_sets := by
    rintro s t ⟨n,L,h,f⟩ ⟨m,K,v,g⟩
    refine ⟨max n m,L++K,?_,fun u a b c => ⟨f _ a ((le_max_left _ _).trans b)
      (List.Subset.trans (List.subset_append_left _ _) c),g _ a ((le_max_right _ _).trans b)
      (List.Subset.trans (List.subset_append_right _ _) c)⟩⟩
    intro i hi
    exact (List.mem_append.mp hi).elim (h _) (v _)

theorem eventually_good (A : ℕ → Prop) : ∀ᶠ s in feed A, Good A s :=
  ⟨0,[],by simp [Good],fun _ h _ _ => h⟩

theorem eventually_large (A : ℕ → Prop) (n : ℕ) : ∀ᶠ s in feed A, n ≤ s.1 :=
  ⟨n,[],by simp [Good],fun _ _ h _ => h⟩

theorem eventually_fact {n : ℕ} (h : A n) : ∀ᶠ s in feed A, n ∈ s.2 :=
  ⟨0,[n],by simpa [Good] using h,fun _ _ _ g => g List.mem_cons_self⟩

theorem finite_witness {T : Stage → Prop} (h : ∀ᶠ s in feed A, T s) :
    ∃ s, Good A s ∧ T s := by
  obtain ⟨n,L,w,v⟩ := h
  exact ⟨(n,L),w,v (n,L) w le_rfl (List.Subset.refl _)⟩

def Pos (A : ℕ → Prop) (P : α → Prop) :=
  ∃ r : α × Stage → Prop, PrimrecPred r ∧ ∀ x,
    (∀ s, Good A s → r (x,s) → P x) ∧ (P x → ∀ᶠ s in feed A, r (x,s))

namespace Pos

theorem congr (h : Pos A P) (e : ∀ x, P x ↔ Q' x) : Pos A Q' :=
  (funext fun x => propext (e x)) ▸ h

theorem prim (h : PrimrecPred P) : Pos A P :=
  ⟨_,h.comp Primrec.fst,fun _ => ⟨fun _ _ a => a,fun a => Eventually.of_forall fun _ => a⟩⟩

theorem const (A : ℕ → Prop) (b : Prop) : Pos A (fun _ : α => b) :=
  prim (RealDec.Q.const ground b).closed

theorem pre {f : β → α} (h : Pos A P) (c : Primrec f) : Pos A (fun x => P (f x)) := by
  obtain ⟨r,u,t⟩ := h
  exact ⟨_,u.comp ((c.comp Primrec.fst).pair Primrec.snd),fun x => t (f x)⟩

theorem and (h : Pos A P) (k : Pos A Q') : Pos A (fun x => P x ∧ Q' x) := by
  obtain ⟨r,u,t⟩ := h
  obtain ⟨a,b,c⟩ := k
  exact ⟨_,u.and b,fun x => ⟨fun s e z => ⟨(t x).1 s e z.1,(c x).1 s e z.2⟩,
    fun z => ((t x).2 z.1).and ((c x).2 z.2)⟩⟩

theorem or (h : Pos A P) (k : Pos A Q') : Pos A (fun x => P x ∨ Q' x) := by
  obtain ⟨r,u,t⟩ := h
  obtain ⟨a,b,c⟩ := k
  refine ⟨_,u.or b,fun x => ⟨fun s e z => z.imp ((t x).1 s e) ((c x).1 s e),?_⟩⟩
  rintro (p|q)
  · exact ((t x).2 p).mono (fun _ => Or.inl)
  exact ((c x).2 q).mono (fun _ => Or.inr)

theorem fact : Pos A A := by
  let p := fun z : ℕ × Stage => z.1 ∈ z.2.2
  have h : PrimrecPred p := by
    have a := Primrec.fst (α := ℕ × Stage) (β := ℕ)
    exact (RealDec.Q.anyList (Primrec.snd.comp (Primrec.snd (α := ℕ) (β := Stage)))
      (RealDec.Q.discrete ground (Primrec.eq.comp Primrec.snd (Primrec.fst.comp a)))).closed.of_eq
      (fun _ => by simp [p])
  exact ⟨_,h,fun _ => ⟨fun _ g u => g _ u,eventually_fact⟩⟩

theorem search {R : α × ℕ → Prop} (h : Pos A R) :
    Pos A (fun x => ∃ y, R (x,y)) := by
  obtain ⟨r,v,t⟩ := h
  have z := Primrec.fst (α := α × Stage) (β := ℕ)
  have b := (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp
    (Primrec.snd (α := α) (β := Stage)))))
  have k := v.comp (((Primrec.fst.comp z).pair Primrec.snd).pair (Primrec.snd.comp z))
  refine ⟨_,(RealDec.Q.anyList b (RealDec.Q.discrete ground k)).closed,fun x => ⟨?_,?_⟩⟩
  · rintro s a ⟨y,_,e⟩
    exact ⟨y,(t _).1 s a e⟩
  rintro ⟨y,e⟩
  filter_upwards [(t _).2 e,eventually_large A y] with s a d
  exact ⟨y,List.mem_range.mpr (Nat.lt_succ_of_le d),a⟩

theorem ex {R : α × β → Prop} (h : Pos A R) :
    Pos A (fun x => ∃ y, R (x,y)) := by
  rcases isEmpty_or_nonempty β with e|⟨z⟩
  · exact (const A False).congr (fun _ => ⟨False.elim,fun ⟨b,_⟩ => isEmptyElim b⟩)
  let _ : Inhabited β := ⟨Classical.choice z⟩
  have v := h.pre ((Primrec.fst (α := α) (β := ℕ)).pair (parseN_pr.comp Primrec.snd))
  apply v.search.congr
  intro x
  exact ⟨fun ⟨n,t⟩ => ⟨_,t⟩,fun ⟨b,t⟩ => ⟨packN b,by simpa only [parse_pack] using t⟩⟩

theorem re (h : REPred P) : Pos A P := by
  obtain ⟨r,v,t⟩ := GridCode.Board.Check.approx h
  exact (prim (P := fun z : α × ℕ => r z.1 z.2) v).search.congr (fun x => (t x).symm)

#print axioms ex
#print axioms re
end Pos
end PositiveInfo
end
