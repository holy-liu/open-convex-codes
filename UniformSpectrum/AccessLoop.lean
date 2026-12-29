import SignAccess

/-! # Bounded iteration and list recursion with sign access -/
open scoped Classical
noncomputable section
namespace RealDec

variable {D Ω α β γ : Type} [Primcodable D] [Primcodable α] [Primcodable β] [Primcodable γ]
  {M : RingData D Ω}

theorem pr_iter {s : α → β → β} (p : Primrec₂ s) :
    Primrec₂ (fun v : α × β => fun n : ℕ => (s v.1)^[n] v.2) := by
  have g : Primrec₂ (fun v : α × β => fun z : ℕ × β => s v.1 z.2) :=
    Primrec₂.mk (p.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  apply (Primrec.nat_rec Primrec.snd g).of_eq
  intro v n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',← ih]

namespace Access

theorem iterate {f : α → Ω → α} (h : Access M f) :
    Access M (fun z : α × ℕ => fun w => (fun a => f a w)^[z.2] z.1) := by
  obtain ⟨b,hb,hit⟩ := h.bounded
  obtain ⟨q,hq,r,hr,c⟩ := h
  let step := fun l : List α => l ++ l.flatMap b
  have ps : Primrec₂ (fun _ : α => step) := by
    apply Primrec₂.mk
    exact Primrec.list_append.comp Primrec.snd
      (Primrec.list_flatMap Primrec.snd (Primrec₂.mk (hb.comp Primrec.snd)))
  let st := fun a : α => fun n : ℕ => step^[n] [a]
  have pp : Primrec₂ st := Primrec₂.mk ((pr_iter ps).comp
    (Primrec.fst.pair (Primrec.list_cons.comp Primrec.fst (Primrec.const []))) Primrec.snd)
  have actual (a : α) (w : Ω) (n : ℕ) : (fun x => f x w)^[n] a ∈ st a n := by
    induction n with
    | zero => exact List.mem_cons_self
    | succ n ih =>
      unfold st
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,ih,hit _ _⟩)
  have rr : Primrec₂ (fun l : Table D => fun a : α => r a l) :=
    Primrec₂.mk (hr.comp Primrec.snd Primrec.fst)
  refine ⟨fun z => (st z.1 z.2).flatMap q,Primrec.list_flatMap (pp.comp Primrec.fst Primrec.snd)
      (Primrec₂.mk (hq.comp Primrec.snd)),
    fun z t => (fun a => r a t)^[z.2] z.1,?_,?_⟩
  · exact Primrec₂.mk ((pr_iter rr).comp (Primrec.snd.pair (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))
  rintro ⟨a,n⟩ w l m
  change (st a n).flatMap q ⊆ l at m
  change (fun x => r x (report M w l))^[n] a = (fun x => f x w)^[n] a
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold st at m
    rw [Function.iterate_succ_apply'] at m
    have sub : st a n ⊆ step (st a n) := fun _ t => List.mem_append_left _ t
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by
      intro y hy
      obtain ⟨u,hu,e⟩ := List.mem_flatMap.mp hy
      exact m (List.mem_flatMap.mpr ⟨_,sub hu,e⟩))]
    exact c _ _ _ (fun _ t => m (List.mem_flatMap.mpr ⟨_,sub (actual _ _ _),t⟩))

theorem times {f : β → Ω → β} {a : α → Ω → β} {n : α → Ω → ℕ}
    (h : Access M f) (u : Access M a) (v : Access M n) :
    Access M (fun x w => (fun y => f y w)^[n x w] (a x w)) :=
  (u.pair v).bind h.iterate

theorem cases {l : α → List β} (p : Primrec l)
    {x : α → Ω → γ} (u : Access M x) {y : α × β × List β → Ω → γ} (v : Access M y) :
    Access M (fun a w => List.casesOn (motive := fun _ => γ) (l a) (x a w) (fun b t => y (a,b,t) w)) := by
  obtain ⟨q,hq,r,hr,c⟩ := u
  obtain ⟨k,hk,s,hs,d⟩ := v
  refine ⟨_,Primrec.list_casesOn p hq (Primrec₂.mk (f := fun a b => k (a,b)) hk),
    fun a t => List.casesOn (motive := fun _ => γ) (l a) (r a t) (fun b i => s (a,b,i) t),?_,?_⟩
  · apply Primrec₂.mk
    apply Primrec.list_casesOn (h := fun a b => s (a.1,b) a.2) (p.comp Primrec.fst) (hr.comp Primrec.fst Primrec.snd)
    apply Primrec₂.mk
    exact hs.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd) (Primrec.snd.comp Primrec.fst)
  intro a w t
  dsimp only
  cases l a with
  | nil => exact c a w t
  | cons b i => exact d (a,b,i) w t

theorem foldl {f : α × β → Ω → α} (h : Access M f) :
    Access M (fun z : α × List β => fun w => z.2.foldl (fun x y => f (x,y) w) z.1) := by
  let s := fun p : α × List β => fun w =>
    List.casesOn (motive := fun _ => α × List β) p.2 p (fun b l => (f (p.1,b) w,l))
  have j : Access M s :=
    cases Primrec.snd (pure M Primrec.id)
      ((h.pre ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd))).pair
        (pure M (Primrec.snd.comp Primrec.snd)))
  apply (j.times (pure M Primrec.id) (pure M (Primrec.list_length.comp Primrec.snd))).fst.congr
  rintro ⟨a,l⟩ w
  change ((fun x => s x w)^[l.length] (a,l)).1 = l.foldl _ a
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    exact ih _

theorem foldr {f : α × β → Ω → β} (h : Access M f) :
    Access M (fun z : List α × β => fun w => z.1.foldr (fun x y => f (x,y) w) z.2) := by
  apply ((h.pre (Primrec.snd.pair Primrec.fst)).foldl.pre
    (Primrec.snd.pair (Primrec.list_reverse.comp Primrec.fst))).congr
  intro a w
  exact List.foldr_eq_foldl_reverse.symm

theorem fold {l : γ → Ω → List α} {a : γ → Ω → β} {f : α × β → Ω → β}
    (u : Access M l) (v : Access M a) (h : Access M f) :
    Access M (fun x w => (l x w).foldr (fun i j => f (i,j) w) (a x w)) :=
  (u.pair v).bind h.foldr

theorem all {l : α → Ω → List β} (u : Access M l) {P : α × β → Ω → Prop}
    [∀ z, DecidablePred (P z)] (v : Access M (fun z w => decide (P z w))) :
    Access M (fun a w => decide (∀ b ∈ l a w, P (a,b) w)) := by
  have p : PrimrecPred (fun b : Bool => b = true) := Primrec.eq.comp Primrec.id (Primrec.const _)
  apply ((u.mapWith v).post p.forall_mem_list.decide).congr
  intro a w
  simp

theorem any {l : α → Ω → List β} (u : Access M l) {P : α × β → Ω → Prop}
    [∀ z, DecidablePred (P z)] (v : Access M (fun z w => decide (P z w))) :
    Access M (fun a w => decide (∃ b ∈ l a w, P (a,b) w)) := by
  have p : PrimrecPred (fun b : Bool => b = true) := Primrec.eq.comp Primrec.id (Primrec.const _)
  apply ((u.mapWith v).post p.exists_mem_list.decide).congr
  intro a w
  simp

variable {P Q : α → Ω → Prop} [∀ a, DecidablePred (P a)] [∀ a, DecidablePred (Q a)]
theorem both (h : Access M (fun a w => decide (P a w)))
    (k : Access M (fun a w => decide (Q a w))) :
    Access M (fun a w => decide (P a w ∧ Q a w)) :=
  (h.bin k Primrec.and).congr (by intros; simp)

theorem either (h : Access M (fun a w => decide (P a w)))
    (k : Access M (fun a w => decide (Q a w))) :
    Access M (fun a w => decide (P a w ∨ Q a w)) :=
  (h.bin k Primrec.or).congr (by intros; simp)

theorem flip (h : Access M (fun a w => decide (P a w))) :
    Access M (fun a w => decide (¬P a w)) :=
  (h.post Primrec.not).congr (by intros; simp)

#print axioms iterate
#print axioms fold
#print axioms any
end Access
end RealDec
end
