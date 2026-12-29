import Mathlib.Order.Filter.Finite
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# A finite observation lemma for one exact output

Histories need only form a preorder. An exterior word that disappears when
the window expands must have a persistent finite witness. Words visible
outside every window need not have any continuity in the history.
-/
namespace ExactWindows
open Set Filter

variable {H W : Type} [Preorder H] [Finite W]

private theorem least_set {A : Type} [Nonempty A] (f : A → Set W) :
    ∃ a, ∀ b, f b ⊆ f a → f b = f a := by
  classical
  obtain ⟨a⟩ := ‹Nonempty A›
  have ex : ∃ n : ℕ, ∃ t, (f t).ncard = n := ⟨_,a,rfl⟩
  obtain ⟨c,h⟩ := Nat.find_spec ex
  refine ⟨c,fun b sub => Set.eq_of_subset_of_ncard_le sub ?_⟩
  rw [h]
  exact Nat.find_min' ex ⟨b,rfl⟩

/-- One colour is dense above some node, even in a tree without any infinite paths
specified as elements of the space. -/
theorem dense_color [Nonempty H] (f : H → W) :
    ∃ p c, ∀ q, p ≤ q → ∃ r, q ≤ r ∧ f r = c := by
  let reach := fun p => {c | ∃ q, p ≤ q ∧ f q = c}
  obtain ⟨p,h⟩ := least_set reach
  refine ⟨p,f p,fun q le => ?_⟩
  change f p ∈ reach q
  rw [h q (by rintro _ ⟨r,hq,e⟩; exact ⟨r,le.trans hq,e⟩)]
  exact ⟨p,le_rfl,rfl⟩

/-- All sufficiently large nested windows admit a common exterior code densely
on a single cone. No computability of the colouring or the histories is needed. -/
theorem stabilize [Nonempty H] (E : H → ℕ → Set W)
    (down : ∀ h, Antitone (E h))
    (locality : ∀ h n w, w ∈ E h n → (∃ m, w ∉ E h m) →
      ∃ k, h ≤ k ∧ ∀ l, k ≤ l → w ∈ E l n) :
    ∃ p N A, ∀ q, p ≤ q → ∀ n : ℕ, N ≤ n → ∃ r, q ≤ r ∧ E r n = A := by
  classical
  let limitCode := fun h => {w | ∀ n, w ∈ E h n}
  obtain ⟨p,c,hd⟩ := dense_color limitCode
  let D := {h : H // p ≤ h ∧ limitCode h = c}
  obtain ⟨d,ld,ed⟩ := hd p le_rfl
  let _ : Nonempty D := ⟨⟨d,ld,ed⟩⟩
  let reach := fun a : D × ℕ => {w | ∃ h : D, a.1 ≤ h ∧ w ∈ E h.val a.2}
  obtain ⟨a,ha⟩ := least_set reach
  have stable (h : D) (lh : a.1 ≤ h) (n : ℕ) (ln : a.2 ≤ n) :
      reach (h,n) = reach a := by
    apply ha
    rintro w ⟨k,lk,wk⟩
    exact ⟨k,lh.trans lk,down k.val ln wk⟩
  refine ⟨a.1.val,a.2,reach a,?_⟩
  intro q lq n ln
  obtain ⟨r,lr,er⟩ := hd q (a.1.property.1.trans lq)
  let b : D := ⟨r,a.1.property.1.trans (lq.trans lr),er⟩
  have lb : a.1 ≤ b := lq.trans lr
  have get (w : W) (hw : w ∈ reach a) (i : D) (li : b ≤ i) :
      ∃ j : D, i ≤ j ∧ ∀ u : D, j ≤ u → w ∈ E u.val n := by
    by_cases hc : w ∈ c
    · refine ⟨i,le_rfl,fun u _ => ?_⟩
      have hu : w ∈ limitCode u.val := by rw [u.property.2]; exact hc
      exact hu n
    rw [← stable i (lb.trans li) n ln] at hw
    obtain ⟨j,lj,wj⟩ := hw
    have bad : ¬ ∀ m, w ∈ E j.val m := by
      change w ∉ limitCode j.val
      rwa [j.property.2]
    obtain ⟨k,lk,g⟩ := locality j.val n w wj (not_forall.mp bad)
    obtain ⟨l,ll,el⟩ := hd k (j.property.1.trans lk)
    exact ⟨⟨l,j.property.1.trans (lk.trans ll),el⟩,lj.trans (lk.trans ll),
      fun u lu => g u.val (ll.trans lu)⟩
  have aux (s : Set W) (fin : s.Finite) (sub : s ⊆ reach a) :
      ∃ i : D, b ≤ i ∧ ∀ u : D, i ≤ u → s ⊆ E u.val n := by
    induction s, fin using Set.Finite.induction_on with
    | empty => exact ⟨b,le_rfl,fun _ _ => empty_subset _⟩
    | @insert w s _ _ ih =>
      obtain ⟨i,li,g⟩ := ih (Set.Subset.trans (subset_insert _ _) sub)
      obtain ⟨j,lj,h⟩ := get w (sub (mem_insert _ _)) i li
      exact ⟨j,li.trans lj,fun u lu => insert_subset (h u lu) (g u (lj.trans lu))⟩
  obtain ⟨i,li,g⟩ := aux _ (Set.toFinite _) (Set.Subset.rfl)
  refine ⟨i.val,lr.trans li,Set.Subset.antisymm ?_ (g i le_rfl)⟩
  intro w hw
  exact ⟨i,lb.trans li,down i.val ln hw⟩


/-- Window contents may freeze after extending a history to include a few idle
cells. No stabilization rate for any infinite run is required. -/
theorem window_selection [Nonempty H] {X : Type} (box : ℕ → Set X)
    (inside : Monotone box) (obs : H → ℕ → X → W)
    (freeze : ∀ h n, ∃ k, h ≤ k ∧ ∀ l, k ≤ l →
      ∀ᶠ t in atTop, ∀ x ∈ box n, obs l t x = obs h t x)
    (extCode : H → ℕ → Set W)
    (eventual : ∀ h n, ∀ᶠ t in atTop, extCode h n = obs h t '' (box n)ᶜ) :
    ∃ p N A, ∀ q, p ≤ q → ∀ n : ℕ, N ≤ n →
      ∃ r, q ≤ r ∧ ∀ᶠ t in atTop, obs r t '' (box n)ᶜ = A := by
  classical
  have down : ∀ h, Antitone (extCode h) := by
    intro h n m nm
    obtain ⟨t,a,b⟩ := ((eventual h n).and (eventual h m)).exists
    rw [a,b]
    exact image_mono (compl_subset_compl.mpr (inside nm))
  have loc : ∀ h n w, w ∈ extCode h n → (∃ m, w ∉ extCode h m) →
      ∃ k, h ≤ k ∧ ∀ l, k ≤ l → w ∈ extCode l n := by
    rintro h n w yes ⟨m,no⟩
    obtain ⟨k,le,hk⟩ := freeze h m
    refine ⟨k,le,fun l hl => ?_⟩
    obtain ⟨t,a,b,c,d⟩ := ((eventual h n).and ((eventual h m).and
      ((eventual l n).and (hk l hl)))).exists
    rw [a] at yes
    rw [b] at no
    rw [c]
    obtain ⟨x,hx,e⟩ := yes
    have xm : x ∈ box m := by
      by_contra out
      exact no ⟨x,out,e⟩
    exact ⟨x,hx,(d x xm).trans e⟩
  obtain ⟨p,N,A,u⟩ := stabilize extCode down loc
  refine ⟨p,N,A,fun q pq n hn => ?_⟩
  obtain ⟨r,lr,er⟩ := u q pq n hn
  exact ⟨r,lr,(eventual r n).mono fun _ h => h.symm.trans er⟩

/-- A single decreasing bit can vary with the threshold without disrupting
eventual constancy of the entire image on any fixed subset. -/
theorem last_bit {X : Type} (f : X → W) (D : Set X) (bit : ℕ → Set X)
    (shrink : Antitone bit) :
    ∃ A : Set (W × Prop), ∀ᶠ t in atTop, A = (fun x => (f x,x ∈ bit t)) '' D := by
  classical
  let C := fun t => (fun x => (f x,x ∈ bit t)) '' D
  let A := {w | ∀ᶠ t in atTop, w ∈ C t}
  refine ⟨A,?_⟩
  have event (w : W × Prop) : ∀ᶠ t in atTop, w ∈ A ↔ w ∈ C t := by
    by_cases hw : w ∈ A
    · exact (show ∀ᶠ t in atTop, w ∈ C t from hw).mono fun _ h => iff_of_true hw h
    simp only [hw,false_iff]
    obtain ⟨w,p⟩ := w
    by_cases hp : p
    · have ex : ∃ n, (w,p) ∉ C n := by
        by_contra! all
        exact hw (Eventually.of_forall all)
      obtain ⟨n,bad⟩ := ex
      filter_upwards [eventually_ge_atTop n] with t nt
      rintro ⟨x,hx,eq⟩
      change (f x,x ∈ bit t) = (w,p) at eq
      obtain ⟨ex,ep⟩ := Prod.mk.inj eq
      exact bad ⟨x,hx,Prod.ext ex (propext (iff_of_true (shrink nt (ep.mpr hp)) hp))⟩
    · apply Eventually.of_forall
      rintro t ⟨x,hx,eq⟩
      change (f x,x ∈ bit t) = (w,p) at eq
      obtain ⟨ex,ep⟩ := Prod.mk.inj eq
      apply hw
      change ∀ᶠ s in atTop, (w,p) ∈ C s
      filter_upwards [eventually_ge_atTop t] with s ts
      exact ⟨x,hx,Prod.ext ex (propext (iff_of_false (fun h => hp (ep.mp (shrink ts h))) hp))⟩
  exact (eventually_all.mpr event).mono fun _ h => Set.ext h

#print axioms stabilize
#print axioms window_selection
#print axioms last_bit
end ExactWindows

