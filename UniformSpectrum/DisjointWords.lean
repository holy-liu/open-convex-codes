import RecognitionTypes

/-! # Disjoint union of finite codes

Indices in the first summand stay put. An out-of-range index cannot
become a valid index in the other summand. -/
open Set
open scoped Classical
noncomputable section
namespace NeuralCode
variable {m n d : ℕ} {p q : Instance}

def avoid (m n i : ℕ) := if i < m then i else m+n

def joinCodes (p q : Instance) : Instance :=
  (p.1+q.1, p.2.map (List.map (avoid p.1 q.1)) ++ q.2.map (List.map (p.1 + ·)))

theorem join_pr : Primrec₂ joinCodes := by
  have m := Primrec.fst.comp (Primrec.fst (α := Instance) (β := Instance))
  have n := Primrec.fst.comp (Primrec.snd (α := Instance) (β := Instance))
  have a := Primrec.snd.comp (Primrec.fst (α := Instance) (β := Instance))
  have b := Primrec.snd.comp (Primrec.snd (α := Instance) (β := Instance))
  apply Primrec₂.mk
  apply (Primrec.nat_add.comp m n).pair
  apply Primrec.list_append.comp
  · apply a.list_map
    apply Primrec₂.mk
    apply Primrec.snd.list_map
    apply Primrec₂.mk
    have k := m.comp ((Primrec.fst (α := Instance × Instance) (β := List ℕ)).comp
      (Primrec.fst (β := ℕ)))
    have l := n.comp ((Primrec.fst (α := Instance × Instance) (β := List ℕ)).comp
      (Primrec.fst (β := ℕ)))
    exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd k) Primrec.snd
      (Primrec.nat_add.comp k l)
  apply b.list_map
  apply Primrec₂.mk
  apply Primrec.snd.list_map
  exact Primrec₂.mk (Primrec.nat_add.comp (m.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)

def Allowed (p : Instance) (W : Set (Fin p.1)) :=
  ∃ l ∈ [] :: p.2, {i : Fin p.1 | i.val ∈ l} = W

theorem empty_allowed (p : Instance) : Allowed p ∅ := ⟨[],by simp,by simp⟩

def L (n : ℕ) (W : Set (Fin (m+n))) := (Fin.castAdd n) ⁻¹' W
def R (m : ℕ) (W : Set (Fin (m+n))) := (Fin.natAdd m) ⁻¹' W

theorem split_eq {A B : Set (Fin (m+n))} (l : L n A = L n B) (r : R m A = R m B) :
    A = B := by
  ext i
  cases i using Fin.addCases with
  | left i => exact Set.ext_iff.mp l i
  | right i => exact Set.ext_iff.mp r i

def letter (m : ℕ) (l : List ℕ) := {i : Fin m | i.val ∈ l}

theorem avoid_left (m n : ℕ) (l : List ℕ) :
    L n (letter (m+n) (l.map (avoid m n))) = letter m l := by
  ext i
  change i.val ∈ l.map (avoid m n) ↔ i.val ∈ l
  rw [List.mem_map]
  refine ⟨?_,fun h => ⟨_,h,if_pos i.isLt⟩⟩
  rintro ⟨j,h,e⟩
  unfold avoid at e
  split at e
  · exact e ▸ h
  omega

theorem avoid_right (m n : ℕ) (l : List ℕ) :
    R m (letter (m+n) (l.map (avoid m n))) = ∅ := by
  ext i
  change m + i.val ∈ l.map (avoid m n) ↔ False
  rw [List.mem_map,iff_false]
  rintro ⟨j,h,e⟩
  unfold avoid at e
  split at e <;> omega

theorem shift_left (m n : ℕ) (l : List ℕ) :
    L n (letter (m+n) (l.map (m + ·))) = ∅ := by
  ext i
  change i.val ∈ l.map (m + ·) ↔ False
  rw [List.mem_map,iff_false]
  rintro ⟨j,h,e⟩
  omega

theorem shift_right (m n : ℕ) (l : List ℕ) :
    R m (letter (m+n) (l.map (m + ·))) = letter n l := by
  ext i
  change m + i.val ∈ l.map (m + ·) ↔ i.val ∈ l
  simp

theorem allowed_join {W : Set (Fin (p.1+q.1))} :
    Allowed (joinCodes p q) W ↔
      (Allowed p (L q.1 W) ∧ R p.1 W = ∅) ∨ (L q.1 W = ∅ ∧ Allowed q (R p.1 W)) := by
  constructor
  · rintro ⟨l,h,rfl⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact Or.inl ⟨⟨[],by simp,rfl⟩,by
        ext i
        change p.1 + i.val ∈ ([] : List ℕ) ↔ False
        simp⟩
    rcases List.mem_append.mp h with h|h
    · obtain ⟨v,k,rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨⟨_,List.mem_cons_of_mem [] k,(avoid_left _ _ _).symm⟩,avoid_right _ _ _⟩
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨shift_left _ _ _,⟨_,List.mem_cons_of_mem [] k,(shift_right _ _ _).symm⟩⟩
  rintro (⟨⟨l,h,e⟩,r⟩|⟨r,l,h,e⟩)
  · refine ⟨l.map (avoid p.1 q.1),?_,split_eq ((avoid_left _ _ _).trans e)
      ((avoid_right _ _ _).trans r.symm)⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h))
  refine ⟨l.map (p.1 + ·),?_,split_eq ((shift_left _ _ _).trans r.symm)
      ((shift_right _ _ _).trans e)⟩
  rcases List.mem_cons.mp h with rfl|h
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem h))

#print axioms allowed_join
#print axioms join_pr
end NeuralCode
end
