import RelayInsert
import RelayShift

/-! # Realizing simultaneous samples by finite insertions -/
open GridCode.Board
open scoped Classical
noncomputable section
namespace RelayBoard
variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {q : ℕ}

def Feasible (q : ℕ) (k : J → ℕ) (r : Rules J T)
    (m d : I → ℕ) (x : I → Cell T) : Prop :=
  ∀ i, ∃ s : Sheet k r, s.simple ∧ (∃ M, s.bounded M) ∧
    ∀ j, Parallel m d i j → s.draw q (m j) = x j

theorem feasible_of_links [Finite I] (h : Separate q k) (L : Layout q k r)
    (m d : I → ℕ) (hm : ∀ i, 0 < m i)
    (g : ∀ i j, Parallel m d i j → Linked q k (m i) (m j)) :
    Feasible q k r m d (fun i => (L.run h).val (m i)) := by
  obtain ⟨M,hM⟩ := uniform_bound m
  intro i
  let v : {j // Parallel m d i j} → ℕ := fun j => m j.val
  have l (j z : {j // Parallel m d i j}) : Linked q k (v j) (v z) :=
    g _ _ (j.property.symm.trans z.property (hm i))
  obtain ⟨s,e,f,u⟩ := agree_of_linked h L v l (M := M) (fun j => hM _)
  exact ⟨s,e,⟨M,f⟩,fun j hj => u ⟨j,hj⟩⟩

theorem feasible_iff_tables {m d : I → ℕ} {x : I → Cell T} {M : ℕ} (hM : ∀ i, m i ≤ M) :
    Feasible q k r m d x ↔ ∀ i, ∃ t : Table k r M,
      ∀ j, Parallel m d i j → t.sheet.draw q (m j) = x j := by
  constructor
  · intro h i
    obtain ⟨s,e,_,y⟩ := h i
    let v : {j // Parallel m d i j} → ℕ := fun j => m j
    have a : Agree q k r v (fun j => x j) M := by
      refine ⟨s.trim M s.bottom,s.trim_simple M s.bottom,s.trim_bounded M s.bottom,?_⟩
      rintro ⟨j,hj⟩
      by_cases b : s.bottom
      · have nr : ¬ s.roof := fun z => e ⟨b,z⟩
        have w : (s.trim M s.bottom).draw q (m j) = s.draw q (m j) := by
          simp only [Sheet.draw,Sheet.trim,Sheet.signal,b,nr,if_pos (hM j),
            if_pos ((Nat.div_le_self (m j) q).trans (hM j)),
            if_pos ((Nat.div_le_self (m j) (q*q)).trans (hM j)), and_true, false_and,not_true_eq_false]
        exact w.trans (y j hj)
      exact (s.trim_draw s.bottom (hM j) (fun _ => id) (fun _ => b) id).trans (y j hj)
    obtain ⟨t,z⟩ := (agree_iff_table _ _ _).mp a
    exact ⟨t,fun j hj => z ⟨j,hj⟩⟩
  · intro h i
    obtain ⟨t,e⟩ := h i
    refine ⟨t.sheet,t.erase,⟨M,?_⟩,e⟩
    intro n hn
    exact dif_neg (by omega)

def Keeps (L V : Layout q k r) (B : ℕ) := ∀ n, n ≤ B → V.which n = L.which n

theorem Keeps.trans {L V W : Layout q k r} {B D : ℕ}
    (a : Keeps L V B) (b : Keeps V W D) (le : B ≤ D) : Keeps L W B :=
  fun n hn => (b _ (hn.trans le)).trans (a n hn)

theorem Keeps.same {L V : Layout q k r} {B : ℕ} (a : Keeps L V B)
    (h : Separate q k) {n : ℕ} (hn : n ≤ B) : (V.run h).val n = (L.run h).val n := by
  simp only [Layout.run,a _ hn]

theorem realise_shift (h : Separate q k) (L : Layout q k r)
    {m d c : I → ℕ} {B t : ℕ} {x : I → Cell T} (hb : 1 ≤ B)
    (hm : ∀ i, q*q < m i) (g : Feasible q k r m d x)
    (a : Shift (axis q k) m d B t c) (F : Finset I) :
    ∃ V, Extension h L V ∧ Keeps L V B ∧
      ∀ i ∈ F, (V.run h).val (m i + t*d i) = x i := by
  induction F using Finset.induction_on with
  | empty => exact ⟨L,.refl,fun _ _ => rfl,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨V,u,v,w⟩ := ih
    obtain ⟨s,e,⟨M,b⟩,y⟩ := g i
    have hc := lt_of_le_of_lt hb (a.above i)
    let W := V.put h s e hc (a.prime i)
    refine ⟨W,u.put e b hc (a.prime i),?_,?_⟩
    · intro n hn
      exact (V.untouched h s e hc (a.prime i)
        (miss (lt_of_le_of_lt hn (a.above i)))).trans (v _ hn)
    · intro j hj
      by_cases z : Parallel m d i j
      · rw [← a.move, ← a.same i j z]
        exact (V.placed h s e hc (a.prime i) (hm j)).trans (y j z)
      have nj : j ≠ i := by rintro rfl; exact z rfl
      have o : ¬ hit (c i) (m j+t*d j) := fun p => z (a.disjoint i j p.2)
      have A : W.which (m j+t*d j) = V.which (m j+t*d j) :=
        V.untouched h s e hc (a.prime i) o
      have rj := w j ((Finset.mem_insert.mp hj).resolve_left nj)
      simpa only [Layout.run,A] using rj

theorem realise [Finite I] [Finite J] (h : Separate q k) (L : Layout q k r)
    {m d : I → ℕ} {x : I → Cell T} (hm : ∀ i, q*q < m i) (hd : ∀ i, 0 < d i)
    (g : Feasible q k r m d x) (B : ℕ) :
    ∃ t V, B < t ∧ Extension h L V ∧ Keeps L V B ∧
      ∀ i, (V.run h).val (m i + t*d i) = x i := by
  obtain ⟨t,c,a⟩ := shift_exists _ m d h.all (fun i => Nat.zero_lt_of_lt (hm i)) hd (B+1)
  let _ := Fintype.ofFinite I
  obtain ⟨V,u,v,w⟩ := realise_shift h L (by omega) hm g a Finset.univ
  exact ⟨t,V,lt_trans (Nat.lt_succ_self _) a.big,u,fun n hn => v n (by omega),
    fun i => w i (Finset.mem_univ _)⟩

end RelayBoard
end

#print axioms RelayBoard.feasible_of_links
#print axioms RelayBoard.feasible_iff_tables
#print axioms RelayBoard.realise

