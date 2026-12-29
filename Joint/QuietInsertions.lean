import RelayObservation

/-! # Maintaining a specified last possible marked address -/
open GridCode.Board Set
open scoped Classical
noncomputable section
namespace RelayBoard
namespace Quiet
variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {q : ℕ} {bad : T → Prop}

def Safe (bad : T → Prop) (s : Sheet k r) :=
  ∀ n a, s.paint n = some a → ¬bad a

def CleanFrom (bad : T → Prop) (M : ℕ) (L : Layout q k r) :=
  ∀ n, M ≤ n → ∀ a, (L.which n).paint n = some a → ¬bad a

def Fits (bad : T → Prop) (q : ℕ) (k : J → ℕ) (r : Rules J T)
    (m d : I → ℕ) (x : I → Cell T) : Prop :=
  ∀ i, ∃ s : Sheet k r, s.simple ∧ (∃ M, s.bounded M) ∧ Safe bad s ∧
    ∀ j, Parallel m d i j → s.draw q (m j) = x j

theorem Safe.pull {s : Sheet k r} (u : Safe bad s) (e : s.simple)
    {v w : ℕ} (hv : 0 < v) (hw : 0 < w) : Safe bad (s.pull e hv hw) := by
  intro n a g
  simp only [Sheet.pull] at g
  split at g
  · exact u _ _ g
  contradiction

theorem Safe.expand {s : Sheet k r} (u : Safe bad s) (e : s.simple) (c : ℕ) :
    Safe bad (s.expand e c) := by
  intro n a g
  simp only [Sheet.expand] at g
  split at g
  · exact u _ _ g
  contradiction

theorem CleanFrom.mono {L : Layout q k r} {M N : ℕ} (g : CleanFrom bad M L) (h : M ≤ N) :
    CleanFrom bad N L := fun n b => g n (h.trans b)

theorem CleanFrom.put {L : Layout q k r} {M : ℕ} (g : CleanFrom bad M L)
    (h : Separate q k) {s : Sheet k r} (e : s.simple) (u : Safe bad s)
    {c : ℕ} (hc : 1 < c) (co : ∀ j, Nat.Coprime c (axis q k j)) :
    CleanFrom bad M (L.put h s e hc co) := by
  intro n hn a t
  simp only [Layout.put] at t
  split at t
  · exact u.expand e c n a t
  exact g n hn a t

theorem later {L V : Layout q k r} {M : ℕ} {h : Separate q k}
    (g : CleanFrom bad M L) (u : Extension h L V) :
    ∃ N, CleanFrom bad N V := by
  induction u with
  | refl => exact ⟨M,g⟩
  | @put V s c d _ e b hc co ih =>
    obtain ⟨m,l⟩ := ih
    refine ⟨m+c*d+1,?_⟩
    intro n hn a t
    simp only [Layout.put] at t
    split at t
    · rw [s.expanded e b c n (by omega)] at t
      contradiction
    exact l n (by omega) a t

end Quiet
end RelayBoard
end
#print axioms RelayBoard.Quiet.CleanFrom.put
#print axioms RelayBoard.Quiet.later

/-! # Quiet tables suffice at distant samples -/
open GridCode.Board Set
open scoped Classical
noncomputable section
namespace RelayBoard
namespace Quiet
variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {q : ℕ} {bad : T → Prop}

def filterSheet (s : Sheet k r) (e : s.simple) (bad : T → Prop) : Sheet k r where
  bottom := s.bottom
  roof := s.roof
  paint n := if ∀ a, s.paint n = some a → ¬bad a then s.paint n else none
  legal := by
    intro i n hn a b l t
    split at l <;> [skip; contradiction]
    split at t <;> [skip; contradiction]
    exact s.legal i n hn a b l t
  total b t := (e ⟨b,t⟩).elim

theorem filtered (s : Sheet k r) (e : s.simple) (bad : T → Prop) :
    Safe bad (filterSheet s e bad) := by
  intro n a g
  simp only [filterSheet] at g
  split at g
  next h => exact h _ g
  contradiction

theorem bound_filter {s : Sheet k r} {M : ℕ} (b : s.bounded M) (e : s.simple)
    (bad : T → Prop) : (filterSheet s e bad).bounded M := by
  intro n hn
  simp [filterSheet,b n hn]

theorem filter_draw (s : Sheet k r) (e : s.simple) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ 2 → band q d n →
      ∀ a, s.paint (n / q^d) = some a → ¬bad a) :
    (filterSheet s e bad).draw q n = s.draw q n := by
  have u (d : ℕ) (b : d ≤ 2) (a : band q d n) :
      (filterSheet s e bad).paint (n / q^d) = s.paint (n / q^d) :=
    if_pos (h d b a)
  have v (d : ℕ) (b : d ≤ 2) (a : band q d n) :
      (filterSheet s e bad).signal (n / q^d) ↔ s.signal (n / q^d) := by
    rw [Sheet.signal,Sheet.signal,u d b a]
    rfl
  simp only [Sheet.draw,Cell.mk.injEq]
  refine ⟨trivial,trivial,trivial,rfl,?_,?_,rfl,?_⟩
  · exact propext (and_congr_right fun a => by simpa using v 1 (by decide) a)
  · exact propext (and_congr_right fun a => by simpa [sq] using v 2 le_rfl a)
  split
  next a => simpa using u 0 (by decide) a
  rfl

theorem read_smaller {L : Layout q k r} (n d : ℕ) (a : band q d n) :
    L.which (n/q^d) = L.which n := by
  have aux (i m : ℕ) : L.which (q^i*m) = L.which m := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact (L.same none _).trans ih
  exact (aux d (n/q^d)).symm.trans (congrArg L.which (Nat.mul_div_cancel' a.1))

end Quiet
end RelayBoard
end
#print axioms RelayBoard.Quiet.filter_draw
#print axioms RelayBoard.Quiet.read_smaller

/-! # Distant parallel samples admit clean insertions -/
open GridCode.Board Set
open scoped Classical
noncomputable section
namespace RelayBoard
namespace Quiet
variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {q : ℕ} {bad : T → Prop}

theorem quiet_links [Finite I] (h : Separate q k) (L : Layout q k r) {M : ℕ}
    (u : CleanFrom bad M L) (m d : I → ℕ)
    (hm : ∀ i, M*q^2 < m i)
    (g : ∀ i j, Parallel m d i j → Linked q k (m i) (m j)) :
    Fits bad q k r m d (fun i => (L.run h).val (m i)) := by
  obtain ⟨B,t⟩ := uniform_bound m
  intro i
  let s := L.which (m i)
  let b := s.bottom ∧ ∃ j, Parallel m d i j ∧ band q 0 (m j)
  let v := s.trim B b
  have e := s.trim_simple B b
  refine ⟨filterSheet v e bad,e,⟨B,bound_filter (s.trim_bounded B b) e bad⟩,
    filtered _ _ _,?_⟩
  intro j p
  change _ = (L.which (m j)).draw q (m j)
  have l : L.which (m j) = s := (g i j p).same L |>.symm
  rw [l]
  refine (filter_draw v e (m j) ?_).trans ?_
  · intro a ha f x hx
    have w : M ≤ m j / q^a :=
      (Nat.le_div_iff_mul_le (pow_pos (Nat.zero_lt_of_lt h.large) _)).mpr
        ((Nat.mul_le_mul_left M (Nat.pow_le_pow_right (Nat.zero_lt_of_lt h.large) ha)).trans
          (hm j).le)
    apply u _ w x
    rw [read_smaller _ _ f,l]
    simpa only [v,Sheet.trim,if_pos ((Nat.div_le_self _ _).trans (t j))] using hx
  apply s.trim_draw b (t j)
  · exact fun f y => ⟨y,j,p,f⟩
  · rintro f ⟨_,l',z,y⟩
    exact (g _ _ (z.symm.trans p (Nat.zero_lt_of_lt (hm i)))).gap h y f
  exact And.left

theorem Fits.pull (h : Separate q k) {m d : I → ℕ} {x : I → Cell T}
    (hm : ∀ i, q*q < m i) (period : ∀ i, q^4 ∣ d i) (t : ℕ)
    (b : Fits bad q k r (along m d t) d x) : Fits bad q k r m d x := by
  have hn (i) : q*q < along m d t i := lt_of_lt_of_le (hm i) (Nat.le_add_right ..)
  have cm (i) : along m d t i ≡ m i [MOD q^4] := by
    have f := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (period i) t)
    simpa [along] using f.add_left (m i)
  have p (i) := Nat.zero_lt_of_lt (hm i)
  have w (i) := Nat.zero_lt_of_lt (hn i)
  intro i
  obtain ⟨s,e,⟨M,o⟩,y,u⟩ := b i
  refine ⟨s.pull e (w i) (p i),e,⟨_,s.pulled e _ _ o⟩,y.pull e _ _,?_⟩
  intro j a
  rw [s.draw_pull e (w i) (p i) h (proportional a t) (cm j).symm (hm j) (hn j)]
  exact u j ((same_parallel ..).mpr a)

end Quiet
end RelayBoard
end
#print axioms RelayBoard.Quiet.quiet_links
#print axioms RelayBoard.Quiet.Fits.pull

/-! # Inserting a requested pattern without moving the threshold -/
open GridCode.Board Set
open scoped Classical
noncomputable section
namespace RelayBoard
namespace Quiet
variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {q : ℕ} {bad : T → Prop}

theorem insert_shift {R : ℕ} (h : Separate q k) (L : Layout q k r)
    {m d c : I → ℕ} {B t : ℕ} {x : I → Cell T} (u0 : CleanFrom bad R L) (hb : 1 ≤ B)
    (hm : ∀ i, q*q < m i) (g : Fits bad q k r m d x)
    (a : Shift (axis q k) m d B t c) (F : Finset I) :
    ∃ V, Extension h L V ∧ Keeps L V B ∧ CleanFrom bad R V ∧
      ∀ i ∈ F, (V.run h).val (m i + t*d i) = x i := by
  induction F using Finset.induction_on with
  | empty => exact ⟨L,.refl,fun _ _ => rfl,u0,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨V,u,v,p,w⟩ := ih
    obtain ⟨s,e,⟨M,b⟩,ok,y⟩ := g i
    have hc := lt_of_le_of_lt hb (a.above i)
    let W := V.put h s e hc (a.prime i)
    refine ⟨W,u.put e b hc (a.prime i),?_,p.put h e ok hc (a.prime i),?_⟩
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

theorem insert_pattern [Finite I] [Finite J] {R : ℕ} (h : Separate q k) (L : Layout q k r)
    (u0 : CleanFrom bad R L) {m d : I → ℕ} {x : I → Cell T} (hm : ∀ i, q*q < m i) (hd : ∀ i, 0 < d i)
    (g : Fits bad q k r m d x) (B : ℕ) :
    ∃ t V, B < t ∧ Extension h L V ∧ Keeps L V B ∧ CleanFrom bad R V ∧
      ∀ i, (V.run h).val (m i + t*d i) = x i := by
  obtain ⟨t,c,a⟩ := shift_exists _ m d h.all (fun i => Nat.zero_lt_of_lt (hm i)) hd (B+1)
  let _ := Fintype.ofFinite I
  obtain ⟨V,u,v,p,w⟩ := insert_shift h L u0 (by omega) hm g a Finset.univ
  exact ⟨t,V,lt_trans (Nat.lt_succ_self _) a.big,u,fun n hn => v n (by omega),p,
    fun i => w i (Finset.mem_univ _)⟩

end Quiet
end RelayBoard
end
#print axioms RelayBoard.Quiet.insert_pattern

/-! # Finite feasibility test for the second phase -/
open GridCode.Board Set
open scoped Classical
noncomputable section
namespace RelayBoard
namespace Quiet
variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {q : ℕ} {bad : T → Prop}

def TableSafe (bad : T → Prop) {M : ℕ} (t : Table k r M) :=
  ∀ i a, t.paint i = some a → ¬bad a

theorem fits_iff_tables {m d : I → ℕ} {x : I → Cell T} {M : ℕ} (hM : ∀ i, m i ≤ M) :
    Fits bad q k r m d x ↔ ∀ i, ∃ t : Table k r M, TableSafe bad t ∧
      ∀ j, Parallel m d i j → t.sheet.draw q (m j) = x j := by
  constructor
  · intro h i
    obtain ⟨s,e,_,u,y⟩ := h i
    let t : Table k r M :=
      ⟨s.bottom,s.roof,fun i => s.paint i.val,e,by
        intro a i j hi d b c l z
        exact s.legal a i.val hi b c l (d ▸ z)⟩
    refine ⟨t,fun _ => u _,?_⟩
    have eq (n : ℕ) (hn : n ≤ M) : t.sheet.paint n = s.paint n :=
      dif_pos (Nat.lt_succ_of_le hn)
    intro j hj
    rw [← y _ hj]
    simp only [Sheet.draw,Sheet.signal,eq _ (hM j),
      eq _ ((Nat.div_le_self _ q).trans (hM j)),eq _ ((Nat.div_le_self _ (q*q)).trans (hM j))]
    rfl
  intro h i
  obtain ⟨t,g,e⟩ := h i
  refine ⟨t.sheet,t.erase,⟨M,fun n hn => dif_neg (by omega)⟩,?_,e⟩
  intro n a b
  simp only [Table.sheet] at b
  split at b
  · exact g _ _ b
  contradiction

end Quiet
end RelayBoard
end
#print axioms RelayBoard.Quiet.fits_iff_tables

