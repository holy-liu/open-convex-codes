import RelayLayout

/-! # Finite certificates on proportional groups of samples

On a group of addresses linked by at most two steps on each side,
the bottom band and the roof band cannot both occur. One can erase
a sheet and truncate the paint. Only finitely many edge tests remain.
-/
open GridCode.Board
open scoped Classical
noncomputable section
namespace RelayBoard
variable {J T I : Type} {k : J → ℕ} {r : Rules J T} {q n : ℕ}

def scale (q : ℕ) (k : J → ℕ) (u : ℕ) : Prop :=
  u = 1 ∨ ∃ i, u = axis q k i ∨ u = (axis q k i)^2

theorem scale.pos (h : Separate q k) {u : ℕ} (a : scale q k u) : 0 < u := by
  rcases a with rfl | ⟨i,e⟩
  · decide
  have hp : 0 < axis q k i := by
    cases i with
    | none => exact Nat.zero_lt_of_lt h.large
    | some j => exact h.pos j
  rcases e with rfl|rfl
  · exact hp
  · exact pow_pos hp _

theorem scale.same (L : Layout q k r) {u : ℕ} (a : scale q k u) (n : ℕ) :
    L.which (u*n) = L.which n := by
  rcases a with rfl | ⟨i,rfl|rfl⟩
  · rw [one_mul]
  · exact L.same i n
  · rw [sq, mul_assoc, L.same, L.same]

theorem scale.low (h : Separate q k) {u : ℕ} (a : scale q k u) (g : band q 0 n) :
    ¬ q^3 ∣ u*n := by
  have nd := (band_zero ..).1 g
  have hp := Nat.zero_lt_of_lt h.large
  have h1 : q ∣ q^3 := by exact dvd_pow_self _ (by decide)
  have h2 : q^2 ∣ q^3 := pow_dvd_pow q (by decide)
  rcases a with rfl | ⟨i,e⟩
  · rw [one_mul]
    exact fun d => nd (dvd_trans h1 d)
  cases i with
  | some i =>
    have hc : Nat.Coprime q u := by
      rcases e with rfl|rfl
      · exact h.cop i
      · exact (h.cop i).pow_right _
    exact fun d => nd (hc.dvd_mul_left.mp (dvd_trans h1 d))
  | none =>
    change u = q ∨ u = q^2 at e
    rcases e with e|e <;> rw [e]
    · intro d
      apply nd
      have f : q*q ∣ q*n := by simpa [sq] using (dvd_trans h2 d)
      exact Nat.dvd_of_mul_dvd_mul_left hp f
    · intro d
      apply nd
      rw [show q^3 = q^2*q by ring] at d
      exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp 2) d

def Linked (q : ℕ) (k : J → ℕ) (m n : ℕ) :=
  ∃ u v, scale q k u ∧ scale q k v ∧ u*m = v*n

theorem Linked.same (L : Layout q k r) {m n : ℕ} (g : Linked q k m n) :
    L.which m = L.which n := by
  obtain ⟨u,v,hu,hv,e⟩ := g
  rw [← hu.same L m, e, hv.same L n]

theorem Linked.gap (h : Separate q k) {m n : ℕ} (g : Linked q k m n) :
    band q 0 m → ¬ band q 3 n := by
  obtain ⟨u,v,hu,_,e⟩ := g
  intro b t
  apply hu.low h b
  rw [e]
  exact dvd_mul_of_dvd_right t.1 _

def Sheet.simple (s : Sheet k r) := ¬ (s.bottom ∧ s.roof)

def Sheet.bounded (s : Sheet k r) (M : ℕ) := ∀ n, M < n → s.paint n = none

/-- Keep the bottom status and erase the roof, or erase the bottom and
keep the roof. No extension problem remains on the erased sheet. -/
def Sheet.trim (s : Sheet k r) (M : ℕ) (b : Prop) : Sheet k r where
  bottom := s.bottom ∧ b
  roof := s.roof ∧ ¬ b
  paint n := if n ≤ M then s.paint n else none
  legal := by
    intro i n hn x y hx hy
    split at hx <;> [skip; contradiction]
    split at hy <;> [skip; contradiction]
    exact s.legal i n hn x y hx hy
  total x y := False.elim (y.2 x.2)

theorem Sheet.trim_bounded (s : Sheet k r) (M : ℕ) (b : Prop) :
    (s.trim M b).bounded M := by
  intro n hn
  simp [trim,not_le.mpr hn]

theorem Sheet.trim_simple (s : Sheet k r) (M : ℕ) (b : Prop) :
    (s.trim M b).simple := fun h => h.2.2 h.1.2

/-- With roof but no bottom, signals may still be needed even where
paint is absent. For this case always retain the roof. -/
theorem Sheet.trim_draw (s : Sheet k r) {M : ℕ} (b : Prop) (hn : n ≤ M)
    (hb : band q 0 n → s.bottom → b) (ht : band q 3 n → ¬ b) (hs : b → s.bottom) :
    (s.trim M b).draw q n = s.draw q n := by
  have sig {m : ℕ} (hm : m ≤ M) (hp : 0 < m) :
      (s.trim M b).signal m ↔ s.signal m := by
    simp only [signal,trim,if_pos hm]
    refine ⟨fun v => v.imp_left And.left,?_⟩
    rintro (e|e)
    · by_cases g : b
      · exact Or.inr (s.total (hs g) e m hp)
      exact Or.inl ⟨e,g⟩
    exact Or.inr e
  simp only [draw,Cell.mk.injEq]
  refine ⟨trivial,trivial,trivial,?_,?_,?_,?_,?_⟩
  · exact propext ⟨fun f => ⟨f.1,f.2.1⟩, fun f => ⟨f.1,f.2,hb f.1 f.2⟩⟩
  · apply propext
    exact and_congr_right fun f => sig ((Nat.div_le_self _ _).trans hn)
      (by simpa using band_pos f)
  · apply propext
    exact and_congr_right fun f => sig ((Nat.div_le_self _ _).trans hn)
      (by simpa [sq] using band_pos f)
  · exact propext ⟨fun f => ⟨f.1,f.2.1⟩, fun f => ⟨f.1,f.2,ht f.1⟩⟩
  · simp only [trim,if_pos hn]

def Agree (q : ℕ) (k : J → ℕ) (r : Rules J T)
    (m : I → ℕ) (x : I → Cell T) (M : ℕ) : Prop :=
  ∃ s : Sheet k r, s.simple ∧ s.bounded M ∧ ∀ i, s.draw q (m i) = x i

theorem agree_of_linked (h : Separate q k) (L : Layout q k r) (m : I → ℕ)
    (g : ∀ i j, Linked q k (m i) (m j)) {M : ℕ} (hm : ∀ i, m i ≤ M) :
    Agree q k r m (fun i => (L.run h).val (m i)) M := by
  have same : ∃ s, ∀ i, L.which (m i) = s := by
    by_cases a : Nonempty I
    · obtain ⟨i⟩ := a
      exact ⟨L.which (m i),fun j => (g j i).same L⟩
    exact ⟨L.which 1,fun i => (a ⟨i⟩).elim⟩
  obtain ⟨s,e⟩ := same
  let b := s.bottom ∧ ∃ i, band q 0 (m i)
  refine ⟨s.trim M b,s.trim_simple M b,s.trim_bounded M b,?_⟩
  intro i
  change _ = (L.which (m i)).draw q (m i)
  rw [e]
  exact s.trim_draw b (hm i) (fun v w => ⟨w,i,v⟩)
    (fun t y => by obtain ⟨j,f⟩ := y.2; exact (g j i).gap h f t)
    And.left

/-- A bounded table with a finite collection of constraints. -/
structure Table (k : J → ℕ) (r : Rules J T) (M : ℕ) where
  bottom : Prop
  roof : Prop
  paint : Fin (M+1) → Option T
  erase : ¬ (bottom ∧ roof)
  edges : ∀ (i : J) (u v : Fin (M+1)), 0 < u.val → v.val = k i * u.val →
    ∀ a b, paint u = some a → paint v = some b → r.edge i a b

instance [Finite T] {M : ℕ} : Finite (Table k r M) :=
  Finite.of_injective (fun s => (s.bottom,s.roof,s.paint)) (by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
    simp only [Prod.mk.injEq, Table.mk.injEq,imp_self])

def Table.sheet {M : ℕ} (s : Table k r M) : Sheet k r where
  bottom := s.bottom
  roof := s.roof
  paint n := if hn : n < M+1 then s.paint ⟨n,hn⟩ else none
  total b t := False.elim (s.erase ⟨b,t⟩)
  legal := by
    intro i n hn a b x y
    split at x <;> [skip; contradiction]
    split at y <;> [skip; contradiction]
    exact s.edges i ⟨n,by assumption⟩ ⟨k i*n,by assumption⟩ hn rfl a b x y

theorem agree_iff_table (m : I → ℕ) (x : I → Cell T) (M : ℕ) :
    Agree q k r m x M ↔ ∃ t : Table k r M, ∀ i, t.sheet.draw q (m i) = x i := by
  constructor
  · rintro ⟨s,g,f,e⟩
    let t : Table k r M :=
      ⟨s.bottom,s.roof,fun u => s.paint u.val,g,by
        intro i u v hu hv a b l z
        exact s.legal i u.val hu a b l (hv ▸ z)⟩
    have d : t.sheet = s := by
      have v : t.sheet.paint = s.paint := by
        funext n
        simp only [Table.sheet,t]
        split
        · rfl
        · exact (f n (by omega)).symm
      cases s
      exact (Sheet.mk.injEq ..).mpr ⟨rfl,rfl,v⟩
    exact ⟨t,by rw [d]; exact e⟩
  · rintro ⟨t,e⟩
    refine ⟨t.sheet,t.erase,?_,e⟩
    intro n hn
    exact dif_neg (by omega)

end RelayBoard
end

#print axioms RelayBoard.agree_of_linked
#print axioms RelayBoard.agree_iff_table

