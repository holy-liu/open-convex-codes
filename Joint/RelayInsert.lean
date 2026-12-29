import RelayFinite

/-! # Inserting finite sheets without changing the initial segment -/
open GridCode.Board
open scoped Classical
noncomputable section
namespace RelayBoard
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {q c n : ℕ}

theorem Separate.all (h : Separate q k) (j : Option J) : 0 < axis q k j := by
  cases j with
  | none => exact Nat.zero_lt_of_lt h.large
  | some i => exact h.pos i

/-- A copy with paint restricted to the multiples of the new factor. -/
def Sheet.expand (s : Sheet k r) (e : s.simple) (c : ℕ) : Sheet k r where
  bottom := s.bottom
  roof := s.roof
  paint n := if c ∣ n then s.paint (n/c) else none
  legal := by
    intro i n hn x y a b
    by_cases g : c ∣ n
    · have f : c ∣ k i*n := dvd_mul_of_dvd_right g _
      rw [if_pos g] at a
      rw [if_pos f,Nat.mul_div_assoc _ g] at b
      have pc : 0 < c := Nat.pos_of_ne_zero (by
        intro z
        simp [z,hn.ne'] at g)
      exact s.legal i (n/c) (Nat.div_pos (Nat.le_of_dvd hn g) pc) _ _ a b
    · simp [g] at a
  total x y := False.elim (e ⟨x,y⟩)

theorem Sheet.expanded (s : Sheet k r) (e : s.simple) {M : ℕ} (h : s.bounded M)
    (c : ℕ) : (s.expand e c).bounded (c*M) := by
  intro n hn
  by_cases hc : c ∣ n
  · have gt : M < n/c := by
      by_contra! z
      have le := Nat.mul_le_mul_left c z
      rw [Nat.mul_div_cancel' hc] at le
      exact hn.not_ge le
    simp only [expand,if_pos hc,h _ gt]
  simp only [expand,if_neg hc]

theorem Sheet.signal_expand (s : Sheet k r) (e : s.simple) (hc : 0 < c) (n : ℕ) :
    (s.expand e c).signal (c*n) ↔ s.signal n := by
  simp only [signal,expand,if_pos (dvd_mul_right c n),Nat.mul_div_cancel_left _ hc]

theorem Sheet.draw_expand (s : Sheet k r) (e : s.simple) (h : Separate q k)
    (co : Nat.Coprime c q) (hc : 0 < c) (hn : q*q < n) :
    (s.expand e c).draw q (c*n) = s.draw q n := by
  have aq := h.large
  have qb : q ≤ q*q := Nat.le_mul_of_pos_left _ (by omega)
  have cn : n ≤ c*n := Nat.le_mul_of_pos_left _ hc
  simp only [draw,band_scale co.symm,Cell.mk.injEq]
  refine ⟨propext (by omega),propext (by omega),propext (by omega),rfl,?_,?_,rfl,?_⟩
  · apply propext
    apply and_congr_right
    intro f
    have d : q ∣ n := by simpa using f.1
    rw [Nat.mul_div_assoc _ d]
    exact s.signal_expand e hc _
  · apply propext
    apply and_congr_right
    intro f
    have d : q*q ∣ n := by simpa [sq] using f.1
    rw [Nat.mul_div_assoc _ d]
    exact s.signal_expand e hc _
  · simp only [expand,if_pos (dvd_mul_right c n),Nat.mul_div_cancel_left _ hc]

def hit (c n : ℕ) : Prop := 0 < n ∧ c ∣ n

theorem hit_step (h : Separate q k) (co : ∀ j, Nat.Coprime c (axis q k j))
    (j : Option J) (n : ℕ) : hit c (axis q k j * n) ↔ hit c n := by
  simp [hit,(co j).dvd_mul_left,h.all j]

theorem miss (hn : n < c) : ¬ hit c n := fun a => hn.not_ge (Nat.le_of_dvd a.1 a.2)

def Layout.put (L : Layout q k r) (h : Separate q k) (s : Sheet k r) (e : s.simple)
    (hc : 1 < c) (co : ∀ j, Nat.Coprime c (axis q k j)) : Layout q k r where
  which n := if hit c n then s.expand e c else L.which n
  same := by
    intro j n
    simp only [hit_step h co, L.same]
  start := by
    simp only [if_neg (miss hc)]
    exact L.start

theorem Layout.untouched (L : Layout q k r) (h : Separate q k) (s : Sheet k r) (e : s.simple)
    (hc : 1 < c) (co : ∀ j, Nat.Coprime c (axis q k j)) (a : ¬ hit c n) :
    (L.put h s e hc co).which n = L.which n := if_neg a

theorem Layout.placed (L : Layout q k r) (h : Separate q k) (s : Sheet k r) (e : s.simple)
    (hc : 1 < c) (co : ∀ j, Nat.Coprime c (axis q k j)) (hn : q*q < n) :
    ((L.put h s e hc co).run h).val (c*n) = s.draw q n := by
  have pc := Nat.zero_lt_of_lt hc
  have hh : hit c (c*n) := ⟨Nat.mul_pos pc (Nat.zero_lt_of_lt hn),dvd_mul_right ..⟩
  simp only [run, put, if_pos hh]
  exact s.draw_expand e h (co none) pc hn

/-- An insertion history of finitely many bounded sheets. -/
inductive Extension (h : Separate q k) (L : Layout q k r) : Layout q k r → Prop
  | refl : Extension h L L
  | put {V : Layout q k r} {s : Sheet k r} {c M : ℕ}
      (prev : Extension h L V) (e : s.simple) (b : s.bounded M)
      (hc : 1 < c) (co : ∀ j, Nat.Coprime c (axis q k j)) :
      Extension h L (V.put h s e hc co)

theorem Extension.trans {h : Separate q k} {L V W : Layout q k r}
    (a : Extension h L V) (b : Extension h V W) : Extension h L W := by
  induction b with
  | refl => exact a
  | put _ e g hc co ih => exact ih.put e g hc co

theorem Extension.same {h : Separate q k} {L V : Layout q k r} (a : Extension h L V)
    (b : Reach (axis q k) n) : (V.run h).val n = (L.run h).val n := by
  have cut (W : Layout q k r) : W.which n = W.which 1 := by
    induction b with
    | start => rfl
    | step j _ ih => exact (W.same j _).trans ih
  have key : V.which 1 = L.which 1 := by
    induction a with
    | refl => rfl
    | put _ _ _ hc _ ih => exact (Layout.untouched _ _ _ _ _ _ (miss hc)).trans ih
  simp only [Layout.run,cut V,cut L,key]

end RelayBoard
end

#print axioms RelayBoard.Layout.placed
#print axioms RelayBoard.Extension.same

