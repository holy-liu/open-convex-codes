import RelayRealise

/-! # One finite test for a whole progression of sample addresses -/
open GridCode.Board
open scoped Classical
noncomputable section
namespace RelayBoard
variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {q : ℕ}

/-- Partial pullback along a positive rational dilation. Only paint
whose argument stays integral has to be retained. -/
def Sheet.pull (s : Sheet k r) (e : s.simple) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Sheet k r where
  bottom := s.bottom
  roof := s.roof
  paint n := if v ∣ u*n then s.paint (u*n/v) else none
  legal := by
    intro i n hn a b x y
    split at x <;> [skip; contradiction]
    next h =>
      have z : v ∣ u * (k i*n) := by
        rw [mul_left_comm]
        exact dvd_mul_of_dvd_right h _
      rw [if_pos z,mul_left_comm u (k i),Nat.mul_div_assoc _ h] at y
      exact s.legal i _ (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hu hn) h) hv) a b x y
  total x y := False.elim (e ⟨x,y⟩)

variable {u v m n : ℕ}

theorem Sheet.pulled (s : Sheet k r) (e : s.simple) (hu : 0 < u) (hv : 0 < v)
    {M : ℕ} (h : s.bounded M) : (s.pull e hu hv).bounded (v*M) := by
  intro n hn
  by_cases a : v ∣ u*n
  · have lt : M < u*n/v := by
      by_contra! w
      have d := Nat.mul_le_mul_left v w
      rw [Nat.mul_div_cancel' a] at d
      exact hn.not_ge ((Nat.le_mul_of_pos_left n hu).trans d)
    simp only [pull,if_pos a,h _ lt]
  exact if_neg a

theorem Sheet.read_pull (s : Sheet k r) (e : s.simple) (hu : 0 < u) (hv : 0 < v)
    (a : u*m = v*n) : (s.pull e hu hv).paint m = s.paint n := by
  simp only [pull,a,if_pos (dvd_mul_right v n),Nat.mul_div_cancel_left _ hv]

theorem Sheet.signal_pull (s : Sheet k r) (e : s.simple) (hu : 0 < u) (hv : 0 < v)
    (a : u*m = v*n) {z : ℕ} (b : z ∣ m) (c : z ∣ n) :
    (s.pull e hu hv).signal (m/z) ↔ s.signal (n/z) := by
  have t : u*(m/z) = v*(n/z) := by rw [← Nat.mul_div_assoc _ b,a,Nat.mul_div_assoc _ c]
  simp only [signal, s.read_pull e hu hv t]
  rfl

theorem band_mod (b : m ≡ n [MOD q^4]) {z : ℕ} (h : z ≤ 3) :
    band q z m ↔ band q z n :=
  and_congr (b.dvd_iff (pow_dvd_pow _ (by omega : z ≤ 4)))
    (not_congr (b.dvd_iff (pow_dvd_pow _ (by omega : z+1 ≤ 4))))

theorem Sheet.draw_pull (s : Sheet k r) (e : s.simple) (hu : 0 < u) (hv : 0 < v)
    (h : Separate q k) (a : u*m = v*n) (b : m ≡ n [MOD q^4]) (x : q*q < m)
    (y : q*q < n) : (s.pull e hu hv).draw q m = s.draw q n := by
  have aq := h.large
  have qb : q ≤ q*q := Nat.le_mul_of_pos_left _ (by omega)
  have z (i) (hi : i ≤ 3) := band_mod b hi
  simp only [draw,Cell.mk.injEq,z 0 (by decide),z 1 (by decide),z 2 (by decide),z 3 (by decide)]
  refine ⟨propext (by omega),propext (by omega),propext (by omega),rfl,?_,?_,rfl,?_⟩
  · apply propext
    apply and_congr_right
    intro d
    exact s.signal_pull e hu hv a (by simpa using ((z 1 (by decide)).mpr d).1)
      (by simpa using d.1)
  · apply propext
    apply and_congr_right
    intro d
    exact s.signal_pull e hu hv a (by simpa [sq] using ((z 2 (by decide)).mpr d).1)
      (by simpa [sq] using d.1)
  rw [s.read_pull e hu hv a]

def along (m d : I → ℕ) (t : ℕ) := fun i => m i + t*d i

theorem same_parallel (m d : I → ℕ) (t : ℕ) (i j : I) :
    Parallel (along m d t) d i j ↔ Parallel m d i j := by
  unfold Parallel along
  simp only [mul_add]
  rw [show d i * (t*d j) = d j * (t*d i) by ring,add_left_inj]

theorem proportional {m d : I → ℕ} {i j : I} (a : Parallel m d i j) (t : ℕ) :
    along m d t i * m j = m i * along m d t j := by
  unfold along
  rw [add_mul,mul_add,mul_assoc t,show d i*m j = d j*m i from a]
  ring

theorem feasible_progression (h : Separate q k) {m d : I → ℕ} {x : I → Cell T}
    (hm : ∀ i, q*q < m i) (period : ∀ i, q^4 ∣ d i) (t : ℕ) :
    Feasible q k r (along m d t) d x ↔ Feasible q k r m d x := by
  have hn (i) : q*q < along m d t i := lt_of_lt_of_le (hm i) (Nat.le_add_right ..)
  have cm (i) : along m d t i ≡ m i [MOD q^4] := by
    have f := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (period i) t)
    simpa [along] using f.add_left (m i)
  have p (i) := Nat.zero_lt_of_lt (hm i)
  have w (i) := Nat.zero_lt_of_lt (hn i)
  constructor
  · intro b i
    obtain ⟨s,e,⟨M,o⟩,u⟩ := b i
    refine ⟨s.pull e (w i) (p i),e,⟨_,s.pulled e _ _ o⟩,?_⟩
    intro j a
    rw [s.draw_pull e (w i) (p i) h (proportional a t) (cm j).symm (hm j) (hn j)]
    exact u j ((same_parallel ..).mpr a)
  · intro b i
    obtain ⟨s,e,⟨M,o⟩,u⟩ := b i
    refine ⟨s.pull e (p i) (w i),e,⟨_,s.pulled e _ _ o⟩,?_⟩
    intro j a
    have z := (same_parallel ..).mp a
    rw [s.draw_pull e (p i) (w i) h (proportional z t).symm (cm j) (hn j) (hm j)]
    exact u j z

end RelayBoard
end

#print axioms RelayBoard.feasible_progression

