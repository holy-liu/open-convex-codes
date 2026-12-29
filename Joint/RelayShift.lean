import RelayBoard

/-! # Simultaneous arithmetic separation of affine progressions

Translate all input addresses by a common parameter times their
respective strides. This permits independent insertions even when
the multipliers are composite. No theorem on prime gaps is needed.
-/
namespace RelayBoard
variable {I J : Type}

def Parallel (m d : I → ℕ) (i j : I) := d i * m j = d j * m i

theorem Parallel.refl (m d : I → ℕ) (i : I) : Parallel m d i i := rfl

theorem Parallel.symm {m d : I → ℕ} {i j : I} (h : Parallel m d i j) :
    Parallel m d j i := Eq.symm h

theorem Parallel.trans {m d : I → ℕ} {i j l : I} (a : Parallel m d i j)
    (b : Parallel m d j l) (hm : 0 < m j) : Parallel m d i l := by
  apply Nat.eq_of_mul_eq_mul_left hm
  calc
    m j * (d i * m l) = (d i * m j) * m l := by ring
    _ = (d j * m i) * m l := by rw [show d i * m j = d j * m i from a]
    _ = (d j * m l) * m i := by ring
    _ = (d l * m j) * m i := by rw [show d j * m l = d l * m j from b]
    _ = m j * (d l * m i) := by ring

theorem uniform_bound [Finite I] (a : I → ℕ) : ∃ B, ∀ i, a i ≤ B := by
  obtain ⟨B,hB⟩ := Finite.bddAbove_range a
  exact ⟨B,fun i => hB ⟨i,rfl⟩⟩

theorem common_multiple [Finite I] (a : I → ℕ) (ha : ∀ i, 0 < a i) :
    ∃ P, 0 < P ∧ ∀ i, a i ∣ P := by
  obtain ⟨B,hB⟩ := uniform_bound a
  exact ⟨B.factorial,Nat.factorial_pos B,fun i => Nat.dvd_factorial (ha i) (hB i)⟩

/-- Divisibility at an unintended sample would force equality of two
bounded cross-products modulo a strictly larger modulus. -/
theorem no_cross {a b u v t c : ℕ} (hu : u*b < c) (hv : v*a < c)
    (x : c ∣ a + t*u) (y : c ∣ b + t*v) : u*b = v*a := by
  have p : c ∣ (a + t*u)*v := dvd_mul_of_dvd_left x _
  have z : c ∣ (b + t*v)*u := dvd_mul_of_dvd_left y _
  rw [show (a+t*u)*v = t*u*v + v*a by ring] at p
  rw [show (b+t*v)*u = t*u*v + u*b by ring] at z
  have eq : (t*u*v + u*b) % c = (t*u*v + v*a) % c := by
    rw [Nat.mod_eq_zero_of_dvd p,Nat.mod_eq_zero_of_dvd z]
  have b1 : u*b ≡ v*a [MOD c] := Nat.ModEq.add_left_cancel' (t*u*v) eq
  exact (Nat.mod_eq_of_lt hu).symm.trans (Eq.trans b1 (Nat.mod_eq_of_lt hv))

structure Shift (k : J → ℕ) (m d : I → ℕ) (B t : ℕ) (c : I → ℕ) : Prop where
  big : B < t
  above : ∀ i, B < c i
  prime : ∀ i j, Nat.Coprime (c i) (k j)
  move : ∀ i, c i * m i = m i + t*d i
  same : ∀ i j, Parallel m d i j → c i = c j
  disjoint : ∀ i j, c i ∣ m j + t*d j → Parallel m d i j

theorem shift_exists [Finite I] [Finite J] (k : J → ℕ) (m d : I → ℕ)
    (hk : ∀ j, 0 < k j) (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (B : ℕ) :
    ∃ t c, Shift k m d B t c := by
  obtain ⟨K,hK,g⟩ := common_multiple k hk
  obtain ⟨P,hP,f⟩ := common_multiple m hm
  obtain ⟨D,b⟩ := uniform_bound (fun z : I × I => d z.1 * m z.2)
  let N := B+D+1
  let t := K*(P*N)
  let a := fun i => (P / m i) * d i * N
  let c := fun i => 1 + K*a i
  have hp (i) : 0 < P / m i := Nat.div_pos (Nat.le_of_dvd hP (f i)) (hm i)
  have lc (i) : N ≤ c i := by
    have hl : N ≤ a i := Nat.le_mul_of_pos_left _ (Nat.mul_pos (hp i) (hd i))
    exact (hl.trans (Nat.le_mul_of_pos_left _ hK)).trans (Nat.le_add_left ..)
  have mv (i) : c i * m i = m i + t*d i := by
    calc
      _ = m i + K * ((m i * (P / m i))*N) * d i := by unfold c a; ring
      _ = _ := by rw [Nat.mul_div_cancel' (f i)]
  have small (i j l) : d i * m j < c l := by
    have x : d i * m j ≤ D := b (i,j)
    exact lt_of_lt_of_le (by unfold N; omega) (lc l)
  refine ⟨t,c,?_,?_,?_,mv,?_,?_⟩
  · have ht : N ≤ t := (Nat.le_mul_of_pos_left _ hP).trans (Nat.le_mul_of_pos_left _ hK)
    unfold N at ht
    omega
  · intro i
    exact lt_of_lt_of_le (by unfold N; omega) (lc i)
  · intro i j
    apply Nat.Coprime.coprime_dvd_right (g j)
    exact (Nat.coprime_add_mul_left_left 1 K (a i)).mpr (Nat.coprime_one_left _)
  · intro i j e
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (hm i) (hm j))
    calc
      _ = (c i*m i)*m j := by ring
      _ = m i*m j + t*(d i*m j) := by rw [mv]; ring
      _ = m i*m j + t*(d j*m i) := by rw [show d i*m j = d j*m i from e]
      _ = (c j*m j)*m i := by rw [mv]; ring
      _ = _ := by ring
  · intro i j y
    apply no_cross (small i j i) (small j i i) _ y
    rw [← mv]
    exact dvd_mul_right _ _

end RelayBoard

#print axioms RelayBoard.shift_exists

