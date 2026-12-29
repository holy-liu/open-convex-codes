import RelayProgression

/-! # Explicit finite progression cover for comparable address tuples

All constants here are uniform in the number of observations. A large
pivot makes the approximate scale relations on every pair exact on the
stride vector. Subtract as many copies as possible of that vector.
-/
namespace RelayBoard
variable {I J : Type} {k : J → ℕ} {q H : ℕ}

def strideBase (q H : ℕ) := q^4 * H.factorial
def strideBound (q H : ℕ) := strideBase q H * H
def startBound (q H : ℕ) := H * (q*q + 1 + strideBound q H) + H
def threshold (q H : ℕ) :=
  q*q + (H * (H * strideBase q H) + H * strideBase q H + H * (H * strideBase q H))

def ComparableAt (q : ℕ) (k : J → ℕ) (H x y : ℕ) :=
  ∃ u v, scale q k u ∧ scale q k v ∧ u ≤ H ∧ v ≤ H ∧ Nat.dist (u*x) (v*y) ≤ H

def Comparable (q : ℕ) (k : J → ℕ) (H : ℕ) (n : I → ℕ) :=
  ∀ i j, ComparableAt q k H (n i) (n j)

structure Regular (q : ℕ) (k : J → ℕ) (H : ℕ) (m d : I → ℕ) : Prop where
  above : ∀ i, q*q < m i
  small : ∀ i, m i ≤ startBound q H
  pos : ∀ i, 0 < d i
  step : ∀ i, d i ≤ strideBound q H
  period : ∀ i, q^4 ∣ d i
  link : ∀ i j, Linked q k (d i) (d j)

theorem Linked.parallel {m d : I → ℕ} {i j : I} (h : Linked q k (d i) (d j))
    (a : 0 < d i) (p : Parallel m d i j) : Linked q k (m i) (m j) := by
  obtain ⟨u,v,b,c,e⟩ := h
  refine ⟨u,v,b,c,?_⟩
  apply Nat.eq_of_mul_eq_mul_left a
  calc
    _ = (u*d i)*m i := by ring
    _ = (v*d j)*m i := by rw [e]
    _ = v*(d j*m i) := by ring
    _ = v*(d i*m j) := by rw [show d j*m i = d i*m j from p.symm]
    _ = _ := by ring

theorem prepare_stride (h : Separate q k) {n N : ℕ} (a : ComparableAt q k H n N) :
    ∃ d, 0 < d ∧ d ≤ strideBound q H ∧ q^4 ∣ d ∧
      Nat.dist (d*N) (n*strideBase q H) ≤ H*strideBase q H := by
  obtain ⟨u,v,l,r,b,c,e⟩ := a
  let P := strideBase q H
  let d := q^4 * (H.factorial/u) * v
  have f := Nat.dvd_factorial (l.pos h) b
  have t : u*d = P*v := by
    dsimp [d,P,strideBase]
    rw [← mul_assoc,← mul_assoc,mul_comm u (q^4),mul_assoc (q^4) u,Nat.mul_div_cancel' f]
  have pd : 0 < d := by
    have z := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos H) f) (l.pos h)
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.zero_lt_of_lt h.large) _) z) (r.pos h)
  refine ⟨d,pd,Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) c,
    dvd_mul_of_dvd_left (dvd_mul_right ..) _,?_⟩
  apply le_trans (Nat.le_mul_of_pos_left _ (l.pos h))
  rw [← Nat.dist_mul_left,← mul_assoc,t,show P*v*N = v*N*P by ring,
    ← mul_assoc u n, Nat.dist_mul_right, Nat.dist_comm (v*N)]
  exact Nat.mul_le_mul_right P e

theorem exact_ratio {a b x y u v N P : ℕ} (hu : u ≤ H) (hv : v ≤ H)
    (e : Nat.dist (u*x) (v*y) ≤ H)
    (p : Nat.dist (a*N) (x*P) ≤ H*P) (z : Nat.dist (b*N) (y*P) ≤ H*P)
    (big : H*(H*P) + H*P + H*(H*P) < N) : u*a = v*b := by
  have p1 : Nat.dist (u*a*N) (u*x*P) ≤ H*(H*P) := by
    rw [mul_assoc,mul_assoc,Nat.dist_mul_left]
    exact Nat.mul_le_mul hu p
  have p2 : Nat.dist (u*x*P) (v*y*P) ≤ H*P := by
    rw [Nat.dist_mul_right]
    exact Nat.mul_le_mul_right _ e
  have p3 : Nat.dist (v*y*P) (v*b*N) ≤ H*(H*P) := by
    rw [Nat.dist_comm, mul_assoc,mul_assoc,Nat.dist_mul_left]
    exact Nat.mul_le_mul hv z
  have bound := le_trans (Nat.dist.triangle_inequality (u*a*N) (v*y*P) (v*b*N))
    (Nat.add_le_add (le_trans (Nat.dist.triangle_inequality _ (u*x*P) _)
      (Nat.add_le_add p1 p2)) p3)
  rw [Nat.dist_mul_right] at bound
  apply Nat.eq_of_dist_eq_zero
  by_contra! g
  exact big.not_ge ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero g)).trans bound)

theorem direction [Nonempty I] (h : Separate q k) {n : I → ℕ} (a : Comparable q k H n)
    (big : ∀ i, threshold q H < n i) :
    ∃ d : I → ℕ, (∀ i, 0 < d i) ∧ (∀ i, d i ≤ strideBound q H) ∧
      (∀ i, q^4 ∣ d i) ∧ ∀ i j, ∃ u v, scale q k u ∧ scale q k v ∧
        u ≤ H ∧ v ≤ H ∧ u*d i = v*d j ∧ Nat.dist (u*n i) (v*n j) ≤ H := by
  obtain ⟨o⟩ := (inferInstance : Nonempty I)
  choose d p b e l using fun i => prepare_stride h (a i o)
  refine ⟨d,p,b,e,?_⟩
  intro i j
  obtain ⟨u,v,x,y,f,g,r⟩ := a i j
  exact ⟨u,v,x,y,f,g,exact_ratio f g r (l i) (l j) (by
    have z := big o; unfold threshold at z; omega),r⟩

theorem reduce_vector [Finite I] [Nonempty I] (n d : I → ℕ) (b : ℕ)
    (big : ∀ i, b ≤ n i) (pos : ∀ i, 0 < d i) :
    ∃ t m, n = along m d t ∧ (∀ i, b ≤ m i) ∧ ∃ j, m j < b + d j := by
  obtain ⟨j,h⟩ := Finite.exists_min (fun i => (n i - b) / d i)
  let t := (n j - b) / d j
  have le (i) : t * d i ≤ n i - b := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (h i)).trans (Nat.mul_div_le _ _)
  let m := fun i => n i - t*d i
  have eq (i) : n i = m i + t*d i := (Nat.sub_add_cancel ((le i).trans (Nat.sub_le ..))).symm
  refine ⟨t,m,funext eq,fun i => ?_,j,?_⟩
  · have := big i
    have := le i
    unfold m
    omega
  · have u : n j-b < d j*(t+1) := Nat.lt_mul_div_succ _ (pos j)
    rw [mul_add,mul_one,mul_comm (d j)] at u
    have := pos j
    unfold m
    omega

theorem progression_cover [Finite I] [Nonempty I] (h : Separate q k) {n : I → ℕ}
    (a : Comparable q k H n) (big : ∀ i, threshold q H < n i) :
    ∃ m d t, Regular q k H m d ∧ n = along m d t := by
  obtain ⟨d,p,b,f,c⟩ := direction h a big
  have g (i) : q*q+1 ≤ n i := by have z := big i; unfold threshold at z; omega
  obtain ⟨t,m,e,l,j,hj⟩ := reduce_vector n d _ g p
  refine ⟨m,d,t,⟨l,?_,p,b,f,?_⟩,e⟩
  · intro i
    obtain ⟨u,v,r,_,_,hv,y,z⟩ := c i j
    rw [e] at z
    unfold along at z
    rw [mul_add,mul_add,mul_left_comm u t,y,mul_left_comm v t,Nat.dist_add_add_right] at z
    have w : u*m i ≤ v*m j + H := by unfold Nat.dist at z; omega
    exact le_trans (Nat.le_mul_of_pos_left _ (r.pos h)) (w.trans
      (Nat.add_le_add_right (Nat.mul_le_mul hv
        (hj.le.trans (Nat.add_le_add_left (b j) _))) H))
  · intro i s
    obtain ⟨u,v,r,z,_,_,y,_⟩ := c i s
    exact ⟨u,v,r,z,y⟩

end RelayBoard

#print axioms RelayBoard.progression_cover

