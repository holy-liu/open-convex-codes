import DelayedMock

/-! # Lifting a legal segment to the enlarged board -/
open GridCode.Board RelayBoard LocalGuard LocalReadout PathCodes UniformCodes
open scoped Classical
noncomputable section
namespace RelayReduction
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {q e N : ℕ}

theorem lift_segment {i : J} {a : ℕ → T} (h : Separate q k) (v : Segment k r i e N a) :
    Segment (RelayBoard.axis q k) (rules r) (some i) e N (fun n => wrap q n (a n)) := by
  have h1 : band q 0 1 := (band_zero ..).2 (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one h.large)
  have hb : band q 0 (k i ^ e) := (band_zero ..).2 (by
    intro d
    exact h.large.ne (Nat.eq_one_of_dvd_coprimes (h.cop i |>.pow_right e) (dvd_refl _) d).symm)
  refine ⟨⟨rfl,h1,_,by simp only [wrap,if_pos h1],v.first⟩,
    ⟨a (k i ^ e),if_pos hb,v.last⟩,?_⟩
  rintro (_|j) n hn b
  · have t := (RelayBoard.live (loose k a)).up h (n := n) (fun _ => trivial)
    simp only [Sheet.draw,Sheet.signal,RelayBoard.live,loose,true_or,and_true] at t
    exact t
  change horiz r j (wrap q n (a n)) (wrap q (k j*n) (a (k j*n)))
  simp only [horiz,wrap,band_scale (h.cop j)]
  refine ⟨id,id,?_⟩
  split
  · rintro _ _ l g
    cases l
    cases g
    exact v.edge _ _ hn b
  simp

theorem legal_known {U : Indexed.Family} (u : PairBoard.Device (Indexed.tests U))
    (h : Separate q u.k) (pos : 0 < e) :
    Segment (axes u q) (rules u.indexed) (mainSlot u) e (budget (Indexed.radius e))
      (known u q e) := lift_segment h (mock_segment u pos)

end RelayReduction
end
#print axioms RelayReduction.legal_known
