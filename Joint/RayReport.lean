import RayCore
import OrdinaryComplete

/-! # Certified stopping times for univariate sign reports -/
open RealDec Polynomial
noncomputable section
namespace RayCore
theorem height_prim : Primrec height := by
  have a : Primrec Int.natAbs := (Primrec.nat_add.comp toN negN).of_eq (by intro z; omega)
  have g : Primrec₂ (fun _ : List ℤ => fun v : ℤ × ℕ => max v.1.natAbs v.2) :=
    Primrec₂.mk (Primrec.nat_max.comp (a.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) g

theorem bound_prim : Primrec bound := by
  have g : Primrec₂ (fun _ : List (List ℤ) => fun v : List ℤ × ℕ => max (height v.1) v.2) :=
    Primrec₂.mk (Primrec.nat_max.comp (height_prim.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  exact Primrec.succ.comp (Primrec.list_foldr Primrec.id (Primrec.const 0) g)

def value (p : List ℤ) (x : ℝ) := ground.up.ev ((),x) p

theorem value_nil (x : ℝ) : value [] x = 0 := by
  rw [value,RingData.up_ev,RingData.pol_nil,eval_zero]

theorem value_cons (z : ℤ) (p : List ℤ) (x : ℝ) :
    value (z::p) x = (z:ℝ) + x * value p x := by
  simp only [value,RingData.up_ev,RingData.pol_cons,eval_add,eval_C,eval_mul,eval_X]
  rfl

theorem horner_eq (p : List ℤ) (x : ℕ) : (horner p x:ℝ) = value p x := by
  induction p with
  | nil => simp [horner,value_nil]
  | cons a l ih =>
    rw [value_cons,← ih]
    simp only [horner,List.foldr_cons,Int.cast_add,Int.cast_mul,Int.cast_natCast]

/-- Zero, or uniformly separated from zero on a common closed ray. -/
theorem gap (p : List ℤ) {H : ℕ} (h : height p ≤ H) :
    (∀ x : ℝ, (H:ℝ)+1 ≤ x → value p x = 0) ∨
    (∀ x : ℝ, (H:ℝ)+1 ≤ x → 1 ≤ value p x) ∨
    (∀ x : ℝ, (H:ℝ)+1 ≤ x → value p x ≤ -1) := by
  induction p with
  | nil => exact Or.inl fun x _ => value_nil x
  | cons z p ih =>
    change max z.natAbs (height p) ≤ H at h
    obtain ⟨b,d⟩ := max_le_iff.mp h
    have l : -(H:ℝ) ≤ (z:ℝ) := by exact_mod_cast (show -(H:ℤ) ≤ z by omega)
    have u : (z:ℝ) ≤ (H:ℝ) := by exact_mod_cast (show z ≤ (H:ℤ) by omega)
    rcases ih d with e|e|e
    · rcases lt_trichotomy z 0 with g|g|g
      · have hz : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
        exact Or.inr (Or.inr (fun x a => by simpa only [value_cons,e x a,mul_zero,add_zero] using hz))
      · exact Or.inl (fun x a => by simp [value_cons,e x a,g])
      · have hz : (1:ℝ) ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
        exact Or.inr (Or.inl (fun x a => by simpa only [value_cons,e x a,mul_zero,add_zero] using hz))
    · right; left
      intro x a
      rw [value_cons]
      have xp : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) H]
      linarith only [l,a,mul_le_mul_of_nonneg_left (e x a) xp]
    · right; right
      intro x a
      rw [value_cons]
      have xp : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) H]
      linarith only [u,a,mul_le_mul_of_nonneg_left (e x a) xp]

theorem height_bound {p : List ℤ} {ps : List (List ℤ)} (a : p ∈ ps) :
    height p + 1 ≤ bound ps := by
  induction ps with
  | nil => simp at a
  | cons q r ih =>
    rcases List.mem_cons.mp a with rfl|a
    · exact Nat.add_le_add_right (le_max_left ..) _
    exact (ih a).trans (Nat.add_le_add_right (le_max_right ..) _)

theorem sign_fixed (p : List ℤ) {x y : ℝ}
    (hx : (height p:ℝ)+1 ≤ x) (hy : (height p:ℝ)+1 ≤ y) :
    sg (value p x) = sg (value p y) := by
  rcases gap p le_rfl with h|h|h
  · rw [h x hx,h y hy]
  · rw [sg_pos (by linarith [h x hx] : 0 < value p x),
      sg_pos (by linarith [h y hy] : 0 < value p y)]
  rw [sg_negval (by linarith [h x hx] : value p x < 0),
    sg_negval (by linarith [h y hy] : value p y < 0)]

theorem sign_cast (z : ℤ) : sg (z:ℝ) = sign z := by
  unfold sg sign
  simp only [Int.cast_pos, Int.cast_lt_zero]

theorem final_correct (ps : List (List ℤ)) (x : ℝ) (hx : (bound ps:ℝ) ≤ x) :
    RealDec.report ground.up ((),x) ps = finalReport ps := by
  apply List.map_congr_left
  intro p a
  have u : (height p:ℝ)+1 ≤ (bound ps:ℝ) := by exact_mod_cast height_bound a
  refine Prod.ext rfl ?_
  change sg (value p x) = sign (horner p (bound ps))
  rw [sign_fixed p (u.trans hx) u,← horner_eq,sign_cast]

end RayCore
end

#print axioms RayCore.bound_prim
#print axioms RayCore.final_correct

