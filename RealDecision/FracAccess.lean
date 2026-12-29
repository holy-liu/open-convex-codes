import RealElim

/-! # Arithmetic on code pairs with totalized division -/
open scoped Classical
noncomputable section
namespace RealDec
abbrev Frac (D : Type) := D × D
variable {D Ω α : Type} [Primcodable D] [Primcodable α]

theorem sg_div (x y : ℝ) : sg (x/y) = sg x * sg y := by
  rw [div_eq_mul_inv,sg_mul]
  suffices sg y⁻¹ = sg y by rw [this]
  simp [sg]

theorem sg_neg_one (x : ℝ) : sg x = -1 ↔ x < 0 := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [h]
  · simp [h]
  simp [sg_pos h,not_lt.mpr h.le]

namespace RingData
variable (M : RingData D Ω)

def natural (n : ℕ) : D := (fun d => M.add d M.o)^[n] M.z

theorem natural_pr : Primrec M.natural := by
  have p : Primrec₂ (fun _ : ℕ => fun d : D => M.add d M.o) :=
    Primrec₂.mk (M.pa.comp Primrec.snd (Primrec.const M.o))
  exact (pr_iter p).comp (Primrec.const (0,M.z)) Primrec.id

@[simp] theorem ev_natural (w : Ω) (n : ℕ) : M.ev w (M.natural n) = n := by
  induction n with
  | zero => simp [natural,M.ez]
  | succ n ih =>
    unfold natural at *
    rw [Function.iterate_succ_apply',M.ea,ih,M.eo,Nat.cast_add,Nat.cast_one]

def value (w : Ω) (z : Frac D) := M.ev w z.1 / M.ev w z.2

def whole (d : D) : Frac D := (d,M.o)
theorem whole_pr : Primrec M.whole := Primrec.id.pair (Primrec.const M.o)

@[simp] theorem value_whole (w : Ω) (d : D) : M.value w (M.whole d) = M.ev w d := by
  simp [value,whole,M.eo]

def norm (x : Frac D) (w : Ω) := if M.ev w x.2 = 0 then M.whole M.z else x

theorem norm_access : Access M M.norm := by
  have t := Access.pure M (Primrec.id (α := Frac D))
  apply ((t.snd.readAt.eq (Access.const M 0)).branch (Access.const M (M.whole M.z)) t).congr
  intro x w
  simp [norm]

theorem norm_ne (x : Frac D) (w : Ω) : M.ev w (M.norm x w).2 ≠ 0 := by
  unfold norm
  split
  · simp [whole,M.eo]
  exact ‹_›

@[simp] theorem value_norm (x : Frac D) (w : Ω) : M.value w (M.norm x w) = M.value w x := by
  unfold norm
  split
  next h => simp [value,whole,M.ez,h]
  rfl

def cross (x y : Frac D) : Frac D :=
  (M.add (M.mul x.1 y.2) (M.mul y.1 x.2),M.mul x.2 y.2)

theorem cross_pr : Primrec₂ M.cross := by
  have x := Primrec.fst (α := Frac D) (β := Frac D)
  have y := Primrec.snd (α := Frac D) (β := Frac D)
  have a := Primrec.fst.comp x
  have b := Primrec.snd.comp x
  have c := Primrec.fst.comp y
  have d := Primrec.snd.comp y
  exact Primrec₂.mk ((M.pa.comp (M.pm.comp a d) (M.pm.comp c b)).pair (M.pm.comp b d))

def fadd (x y : Frac D) (w : Ω) := M.cross (M.norm x w) (M.norm y w)

@[simp] theorem value_fadd (w : Ω) (x y : Frac D) :
    M.value w (M.fadd x y w) = M.value w x + M.value w y := by
  rw [← M.value_norm x w,← M.value_norm y w]
  unfold fadd value cross
  simp only [M.ea,M.em]
  rw [div_add_div _ _ (M.norm_ne x w) (M.norm_ne y w)]
  ring

def fneg (x : Frac D) : Frac D := (M.neg x.1,x.2)
def fmul (x y : Frac D) : Frac D := (M.mul x.1 y.1,M.mul x.2 y.2)
def fdiv (x y : Frac D) : Frac D := M.fmul x (y.2,y.1)
def fsub (x y : Frac D) (w : Ω) := M.fadd x (M.fneg y) w

theorem fneg_pr : Primrec M.fneg := (M.pn.comp Primrec.fst).pair Primrec.snd

theorem fmul_pr : Primrec₂ M.fmul :=
  Primrec₂.mk ((M.pm.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (M.pm.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

theorem fdiv_pr : Primrec₂ M.fdiv :=
  Primrec₂.mk (M.fmul_pr.comp Primrec.fst
    ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)))

@[simp] theorem value_fneg (w : Ω) (x : Frac D) :
    M.value w (M.fneg x) = -M.value w x := by simp [value,fneg,M.en,neg_div]

@[simp] theorem value_fmul (w : Ω) (x y : Frac D) :
    M.value w (M.fmul x y) = M.value w x * M.value w y := by
  simp [value,fmul,M.em,div_mul_div_comm]

@[simp] theorem value_fdiv (w : Ω) (x y : Frac D) :
    M.value w (M.fdiv x y) = M.value w x / M.value w y := by
  simp [fdiv,value,fmul,M.em,div_eq_mul_inv]
  ring

@[simp] theorem value_fsub (w : Ω) (x y : Frac D) :
    M.value w (M.fsub x y w) = M.value w x - M.value w y := by
  simp [fsub,sub_eq_add_neg]

end RingData

namespace Access
variable {M : RingData D Ω} {x y : α → Ω → Frac D}

theorem fadd (h : Access M x) (k : Access M y) :
    Access M (fun a w => M.fadd (x a w) (y a w) w) :=
  (h.bind M.norm_access).bin (k.bind M.norm_access) M.cross_pr

theorem fsub (h : Access M x) (k : Access M y) :
    Access M (fun a w => M.fsub (x a w) (y a w) w) :=
  h.fadd (k.post M.fneg_pr)

theorem signValue (h : Access M x) :
    Access M (fun a w => sg (M.value w (x a w))) :=
  (h.fst.readAt.bin h.snd.readAt intMul).congr (by intros; simp [RingData.value,sg_div])

theorem feq (h : Access M x) (k : Access M y) :
    Access M (fun a w => decide (M.value w (x a w) = M.value w (y a w))) :=
  ((h.fsub k).signValue.eq (const M 0)).congr (by intros; simp [sub_eq_zero])

theorem flt (h : Access M x) (k : Access M y) :
    Access M (fun a w => decide (M.value w (x a w) < M.value w (y a w))) :=
  ((h.fsub k).signValue.eq (const M (-1))).congr (by intros; simp [sg_neg_one,sub_neg])

theorem fle (h : Access M x) (k : Access M y) :
    Access M (fun a w => decide (M.value w (x a w) ≤ M.value w (y a w))) :=
  (k.flt h).flip.congr (by intros; simp)

#print axioms fle
end Access
end RealDec
end
