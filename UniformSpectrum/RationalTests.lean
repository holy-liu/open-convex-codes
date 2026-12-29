import FracAccess

/-! # Uniform real tests on rational inputs and finitely many variables -/
open scoped Classical
noncomputable section
namespace RealDec

abbrev RQ := Frac ℤ
def valQ (r : RQ) : ℝ := ground.value () r

theorem valQ_eq (r : RQ) : valQ r = (r.1:ℝ) / r.2 := rfl
theorem rational (q : ℚ) : ∃ r : RQ, valQ r = q :=
  ⟨(q.num,q.den),by simp [valQ_eq,Rat.cast_def]⟩

theorem closeQ (x : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ r : RQ, dist (valQ r) x < ε := by
  obtain ⟨q,a,b⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
  obtain ⟨r,t⟩ := rational q
  refine ⟨r,?_⟩
  rw [t,Real.dist_eq,abs_lt]
  constructor <;> linarith

variable {D Ω α β I : Type} [Primcodable D] [Primcodable α] [Primcodable β]

def V (M : RingData D Ω) (f : α → Ω → ℝ) : Prop :=
  ∃ t : α → Ω → Frac D, Access M t ∧ ∀ a w, M.value w (t a w) = f a w

def Q (M : RingData D Ω) (P : α → Ω → Prop) : Prop :=
  Access M (fun a w => decide (P a w))

variable {M : RingData D Ω}
namespace Q
variable {P R : α → Ω → Prop}

theorem congr (h : Q M P) {T : α → Ω → Prop} (e : ∀ a w, P a w ↔ T a w) : Q M T :=
  (show P = T from funext fun a => funext fun w => propext (e a w)) ▸ h

theorem discrete {P : α → Prop} (M : RingData D Ω) (e : PrimrecPred P) :
    Q M (fun a _ => P a) := Access.pure M e.decide

theorem const (M : RingData D Ω) (p : Prop) : Q M (fun _ : α => fun _ => p) :=
  Access.const M (decide p)

theorem pre (h : Q M P) {u : β → α} (hu : Primrec u) : Q M (fun a w => P (u a) w) :=
  Access.pre h hu

theorem and (h : Q M P) (k : Q M R) : Q M (fun a w => P a w ∧ R a w) := by
  unfold Q at *
  apply (h.both k).congr
  intros
  exact decide_eq_decide.mpr Iff.rfl

theorem or (h : Q M P) (k : Q M R) : Q M (fun a w => P a w ∨ R a w) := by
  unfold Q at *
  apply (h.either k).congr
  intros
  exact decide_eq_decide.mpr Iff.rfl

theorem not (h : Q M P) : Q M (fun a w => ¬P a w) := by
  unfold Q at *
  apply h.flip.congr
  intros
  exact decide_eq_decide.mpr Iff.rfl

theorem imp (h : Q M P) (k : Q M R) : Q M (fun a w => P a w → R a w) :=
  (h.not.or k).congr (by intro a w; exact or_iff_not_imp_left.trans (by simp))

theorem allList {l : α → List β} (v : Primrec l) {P : α × β → Ω → Prop} (h : Q M P) :
    Q M (fun a w => ∀ b ∈ l a, P (a,b) w) := by
  unfold Q at *
  apply ((Access.pure M v).all h).congr
  intros
  exact decide_eq_decide.mpr Iff.rfl

theorem all [Finite I] {S : I → α → Ω → Prop} (h : ∀ i, Q M (S i)) :
    Q M (fun a w => ∀ i, S i a w) := by
  let _ := Fintype.ofFinite I
  suffices ∀ t : Finset I, Q M (fun a w => ∀ i ∈ t, S i a w) by simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using const (α := α) M True
  | insert i t _ ih => simpa using (h i).and ih

theorem bindReal {P : α → Ω × ℝ → Prop} (h : Q M.up P) :
    Q M (fun a w => ∀ t : ℝ, P a (w,t)) := Access.forall_real h

theorem closed {p : α → Prop} (h : Q ground (fun a _ => p a)) : PrimrecPred p :=
  conclude h

end Q

namespace V
variable {f g : α → Ω → ℝ}

theorem congr (h : V M f) (e : ∀ a w, f a w = g a w) : V M g :=
  (show f = g from funext fun a => funext (e a)) ▸ h

theorem pre (h : V M f) {u : β → α} (p : Primrec u) : V M (fun a w => f (u a) w) := by
  obtain ⟨t,b,e⟩ := h
  exact ⟨_,b.pre p,fun _ _ => e _ _⟩

theorem name (M : RingData D Ω) {x : α → D} (p : Primrec x) :
    V M (fun a w => M.ev w (x a)) :=
  ⟨_,Access.pure M (M.whole_pr.comp p),fun _ _ => M.value_whole _ _⟩

theorem var (M : RingData D Ω) (d : D) : V M (fun _ : α => fun w => M.ev w d) :=
  name M (Primrec.const d)

theorem nat (M : RingData D Ω) {n : α → ℕ} (p : Primrec n) :
    V M (fun a _ => (n a:ℝ)) :=
  (name M (M.natural_pr.comp p)).congr (fun _ _ => M.ev_natural _ _)

theorem zero (M : RingData D Ω) : V M (fun _ : α => fun _ => 0) :=
  (var M M.z).congr (fun _ _ => M.ez _)

theorem one (M : RingData D Ω) : V M (fun _ : α => fun _ => 1) :=
  (var M M.o).congr (fun _ _ => M.eo _)

theorem neg (h : V M f) : V M (fun a w => -f a w) := by
  obtain ⟨t,b,e⟩ := h
  exact ⟨_,b.post M.fneg_pr,by intros; simp [e]⟩

theorem add (h : V M f) (k : V M g) : V M (fun a w => f a w + g a w) := by
  obtain ⟨t,b,e⟩ := h
  obtain ⟨s,c,d⟩ := k
  exact ⟨_,b.fadd c,by intros; simp [e,d]⟩

theorem sub (h : V M f) (k : V M g) : V M (fun a w => f a w - g a w) :=
  (h.add k.neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)

theorem mul (h : V M f) (k : V M g) : V M (fun a w => f a w * g a w) := by
  obtain ⟨t,b,e⟩ := h
  obtain ⟨s,c,d⟩ := k
  exact ⟨_,b.bin c M.fmul_pr,by intros; simp [e,d]⟩

theorem div (h : V M f) (k : V M g) : V M (fun a w => f a w / g a w) := by
  obtain ⟨t,b,e⟩ := h
  obtain ⟨s,c,d⟩ := k
  exact ⟨_,b.bin c M.fdiv_pr,by intros; simp [e,d]⟩

theorem int (M : RingData D Ω) {n : α → ℤ} (p : Primrec n) :
    V M (fun a _ => (n a:ℝ)) := by
  apply ((nat M (toN.comp p)).sub (nat M (negN.comp p))).congr
  intro a w
  have e : ((n a).toNat:ℤ) - (-n a).toNat = n a := by omega
  exact_mod_cast e

theorem rat (M : RingData D Ω) {r : α → RQ} (p : Primrec r) :
    V M (fun a _ => valQ (r a)) :=
  (int M (Primrec.fst.comp p)).div (int M (Primrec.snd.comp p))

theorem sum [Fintype I] {u : I → α → Ω → ℝ} (h : ∀ i, V M (u i)) :
    V M (fun a w => ∑ i, u i a w) := by
  suffices ∀ t : Finset I, V M (fun a w => ∑ i ∈ t, u i a w) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using zero (α := α) M
  | insert i t e ih => simpa [e] using (h i).add ih

theorem lt (h : V M f) (k : V M g) : Q M (fun a w => f a w < g a w) := by
  obtain ⟨t,b,e⟩ := h
  obtain ⟨s,c,d⟩ := k
  apply (b.flt c).congr
  intros
  apply decide_eq_decide.mpr
  simp [e,d]

theorem le (h : V M f) (k : V M g) : Q M (fun a w => f a w ≤ g a w) :=
  (k.lt h).not.congr (by intros; simp)

theorem eq (h : V M f) (k : V M g) : Q M (fun a w => f a w = g a w) :=
  ((h.le k).and (k.le h)).congr (by intros; exact le_antisymm_iff.symm)

theorem ball (h : V M f) (k : V M g) {e : α → Ω → ℝ} (v : V M e) :
    Q M (fun a w => dist (f a w) (g a w) < e a w) :=
  ((v.neg.lt (h.sub k)).and ((h.sub k).lt v)).congr (by intros; rw [Real.dist_eq,abs_lt])

#print axioms rat
#print axioms ball
end V
end RealDec
end
