import FullImage

/-! # A bounded test with real quantification for the entire joint word -/
open Filter GridCode GridCode.Board GridCode.Pen GridCode.Model LocalReadout Set FullImage
open scoped Classical
noncomputable section
namespace LastTest

def cut (v : Space) (t : ℝ) := 0 < 2*Y v + Z v - 2*(t+1)^2 * W v

theorem between {v : Space} {a t b : ℝ} (a0 : 0 ≤ a) (lo : a ≤ t) (hi : t ≤ b) :
    cut v t = cut v a ∨ cut v t = cut v b := by
  have x : 2*(a+1)^2 ≤ 2*(t+1)^2 := by gcongr
  have y : 2*(t+1)^2 ≤ 2*(b+1)^2 := by
    have : 0 ≤ t := a0.trans lo
    gcongr
  by_cases w : 0 ≤ W v
  · have e := mul_le_mul_of_nonneg_right x w
    have g := mul_le_mul_of_nonneg_right y w
    by_cases h : cut v t
    · exact Or.inl (propext (iff_of_true h (by unfold cut at *; linarith)))
    exact Or.inr (propext (iff_of_false h (by unfold cut at *; linarith)))
  have e := mul_le_mul_of_nonpos_right x (le_of_not_ge w)
  have g := mul_le_mul_of_nonpos_right y (le_of_not_ge w)
  by_cases h : cut v t
  · exact Or.inr (propext (iff_of_true h (by unfold cut at *; linarith)))
  exact Or.inl (propext (iff_of_false h (by unfold cut at *; linarith)))

variable {J T : Type} {k : J → ℕ} {r : Rules J T}
variable (s : Size k) (S : TestSet) (i : J) (f : Slice.Tri → Large)
def word (e : ℕ) (a : Run k r) (t : ℝ) (x : Slice.Tri) : Joint J T S e :=
  (fun l => match l with
    | none => cut (f x).1.1 t
    | some z => mainWord s S a (f x) z, slots s i f e x)

theorem agrees (e : ℕ) (a : Run k r) (m : ℕ) (t : ℝ) (x : Slice.Tri)
    (h : cut (f x).1.1 t = cut (f x).1.1 m) :
    word s S i f e a t x = whole s S i f e a m x := by
  refine Prod.ext ?_ rfl
  funext l
  cases l with
  | some => rfl
  | none => exact h

/-- Eliminate the unbounded integer threshold. The order of real
quantifiers permits the witnessing spatial point to move with the roof. -/
theorem real_test [Finite J] [Finite T] (e n : ℕ) (a : Run k r) (w : Joint J T S e) :
    w ∈ interiorCode s S i f e n a ↔
      ∀ M : ℝ, ∃ t : ℝ, M ≤ t ∧ ∃ x ∈ box f n, word s S i f e a t x = w := by
  constructor
  · intro hw M
    obtain ⟨N,large⟩ := exists_nat_gt M
    obtain ⟨m,hm,x,hx,h⟩ := ((eventually_ge_atTop N).and
      (show ∀ᶠ t in atTop, w ∈ whole s S i f e a t '' box f n from hw)).exists
    exact ⟨m,large.le.trans (by exact_mod_cast hm),x,hx,(agrees s S i f e a m m x rfl).trans h⟩
  intro h
  obtain ⟨N,agree⟩ := eventually_atTop.mp (steady s S i f e n a)
  obtain ⟨t,ht,x,hx,eq⟩ := h N
  obtain ⟨m,hm⟩ := exists_nat_gt t
  have nm : N ≤ m := by exact_mod_cast ht.trans hm.le
  rcases between (v := (f x).1.1) (Nat.cast_nonneg N) ht hm.le with e₁ | e₂
  · rw [agree N le_rfl]
    exact ⟨x,hx,(agrees s S i f e a N t x e₁).symm.trans eq⟩
  rw [agree m nm]
  exact ⟨x,hx,(agrees s S i f e a m t x e₂).symm.trans eq⟩

def query (n : ℕ) (c : ℕ → T) (t : T) (x y : ℝ) : Prop :=
  x ≤ 2*((n:ℝ)+2) ∧ 1/2 < x ∧ (∀ m ≤ budget n, chord m x < y) ∧
  (∀ m ≤ budget n, 1 ≤ m → c m ≠ t → tangent m x < y)

theorem query_eq {n : ℕ} {p : Space} (h : CrossReadout.Box n p)
    (j : Shift) (w : 0 < j.ww p) (c : ℕ → T) (t : T) {a b x y : ℝ}
    (ha : 1 ≤ a) (hb : a ≤ b) (hx : j.xx p / j.ww p / a = x)
    (hy : 1/2 < x → y ≤ j.yy p / j.ww p / b) :
    Color c t x y ↔ query n c t x y := by
  constructor
  · intro v
    have l := CrossReadout.limit h j w ha hb hx (hy v.1.1) v.1
    exact ⟨l,(truncate c t l).mp v⟩
  exact fun v => (truncate c t v.1).mpr v.2

def finiteField (n : ℕ) (d : Width) (a b : ℝ) (c : ℕ → T) (t : T) (x y : ℝ) :=
  query n c t (x/a) (y/b-1/100+d.e)

theorem shade_query {p : Space} {n : ℕ} (h : CrossReadout.Box n p) (j : Shift)
    (d : Width) (c : ℕ → T) (t : T) {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) :
    shade (CrossReadout.test d a b c t) j p ↔ shade (finiteField n d a b c t) j p :=
  and_congr_right fun w => query_eq h j w c t ha hb rfl (fun _ => by linarith [d.small])

def thinField (n : ℕ) (d : Width) (mid : Bool) (x y : ℝ) :=
  query n (fun _ => true) true x ((if mid then y-2*x-1 else y)-1/100+d.e)

theorem shade_thin {p : Space} {n : ℕ} (h : CrossReadout.Box n p) (j : Shift)
    (d : Width) (mid : Bool) :
    shade (if mid then Tmid d else Thin d) j p ↔ shade (thinField n d mid) j p := by
  apply and_congr_right
  intro w
  let x := j.xx p / j.ww p
  let y := j.yy p / j.ww p
  let z := (if mid then y-2*x-1 else y)-1/100+d.e
  have a : j.xx p / j.ww p / 1 = x := div_one _
  have b : 1/2 < x → z ≤ j.yy p / j.ww p / 1 := by
    intro hx
    rw [div_one]
    change z ≤ y
    unfold z
    split <;> linarith [d.small]
  have t := query_eq h j w (fun _ => true) true le_rfl le_rfl a b
  cases mid <;> simpa [Color,Thin,Tmid,thinField,z,x,y] using t

open CrossReadout in
def baseCheck (n : ℕ) (c : ℕ → T) : Name J T → Board.Field
  | .inl (.inl b) => thinField n s.d b
  | .inl (.inr none) => Exceptional
  | .inl (.inr (some j)) => Emid (k j)
  | .inr (t,none) => finiteField n s.d 1 1 c t
  | .inr (t,some (j,false)) => finiteField n s.d 1 ((k j:ℝ)^2) c t
  | .inr (t,some (j,true)) => finiteField n s.d (k j) ((k j:ℝ)^2) c t

def flagCheck (n e : ℕ) : Option Bool → Board.Field
  | none => finiteField n s.d 1 1 (flag k i e) true
  | some false => finiteField n s.d 1 ((k i:ℝ)^2) (flag k i e) true
  | some true => finiteField n s.d (k i) ((k i:ℝ)^2) (flag k i e) true

theorem check_main {p : Space} {n : ℕ} (h : CrossReadout.Box n p) (j : Shift)
    (a : Run k r) : ∀ l, shade (mainField s a l) j p ↔ shade (baseCheck s n a.val l) j p
  | .inl (.inl false) => shade_thin h j s.d false
  | .inl (.inl true) => shade_thin h j s.d true
  | .inl (.inr none) => Iff.rfl
  | .inl (.inr (some _)) => Iff.rfl
  | .inr (t,none) => by
    simpa only [shade,CrossReadout.test,div_one,mainField,baseCheck] using
      shade_query h j s.d a.val t le_rfl le_rfl
  | .inr (t,some (l,false)) => by
    simpa only [shade,CrossReadout.test,div_one,mainField,baseCheck,rise] using
      shade_query h j s.d a.val t le_rfl (one_le_pow₀ (s.lo l) (n := 2))
  | .inr (t,some (l,true)) =>
    shade_query h j s.d a.val t (s.lo l) (by nlinarith [s.lo l])

theorem check_slot {p : Space} {n : ℕ} (h : CrossReadout.Box n p) (j : Shift)
    (e : ℕ) : ∀ l, shade (slotField s i e l) j p ↔ shade (flagCheck s i n e l) j p
  | none => by
    simpa only [shade,CrossReadout.test,div_one,slotField,flagCheck] using
      shade_query h j s.d (flag k i e) true le_rfl le_rfl
  | some false => by
    simpa only [shade,CrossReadout.test,div_one,slotField,flagCheck,rise] using
      shade_query h j s.d (flag k i e) true le_rfl (one_le_pow₀ (s.lo i) (n := 2))
  | some true => shade_query h j s.d (flag k i e) true (s.lo i) (by nlinarith [s.lo i])

def finiteWord (e n : ℕ) (c : ℕ → T) (t : ℝ) (x : Slice.Tri) : Joint J T S e :=
  (fun l => match l with
    | none => cut (f x).1.1 t
    | some (.inl (z,b)) => Sign b (z.val (f x))
    | some (.inr (z,j)) => shade (baseCheck s n c z) j (f x).1.1,
    fun z l => shade (flagCheck s i n z.val l.1) l.2 (f x).1.1)

theorem finite_eq (e n : ℕ) (a : Run k r) (c : ℕ → T)
    (eq : ∀ m ≤ budget n, a.val m = c m) (t : ℝ) {x : Slice.Tri} (h : x ∈ box f n) :
    word s S i f e a t x = finiteWord s S i f e n c t x := by
  apply Prod.ext
  · funext l
    rcases l with _|⟨z,b⟩|⟨z,j⟩
    · rfl
    · rfl
    apply propext
    apply (check_main s h j a z).trans
    have same (u v : ℝ) (b : T) : finiteField n s.d u v a.val b = finiteField n s.d u v c b := by
      funext X Y
      apply propext
      exact and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => forall_congr' fun m => forall_congr' fun le => by rw [eq m le]
    change _ ↔ shade (baseCheck s n c z) j (f x).1.1
    rcases z with ((_ | (_|_)) | ⟨v,_ | ⟨j,b⟩⟩)
    · rfl
    · rfl
    · rfl
    · simp only [baseCheck,same]
    cases b <;> simp only [baseCheck,same]
  funext z l
  exact propext (check_slot s i h l.2 z.val l.1)

/-- A finite word test over the reals and the fixed exterior table.
All remaining quantifiers in query are bounded by budget n. -/
theorem decision [Finite J] [Finite T] (e n : ℕ) (a : Run k r) (c : ℕ → T)
    (eq : ∀ m ≤ budget n, a.val m = c m) (A : Set (Outer J T S)) (w : Joint J T S e) :
    w ∈ candidate s S i f A e n a ↔
      (∀ M : ℝ, ∃ t : ℝ, M ≤ t ∧ ∃ x ∈ box f n, finiteWord s S i f e n c t x = w) ∨
      w ∈ FullImage.lift S e '' A := by
  unfold candidate
  rw [mem_union,real_test]
  apply or_congr_left
  apply forall_congr'
  intro M
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  rw [finite_eq s S i f e n a c eq t hx]

#print axioms real_test
#print axioms decision
end LastTest
end

