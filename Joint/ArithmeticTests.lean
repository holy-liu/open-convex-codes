import ArithmeticTerms

/-! # Boolean tests and an unbounded natural parameter -/
open RealDec
namespace RealEngine

def checkSign (a : E) (f : ℤ → Bool) : Program := do
  let p ← a.compile
  let s ← Tree.read p.1
  pure (f s)

def lt (a b : E) := checkSign (b-a) (fun s => decide (0 < s))
def eq (a b : E) := checkSign (b-a) (fun s => decide (s = 0))
def yes (b : Bool) : Program := pure b
def inv (f : Program) : Program := (!·) <$> f
def le (a b : E) := inv (lt b a)
def conj (p q : Program) := p.both (fun _ => q)
def disj (p q : Program) := p.either (fun _ => q)
def iffB (p q : Program) := p >>= fun b => if b then q else inv q
def isB (p : Program) (b : Bool) := if b then p else inv p

def test (p : Program) (n : ℕ) := atNat (collapse p) n
def stop (p : Program) := (future (collapse p)).1
def someNat (p : Program) :=
  let q := collapse p
  let z := future q
  z.2 || (List.range z.1).any (atNat q)

abbrev XYZ := ℝ × ℝ × ℝ

noncomputable section
def atE (t : ℝ) (x : XYZ) := E.val t x.1 x.2.1 x.2.2
def atP (t : ℝ) (x : XYZ) (p : Program) := holds p t x.1 x.2.1 x.2.2
variable (t : ℝ) (x : XYZ)

theorem checkSign_ok (a : E) (f : ℤ → Bool) :
    atP t x (checkSign a f) ↔ f (sg (atE t x a)) = true := by
  have c := E.compile_ok t x.1 x.2.1 x.2.2 a
  unfold atP holds
  rw [checkSign,Tree.run_bind,Tree.run_bind,Tree.run_read,Tree.run_pure]
  change f (sg (E.ev t x.1 x.2.1 x.2.2 (Tree.run (E.observe t x.1 x.2.1 x.2.2)
    a.compile).1)) = _ ↔ _
  rw [c.2,sg_mul,sg_pos c.1,mul_one]
  rfl

@[simp] theorem at_lt (a b : E) : atP t x (lt a b) ↔ atE t x a < atE t x b := by
  rw [lt,checkSign_ok,decide_eq_true_eq]
  unfold atE
  rw [E.val_sub,← sub_pos (a := E.val _ _ _ _ b)]
  generalize E.val _ _ _ _ b - E.val _ _ _ _ a = r
  unfold sg
  split_ifs <;> simp_all

@[simp] theorem at_eq (a b : E) : atP t x (eq a b) ↔ atE t x a = atE t x b := by
  rw [eq,checkSign_ok,decide_eq_true_eq,sg_eq_zero]
  unfold atE
  rw [E.val_sub,sub_eq_zero,eq_comm]

@[simp] theorem at_yes (b : Bool) : atP t x (yes b) ↔ b = true := Iff.rfl

@[simp] theorem at_inv (f : Program) : atP t x (inv f) ↔ ¬atP t x f := by
  simp [inv,atP,holds]

@[simp] theorem at_le (a b : E) : atP t x (le a b) ↔ atE t x a ≤ atE t x b := by
  rw [le,at_inv,at_lt,not_lt]

@[simp] theorem at_conj (p q : Program) : atP t x (conj p q) ↔ atP t x p ∧ atP t x q := by
  simp [conj,atP,holds]

@[simp] theorem at_disj (p q : Program) : atP t x (disj p q) ↔ atP t x p ∨ atP t x q := by
  simp [disj,atP,holds]

@[simp] theorem at_iff (p q : Program) : atP t x (iffB p q) ↔ (atP t x p ↔ atP t x q) := by
  simp only [iffB,atP,holds,Tree.run_bind,inv]
  cases Tree.run (sign RealDec.ground.up.up.up.up (((((),t),x.1),x.2.1),x.2.2)) p <;> simp

@[simp] theorem at_is (p : Program) (b : Bool) : atP t x (isB p b) ↔ (atP t x p ↔ b = true) := by
  cases b <;> simp [isB]

@[simp] theorem at_all {α : Type} (f : α → Program) (l : List α) :
    atP t x (Tree.all f l) ↔ ∀ a ∈ l, atP t x (f a) := Tree.run_all ..

@[simp] theorem at_any {α : Type} (f : α → Program) (l : List α) :
    atP t x (Tree.any f l) ↔ ∃ a ∈ l, atP t x (f a) := Tree.run_any ..

theorem event_at (p : Program) : event p t ↔ ∃ y : XYZ, atP t y p :=
  ⟨fun ⟨a,b,c,h⟩ => ⟨(a,b,c),h⟩,fun ⟨⟨a,b,c⟩,h⟩ => ⟨a,b,c,h⟩⟩

theorem test_ok (p : Program) (n : ℕ) : test p n = true ↔ ∃ y : XYZ, atP n y p :=
  (at_event p n).trans (event_at n p)

theorem stable (p : Program) {a b : ℝ} (ha : (stop p:ℝ) ≤ a) (hb : (stop p:ℝ) ≤ b) :
    (∃ y : XYZ, atP a y p) ↔ ∃ y : XYZ, atP b y p := by
  rw [← event_at,← event_at,eventual_event p a ha,eventual_event p b hb]

theorem someNat_ok (p : Program) :
    someNat p = true ↔ ∃ n : ℕ, ∃ y : XYZ, atP n y p := by
  simp only [someNat,Bool.or_eq_true,List.any_eq_true,List.mem_range,at_event,← event_at]
  constructor
  · rintro (h|⟨n,_,h⟩)
    · exact ⟨stop p,(eventual_event p _ le_rfl).mpr h⟩
    exact ⟨n,h⟩
  rintro ⟨n,h⟩
  rcases lt_or_ge n (stop p) with b|b
  · exact Or.inr ⟨n,b,h⟩
  exact Or.inl ((eventual_event p n (by exact_mod_cast b)).mp h)
end
end RealEngine
#print axioms RealEngine.someNat_ok
#print axioms RealEngine.stable
