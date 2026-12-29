import ArithmeticTests

/-! # Verified fast path for rational witnesses

At a proposed rational point we can run the original query tree directly.
Successful probes certify a positive answer. Failed probes defer to the
complete projection algorithm, including on lower-dimensional faces.
-/
open RealDec
namespace RealEngine

abbrev PointQ := ℚ × ℚ × ℚ

def evaluate {D : Type} (f : D → ℚ) (x : ℚ) (l : List D) : ℚ :=
  l.foldr (fun a b => f a + x*b) 0

def valueQ (t : ℚ) (x : PointQ) : P4 → ℚ :=
  evaluate (evaluate (evaluate (evaluate (fun a : ℤ => (a : ℚ)) t) x.1) x.2.1) x.2.2

def signQ (r : ℚ) : ℤ := if 0 < r then 1 else if r < 0 then -1 else 0
def probe (p : Program) (t : ℚ) (x : PointQ) := Tree.run (signQ ∘ valueQ t x) p

def samples : List PointQ :=
  [(0,0,0),(1,1,1),(1/8,1/8,1/8),(0,0,1),(1,2,1),(0,1,1),(-1,-1,-1)]

def hit (p : Program) (n : ℕ) := samples.any (probe p n)
def quick (p : Program) (n : ℕ) := hit p n || test p n
def quickSome (p : Program) := hit p 0 || hit p 1 || someNat p

noncomputable section
def castPoint (x : PointQ) : XYZ := (x.1,x.2.1,x.2.2)

theorem evaluate_ok {D Ω : Type} [Primcodable D] (M : RingData D Ω) (w : Ω)
    {f : D → ℚ} (h : ∀ a, (f a : ℝ) = M.ev w a) (x : ℚ) (l : List D) :
    (evaluate f x l : ℝ) = M.up.ev (w,x) l := by
  induction l with
  | nil => simp [evaluate,RingData.up_ev,RingData.pol_nil]
  | cons a l ih =>
    change ((f a + x * evaluate f x l : ℚ) : ℝ) = _
    rw [Rat.cast_add,Rat.cast_mul,h,ih,RingData.up_ev,RingData.up_ev,
      RingData.pol_cons,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]

theorem valueQ_ok (t : ℚ) (x : PointQ) (p : P4) :
    (valueQ t x p : ℝ) = E.ev t x.1 x.2.1 x.2.2 p :=
  evaluate_ok RealDec.ground.up.up.up _ (evaluate_ok RealDec.ground.up.up _
    (evaluate_ok RealDec.ground.up _ (evaluate_ok RealDec.ground ()
      (fun a => show ((a:ℚ):ℝ) = (a:ℝ) from Rat.cast_intCast _) t) x.1) x.2.1) x.2.2 p

theorem probe_ok (p : Program) (t : ℚ) (x : PointQ) :
    probe p t x = true ↔ atP t (castPoint x) p := by
  have g : signQ ∘ valueQ t x = E.observe t x.1 x.2.1 x.2.2 := by
    funext a
    change signQ _ = sg (E.ev _ _ _ _ _)
    rw [← valueQ_ok]
    simp only [signQ,sg,Rat.cast_pos,Rat.cast_lt_zero]
  rw [probe,g]
  rfl

theorem hit_sound {p : Program} {n : ℕ} (h : hit p n = true) : ∃ x, atP n x p := by
  obtain ⟨x,_,a⟩ := List.any_eq_true.mp h
  exact ⟨castPoint x,by simpa using (probe_ok ..).mp a⟩

theorem quick_eq (p : Program) (n : ℕ) : quick p n = test p n := by
  rw [Bool.eq_iff_iff,quick,Bool.or_eq_true,test_ok]
  exact or_iff_right_of_imp hit_sound

theorem quickSome_eq (p : Program) : quickSome p = someNat p := by
  rw [Bool.eq_iff_iff,quickSome,Bool.or_eq_true,Bool.or_eq_true,someNat_ok]
  exact or_iff_right_of_imp (fun g => g.elim (fun h => ⟨0,hit_sound h⟩) (fun h => ⟨1,hit_sound h⟩))
end
end RealEngine
#print axioms RealEngine.probe_ok
#print axioms RealEngine.quick_eq
#print axioms RealEngine.quickSome_eq

