import PrefixBridge

/-! # A local mark for a true bit at an even index -/
open Filter GridCode GridCode.Board NeuralCode
namespace PrefixMachine
namespace EvenTail

def Quiet (g : ℕ → Bool) : Prop := ∀ᶠ n in atTop, g (n+n) = false

def addPort : Port := ⟨14,by decide⟩

theorem read_add (T : Table) (x : Var → ℕ) :
    ports T x addPort = T .add (x 2) (x 2) (x 3) (x 3) := rfl

def free (i : Var) := i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 3

instance (i : Var) : Decidable (free i) := by unfold free; infer_instance

def Flag (b : Tile) : Prop :=
  b.localBits bitPort = true ∧ b.localBits addPort = true ∧
  b.v.eq (work 0) (work 3) = true ∧
  (∀ i, free i → b.v.low (work i) = 0) ∧ ∀ j, b.v.low (aux j) = 0

instance (b : Tile) : Decidable (Flag b) := by unfold Flag; infer_instance

def flag (b : Tile) := decide (Flag b)

theorem flag_ok (b : Tile) : flag b = true ↔ Flag b := decide_eq_true_iff

def args (n : ℕ) (i : Var) : ℕ :=
  if i = 2 then n else if i = 0 ∨ i = 3 then n+n else 0

def pos (e n : ℕ) := site e (args n) 0

theorem flag_on {u : Pos → Tile} (h : Tiling u) {e : ℕ} (v : (u (root e)).Goal)
    (n : ℕ) (p : Tiling.path u e (n+n) = true) : Flag (u (pos e n)) := by
  have a := Forced.add (h.sound v) n n
  rw [Tiling.path,h.explains v,bits] at p
  rw [Flag,pos,h.explains v,h.gauge,bits,read_add,Gauge.same]
  refine ⟨p,a,decide_eq_true rfl,?_,fun _ => rfl⟩
  intro j w
  have t : args n j = 0 := by simp [args,w.1,w.2.1,w.2.2]
  change cap (args n j) = 0
  rw [t]
  rfl

theorem spare (x : Pos) : ¬Flag (idle x) := fun h => Bool.false_ne_true h.1

end EvenTail
end PrefixMachine
#print axioms PrefixMachine.EvenTail.flag_ok
#print axioms PrefixMachine.EvenTail.flag_on

/-! # Exactly one marked position per true even bit in the canonical tiling -/
open Filter GridCode GridCode.Board NeuralCode
namespace PrefixMachine
namespace EvenTail

theorem zero_low {a : ℕ} (h : cap a = 0) : a = 0 := by
  have z := congrArg Fin.val h
  change min a 8 = 0 at z
  omega

theorem flag_only {e : ℕ} {g : ℕ → Bool} {x : Pos} (v : Flag (draw e (exactTable g) x)) :
    ∃ n, x = pos e n ∧ g (n+n) = true := by
  unfold draw shield at v
  split at v
  next h =>
    obtain ⟨b,a,w,s,t⟩ := v
    change ports (exactTable g) (valuesAt x) bitPort = true at b
    rw [bits,read_exact] at b
    change ports (exactTable g) (valuesAt x) addPort = true at a
    rw [read_add,exactTable,decide_eq_true_iff] at a
    change (Gauge.real x).eq (work 0) (work 3) = true at w
    rw [Gauge.same,decide_eq_true_iff] at w
    let n := x (work 2)
    have w3 : x (work 3) = n+n := a.symm
    have w0 := w.trans w3
    refine ⟨n,?_,w0 ▸ (show g (x (work 0)) = true from b)⟩
    funext j
    rcases j with (_|_)|i|i
    · exact h.1
    · exact h.2
    · change x (work i) = args n i
      by_cases h0 : i = 0
      · subst i; exact w0
      by_cases h2 : i = 2
      · subst i; rfl
      by_cases h3 : i = 3
      · subst i; exact w3
      rw [show args n i = 0 by simp [args,h0,h2,h3]]
      exact zero_low (s i ⟨h0,h2,h3⟩)
    exact zero_low (t i)
  exact (Bool.false_ne_true v.1).elim

theorem lower (e n : ℕ) : n < address (pos e n) := by
  have d : scale (work 2) ^ n ∣ address (pos e n) := by
    apply ((prime _).pow_dvd_iff_le_factorization (addr_pos _).ne').mpr
    change n ≤ locate (address (pos e n)) (work 2)
    rw [located]
    exact le_rfl
  exact (Nat.lt_pow_self (prime _).one_lt).trans_le (Nat.le_of_dvd (addr_pos _) d)

theorem follows {e : ℕ} (a : PartialRun scale law) (g : law.goal (a.val (scale row ^ e)))
    (h : ∀ᶠ n in atTop, Reach scale n → ¬Flag (a.val n)) :
    Quiet (readPath a e) := by
  have v : (toGrid a (root e)).Goal := by rw [toGrid,root_address]; exact g
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N] with n hn
  apply Bool.eq_false_iff.mpr
  intro b
  have c : Tiling.path (toGrid a) e (n+n) = true := by
    rw [readPath,← track_address] at b
    exact b
  exact hN _ (hn.trans (lower e n).le) (reaches _) (flag_on (legal a) v n c)

end EvenTail
end PrefixMachine
#print axioms PrefixMachine.EvenTail.flag_only
#print axioms PrefixMachine.EvenTail.follows

