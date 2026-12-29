import Mathlib.Computability.PartrecCode

/-! # A fixed finite language for forbidden-prefix computations

The names of the variables do not denote numerical constants. A test
uses one tuple of coordinates. Every clause is a Boolean check, including
the two recursion schemes and the code-number arithmetic.
-/
namespace PrefixMachine

inductive Tag where
  | add | mul | pair | both | compose | recurse | search | step | bit | segment
  deriving DecidableEq, Repr

instance : Fintype Tag := ⟨{.add,.mul,.pair,.both,.compose,.recurse,.search,.step,.bit,.segment},
  by intro a; cases a <;> simp⟩

structure View (X : Type) where
  tiny : X → ℕ → Bool
  lt : X → X → Bool
  succ : X → X → Bool
  row : X → Bool
  rel : Tag → X → X → X → X → Bool

namespace View
variable {X Y : Type} (v : View X)

def pull (f : Y → X) : View Y where
  tiny a := v.tiny (f a)
  lt a b := v.lt (f a) (f b)
  succ a b := v.succ (f a) (f b)
  row a := v.row (f a)
  rel op a b c d := v.rel op (f a) (f b) (f c) (f d)

def tri (op : Tag) (a b c : X) := v.rel op a b c c
def A := v.tri .add
def M := v.tri .mul
def P := v.tri .pair
def E := v.rel .step
def B (j : X) := v.rel .bit j j j j
def L := v.tri .segment

def sums (a b c d e : X) : Prop :=
  (v.tiny b 0 → v.A a b a) ∧
  (v.A a b c → v.succ b d → v.succ c e → v.A a d e) ∧
  (v.tiny b 0 → v.M a b b) ∧
  (v.M a b c → v.succ b d → v.A c a e → v.M a d e) ∧
  (v.lt a b → v.M b b c → v.A c a d → v.P a b d) ∧
  (¬v.lt a b → v.M a a c → v.A c a d → v.A d b e → v.P a b e)

def nodes (f g p q r a c : X) : Prop :=
  (v.P f g p → v.A p p q → v.A q q r → v.A r a c →
    (v.tiny a 4 → v.tri .both f g c) ∧
    (v.tiny a 6 → v.tri .compose f g c) ∧
    (v.tiny a 5 → v.tri .recurse f g c)) ∧
  (v.A f f q → v.A q q r → v.A r a c → v.tiny a 7 → v.tri .search f f c)

def basic (k c n a b : X) : Prop :=
  v.lt n k →
    (v.tiny c 0 → v.E k c n c) ∧
    (v.tiny c 1 → v.succ n a → v.E k c n a) ∧
    (v.tiny c 2 → v.P a b n → v.E k c n a) ∧
    (v.tiny c 3 → v.P a b n → v.E k c n b)

def combine (k c n f g a b y : X) : Prop :=
  v.lt n k →
    (v.tri .both f g c → v.E k f n a → v.E k g n b → v.P a b y → v.E k c n y) ∧
    (v.tri .compose f g c → v.E k g n a → v.E k f a y → v.E k c n y)

def iterate (k c n f g a b y l m i p q r : X) : Prop :=
  v.lt n k → v.tri .recurse f g c → v.P a b n →
    (v.tiny b 0 → v.E k f a y → v.E k c n y) ∧
    (v.succ l k → v.succ m b → v.P a m p → v.E l c p i →
      v.P m i q → v.P a q r → v.E k g r y → v.E k c n y)

def seek (k c n f a m x y l j p : X) : Prop :=
  v.lt n k → v.tri .search f f c → v.P a m n → v.E k f n x →
    (v.tiny x 0 → v.E k c n m) ∧
    (¬v.tiny x 0 → v.succ l k → v.succ m j → v.P a j p → v.E l c p y → v.E k c n y)

def prefixTest (j n x a b t p y : X) : Prop :=
  (v.tiny n 0 → v.L j n n) ∧
  (v.succ j a → v.succ n b → v.L a n x → v.P t x p → v.succ p y →
    ((v.B j → v.tiny t 1) ∧ (¬ v.B j → v.tiny t 0)) → v.L j b y)

def exclude (e i p j n x k y : X) : Prop :=
  v.row e → v.P i p e → v.tiny j 0 → v.L j n x → v.E k i x y → False

def check (a b c d e f g h i j k l m n : X) : Prop :=
  v.sums a b c d e ∧ v.nodes a b c d e f g ∧ v.basic a b c d e ∧
  v.combine a b c d e f g h ∧ v.iterate a b c d e f g h i j k l m n ∧
  v.seek a b c d e f g h i j k ∧ v.prefixTest a b c d e f g h ∧ v.exclude a b c d e f g h

instance sums_dec (a b c d e : X) : Decidable (v.sums a b c d e) := by
  unfold sums
  infer_instance

instance nodes_dec (f g p q r a c : X) : Decidable (v.nodes f g p q r a c) := by
  unfold nodes
  exact instDecidableAnd

instance basic_dec (k c n a b : X) : Decidable (v.basic k c n a b) := by
  unfold basic
  infer_instance

instance combine_dec (k c n f g a b y : X) : Decidable (v.combine k c n f g a b y) := by
  unfold combine
  infer_instance

instance iterate_dec (k c n f g a b y l m i p q r : X) : Decidable (v.iterate k c n f g a b y l m i p q r) := by
  unfold iterate
  infer_instance

instance seek_dec (k c n f a m x y l j p : X) : Decidable (v.seek k c n f a m x y l j p) := by
  unfold seek
  infer_instance

instance prefixTest_dec (j n x a b t p y : X) : Decidable (v.prefixTest j n x a b t p y) := by
  unfold prefixTest
  infer_instance

instance exclude_dec (e i p j n x k y : X) : Decidable (v.exclude e i p j n x k y) := by
  unfold exclude
  infer_instance

instance check_dec (a b c d e f g h i j k l m n : X) : Decidable (v.check a b c d e f g h i j k l m n) := by
  unfold check
  infer_instance

def test (a b c d e f g h i j k l m n : X) : Bool :=
  decide (v.check a b c d e f g h i j k l m n)

theorem test_iff (a b c d e f g h i j k l m n : X) :
    v.test a b c d e f g h i j k l m n ↔ v.check a b c d e f g h i j k l m n := by
  unfold test
  exact decide_eq_true_iff

def Sound := ∀ a b c d e f g h i j k l m n, v.check a b c d e f g h i j k l m n

end View
end PrefixMachine
#print axioms PrefixMachine.View.test_iff
