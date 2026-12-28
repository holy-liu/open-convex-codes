import TapeAxes

/-!
# From finite local rules to exact open convex codes

The local constraints may depend on a fixed machine, but the only
unbounded input of their geometric compilation is the length e.
-/
namespace GridCode.Tape
open Filter
open scoped Classical

open Board
variable {A : Type} {d : ℕ}

noncomputable def scale (d : ℕ) (i : Fin (d+1)) : ℕ := factor i.val

def board (d : ℕ) (r : Point → A) (ok : A → Prop) : Rules (Fin (d+1)) A where
  start a := a = r 0
  edge i a b := ∃ y, a = r y ∧ b = r (bump i.val y)
  goal := ok

noncomputable def actual (d : ℕ) (r : Point → A) (ok : A → Prop) :
    Run (scale d) (board d r ok) where
  val m := r (point m)
  init := by change r (point 1) = r 0; rw [point_one]
  next i m h := ⟨_,rfl,congrArg r (point_mul i m h)⟩

theorem push {r : Point → A} {ok : A → Prop} {e : ℕ}
    (h : ok (r (Finsupp.single 0 e))) : Good (scale d) (board d r ok) 0 e := by
  refine ⟨actual d r ok,?_⟩
  change ok (r (point (factor 0 ^ e)))
  rwa [point_pow]

theorem pull {r : Point → A} {ok : A → Prop} {e : ℕ}
    (sm : ∀ i ≥ d, ∀ x, r (bump i x) = r x)
    (h : Weak (scale d) (board d r ok) 0 e) :
    ∃ a, Copy r a ∧ ok (a (Finsupp.single 0 e)) := by
  obtain ⟨a,h⟩ := h
  let k := scale d
  let b := fun x => a.val (addr k x)
  refine ⟨b,⟨?_,?_⟩,?_⟩
  · unfold b
    rw [addr_zero]
    exact a.init
  · intro i x
    by_cases g : i < d+1
    · let l : Fin (d+1) := ⟨i,g⟩
      unfold b
      rw [addr_step k x l]
      exact a.next l _ (addr_reach k x)
    · have ge := le_of_not_gt g
      obtain ⟨y,z,_⟩ := a.next 0 _ (addr_reach k x)
      refine ⟨y,z,?_⟩
      unfold b
      rw [addr_skip k x ge,sm i (by omega)]
      exact z
  · unfold b
    rw [show addr k (Finsupp.single 0 e) = k 0 ^ e from addr_pow k 0 e]
    exact h

theorem reduce {p : ℕ → Prop} (h : REPred p) (c : REPred target) :
    REPred (fun e => ¬p e) := by
  obtain ⟨A,f,r,o,s,hv,g⟩ := on_axis h
  obtain ⟨d,sm⟩ := eventually_atTop.mp s
  let _ := Fintype.ofFinite A
  apply transfer (k := scale d) (fun j => (prime j.val).one_le)
    (board d r (fun x => ¬ o x)) 0 _ _ c
  · intro e hn
    apply push
    intro v
    apply hn
    simpa using (hv _).mp v
  · intro e w hp
    obtain ⟨a,u,t⟩ := pull sm w
    exact t (g a u _ (by simpa using hp))

theorem not_enumerable : ¬REPred target :=
  fun h => not_re (reduce halts_re h)

#print axioms reduce
#print axioms not_enumerable
end GridCode.Tape
