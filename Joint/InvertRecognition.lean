import AlternatingChain

/-! # Inverting the matching and preserving both recognition answers -/
open RealDec NeuralCode Incidence CodeCanonical RecognitionMode
noncomputable section
namespace ModeChange
variable {F : ℕ → Instance} {a b : Setting} {x : Instance}


def turn (F : ℕ → Instance) (a b : Setting) (x : Instance) :=
  if reverseAt F a b x then pull F b x else push F a b x

theorem turn_ok (F : ℕ → Instance) (a b : Setting) (x : Instance) :
    Valid b (turn F a b x) := by
  unfold turn
  split
  · exact pull_ok ..
  exact push_ok ..

theorem undo (w : Source F) (a b : Setting) {x} (u : Valid a x) :
    turn F b a (turn F a b x) = x := by
  by_cases e : reverseAt F a b x
  · have j : push F b a (pull F b x) = x := has_edge e
    have k := toggle (b := a) w (pull_ok F b x)
    rw [j] at k
    rw [turn.eq_def F a b x,if_pos e,turn,if_neg (k.mp e)]
    exact j
  rw [turn.eq_def F a b x,if_neg e,turn,if_pos ((toggle (b := b) w u).mpr e),back_push w u]

theorem turn_semantic (w : Source F) (ha : high a.mode) (hb : high b.mode) (x) :
    Matches a.mode b.mode x (turn F a b x) := by
  rw [turn]
  split
  next e =>
    have k := (pushes w b a ha (pull F b x)).symm
    rw [show push F b a (pull F b x) = x from has_edge e] at k
    exact k
  exact pushes w a b hb x

def move (F : ℕ → Instance) (a b : Setting) (x : Instance) :=
  turn F a b (a.write x)

theorem move_ok (F a b x) : Valid b (move F a b x) := turn_ok ..

theorem roundtrip (w : Source F) (a b : Setting) (x : Instance) :
    move F b a (move F a b x) = a.write x := by
  rw [move, show b.write (move F a b x) = _ from move_ok F a b x,move]
  exact undo w a b (valid a x)

theorem move_semantic (w : Source F) (ha : high a.mode) (hb : high b.mode) (x) :
    Matches a.mode b.mode x (move F a b x) :=
  (identical_mode (a.convention.agrees x)).trans (turn_semantic w ha hb _)

end ModeChange
end
#print axioms ModeChange.undo
#print axioms ModeChange.roundtrip
#print axioms ModeChange.move_semantic

/-! # Uniform primitive recursion in the modes and the table -/
open RealDec NeuralCode Incidence CodeCanonical RecognitionMode
noncomputable section
namespace ModeChange
variable {F : ℕ → Instance} {X : Type} [Primcodable X]
  {s t : X → ℕ} {p : X → Instance} (w : Source F) (C D : Convention)

include w

theorem push_pr (hs : Primrec s) (_ht : Primrec t) (hp : Primrec p) :
    Primrec fun x => push F ⟨C,s x⟩ ⟨D,t x⟩ (p x) :=
  D.primitive.comp ((convert_pr w).comp hs hp)

theorem pull_pr (_hs : Primrec s) (hp : Primrec p) :
    Primrec fun x => pull F ⟨C,s x⟩ (p x) :=
  C.primitive.comp (Primrec.snd.comp ((restore_pr w).comp hp))

theorem incoming_pr (hs : Primrec s) (ht : Primrec t) (hp : Primrec p) :
    PrimrecPred fun x => incoming F ⟨C,s x⟩ ⟨D,t x⟩ (p x) :=
  Primrec.eq.comp (push_pr w D C ht hs (pull_pr w D ht hp)) hp

theorem retreat_pr (hs : Primrec s) (ht : Primrec t) (hp : Primrec p) :
    Primrec fun x => retreat F ⟨C,s x⟩ ⟨D,t x⟩ (p x) :=
  Primrec.ite ((incoming_pr w C D hs ht hp).and
    (incoming_pr w D C ht hs (pull_pr w D ht hp)))
      (pull_pr w C hs (pull_pr w D ht hp)) hp

theorem root_pr (hs : Primrec s) (ht : Primrec t) (hp : Primrec p) :
    Primrec fun x => root F ⟨C,s x⟩ ⟨D,t x⟩ (p x) :=
  Primrec.nat_iterate (h := fun x y => retreat F ⟨C,s x⟩ ⟨D,t x⟩ y)
    (Primrec.encode.comp hp) hp (retreat_pr w C D (hs.comp .fst) (ht.comp .fst) .snd)

theorem turn_pr (hs : Primrec s) (ht : Primrec t) (hp : Primrec p) :
    Primrec fun x => turn F ⟨C,s x⟩ ⟨D,t x⟩ (p x) :=
  Primrec.ite (incoming_pr w C D hs ht (root_pr w C D hs ht hp))
    (pull_pr w D ht hp) (push_pr w C D hs ht hp)

theorem move_pr (hs : Primrec s) (ht : Primrec t) (hp : Primrec p) :
    Primrec fun x => move F ⟨C,s x⟩ ⟨D,t x⟩ (p x) :=
  turn_pr w C D hs ht (C.primitive.comp hp)

end ModeChange
end
#print axioms ModeChange.root_pr
#print axioms ModeChange.move_pr

