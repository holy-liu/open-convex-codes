import InvertRecognition

/-! # Coherent dimension change through the unrestricted literal problem -/
open RealDec NeuralCode Incidence CodeCanonical RecognitionMode
noncomputable section
namespace ModeChange
variable {F : ℕ → Instance} {a b : Setting} {x : Instance}


def anchor : Setting := ⟨literal,0⟩

theorem base_high : high anchor.mode := Or.inl rfl

def route (F : ℕ → Instance) (a b : Setting) (x : Instance) :=
  move F anchor b (move F a anchor x)

theorem route_ok (F a b x) : Valid b (route F a b x) :=
  move_ok ..

theorem route_from (F a b x) :
    route F a b (a.write x) = route F a b x := by
  unfold route move
  rw [show a.write (a.write x) = a.write x from valid a x]

theorem route_same (w : Source F) (a x) :
    route F a a x = a.write x := roundtrip w a anchor x

theorem route_comp (w : Source F) (a b c x) :
    route F b c (route F a b x) = route F a c x := by
  unfold route
  rw [roundtrip w]
  rfl

theorem route_back (w : Source F) (a b x) :
    route F b a (route F a b x) = a.write x :=
  (route_comp w a b a x).trans (route_same w a x)

theorem route_semantic (w : Source F) (ha : high a.mode) (hb : high b.mode) (x) :
    Matches a.mode b.mode x (route F a b x) :=
  (move_semantic w ha base_high _).trans (move_semantic w base_high hb _)

theorem route_pr (w : Source F) (C D : Convention) {X : Type} [Primcodable X]
    {s t : X → ℕ} {p : X → Instance} (hs : Primrec s) (ht : Primrec t) (hp : Primrec p) :
    Primrec fun x => route F ⟨C,s x⟩ ⟨D,t x⟩ (p x) :=
  move_pr w literal D (.const 0) ht (move_pr w C literal hs (.const 0) hp)

theorem route_eq (w : Source F) (a b x y) :
    route F a b x = route F a b y ↔ a.write x = a.write y := by
  constructor
  · intro e
    rw [← route_back w a b x,e,route_back w]
  intro e
  rw [← route_from F a b x,e,route_from]

end ModeChange
end
#print axioms ModeChange.route_comp
#print axioms ModeChange.route_semantic
#print axioms ModeChange.route_pr

/-! # A single primitive recursive function for the two conventions and all modes -/
open RealDec NeuralCode Incidence CodeCanonical RecognitionMode
noncomputable section
namespace ModeChange
variable {F : ℕ → Instance} {a b : Setting} {x : Instance}


/-- False keeps literal lists. True uses the incidence quotient. -/
abbrev Request := Bool × ℕ
abbrev Job := (Request × Request) × Instance

def regime (r : Request) : Setting :=
  ⟨bif r.1 then abstractCode else literal,r.2⟩

def drive (F : ℕ → Instance) (z : Job) : Instance :=
  route F (regime z.1.1) (regime z.1.2) z.2

theorem dispatch (f : Convention → Convention → Job → Instance)
    (h : ∀ C D, Primrec (f C D)) :
    Primrec fun z => f (regime z.1.1).convention (regime z.1.2).convention z := by
  have a : Primrec fun z : Job => z.1.1.1 := Primrec.fst.comp (Primrec.fst.comp .fst)
  have b : Primrec fun z : Job => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp .fst)
  have v := Primrec.cond a
    (Primrec.cond b (h abstractCode abstractCode) (h abstractCode literal))
    (Primrec.cond b (h literal abstractCode) (h literal literal))
  refine v.of_eq ?_
  rintro ⟨⟨⟨e,s⟩,⟨m,t⟩⟩,p⟩
  cases e <;> cases m <;> rfl

theorem drive_pr (w : Source F) : Primrec (drive F) :=
  dispatch (fun C D z => route F ⟨C,z.1.1.2⟩ ⟨D,z.1.2.2⟩ z.2) fun C D =>
    route_pr w C D (Primrec.snd.comp (Primrec.fst.comp .fst))
      (Primrec.snd.comp (Primrec.snd.comp .fst)) .snd

def output (r : Request) := (regime r).write

theorem output_true (s p) : output (true,s) p = representative p := rfl
theorem output_false (s p) : output (false,s) p = p := rfl

def Coherent (T : Job → Instance) : Prop :=
  Primrec T ∧
  (∀ a x, T ((a,a),x) = output a x) ∧
  (∀ a b c x, T ((b,c),T ((a,b),x)) = T ((a,c),x)) ∧
  (∀ a b x y, T ((a,b),x) = T ((a,b),y) ↔ output a x = output a y) ∧
  (∀ a b x, output b (T ((a,b),x)) = T ((a,b),x)) ∧
  ∀ a b x, high a.2 → high b.2 → Matches a.2 b.2 x (T ((a,b),x))

theorem coherent_of (w : Source F) : Coherent (drive F) :=
  ⟨drive_pr w,fun _ _ => route_same w _ _,fun _ _ _ _ => route_comp w _ _ _ _,
    fun _ _ _ _ => route_eq w _ _ _ _,fun _ _ _ => route_ok ..,
    fun a b x h k => route_semantic (a := regime a) (b := regime b) w h k x⟩

theorem coherent : ∃ T, Coherent T := by
  obtain ⟨G,h⟩ := source
  exact ⟨_,coherent_of h⟩

end ModeChange
end
#print axioms ModeChange.drive_pr
#print axioms ModeChange.coherent

