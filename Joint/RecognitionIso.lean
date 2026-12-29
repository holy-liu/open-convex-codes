import CoherentRecognition

/-! # Quotient equivalences with one primitive recursive realizer -/
open RealDec NeuralCode Incidence CodeCanonical RecognitionMode
noncomputable section
namespace ModeChange
variable {T : Job → Instance}

def compareBy (a : Request) : Setoid Instance :=
  Setoid.ker (output a)

abbrev Space (a : Request) := Quotient (compareBy a)

def point (a : Request) (x : Instance) : Space a := Quotient.mk _ x

theorem equal_point (a : Request) (x y : Instance) :
    point a x = point a y ↔ output a x = output a y :=
  ⟨Quotient.exact,fun e => Quotient.sound (s := compareBy a) (a := x) (b := y) e⟩

theorem point_list (s x y) : point (false,s) x = point (false,s) y ↔ x = y :=
  equal_point _ _ _

theorem point_class (s x y) : point (true,s) x = point (true,s) y ↔ Similar x y :=
  (equal_point _ _ _).trans rep_iff

theorem Coherent.inverse (h : Coherent T) (a b x) :
    T ((b,a),T ((a,b),x)) = output a x :=
  (h.2.2.1 a b a x).trans (h.2.1 a x)

def carry (h : Coherent T) (a b : Request) : Space a → Space b :=
  Quotient.lift (fun x => point b (T ((a,b),x)))
    (fun x y e => congrArg (point b) ((h.2.2.2.1 a b x y).mpr e))

theorem carry_point (h : Coherent T) (a b p) :
    carry h a b (point a p) = point b (T ((a,b),p)) := rfl

theorem carry_chain (h : Coherent T) (a b c p) :
    carry h b c (carry h a b p) = carry h a c p := by
  induction p using Quotient.inductionOn with
  | _ x => exact congrArg (point c) (h.2.2.1 a b c x)

theorem carry_cancel (h : Coherent T) (a b p) :
    carry h b a (carry h a b p) = p := by
  induction p using Quotient.inductionOn with
  | _ x =>
    change point a (T ((b,a),T ((a,b),x))) = point a x
    rw [h.inverse,equal_point]
    exact (regime a).convention.stable x

def transport (h : Coherent T) (a b : Request) : Space a ≃ Space b where
  toFun := carry h a b
  invFun := carry h b a
  left_inv := carry_cancel h a b
  right_inv := carry_cancel h b a

end ModeChange
end
#print axioms ModeChange.point_class
#print axioms ModeChange.carry_chain
#print axioms ModeChange.transport

/-! # Simultaneous isomorphism of the two recognition predicates -/
open RealDec NeuralCode Incidence CodeCanonical RecognitionMode
noncomputable section
namespace ModeChange
variable {T : Job → Instance}

def bits (s : ℕ) (p : Instance) :=
  (test Ordinary s p,test NeuralCode.Effective s p)

theorem bits_eq {s t p q} (e : Matches s t p q) : bits s p = bits t q :=
  Prod.ext (propext e.1) (propext e.2)

theorem change (a : Request) (p : Instance) : bits a.2 p = bits a.2 (output a p) :=
  bits_eq (identical_mode ((regime a).convention.agrees p))

def answers (a : Request) : Space a → Prop × Prop :=
  Quotient.lift (bits a.2) fun x y e => (change a x).trans
    ((congrArg (bits a.2) (show output a x = output a y from e)).trans (change a y).symm)

theorem answer_point (a x) : answers a (point a x) = bits a.2 x := rfl

theorem simultaneous_iso (h : Coherent T) (a b : Request)
    (ha : high a.2) (hb : high b.2) (x : Space a) :
    answers b (transport h a b x) = answers a x := by
  induction x using Quotient.inductionOn with
  | _ p => exact (bits_eq (h.2.2.2.2.2 a b p ha hb)).symm

theorem realization_isomorphisms :
    ∃ T : Job → Instance, Primrec T ∧
    ∃ e : ∀ a b, Space a ≃ Space b,
      (∀ a b p, e a b (point a p) = point b (T ((a,b),p))) ∧
      (∀ a b x, (e a b).symm x = e b a x) ∧
      (∀ a b c x, e b c (e a b x) = e a c x) ∧
      ∀ a b, high a.2 → high b.2 → ∀ x, answers b (e a b x) = answers a x := by
  obtain ⟨f,h⟩ := coherent
  exact ⟨f,h.1,transport h,fun _ _ _ => rfl,fun _ _ _ => rfl,carry_chain h,
    simultaneous_iso h⟩

theorem literal_isomorphisms :
    ∃ f : (ℕ × ℕ) × Instance → Instance, Primrec f ∧
      (∀ s p, f ((s,s),p) = p) ∧
      (∀ s t u p, f ((t,u),f ((s,t),p)) = f ((s,u),p)) ∧
      (∀ s t p, f ((t,s),f ((s,t),p)) = p) ∧
      ∀ s t, high s → high t → ∀ p, Matches s t p (f ((s,t),p)) := by
  obtain ⟨f,h⟩ := coherent
  let L : ℕ → Request := fun n => (false,n)
  have u : Primrec L := (Primrec.const false).pair .id
  refine ⟨fun z => f ((L z.1.1,L z.1.2),z.2),
    h.1.comp (((u.comp (Primrec.fst.comp .fst)).pair (u.comp (Primrec.snd.comp .fst))).pair .snd),
    fun s p => h.2.1 (L s) p,fun s t v p => h.2.2.1 (L s) (L t) (L v) p,
    fun s t p => h.inverse (L s) (L t) p,?_⟩
  exact fun s t a b p => h.2.2.2.2.2 (L s) (L t) p a b

end ModeChange
end
#print axioms ModeChange.realization_isomorphisms
#print axioms ModeChange.literal_isomorphisms

