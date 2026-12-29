import UnionGeometry
import OrdinaryPositive

/-! # Simultaneous completeness for pairs of predicates

One finite code per input. It realizes the ordinary and effective answers
at once. The only compatibility condition on the prescribed answers is
that the effective yes-set be contained in the ordinary yes-set.
-/
open scoped Classical
noncomputable section
namespace NeuralCode

theorem forget {d : ℕ} {x : Instance} (h : Effective d x) : Ordinary d x :=
  let ⟨_,r⟩ := h
  ⟨_,r⟩

def Spectrum (p : Instance) (A B : Prop) : Prop :=
  Obstruction p ∧ ∀ d,
    (Ordinary d p ↔ 3 ≤ d ∧ A) ∧ (Effective d p ↔ 3 ≤ d ∧ B)

theorem paired_nat {A B : ℕ → Prop} (a : Sigma2 A) (b : Sigma3 B) (e : ∀ x, B x → A x) :
    ∃ F : ℕ → Instance, Computable F ∧ ∀ x, Spectrum (F x) (A x) (B x) := by
  obtain ⟨f,c,h⟩ := FieldProgram.ordinary_positive a
  obtain ⟨g,t,v⟩ := promised b
  refine ⟨_,join_pr.to_comp.comp c t,fun x =>
    ⟨join_obstruction _ (v x).1.2 _,fun d => ⟨?_,?_⟩⟩⟩
  · constructor
    · intro u
      obtain ⟨k,r⟩ := project_ordinary u
      rw [ordinary_eq] at k
      exact ⟨((v x).1.1 d).mp r,(h x).2 ⟨d,k⟩⟩
    rintro ⟨hd,w⟩
    have u := (h x).1 w d hd
    rw [←effective_eq] at u
    exact (join_ordinary (by omega : 0 < d)).mpr ⟨forget u,((v x).1.1 d).mpr hd⟩
  constructor
  · exact fun u => ((v x).2 d).mp (project_effective u).2
  rintro ⟨hd,w⟩
  have u := (h x).1 (e x w) d hd
  rw [←effective_eq] at u
  exact (join_effective (by omega : 0 < d)).mpr ⟨u,((v x).2 d).mpr ⟨hd,w⟩⟩

variable {α : Type} [Primcodable α] {A B : α → Prop}

theorem paired (a : Sigma2 A) (b : Sigma3 B) (e : ∀ x, B x → A x) :
    ∃ F : α → Instance, Computable F ∧ ∀ x, Spectrum (F x) (A x) (B x) := by
  rcases isEmpty_or_nonempty α with z|⟨z⟩
  · exact ⟨_,Computable.const (0,[]),fun x => isEmptyElim x⟩
  let _ : Inhabited α := ⟨Classical.choice z⟩
  have u := (CEBalls.unpack_pr (α := α)).to_comp
  obtain ⟨F,c,r⟩ := paired_nat (ConvexRecognition.Two.pre a u)
    (ConvexRecognition.Three.pre b u) (fun n => e _)
  refine ⟨_,c.comp Primrec.encode.to_comp,fun x => ?_⟩
  simpa only [CEBalls.full] using r (Encodable.encode x)

/-- Sharp characterization, including dimension, the shared output
requirement and the geometric restriction on all models. -/
theorem simultaneous_classification :
    (∃ F : α → Instance, Computable F ∧ ∀ x, Spectrum (F x) (A x) (B x)) ↔
    Sigma2 A ∧ Sigma3 B ∧ ∀ x, B x → A x := by
  refine ⟨?_,fun ⟨a,b,e⟩ => paired a b e⟩
  rintro ⟨f,c,h⟩
  have p (x) : Ordinary 3 (f x) ↔ A x := ((h x).2 3).1.trans (and_iff_right le_rfl)
  have q (x) : Effective 3 (f x) ↔ B x := ((h x).2 3).2.trans (and_iff_right le_rfl)
  have v := ConvexRecognition.Two.pre (ordinary.2 3 le_rfl).1 c
  have u := ConvexRecognition.Three.pre (effective.2 3 le_rfl).1 c
  rw [show (fun x => Ordinary 3 (f x)) = A from funext fun x => propext (p x)] at v
  rw [show (fun x => Effective 3 (f x)) = B from funext fun x => propext (q x)] at u
  exact ⟨v,u,fun x w => (p x).mp (forget ((q x).mpr w))⟩

#print axioms paired
#print axioms simultaneous_classification
end NeuralCode
end
