import PairClassification

/-! # Restricting a level-three predicate to a primitive recursive set -/
open NeuralCode Incidence Set ExactCompiler PositiveInfo
namespace InputFamily

variable {X : Type} [Primcodable X] {A P : X → Prop}

theorem intersect (a : PrimrecPred A) (p : NeuralCode.Sigma3 P) :
    NeuralCode.Sigma3 (fun x => A x ∧ P x) := by
  obtain ⟨R,c,r⟩ := ConvexRecognition.normal.mp p
  have k : PrimrecPred (fun z : ((X × ℕ) × ℕ) × ℕ => A z.1.1.1) :=
    a.comp (Primrec.fst.comp (Primrec.fst.comp .fst))
  refine ⟨_,(k.and c).computablePred,fun x => ?_⟩
  dsimp only
  rw [r]
  constructor
  · rintro ⟨u,i,h⟩
    refine ⟨i,fun b => ?_⟩
    obtain ⟨t,v⟩ := h b
    exact ⟨t,u,v⟩
  rintro ⟨i,h⟩
  obtain ⟨_,u,_⟩ := h 0
  exact ⟨u,i,fun b => by obtain ⟨t,_,v⟩ := h b;exact ⟨t,v⟩⟩

theorem add_mask (a : PrimrecPred A) (p : NeuralCode.Sigma3 P) :
    NeuralCode.Sigma3 (fun x => A x ∨ P x) := by
  obtain ⟨R,c,r⟩ := ConvexRecognition.normal.mp p
  have k : PrimrecPred (fun z : ((X × ℕ) × ℕ) × ℕ => A z.1.1.1) :=
    a.comp (Primrec.fst.comp (Primrec.fst.comp .fst))
  refine ⟨_,(k.or c).computablePred,fun x => ?_⟩
  dsimp only
  rw [r]
  constructor
  · rintro (u|⟨i,h⟩)
    · exact ⟨0,fun _ => ⟨0,.inl u⟩⟩
    refine ⟨i,fun b => ?_⟩
    obtain ⟨t,v⟩ := h b
    exact ⟨t,.inr v⟩
  rintro ⟨i,h⟩
  by_cases v : A x
  · exact .inl v
  refine .inr ⟨i,fun b => ?_⟩
  obtain ⟨t,u⟩ := h b
  exact ⟨t,u.resolve_left v⟩

def yes (F : ℕ → NeuralCode.Instance) (p : NeuralCode.Instance) :=
  family F p ∧ U (readAt F p)

def gap (F : ℕ → NeuralCode.Instance) (p : NeuralCode.Instance) :=
  family F p ∧ ¬ U (readAt F p)

variable {F : ℕ → NeuralCode.Instance}

theorem top (h : Universal F) :
    NeuralCode.Sigma3 (yes F) ∧ NeuralCode.Sigma3 (fun p => ¬gap F p) := by
  have t : NeuralCode.Sigma3 (fun p => U (readAt F p)) :=
    ConvexRecognition.Three.pre (ConvexRecognition.normal.mpr ConvexRecognition.universal_three)
      h.2.2.1.to_comp
  refine ⟨intersect h.2.2.2.1 t,?_⟩
  have eq : (fun p => ¬gap F p) = fun p => ¬family F p ∨ U (readAt F p) :=
    funext fun p => propext (by unfold gap; tauto)
  rw [eq]
  exact add_mask h.2.2.2.1.not t

theorem semantic (h : Universal F) (p) :
    (yes F p ↔ family F p ∧ SomeDimension NeuralCode.Effective p) ∧
    (gap F p ↔ family F p ∧ ¬SomeDimension NeuralCode.Effective p) ∧
    ∀ d ≥ 3, (yes F p ↔ family F p ∧ NeuralCode.Effective d p) ∧
      (gap F p ↔ family F p ∧ ¬NeuralCode.Effective d p) := by
  by_cases m : family F p
  · have a := (everything h m).2
    have v : SomeDimension NeuralCode.Effective p ↔ U (readAt F p) := by
      exact ⟨fun ⟨d,z⟩ => ((a d).mp z).2,fun w => ⟨3,(a 3).mpr ⟨le_rfl,w⟩⟩⟩
    refine ⟨and_congr Iff.rfl v.symm,and_congr Iff.rfl (not_congr v.symm),fun d b => ?_⟩
    have w := (a d).trans (and_iff_right b)
    exact ⟨and_congr Iff.rfl w.symm,and_congr Iff.rfl (not_congr w.symm)⟩
  simp [yes,gap,m]

end InputFamily
#print axioms InputFamily.top
#print axioms InputFamily.semantic

/-! # Injective primitive recursive reductions into a single geometric promise -/
open NeuralCode Incidence Set ExactCompiler PositiveInfo
namespace InputFamily

variable {F : ℕ → NeuralCode.Instance}
variable {X : Type} [Primcodable X]

theorem reduce_yes (h : Universal F) {P : X → Prop} (b : NeuralCode.Sigma3 P) :
    ∃ f : X → NeuralCode.Instance, Primrec f ∧
      (∀ x y, Similar (f x) (f y) ↔ x = y) ∧
      ∀ x, family F (f x) ∧ (P x ↔ yes F (f x)) ∧ (¬P x ↔ gap F (f x)) := by
  rcases isEmpty_or_nonempty X with e|⟨z⟩
  · exact ⟨_,Primrec.const (0,[]),fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  let _ : Inhabited X := ⟨Classical.choice z⟩
  have t := ConvexRecognition.Three.pre b CEBalls.unpack_pr.to_comp
  obtain ⟨i,r⟩ := sections t
  let s := fun x : X => Nat.pair i (Encodable.encode x)
  have g : Primrec s := (ConvexRecognition.slice_pr i).comp Primrec.encode
  refine ⟨_,h.1.comp g,fun x y => ?_,fun x => ?_⟩
  · rw [no_duplicates h.2.1]
    exact ⟨fun k => Encodable.encode_injective (Nat.pair_eq_pair.mp k).2,congrArg s⟩
  have v : U (s x) ↔ P x := by
    simpa only [s,CEBalls.full] using r (Encodable.encode x)
  have a : family F (F (s x)) := ⟨_,identical _⟩
  have y : readAt F (F (s x)) = s x := h.inverse _
  refine ⟨a,?_,?_⟩
  · exact (v.symm.trans (by rw [y])).trans (and_iff_right a).symm
  exact (not_congr (v.symm.trans (by rw [y]))).trans (and_iff_right a).symm

theorem high (h : Universal F) :
    NeuralCode.Complete3 (yes F) ∧ NeuralCode.PiComplete3 (gap F) := by
  constructor
  · refine ⟨(top h).1,?_⟩
    intro α _ P p
    obtain ⟨f,c,_,v⟩ := reduce_yes h p
    exact ⟨f,c.to_comp,fun x => (v x).2.1⟩
  refine ⟨(top h).2,?_⟩
  intro α _ P p
  obtain ⟨f,c,_,v⟩ := reduce_yes h p
  exact ⟨f,c.to_comp,fun x => not_not.symm.trans (v x).2.2⟩

end InputFamily
#print axioms InputFamily.reduce_yes
#print axioms InputFamily.high

/-! # Exact promise completeness, simultaneously for every dimension -/
open NeuralCode Incidence Set ExactCompiler PositiveInfo
namespace InputFamily

theorem complete_on_family {F} (h : Universal F) :
    NeuralCode.Complete3 (fun p => family F p ∧ SomeDimension NeuralCode.Effective p) ∧
    NeuralCode.PiComplete3 (fun p => family F p ∧ ¬SomeDimension NeuralCode.Effective p) ∧
    ∀ d ≥ 3,
      NeuralCode.Complete3 (fun p => family F p ∧ NeuralCode.Effective d p) ∧
      NeuralCode.PiComplete3 (fun p => family F p ∧ ¬NeuralCode.Effective d p) := by
  have a := high h
  have e := funext fun p => propext (semantic h p).1
  have v := funext fun p => propext (semantic h p).2.1
  refine ⟨e ▸ a.1,v ▸ a.2,fun d k => ?_⟩
  have r := funext fun p => propext ((semantic h p).2.2 d k).1
  have t := funext fun p => propext ((semantic h p).2.2 d k).2
  exact ⟨r ▸ a.1,t ▸ a.2⟩

theorem geometric_classification :
    ∃ F : ℕ → NeuralCode.Instance, Primrec F ∧ sorted F ∧
      PrimrecPred (family F) ∧ Primrec (readAt F) ∧
      (∀ n, Normal (F n) ∧ inOrbit (F n)) ∧
      (∀ p, family F p → Geometry p) ∧
      (∀ P : ℕ → Prop, NeuralCode.Sigma3 P → ∃ i, Embeds (fun _ => True) P (sectionAt F i)) ∧
      NeuralCode.Complete3 (fun p => family F p ∧ SomeDimension NeuralCode.Effective p) ∧
      NeuralCode.PiComplete3 (fun p => family F p ∧ ¬SomeDimension NeuralCode.Effective p) ∧
      ∀ d ≥ 3,
        NeuralCode.Complete3 (fun p => family F p ∧ NeuralCode.Effective d p) ∧
        NeuralCode.PiComplete3 (fun p => family F p ∧ ¬NeuralCode.Effective d p) := by
  obtain ⟨F,h⟩ := exists_universal
  refine ⟨F,h.1,h.2.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2.1,fun _ a => (everything h a).1,
    fun _ b => ?_,complete_on_family h⟩
  obtain ⟨i,k,_⟩ := subfamily h b
  exact ⟨i,k⟩

end InputFamily
#print axioms InputFamily.complete_on_family
#print axioms InputFamily.geometric_classification

/-! # The recognized sets are closed under the presentation equivalence -/
open NeuralCode Set
namespace Incidence
variable {p q r : NeuralCode.Instance}

theorem Similar.trans (h : Similar p q) (g : Similar q r) : Similar p r := by
  obtain ⟨a,u,v⟩ := h
  obtain ⟨b,m,w⟩ := g
  refine ⟨b ∘ a,m.comp u,?_⟩
  rw [v,w,Set.image_image]
  rfl

theorem similar_equivalence : Equivalence Similar :=
  ⟨identical,fun h => h.symm,fun h g => h.trans g⟩

theorem Similar.nonempty_count (h : Similar p q) : rows p = rows q := by
  obtain ⟨_,k⟩ := h
  exact (quotient p).row_count.trans (k.row_count.trans (quotient q).row_count.symm)

end Incidence

open Incidence
namespace InputFamily

variable {p q : NeuralCode.Instance} {F : ℕ → NeuralCode.Instance}

theorem unchanged (a : Similar p q) :
    family F p ↔ family F q :=
  ⟨fun ⟨i,t⟩ => ⟨i,a.symm.trans t⟩,fun ⟨i,t⟩ => ⟨i,a.trans t⟩⟩

theorem stable_read (a : Similar p q) : readAt F p = readAt F q := by
  unfold readAt
  rw [minimal p,minimal q,a.width]

theorem invariant (F : ℕ → NeuralCode.Instance) (a : Similar p q) :
    (family F p ↔ family F q) ∧ (yes F p ↔ yes F q) ∧ (gap F p ↔ gap F q) := by
  unfold yes gap
  rw [unchanged a,stable_read (F := F) a]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem contained {A B} (h : Embeds A B F) {p} (u : family F p) :
    ExactCompiler.inOrbit p := by
  obtain ⟨n,v⟩ := u
  obtain ⟨j,t⟩ := (h.2.2.2.2.1 n).2
  exact ⟨j,v.trans t⟩

end InputFamily
#print axioms Incidence.similar_equivalence
#print axioms InputFamily.invariant
#print axioms InputFamily.contained

