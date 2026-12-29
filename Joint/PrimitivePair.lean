import PositiveReduction
import GeometricFamily
import PairedRecognition

/-! # Joining does not erase the distinct columns of the second table -/
open NeuralCode Incidence InputFamily Set
namespace JoinedFamily

theorem right_columns (p q : Instance) (h : Function.Injective (incidence q)) :
    q.1 ≤ (Incidence.reduce (joinCodes p q)).1 := by
  let z := joinCodes p q
  let f : Fin q.1 → Fin z.1 := Fin.natAdd p.1
  have t : Function.Injective (rename z ∘ f) := by
    intro i j e
    apply h
    apply distinguish.mpr
    apply Incidence.same.mpr
    intro l a
    let m := l.map (fun x => p.1 + x)
    have v : m ∈ z.2 := List.mem_append_right _ (List.mem_map.mpr ⟨l,a,rfl⟩)
    have u (x : Fin q.1) : (f x).val ∈ m ↔ x.val ∈ l := by
      change (p.1 + x.val) ∈ l.map (fun y => p.1 + y) ↔ _
      simp
    exact (u i).symm.trans (((Incidence.same (p := z) (i := f i) (j := f j)).mp e m v).trans (u j))
  have k := Nat.card_le_card_of_injective _ t
  rwa [Nat.card_fin,Nat.card_fin] at k

theorem reduced_le (p : Instance) : (Incidence.reduce p).1 ≤ p.1 := by
  have t := Nat.card_le_card_of_surjective _ (Incidence.onto p)
  rwa [Nat.card_fin,Nat.card_fin] at t

theorem reduced_size (p : Instance) : columns (Incidence.reduce p) = (Incidence.reduce p).1 := by
  rw [columns,Set.ncard_range_of_injective (unique_columns p),Nat.card_fin]

theorem normalize {A B : Prop} {p : Instance} (g : NeuralCode.Spectrum p A B) :
    NeuralCode.Spectrum (Incidence.reduce p) A B := by
  have q := quotient p
  refine ⟨fun d U v => ?_,fun d =>
    ⟨(q.ordinary d).symm.trans (g.2 d).1,(q.effective d).symm.trans (g.2 d).2⟩⟩
  obtain ⟨u,t⟩ := g.1 d _ (q.realizes.mpr v)
  exact ⟨fragments q.1 u,project_crossing t⟩

end JoinedFamily
#print axioms JoinedFamily.right_columns
#print axioms JoinedFamily.normalize

/-! # Increasing widths by primitive recursion on the previous unreduced width -/
open NeuralCode Incidence InputFamily Set
namespace JoinedFamily

variable (G H : ℕ → Instance)

def place : ℕ → ℕ :=
  Nat.rec 0 (fun i t => (G i).1 + (H (Nat.pair i t)).1 + 1)

def address (n : ℕ) := Nat.pair n (place G H n)

def combine (n : ℕ) := Incidence.reduce (joinCodes (G n) (H (address G H n)))

variable {G H}

theorem place_pr (g : Primrec G) (h : Primrec H) : Primrec (place G H) := by
  have t : Primrec (fun a : ℕ × (ℕ × ℕ) =>
      (G a.2.1).1 + (H (Nat.pair a.2.1 a.2.2)).1 + 1) :=
    Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.fst.comp (g.comp (Primrec.fst.comp .snd)))
      (Primrec.fst.comp (h.comp (Primrec₂.natPair.comp (Primrec.fst.comp .snd)
        (Primrec.snd.comp .snd)))))
  exact Primrec.nat_rec' (h := fun _ : ℕ => fun a : ℕ × ℕ =>
    (G a.1).1 + (H (Nat.pair a.1 a.2)).1 + 1) .id (.const 0) t

theorem combine_pr (g : Primrec G) (h : Primrec H) : Primrec (combine G H) :=
  Incidence.reduce_pr.comp (join_pr.comp g
    (h.comp (Primrec₂.natPair.comp .id (place_pr g h))))

theorem increasing (G : ℕ → Instance) (m : sorted H)
    (z : ∀ n, ExactCompiler.Normal (H n)) :
    sorted (combine G H) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [combine,reduced_size]
  have w : address G H (i+1) ≤ columns (H (address G H (i+1))) := StrictMono.le_apply m
  rw [← minimal] at w
  have q := right_columns (G (i+1)) _ (z (address G H (i+1))).2.2.2
  have s := w.trans ((reduced_le _).trans q)
  have k := (Nat.right_le_pair (i+1) (place G H (i+1))).trans s
  have y : place G H (i+1) = (joinCodes (G i) (H (address G H i))).1 + 1 := rfl
  rw [y] at k
  exact (Nat.lt_succ_of_le (reduced_le _)).trans_le k

end JoinedFamily
#print axioms JoinedFamily.combine_pr
#print axioms JoinedFamily.increasing

/-! # Simultaneous spectra with increasing reduced width -/
open NeuralCode Incidence InputFamily Set
namespace JoinedFamily

def Encodes (A B : ℕ → Prop) (F : ℕ → Instance) :=
  Primrec F ∧ sorted F ∧ Primrec (readAt F) ∧ PrimrecPred (family F) ∧
  (∀ n, ExactCompiler.Normal (F n)) ∧
  ∀ n p, Similar p (F n) → readAt F p = n ∧ NeuralCode.Spectrum p (A n) (B n)

theorem lift_spec {A B : Prop} {p q : Instance} (h : Similar p q)
    (w : NeuralCode.Spectrum q A B) : NeuralCode.Spectrum p A B := by
  have pull {a b : Instance} {f : Fin a.1 → Fin b.1} (v : QuotientMap a b f)
      (s : NeuralCode.Spectrum b A B) : NeuralCode.Spectrum a A B := by
    refine ⟨fun d V t => ?_,fun d => ⟨(v.ordinary d).trans (s.2 d).1,
      (v.effective d).trans (s.2 d).2⟩⟩
    obtain ⟨U,rfl,g⟩ := v.factor t
    obtain ⟨⟨L,M,r,u,⟨P,k,y,z⟩,j⟩,x⟩ := s.1 d _ g
    constructor
    · refine ⟨f ⁻¹' L,f ⁻¹' M,mt v.1.preimage_subset_preimage_iff.mp r,
        mt v.1.preimage_subset_preimage_iff.mp u,?_⟩
      rw [atom_eq v.1,atom_eq v.1]
      exact ⟨⟨P,k,y,z⟩,j⟩
    obtain ⟨l,e⟩ := v.1.hasRightInverse
    apply project_crossing (f := l)
    have eq : (U ∘ f) ∘ l = U := funext fun i => congrArg U (e i)
    rwa [eq]
  obtain ⟨_,v⟩ := h
  exact pull (quotient p) (pull v (normalize w))

theorem assemble {A B : Prop} (p q : Instance)
    (g : (A → ∀ d ≥ 3, CEBalls.effective d p) ∧ (GridCode.Board.target p → A))
    (h : Specification True B q) (e : B → A) :
    NeuralCode.Spectrum (joinCodes p q) A B := by
  have z := h.1 trivial
  refine ⟨join_obstruction q z.2 p,fun d => ⟨?_,?_⟩⟩
  · constructor
    · intro u
      obtain ⟨k,r⟩ := project_ordinary u
      rw [ordinary_eq] at k
      exact ⟨(z.1 d).mp r,g.2 ⟨d,k⟩⟩
    rintro ⟨hd,w⟩
    have u := g.1 w d hd
    rw [←effective_eq] at u
    exact (join_ordinary (by omega : 0 < d)).mpr ⟨forget u,(z.1 d).mpr hd⟩
  constructor
  · exact fun u => (h.2.2 d).mp (project_effective u).2
  rintro ⟨hd,w⟩
  have u := g.1 (e w) d hd
  rw [←effective_eq] at u
  exact (join_effective (by omega : 0 < d)).mpr ⟨u,(h.2.2 d).mpr ⟨hd,w⟩⟩

end JoinedFamily
#print axioms JoinedFamily.lift_spec
#print axioms JoinedFamily.assemble

/-! # An injective primitive recursive refinement of simultaneous classification -/
open NeuralCode Incidence InputFamily Set
namespace JoinedFamily

theorem construct {A B : ℕ → Prop} (a : NeuralCode.Sigma2 A) (b : NeuralCode.Sigma3 B)
    (e : ∀ n, B n → A n) : ∃ F, Encodes A B F := by
  obtain ⟨G,g,v⟩ := BoundedField.ordinary_positive a
  have c : NeuralCode.Sigma3 (fun z : ℕ => B z.unpair.1) :=
    ConvexRecognition.Three.pre b (Primrec.fst.comp Primrec.unpair).to_comp
  obtain ⟨U,t⟩ := exists_universal
  obtain ⟨i,h,_⟩ := subfamily t c
  let H := sectionAt U i
  let F := combine G H
  have y : Primrec F := combine_pr g h.1
  have z : sorted F := increasing G h.2.1 (fun n => (h.2.2.2.2.1 n).1)
  refine ⟨F,y,z,readAt_pr y,family_pr y z,fun _ => ExactCompiler.normalized _,
    fun n p m => ⟨readAt_valid z m,lift_spec m (normalize ?_)⟩⟩
  have k : Specification True (B n) (H (address G H n)) := by
    have w := h.works (address G H n)
    simpa only [H,address,Nat.unpair_pair] using w
  exact assemble _ _ (v n) k (e n)

theorem Encodes.models {A B F} (c : Encodes A B F) (n : ℕ) :
    NeuralCode.Spectrum (F n) (A n) (B n) :=
  (c.2.2.2.2.2 n _ (identical _)).2

theorem unrestricted (A B : ℕ → Prop) :
    (∃ F, Encodes A B F) ↔ NeuralCode.Sigma2 A ∧ NeuralCode.Sigma3 B ∧ ∀ n, B n → A n := by
  constructor
  · rintro ⟨F,c⟩
    exact NeuralCode.simultaneous_classification.mp ⟨F,c.1.to_comp,c.models⟩
  rintro ⟨a,b,e⟩
  exact construct a b e

end JoinedFamily
#print axioms JoinedFamily.construct
#print axioms JoinedFamily.unrestricted

