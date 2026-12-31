import SpectrumReduction

/-! # Effective coanalytic completeness of comparing realization spectra

The same injective primitive recursive reduction works for both
predicates. Its outputs are realizable in dimension three, have
no computable realization in any dimension and contain the fixed
target spectrum. The target can have any dimension requirement.
-/
open RealDec FiniteOracle PositiveInfo RecognitionMode BaireTree
open NeuralCode (Branch ComputesBranch Instance Ordinary Geometry)
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {p q : Task} {Y Z : Oracle} {s t : ℕ}

def SubAt (s : ℕ) (q : Task) (u : Instance) := Included ((s,u),q)
def EqAt (s : ℕ) (q : Task) (u : Instance) := Equal ((s,u),q)

theorem reduce_fixed {B : ℕ → Prop} (a : Coanalytic B) (h : Proper q) :
    ∃ f : ℕ → Instance, Primrec f ∧ (∀ i j, Incidence.Similar (f i) (f j) → i = j) ∧
      ∀ i, Promised (f i) ∧ ∀ s, high s → Compares (B i) (s,f i) q := by
  obtain ⟨F,r,k,w⟩ := uniform_comparison (a.pre (Primrec.snd (α := Task)))
  exact ⟨fun i => F (q,i),r.comp ((Primrec.const q).pair .id),
    fun i j z => congrArg Prod.snd (k (q,i) (q,j) z),fun i => w (q,i) h⟩

theorem complete_fixed (m : high s) (h : Proper q) :
    Complete (SubAt s q) ∧ Complete (EqAt s q) := by
  have t := ((Primrec.const s).pair (Primrec.id (α := Instance))).pair (.const q)
  constructor
  · refine ⟨inclusion.pre t,fun B a => ?_⟩
    obtain ⟨f,p,r,w⟩ := reduce_fixed a h
    exact ⟨f,p,fun {i j} z => r i j (by rw [z]; exact Incidence.identical _),
      fun i => ((w i).2 s m).2.1⟩
  refine ⟨equality.pre t,fun B a => ?_⟩
  obtain ⟨f,p,r,w⟩ := reduce_fixed a h
  exact ⟨f,p,fun {i j} z => r i j (by rw [z]; exact Incidence.identical _),
    fun i => ((w i).2 s m).2.2⟩

theorem proper_target : ∃ u : Instance, ∀ t, high t → Proper (t,u) ∧
    ∀ Y, Spectrum (t,u) Y ↔ BinaryDNR Y := by
  obtain ⟨u,g,n,k⟩ := NeuralCode.maximal_degree
  refine ⟨u,fun t a => ⟨⟨?_,?_⟩,fun Y => threshold (k Y).1 a⟩⟩
  · have e (d) : Ordinary d u ↔ 3 ≤ d ∧ True := (g.1 d).trans (and_iff_left trivial).symm
    exact (threshold e a).mpr trivial
  intro b
  exact NeuralCode.no_computable_dnr (Computable.const _)
    ((threshold (k OracleBarrier.zero).1 a).mp ((bottom _).mpr b))

end SpectrumOrder
end
#print axioms SpectrumOrder.reduce_fixed
#print axioms SpectrumOrder.complete_fixed
#print axioms SpectrumOrder.proper_target

open FiniteOracle
namespace BaireTree

variable {X D : Type} [Primcodable X] [Primcodable D]

theorem Complete.lift {A : X → Prop} {B : D → Prop} {f : X → D}
    (a : Complete A) (b : Coanalytic B) (p : Primrec f) (u : Function.Injective f)
    (e : ∀ x, A x ↔ B (f x)) : Complete B := by
  refine ⟨b,fun C h => ?_⟩
  obtain ⟨g,m,j,r⟩ := a.2 C h
  exact ⟨fun i => f (g i),p.comp m,u.comp j,fun i => (r i).trans (e _)⟩

theorem Complete.many_one {A : X → Prop} (a : Complete A)
    {B : ℕ → Prop} (b : Coanalytic B) : ManyOneReducible B A := by
  obtain ⟨f,p,_,e⟩ := a.2 B b
  exact ⟨f,p.to_comp,e⟩

end BaireTree

open RealDec FiniteOracle PositiveInfo RecognitionMode BaireTree
open NeuralCode (Branch ComputesBranch Instance Ordinary Geometry)
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {p q : Task} {Y Z : Oracle} {s t : ℕ}

def PairSub (s t : ℕ) (z : Instance × Instance) := Included ((s,z.1),(t,z.2))
def PairEq (s t : ℕ) (z : Instance × Instance) := Equal ((s,z.1),(t,z.2))

theorem complete_pair (a : high s) (b : high t) :
    Complete (PairSub s t) ∧ Complete (PairEq s t) := by
  obtain ⟨u,w⟩ := proper_target
  obtain ⟨k,j⟩ := complete_fixed a (w t b).1
  have m := ((Primrec.const s).pair (Primrec.fst (α := Instance) (β := Instance))).pair
    ((Primrec.const t).pair .snd)
  have p := (Primrec.id (α := Instance)).pair (.const u)
  have r : Function.Injective (fun x : Instance => (x,u)) := fun _ _ h => congrArg Prod.fst h
  exact ⟨k.lift (inclusion.pre m) p r (fun _ => Iff.rfl),
    j.lift (equality.pre m) p r (fun _ => Iff.rfl)⟩

theorem complete_tasks : Complete Included ∧ Complete Equal := by
  have a : high 0 := Or.inl rfl
  obtain ⟨k,j⟩ := complete_pair a a
  have p := ((Primrec.const 0).pair (Primrec.fst (α := Instance) (β := Instance))).pair
    ((Primrec.const 0).pair .snd)
  have r : Function.Injective (fun z : Instance × Instance => ((0,z.1),(0,z.2))) :=
    fun _ _ h => congrArg (fun z : Task × Task => (z.1.2,z.2.2)) h
  exact ⟨k.lift inclusion p r (fun _ => Iff.rfl),j.lift equality p r (fun _ => Iff.rfl)⟩

theorem fixed_dimensions (d e : ℕ) (hd : 3 ≤ d) (he : 3 ≤ e) :
    Complete (fun z : Instance × Instance => ∀ Y, WithOracle Y d z.1 → WithOracle Y e z.2) ∧
    Complete (fun z : Instance × Instance => ∀ Y, WithOracle Y d z.1 ↔ WithOracle Y e z.2) := by
  have a : high (d+1) := Or.inr (by omega)
  have b : high (e+1) := Or.inr (by omega)
  have j := complete_pair a b
  unfold PairSub PairEq Included Equal Below FiniteOracle.Spectrum test at j
  simpa only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] using j

theorem unrestricted :
    Complete (fun z : Instance × Instance =>
      ∀ Y, (∃ d, WithOracle Y d z.1) → ∃ e, WithOracle Y e z.2) ∧
    Complete (fun z : Instance × Instance =>
      ∀ Y, (∃ d, WithOracle Y d z.1) ↔ ∃ e, WithOracle Y e z.2) :=
  complete_pair (s := 0) (t := 0) (Or.inl rfl) (Or.inl rfl)

end SpectrumOrder
end
#print axioms SpectrumOrder.complete_tasks
#print axioms SpectrumOrder.fixed_dimensions
#print axioms SpectrumOrder.unrestricted
#print axioms BaireTree.Complete.many_one
