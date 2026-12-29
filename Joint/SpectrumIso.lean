import SpectrumIndex
import DistinctUnion
import RecognitionIso

/-! # A recoverable transformation preserving all oracle spectra -/
open NeuralCode Nat.Partrec RealDec PositiveInfo
open scoped Classical
noncomputable section
namespace SpectrumIndex

open Incidence RecognitionMode InputFamily JoinedFamily

theorem Represents.each {j : ℕ → ℕ} (h : Represents grids j) (x : ℕ) :
    Captures (untag x).1 (untag x).2 (j x) := by
  let f := fun y => if untag y = untag x then j x else j y
  have t : Represents grids f := by
    intro y k g
    by_cases u : untag y = untag x
    · unfold f
      rw [if_pos u,h]
      simp only [grids,u]
    · unfold f
      rw [if_neg u,h]
  have e := t.captures (untag x).1 (untag x).2
  simpa only [f,untag_tag,Prod.mk.eta,if_true] using e

theorem Captures.distinct {t : ℕ} {p : Instance} {j : ℕ} (a : Captures t p j) :
    Absolute t p (UnionCompiler.distinct j) := by
  obtain ⟨b,u,v,w⟩ := (UnionCompiler.distinct_ok j).2
  exact ⟨fun h => b (a.1.mp h),
    fun d => (u d).trans (and_congr_right fun _ => a.1.symm),
    fun d => (v d).trans (and_congr_right fun _ => a.2.1.symm),
    fun Y d => (w Y d).trans (and_congr_right fun _ => (a.2.2 Y).symm)⟩

theorem Absolute.spectrum {s : ℕ} {p q : Instance} (h : Absolute s p q) :
    NeuralCode.Spectrum q (test Ordinary s p) (test NeuralCode.Effective s p) :=
  ⟨fun d U u => (h.1 (((h.2.1 d).mp ⟨U,u⟩).2)).2 d U u,fun d => ⟨h.2.1 d,h.2.2.1 d⟩⟩

def FullSource (F : ℕ → Instance) : Prop :=
  Source F ∧ ∀ n, Absolute (untag n).1 (untag n).2 (F n)

theorem full_source : ∃ F, FullSource F := by
  obtain ⟨j,c,m,h⟩ := grid_indices
  let F := fun n => UnionCompiler.distinct (j n)
  have f : Primrec F := UnionCompiler.distinct_pr.comp c
  have g : sorted F := UnionCompiler.distinct_growth.comp m
  have a (n) : Absolute (untag n).1 (untag n).2 (F n) := (h.each n).distinct
  exact ⟨F,⟨f,g,readAt_pr f,family_pr f g,fun _ => (UnionCompiler.distinct_ok _).1,
    fun n _ e => ⟨readAt_valid g e,lift_spec e (a n).spectrum⟩⟩,a⟩

theorem oracle_same {p q : Instance} (e : Similar p q) (Y : ℕ → ℕ) (d : ℕ) :
    WithOracle Y d p ↔ WithOracle Y d q := by
  obtain ⟨_,h⟩ := e
  exact ((quotient p).oracle Y d).trans ((h.oracle Y d).trans ((quotient q).oracle Y d).symm)

theorem FullSource.models {F : ℕ → Instance} (h : FullSource F) (s : ℕ) (p q : Instance)
    (e : Similar q (convert F s p)) (Y : ℕ → ℕ) (d : ℕ) :
    WithOracle Y d q ↔ 3 ≤ d ∧ test (WithOracle Y) s p := by
  refine (oracle_same e Y d).trans ?_
  simpa only [untag_tag,convert] using (h.2 (tag s p)).2.2.2 Y d

theorem reversible :
    ∃ f : ℕ → Instance → Instance, ∃ g : Instance → Task,
      Primrec₂ f ∧ Primrec g ∧ ∀ s p,
        ExactCompiler.Normal (f s p) ∧ packN p < columns (f s p) ∧
        ∀ q, Similar q (f s p) → g q = (s,p) ∧
          NeuralCode.Spectrum q (test Ordinary s p) (test NeuralCode.Effective s p) ∧
          ∀ Y d, WithOracle Y d q ↔ 3 ≤ d ∧ test (WithOracle Y) s p := by
  obtain ⟨F,h⟩ := full_source
  exact ⟨convert F,restore F,convert_pr h.1,restore_pr h.1,fun s p =>
    ⟨h.1.2.2.2.2.1 _,grows h.1 s p,fun q e =>
      ⟨decode h.1 e,RecognitionMode.models h.1 e,h.models s p q e⟩⟩⟩

end SpectrumIndex
end
#print axioms SpectrumIndex.full_source
#print axioms SpectrumIndex.reversible

/-! # The same permutation works for every oracle -/
open NeuralCode PositiveInfo RecognitionMode CodeCanonical SpectrumIndex
noncomputable section
namespace ModeChange
variable {F : ℕ → Instance} {a b : Setting} {x : Instance}

theorem oracle_push (w : FullSource F) (Y : ℕ → ℕ) (a b : Setting) (hb : high b.mode)
    (x : Instance) :
    test (WithOracle Y) a.mode x ↔ test (WithOracle Y) b.mode (push F a b x) :=
  (threshold (w.models a.mode x _ (b.convention.agrees _).symm Y) hb).symm

theorem oracle_turn (w : FullSource F) (Y : ℕ → ℕ) (ha : high a.mode) (hb : high b.mode)
    (x : Instance) :
    test (WithOracle Y) a.mode x ↔ test (WithOracle Y) b.mode (turn F a b x) := by
  rw [turn]
  split
  next e =>
    have k := (oracle_push w Y b a ha (pull F b x)).symm
    rw [show push F b a (pull F b x) = x from has_edge e] at k
    exact k
  exact oracle_push w Y a b hb x

theorem oracle_move (w : FullSource F) (Y : ℕ → ℕ) (ha : high a.mode) (hb : high b.mode)
    (x : Instance) :
    test (WithOracle Y) a.mode x ↔ test (WithOracle Y) b.mode (move F a b x) :=
  (test_iff (oracle_same (a.convention.agrees x) Y) _).trans (oracle_turn w Y ha hb _)

theorem oracle_route (w : FullSource F) (Y : ℕ → ℕ) (ha : high a.mode) (hb : high b.mode)
    (x : Instance) :
    test (WithOracle Y) a.mode x ↔ test (WithOracle Y) b.mode (route F a b x) :=
  (oracle_move w Y ha base_high _).trans (oracle_move w Y base_high hb _)

def AllOracles (T : Job → Instance) :=
  Coherent T ∧ ∀ a b : Request, high a.2 → high b.2 → ∀ p Y,
    test (WithOracle Y) a.2 p ↔ test (WithOracle Y) b.2 (T ((a,b),p))

theorem all_oracles : ∃ T, AllOracles T := by
  obtain ⟨f,h⟩ := full_source
  exact ⟨drive f,coherent_of h.1,fun a b ha hb p Y =>
    oracle_route (a := regime a) (b := regime b) h Y ha hb p⟩

def degreeSet (s : ℕ) (p : Instance) := {Y | test (WithOracle Y) s p}

theorem degrees_eq (a : Request) (x : Instance) :
    degreeSet a.2 x = degreeSet a.2 (output a x) :=
  Set.ext fun Y => test_iff (oracle_same ((regime a).convention.agrees x) Y) _

def oracles (a : Request) : Space a → Set (ℕ → ℕ) :=
  Quotient.lift (degreeSet a.2) fun x y e => (degrees_eq a x).trans
    ((congrArg (degreeSet a.2) (show output a x = output a y from e)).trans (degrees_eq a y).symm)

theorem oracles_point (a : Request) (p) : oracles a (point a p) = degreeSet a.2 p := rfl

theorem oracle_iso {T} (h : AllOracles T) (a b : Request)
    (ha : high a.2) (hb : high b.2) (x : Space a) :
    oracles b (transport h.1 a b x) = oracles a x := by
  induction x using Quotient.inductionOn with
  | _ p => exact Set.ext fun Y => (h.2 a b ha hb p Y).symm

end ModeChange
end
#print axioms ModeChange.all_oracles
#print axioms ModeChange.oracle_iso

open NeuralCode PositiveInfo RecognitionMode CodeCanonical SpectrumIndex
noncomputable section
namespace ModeChange
variable {F : ℕ → Instance} {a b : Setting} {x : Instance}

/-- One family of bijections, simultaneous in all oracle degrees. -/
theorem oracle_isomorphisms :
    ∃ T : Job → Instance, Primrec T ∧ ∃ e : ∀ a b, Space a ≃ Space b,
      (∀ a b p, e a b (point a p) = point b (T ((a,b),p))) ∧
      (∀ a b x, (e a b).symm x = e b a x) ∧
      (∀ a b c x, e b c (e a b x) = e a c x) ∧
      ∀ a b, high a.2 → high b.2 → ∀ x,
        answers b (e a b x) = answers a x ∧ oracles b (e a b x) = oracles a x := by
  obtain ⟨f,h⟩ := all_oracles
  exact ⟨f,h.1.1,transport h.1,fun _ _ _ => rfl,fun _ _ _ => rfl,carry_chain h.1,
    fun a b ha hb x => ⟨simultaneous_iso h.1 a b ha hb x,oracle_iso h a b ha hb x⟩⟩

theorem literal_oracle_isomorphisms :
    ∃ f : (ℕ × ℕ) × Instance → Instance, Primrec f ∧
      (∀ s p, f ((s,s),p) = p) ∧
      (∀ s t u p, f ((t,u),f ((s,t),p)) = f ((s,u),p)) ∧
      (∀ s t p, f ((t,s),f ((s,t),p)) = p) ∧
      ∀ s t, high s → high t → ∀ p,
        Matches s t p (f ((s,t),p)) ∧ ∀ Y,
          test (WithOracle Y) s p ↔ test (WithOracle Y) t (f ((s,t),p)) := by
  obtain ⟨f,h,a⟩ := all_oracles
  let L : ℕ → Request := fun n => (false,n)
  have u : Primrec L := (Primrec.const false).pair .id
  refine ⟨fun z => f ((L z.1.1,L z.1.2),z.2),
    h.1.comp (((u.comp (Primrec.fst.comp .fst)).pair (u.comp (Primrec.snd.comp .fst))).pair .snd),
    fun s p => h.2.1 (L s) p,fun s t v p => h.2.2.1 (L s) (L t) (L v) p,
    fun s t p => h.inverse (L s) (L t) p,?_⟩
  exact fun s t v w p => ⟨h.2.2.2.2.2 (L s) (L t) p v w,a (L s) (L t) v w p⟩

end ModeChange
end
#print axioms ModeChange.oracle_isomorphisms
#print axioms ModeChange.literal_oracle_isomorphisms

