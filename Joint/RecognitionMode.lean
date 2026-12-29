import PrimitivePair

/-! # Selecting the dimension as part of the input

Mode zero allows an arbitrary dimension. Mode d+1 fixes dimension d.
The uniform upper bounds also cover dimensions zero, one and two.
-/
open NeuralCode Incidence Set
namespace RecognitionMode

abbrev Task := ℕ × Instance

def test (Q : ℕ → Instance → Prop) (s : ℕ) (p : Instance) :=
  if s = 0 then SomeDimension Q p else Q (s-1) p

def dim (s u : ℕ) :=
  if s = 0 then u.unpair.1 else s-1

def high (s : ℕ) := s = 0 ∨ 4 ≤ s

theorem choose (s : ℕ) (p : Instance)
    {Q : ℕ → Instance → Prop} {M : ℕ → Instance → ℕ → Prop}
    (spec : ∀ d p, Q d p ↔ ∃ v, M d p v) :
    test Q s p ↔ ∃ u, M (dim s u) p u.unpair.2 := by
  by_cases h : s = 0
  · simp only [test,dim,if_pos h,SomeDimension,spec]
    constructor
    · rintro ⟨d,v,k⟩
      exact ⟨Nat.pair d v,by simpa only [Nat.unpair_pair] using k⟩
    exact fun ⟨u,k⟩ => ⟨_,_,k⟩
  simp only [test,dim,if_neg h,spec]
  constructor
  · rintro ⟨v,k⟩
    exact ⟨Nat.pair 0 v,by simpa only [Nat.unpair_pair] using k⟩
  exact fun ⟨u,k⟩ => ⟨_,k⟩

theorem dim_pr : Primrec₂ dim :=
  Primrec.ite (Primrec.eq.comp .fst (.const 0)) (Primrec.fst.comp (Primrec.unpair.comp .snd))
    (Primrec.nat_sub.comp .fst (.const 1))

def plain (x : Task) := test Ordinary x.1 x.2
def computableModel (x : Task) := test NeuralCode.Effective x.1 x.2

theorem ordinary : NeuralCode.Sigma2 plain := by
  have p := Primrec.fst (α := Task × ℕ) (β := ℕ)
  have s := Primrec.fst.comp (Primrec.fst.comp p)
  have z := Primrec.snd.comp (Primrec.fst.comp p)
  have u := Primrec.snd.comp p
  have q := Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp u))
  have m := Primrec.unpair.comp (Primrec.snd.comp q)
  have r := RatTest.matrix_pr (Primrec.fst.comp z) (dim_pr.comp s u)
    (Primrec.fst.comp q) Primrec.snd (Primrec.fst.comp m) (Primrec.snd.comp m)
    (Primrec.snd.comp z)
  refine ⟨_,r.computablePred,fun x => ?_⟩
  apply choose (M := fun d p u => ∀ v, RatTest.run d p u v)
  intro d a
  rw [ordinary_eq]
  exact RatTest.as_run d a

theorem effective : NeuralCode.Sigma3 computableModel := by
  have l := Primrec.fst (α := (Task × ℕ) × ℕ) (β := ℕ)
  have p := Primrec.fst.comp l
  have s := Primrec.fst.comp (Primrec.fst.comp p)
  have z := Primrec.snd.comp (Primrec.fst.comp p)
  have u := Primrec.snd.comp p
  have r := CEBalls.matrix_pr' (dim_pr.comp s u) z
    (Primrec.snd.comp (Primrec.unpair.comp u)) (Primrec.snd.comp l) Primrec.snd
  refine ⟨_,r.computablePred,fun x => ?_⟩
  apply choose (M := fun d p u => ∀ v, ∃ w, CEBalls.matrix d p u v w)
  intro d a
  rw [effective_eq]
  exact CEBalls.spec d a

theorem included (x : Task) (h : computableModel x) : plain x := by
  unfold computableModel test at h
  unfold plain test
  by_cases o : x.1 = 0 <;> simp only [o,if_true,if_false] at h ⊢
  · obtain ⟨d,u⟩ := h
    exact ⟨d,NeuralCode.forget u⟩
  exact NeuralCode.forget h

end RecognitionMode
#print axioms RecognitionMode.ordinary
#print axioms RecognitionMode.effective
#print axioms RecognitionMode.included

/-! # Both recognition questions are invariant under exact quotient and relabeling -/
open NeuralCode Incidence Set
namespace RecognitionMode

theorem test_iff {Q : ℕ → Instance → Prop} {p q : Instance}
    (h : ∀ d, Q d p ↔ Q d q) (s : ℕ) :
    test Q s p ↔ test Q s q := by
  unfold test
  split
  · exact exists_congr h
  exact h _

theorem ordinary_same {p q : Instance} (e : Similar p q) (d : ℕ) :
    Ordinary d p ↔ Ordinary d q := by
  obtain ⟨_,h⟩ := e
  exact ((quotient p).ordinary d).trans ((h.ordinary d).trans ((quotient q).ordinary d).symm)

theorem effective_same {p q : Instance} (e : Similar p q) (d : ℕ) :
    NeuralCode.Effective d p ↔ NeuralCode.Effective d q := by
  obtain ⟨_,h⟩ := e
  exact ((quotient p).effective d).trans ((h.effective d).trans ((quotient q).effective d).symm)

def Matches (s t : ℕ) (p q : Instance) :=
  (test Ordinary s p ↔ test Ordinary t q) ∧
  (test NeuralCode.Effective s p ↔ test NeuralCode.Effective t q)

theorem identical_mode {s : ℕ} {p q} (e : Similar p q) : Matches s s p q :=
  ⟨test_iff (ordinary_same e) _,test_iff (effective_same e) _⟩

theorem Matches.symm {s t p q} (h : Matches s t p q) : Matches t s q p :=
  ⟨h.1.symm,h.2.symm⟩

theorem Matches.trans {s t u p q r} (h : Matches s t p q) (k : Matches t u q r) :
    Matches s u p r :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem threshold {Q : ℕ → Instance → Prop} {p : Instance} {A : Prop}
    (g : ∀ d, Q d p ↔ 3 ≤ d ∧ A) {s : ℕ} (h : high s) :
    test Q s p ↔ A := by
  unfold test
  split
  · exact ⟨fun ⟨d,v⟩ => ((g d).mp v).2,fun v => ⟨3,(g 3).mpr ⟨le_rfl,v⟩⟩⟩
  next e =>
    have k : 3 ≤ s-1 := by unfold high at h; omega
    exact (g _).trans (and_iff_right k)

theorem mode_of_spectrum {s t p q}
    (v : NeuralCode.Spectrum q (test Ordinary s p) (test NeuralCode.Effective s p))
    (h : high t) : Matches s t p q :=
  ⟨(threshold (fun d => (v.2 d).1) h).symm,(threshold (fun d => (v.2 d).2) h).symm⟩

end RecognitionMode
#print axioms RecognitionMode.identical_mode
#print axioms RecognitionMode.mode_of_spectrum

/-! # One embedding handles all dimension choices and both recognition questions -/
open NeuralCode Incidence Set
namespace RecognitionMode

open RealDec JoinedFamily InputFamily

def untag (n : ℕ) : Task := parseN (n-1)

def tag (s : ℕ) (p : Instance) := packN (s,p) + 1

theorem untag_pr : Primrec untag :=
  parseN_pr.comp (Primrec.nat_sub.comp .id (.const 1))

theorem tag_pr : Primrec₂ tag :=
  Primrec.succ.comp Primrec.encode

theorem untag_tag (s : ℕ) (p : Instance) : untag (tag s p) = (s,p) := by
  simp only [untag,tag,Nat.add_sub_cancel,parse_pack]

theorem tag_large (s : ℕ) (p : Instance) : packN p < tag s p := by
  rw [tag,packN,Encodable.encode_prod_val]
  exact Nat.lt_succ_of_le (Nat.right_le_pair ..)

theorem size_le (p : Instance) : p.1 ≤ packN p := by
  rcases p with ⟨n,l⟩
  rw [packN,Encodable.encode_prod_val,Encodable.encode_nat]
  exact Nat.left_le_pair ..

def Source (F : ℕ → Instance) :=
  Encodes (fun n => plain (untag n)) (fun n => computableModel (untag n)) F

theorem source : ∃ F, Source F :=
  construct (ConvexRecognition.Two.pre ordinary untag_pr.to_comp)
    (ConvexRecognition.Three.pre effective untag_pr.to_comp) (fun _ => included _)

variable {F : ℕ → Instance}

def convert (F : ℕ → Instance) (s : ℕ) (p : Instance) :=
  F (tag s p)

def restore (F : ℕ → Instance) (q : Instance) :=
  untag (readAt F q)

theorem convert_pr (w : Source F) : Primrec₂ (convert F) :=
  w.1.comp tag_pr

theorem restore_pr (w : Source F) : Primrec (restore F) :=
  untag_pr.comp w.2.2.1

theorem decode (w : Source F) {s : ℕ} {p q : Instance} (e : Similar q (convert F s p)) :
    restore F q = (s,p) := by
  rw [restore,readAt_valid w.2.1 e,untag_tag]

theorem grows (w : Source F) (s : ℕ) (p : Instance) :
    packN p < columns (convert F s p) :=
  (tag_large s p).trans_le (StrictMono.le_apply w.2.1)

theorem models (w : Source F) {s : ℕ} {p q : Instance} (e : Similar q (convert F s p)) :
    NeuralCode.Spectrum q (test Ordinary s p) (test NeuralCode.Effective s p) := by
  have t := (w.2.2.2.2.2 (tag s p) q e).2
  simpa only [untag_tag,plain,computableModel] using t

theorem simultaneous :
    ∃ F : ℕ → Instance → Instance, ∃ G : Instance → Task,
      Primrec₂ F ∧ Primrec G ∧ ∀ s p,
        ExactCompiler.Normal (F s p) ∧ packN p < columns (F s p) ∧
        ∀ q, Similar q (F s p) → G q = (s,p) ∧
          NeuralCode.Spectrum q (test Ordinary s p) (test NeuralCode.Effective s p) := by
  obtain ⟨F,w⟩ := source
  exact ⟨_,_,convert_pr w,restore_pr w,fun s p =>
    ⟨w.2.2.2.2.1 _,grows w s p,fun _ e => ⟨decode w e,models w e⟩⟩⟩

end RecognitionMode
#print axioms RecognitionMode.source
#print axioms RecognitionMode.simultaneous

