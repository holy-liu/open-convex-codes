import IncreasingIndices

/-! # A uniform bounded decoder for any primitive recursive family of increasing width -/
open NeuralCode Incidence Set ExactCompiler PositiveInfo
namespace InputFamily

def sorted (F : ℕ → NeuralCode.Instance) := StrictMono (fun n => columns (F n))

def readAt (F : ℕ → NeuralCode.Instance) (p : NeuralCode.Instance) :=
  let m := (Incidence.reduce p).1
  Nat.findGreatest (fun n => (Incidence.reduce (F n)).1 = m) m

def family (F : ℕ → NeuralCode.Instance) (p : NeuralCode.Instance) :=
  ∃ n, Similar p (F n)

variable {F : ℕ → NeuralCode.Instance}

theorem readAt_pr (c : Primrec F) : Primrec (readAt F) := by
  have m := Primrec.fst.comp Incidence.reduce_pr
  exact Primrec.nat_findGreatest m
    (Primrec.eq.comp (m.comp (c.comp .snd)) (m.comp .fst))

theorem readAt_width (h : sorted F) {n p} (e : columns p = columns (F n)) :
    readAt F p = n := by
  have g : StrictMono (fun i => (Incidence.reduce (F i)).1) := by
    simp_rw [minimal]
    exact h
  have t : (Incidence.reduce (F n)).1 = (Incidence.reduce p).1 := by
    rw [minimal,minimal,e]
  exact g.injective ((Nat.findGreatest_spec
    (P := fun j => (Incidence.reduce (F j)).1 = (Incidence.reduce p).1)
    (show n ≤ (Incidence.reduce p).1 from g.le_apply.trans t.le) t).trans t.symm)

theorem readAt_valid (h : sorted F) {n p} (e : Similar p (F n)) :
    readAt F p = n :=
  readAt_width h e.width

theorem inside (h : sorted F) (p) : family F p ↔ Similar p (F (readAt F p)) := by
  constructor
  · rintro ⟨i,u⟩
    rw [readAt_valid h u]
    exact u
  exact fun v => ⟨_,v⟩

theorem family_pr (c : Primrec F) (h : sorted F) : PrimrecPred (family F) :=
  (similar_pr.comp Primrec.id (c.comp (readAt_pr c))).of_eq fun p => (inside h p).symm

theorem no_duplicates (h : sorted F) {m n} :
    Similar (F m) (F n) ↔ m = n :=
  ⟨fun v => StrictMono.injective h v.width,by rintro rfl; exact identical _⟩

end InputFamily
#print axioms InputFamily.readAt_width
#print axioms InputFamily.family_pr
#print axioms InputFamily.no_duplicates

/-! # Compiling two arbitrary predicates at once on a recognizable subfamily -/
open NeuralCode Incidence Set ExactCompiler PositiveInfo
namespace InputFamily

def Specification (A B : Prop) (p : NeuralCode.Instance) :=
  (A → Geometry p) ∧ (∀ d, Ordinary d p ↔ 3 ≤ d ∧ A) ∧
    (∀ d, NeuralCode.Effective d p ↔ 3 ≤ d ∧ B)

def Embeds (A B : ℕ → Prop) (F : ℕ → NeuralCode.Instance) :=
  Primrec F ∧ sorted F ∧ Primrec (readAt F) ∧ PrimrecPred (family F) ∧
  (∀ n, Normal (F n) ∧ inOrbit (F n)) ∧
  ∀ n p, Similar p (F n) → readAt F p = n ∧ Specification (A n) (B n) p

theorem compile_pair {A B : ℕ → Prop}
    (a : REPred (fun n => ¬ A n)) (b : NeuralCode.Sigma3 B) (h : ∀ n, B n → A n) :
    ∃ F, Embeds A B F := by
  obtain ⟨j,c,m,t⟩ := gated_indices a b
  let F := fun n => distinct (j n)
  have f : Primrec F := distinct_pr.comp c
  have g : sorted F := distinct_growth.comp m
  refine ⟨F,f,g,readAt_pr f,family_pr f g,
    fun n => ⟨(retrievable.2.2.2.2 _).1,_,identical _⟩,fun n p r => ⟨readAt_valid g r,?_⟩⟩
  have v := r.correct (retrievable.2.2.2.2 (j n)).2
  refine ⟨fun l => v.1 ((t n).1.mpr l),fun d => ?_,fun d => ?_⟩
  · rw [v.2.1,(t n).1]
  rw [v.2.2.1,(t n).2]
  exact and_congr Iff.rfl ⟨And.right,fun w => ⟨h n w,w⟩⟩

theorem Embeds.works {A B F} (z : Embeds A B F) (n : ℕ) :
    Specification (A n) (B n) (F n) :=
  (z.2.2.2.2.2 n _ (identical _)).2

theorem Embeds.inverse {A B F} (z : Embeds A B F) : Function.LeftInverse (readAt F) F :=
  fun n => readAt_valid z.2.1 (identical (F n))

end InputFamily
#print axioms InputFamily.compile_pair
#print axioms InputFamily.Embeds.works
#print axioms InputFamily.Embeds.inverse

/-! # Necessity on the entire orbit family -/
open NeuralCode Incidence Set ExactCompiler PositiveInfo
namespace InputFamily

def Admissible (A B : ℕ → Prop) :=
  REPred (fun n => ¬ A n) ∧ NeuralCode.Sigma3 B ∧ ∀ n, B n → A n

def Represents (A B : ℕ → Prop) :=
  ∃ F : ℕ → NeuralCode.Instance, Computable F ∧ ∀ n, inOrbit (F n) ∧
    (Ordinary 3 (F n) ↔ A n) ∧ (NeuralCode.Effective 3 (F n) ↔ B n)

theorem no_path : REPred (fun i => ¬∃ g, Branch (allowedAt i) g) := by
  have v := (Primrec.eq.comp PathCheck.survives_pr (Primrec.const false)).computablePred.to_re
  exact (PathSplice.plain (Pos.re (A := fun _ => True) v).ex).of_eq
    fun i => (NC.runtime_negative i).symm

theorem need {A B} (r : Represents A B) : Admissible A B := by
  obtain ⟨F,f,t⟩ := r
  have a (n) : (∃ g, Branch (allowedAt (recover (F n))) g) ↔ A n :=
    (and_iff_right (le_refl 3)).symm.trans
      (((orbit_correct (t n).1).2.1 3).symm.trans (t n).2.1)
  have b (n) := (t n).2.2
  have c : REPred (fun n => ¬∃ g, Branch (allowedAt (recover (F n))) g) :=
    (show Partrec _ from no_path).comp (recover_pr.to_comp.comp f)
  refine ⟨c.of_eq (fun n => not_congr (a n)),?_,fun n h => ?_⟩
  · have eq : B = fun n => NeuralCode.Effective 3 (F n) :=
      funext fun n => propext (b n).symm
    rw [eq]
    exact ConvexRecognition.Three.pre (NeuralCode.effective.2 3 le_rfl).1 f
  have u := ((orbit_correct (t n).1).2.2.1 3).mp ((b n).mpr h)
  obtain ⟨g,v,_⟩ := u.2
  exact (a n).mp ⟨g,v⟩

theorem sufficient {A B} (h : Admissible A B) : ∃ F, Embeds A B F :=
  compile_pair h.1 h.2.1 h.2.2

theorem basic {A B} (e : ∃ F, Embeds A B F) : Represents A B := by
  obtain ⟨F,h⟩ := e
  exact ⟨F,h.1.to_comp,fun n => ⟨(h.2.2.2.2.1 n).2,
    ((h.works n).2.1 3).trans (and_iff_right le_rfl),
    ((h.works n).2.2 3).trans (and_iff_right le_rfl)⟩⟩

theorem pair_classification (A B : ℕ → Prop) :
    (Represents A B ↔ Admissible A B) ∧
    (Admissible A B ↔ ∃ F, Embeds A B F) :=
  ⟨⟨need,fun a => basic (sufficient a)⟩,⟨sufficient,fun e => need (basic e)⟩⟩

end InputFamily
#print axioms InputFamily.no_path
#print axioms InputFamily.need
#print axioms InputFamily.pair_classification

/-! # A single recognizable family whose every member forces the geometry -/
open NeuralCode Incidence Set ExactCompiler PositiveInfo
namespace InputFamily

abbrev U := ConvexRecognition.universal

def Universal (F : ℕ → NeuralCode.Instance) := Embeds (fun _ => True) U F

theorem exists_universal : ∃ F, Universal F := by
  have p : ComputablePred (fun _ : ℕ => ¬True) :=
    computablePred_iff_computable_decide.mpr (Computable.const false)
  exact compile_pair p.to_re (ConvexRecognition.normal.mpr ConvexRecognition.universal_three)
    (fun _ _ => trivial)

variable {F : ℕ → NeuralCode.Instance}

theorem everything (h : Universal F) {p} (a : family F p) :
    Geometry p ∧ (∀ d, NeuralCode.Effective d p ↔ 3 ≤ d ∧ U (readAt F p)) := by
  have t := (h.2.2.2.2.2 _ _ ((inside h.2.1 p).mp a)).2
  exact ⟨t.1 trivial,t.2.2⟩

theorem sections {B : ℕ → Prop} (b : NeuralCode.Sigma3 B) :
    ∃ i, ∀ x, U (Nat.pair i x) ↔ B x := by
  obtain ⟨i,c⟩ := ConvexRecognition.column
    (ConvexRecognition.Three.pre b (Primrec.snd.comp Primrec.unpair).to_comp)
  exact ⟨i,fun x => by simpa only [Nat.unpair_pair] using c x⟩

def sectionAt (F : ℕ → NeuralCode.Instance) (i x : ℕ) :=
  F (Nat.pair i x)

theorem subfamily (h : Universal F) {B : ℕ → Prop} (b : NeuralCode.Sigma3 B) :
    ∃ i, Embeds (fun _ => True) B (sectionAt F i) ∧
      ∀ n, family F (sectionAt F i n) := by
  obtain ⟨i,v⟩ := sections b
  have c : Primrec (sectionAt F i) := h.1.comp (ConvexRecognition.slice_pr i)
  have t : sorted (sectionAt F i) :=
    fun _ _ lt => h.2.1 (Nat.pair_lt_pair_right i lt)
  refine ⟨i,⟨c,t,readAt_pr c,family_pr c t,
    fun n => h.2.2.2.2.1 _,fun n p r => ⟨readAt_valid t r,?_⟩⟩,
    fun n => ⟨Nat.pair i n,identical _⟩⟩
  rw [← v]
  exact (h.2.2.2.2.2 _ p r).2

end InputFamily
#print axioms InputFamily.exists_universal
#print axioms InputFamily.everything
#print axioms InputFamily.subfamily

