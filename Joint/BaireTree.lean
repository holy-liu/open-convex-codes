import OracleTests

/-! # Lightface coanalytic predicates via well-founded trees

A bad branch must pass every prefix test, including the empty one.
The tests need not be prefix closed. Intersecting with all earlier
tests gives a genuine tree with the same branches.
-/
open RealDec FiniteOracle Nat.Partrec
open scoped Classical
noncomputable section
namespace BaireTree
variable {X V : Type} [Primcodable X] [Primcodable V]

def PathAt (P : X × Seq → Prop) (x : X) (f : Oracle) := ∀ n, P (x,cut f n)

def Well (P : X × Seq → Prop) (x : X) := ¬∃ f, PathAt P x f

def Coanalytic (A : X → Prop) :=
  ∃ P : X × Seq → Prop, PrimrecPred P ∧ ∀ x, A x ↔ Well P x

def Complete (A : X → Prop) :=
  Coanalytic A ∧ ∀ B : ℕ → Prop, Coanalytic B →
    ∃ f : ℕ → X, Primrec f ∧ Function.Injective f ∧ ∀ i, B i ↔ A (f i)

def Earlier (P : X × Seq → Prop) (z : X × Seq) :=
  ∀ i ∈ List.range (z.2.length+1), P (z.1,z.2.take i)

theorem earlier_pr {P : X × Seq → Prop} (a : PrimrecPred P) : PrimrecPred (Earlier P) := by
  have t := Primrec.fst (α := X × Seq) (β := ℕ)
  exact RatTest.ball (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp .snd)))
    (a.comp ((Primrec.fst.comp t).pair (Primrec.list_take.comp .snd (Primrec.snd.comp t))))

omit [Primcodable X] in
theorem earlier_mono {P : X × Seq → Prop} {x : X} {u v : Seq} (h : u <+: v)
    (a : Earlier P (x,v)) : Earlier P (x,u) := by
  intro i j
  have l := h.length_le
  have e := Nat.le_of_lt_succ (List.mem_range.mp j)
  have b : u.take i = v.take i :=
    (List.IsPrefix.take h i).eq_of_length (by simp [min_eq_left e,min_eq_left (e.trans l)])
  exact b.symm ▸ a i (List.mem_range.mpr (Nat.lt_succ_of_le (e.trans l)))

omit [Primcodable X] in
theorem earlier_path {P : X × Seq → Prop} {x : X} {f : Oracle} :
    PathAt (Earlier P) x f ↔ PathAt P x f := by
  constructor
  · exact fun h n => by simpa [take_cut f (le_refl n)] using h n n (by simp)
  intro h n i j
  have l : i ≤ n := by simpa using j
  change P (x,(cut f n).take i)
  rw [take_cut f l]
  exact h i

theorem Coanalytic.pre {A : X → Prop} {f : V → X}
    (a : Coanalytic A) (b : Primrec f) : Coanalytic fun x => A (f x) := by
  obtain ⟨P,p,e⟩ := a
  exact ⟨_,p.comp ((b.comp (Primrec.fst (β := Seq))).pair .snd),fun x => e (f x)⟩

theorem Coanalytic.congr {A B : X → Prop} (a : Coanalytic A)
    (h : ∀ x, A x ↔ B x) : Coanalytic B :=
  (funext fun x => propext (h x)) ▸ a

end BaireTree
end
#print axioms BaireTree.earlier_path
#print axioms BaireTree.Coanalytic.pre

open RealDec FiniteOracle Nat.Partrec
open scoped Classical
noncomputable section
namespace BaireTree
variable {X V : Type} [Primcodable X] [Primcodable V]

def Disjoin (P Q : X × Seq → Prop) (z : X × Seq) :=
  z.2.length = 0 ∨
    (z.2.getD 0 0 = 0 ∧ P (z.1,z.2.tail)) ∨
    (¬z.2.getD 0 0 = 0 ∧ Q (z.1,z.2.tail))

theorem disjoin_pr {P Q : X × Seq → Prop} (a : PrimrecPred P) (b : PrimrecPred Q) :
    PrimrecPred (Disjoin P Q) := by
  have t := Primrec.snd (α := X) (β := Seq)
  have w := Primrec.fst.pair (Primrec.list_tail.comp t)
  have j := Primrec.eq.comp ((Primrec.list_getD 0).comp t (.const 0)) (.const 0)
  exact (Primrec.eq.comp (Primrec.list_length.comp t) (.const 0)).or
    ((j.and (a.comp w)).or (j.not.and (b.comp w)))

theorem cut_shift (f : Oracle) (n : ℕ) :
    cut f (n+1) = f 0 :: cut (fun k => f (k+1)) n := by
  rw [cut,List.ofFn_succ]
  rfl

omit [Primcodable X] in
theorem disjoin_path {P Q : X × Seq → Prop} (x : X) :
    (∃ f, PathAt (Disjoin P Q) x f) ↔ (∃ f, PathAt P x f) ∨ ∃ f, PathAt Q x f := by
  constructor
  · rintro ⟨f,h⟩
    by_cases z : f 0 = 0
    · left
      exact ⟨fun k => f (k+1),fun n => by simpa [Disjoin,cut_shift,z] using h (n+1)⟩
    right
    exact ⟨fun k => f (k+1),fun n => by simpa [Disjoin,cut_shift,z] using h (n+1)⟩
  rintro (⟨f,h⟩ | ⟨f,h⟩)
  · refine ⟨fun k => Nat.casesOn (motive := fun _ => ℕ) k 0 f,?_⟩
    rintro (_|n)
    · exact Or.inl (length_cut _ _)
    rw [cut_shift]
    exact Or.inr (Or.inl ⟨rfl,h n⟩)
  refine ⟨fun k => Nat.casesOn (motive := fun _ => ℕ) k 1 f,?_⟩
  rintro (_|n)
  · exact Or.inl (length_cut _ _)
  rw [cut_shift]
  exact Or.inr (Or.inr ⟨Nat.one_ne_zero,h n⟩)

theorem Coanalytic.and {A B : X → Prop} (a : Coanalytic A) (b : Coanalytic B) :
    Coanalytic fun x => A x ∧ B x := by
  obtain ⟨_,p,e⟩ := a
  obtain ⟨_,q,d⟩ := b
  refine ⟨_,disjoin_pr p q,fun x => ?_⟩
  change A x ∧ B x ↔ _
  rw [e,d,Well,Well,Well,disjoin_path,not_or]

end BaireTree
end
#print axioms BaireTree.Coanalytic.and

open RealDec FiniteOracle Nat.Partrec
open scoped Classical
noncomputable section
namespace BaireTree
variable {X V : Type} [Primcodable X] [Primcodable V]

/-- Replace a recursive test by bounded runs looking for a rejected prefix. -/
def Safe (c : Machine) (z : X × Seq) :=
  ∀ i ∈ List.range (z.2.length+1),
    ¬Code.evaln z.2.length c (packN (z.1,z.2.take i)) = some 0

theorem safe_pr (c : Machine) : PrimrecPred (Safe (X := X) c) := by
  have a := Primrec.fst (α := X × Seq) (β := ℕ)
  have u := Primrec.snd.comp a
  have p := Primrec.encode.comp ((Primrec.fst.comp a).pair (Primrec.list_take.comp .snd u))
  exact RatTest.ball (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp .snd)))
    (Primrec.eq.comp (Code.primrec_evaln.comp
      (((Primrec.list_length.comp u).pair (.const c)).pair p)) (.const (some 0))).not

theorem safe_path [Inhabited X] {P : X × Seq → Prop} (r : ComputablePred P) :
    ∃ c, ∀ x f, PathAt (Safe c) x f ↔ PathAt P x f := by
  obtain ⟨d,g⟩ := r.not
  have e : ComputablePred (fun n => ¬P (parseN n)) :=
    ⟨fun n => d (parseN n),g.comp (parseN_pr (A := X × Seq)).to_comp⟩
  have z := show Partrec _ from e.to_re
  have m : Computable₂ (fun _ : ℕ => fun _ : Unit => (0:ℕ)) := (Computable.const 0).to₂
  obtain ⟨c,h⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (z.map m))
  have v (x : X) (u : Seq) : 0 ∈ c.eval (packN (x,u)) ↔ ¬P (x,u) := by
    rw [h]
    simp [parse_pack,Part.mem_assert_iff]
  refine ⟨c,fun x f => ⟨?_,?_⟩⟩
  · intro t n
    by_contra b
    obtain ⟨j,w⟩ := Code.evaln_complete.mp ((v _ _).mpr b)
    apply t (n+j) n (by simp)
    change Code.evaln (cut f (n+j)).length c (packN (x,(cut f (n+j)).take n)) = some 0
    rw [length_cut,take_cut f (by omega : n ≤ n+j)]
    exact Code.evaln_mono (by omega : j ≤ n+j) w
  intro a n i hi g
  have l : i ≤ n := by simpa using hi
  have b := (v x ((cut f n).take i)).mp (Code.evaln_sound g)
  rw [take_cut f l] at b
  exact b (a i)

theorem recursive_iff [Inhabited X] {A : X → Prop} :
    Coanalytic A ↔ ∃ P : X × Seq → Prop, ComputablePred P ∧ ∀ x, A x ↔ Well P x := by
  constructor
  · rintro ⟨P,h,t⟩
    exact ⟨P,h.computablePred,t⟩
  rintro ⟨P,h,t⟩
  obtain ⟨c,z⟩ := safe_path h
  exact ⟨_,safe_pr c,fun x => (t x).trans (not_congr (exists_congr fun f => (z x f).symm))⟩

end BaireTree
end
#print axioms BaireTree.recursive_iff

open RealDec FiniteOracle Nat.Partrec
open scoped Classical
noncomputable section
namespace BaireTree
variable {X V : Type} [Primcodable X] [Primcodable V]

/-- A finite list need only discharge the obligations for which it
contains enough data. Each obligation has a fixed finite threshold. -/
def Ready [Inhabited V] (m : V → ℕ) (q : X × Seq × V → Prop) (z : X × Seq) :=
  ∀ i ∈ List.range z.2.length, ¬m (parseN i) ≤ z.2.length ∨ q (z.1,z.2,parseN i)

theorem ready_pr [Inhabited V] {m : V → ℕ} (p : Primrec m)
    {q : X × Seq × V → Prop} (r : PrimrecPred q) :
    PrimrecPred (Ready m q) := by
  have a := Primrec.fst (α := X × Seq) (β := ℕ)
  have u := Primrec.snd.comp a
  have z := (parseN_pr (A := V)).comp (Primrec.snd (α := X × Seq))
  exact RatTest.ball (Primrec.list_range.comp (Primrec.list_length.comp .snd))
    ((Primrec.nat_le.comp (p.comp z) (Primrec.list_length.comp u)).not.or
      (r.comp ((Primrec.fst.comp a).pair (u.pair z))))

omit [Primcodable X] in
theorem ready_path [Inhabited V] {m : V → ℕ} {q : X × Seq × V → Prop}
    {b : X → Oracle → V → Prop} (a : ∀ x f v n,
      m v ≤ n → (q (x,cut f n,v) ↔ b x f v)) (x : X) (f : Oracle) :
    PathAt (Ready m q) x f ↔ ∀ v, b x f v := by
  constructor
  · intro h v
    let n := m v + packN v + 1
    have t : m v ≤ n := by unfold n; omega
    have z := h n (packN v) (by simp [n])
    simp only [length_cut,parse_pack] at z
    exact (a x f v n t).mp (z.resolve_left (not_not.mpr t))
  intro h n i _
  simp only [length_cut]
  by_cases t : m (parseN i) ≤ n
  · exact Or.inr ((a x f _ _ t).mpr (h _))
  exact Or.inl t

end BaireTree
end
#print axioms BaireTree.ready_path

