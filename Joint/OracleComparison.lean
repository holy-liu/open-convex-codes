import BaireTree

/-! # Comparing spectra by a well-foundedness test

One sequence stores a separating oracle, a successful program
with finite evidence for each length, and a failing length for
each possible program on the other side.
-/
open RealDec FiniteOracle BaireTree RecognitionMode
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {X V : Type}
variable {R : Query X → Prop} {S : Query V → Prop}

abbrev Demand := ℕ × Seq × ℕ

def channel (f : Oracle) (n : ℕ) := f (4*n+1)
def evidence (f : Oracle) (n : ℕ) : Seq × ℕ := parseN (f (4*n+2))
def failure (f : Oracle) (n : ℕ) := f (4*n+3)

def Rule (R : Query X → Prop) (S : Query V → Prop) (z : X × V) (f : Oracle)
    (v : Demand) :=
  (¬evidence f v.1 = v.2 ∨
    Along (channel f) v.2.1 ∧ R (z.1,f 0,v.1,v.2.1,v.2.2)) ∧
  ¬(Along (channel f) v.2.1 ∧ S (z.2,v.1,failure f v.1,v.2.1,v.2.2))

theorem multiplex (Y : Oracle) (e : ℕ) (w : ℕ → Seq × ℕ) (d : ℕ → ℕ) :
    ∃ f, channel f = Y ∧ f 0 = e ∧ evidence f = w ∧ failure f = d := by
  let f := fun i : ℕ => if i % 4 = 1 then Y (i/4)
    else if i % 4 = 2 then packN (w (i/4)) else if i % 4 = 3 then d (i/4) else e
  refine ⟨f,?_,rfl,?_,?_⟩
  · funext i
    simp [channel,f,show (4*i+1)%4 = 1 by omega,show (4*i+1)/4 = i by omega]
  · funext i
    simp [evidence,f,show (4*i+2)%4 = 2 by omega,show (4*i+2)/4 = i by omega,parse_pack]
  funext i
  simp [failure,f,show (4*i+3)%4 = 3 by omega,show (4*i+3)/4 = i by omega]

theorem separation (R : Query X → Prop) (S : Query V → Prop) (z : X × V) :
    (∃ Y, Satisfies R z.1 Y ∧ ¬Satisfies S z.2 Y) ↔
      ∃ f, ∀ v, Rule R S z f v := by
  constructor
  · rintro ⟨Y,⟨e,h⟩,t⟩
    choose u m a using h
    have k (i : ℕ) : ∃ n, ∀ l b, ¬(Along Y l ∧ S (z.2,i,n,l,b)) := by
      by_contra! r
      exact t ⟨i,r⟩
    choose d b using k
    obtain ⟨f,j,q,r,s⟩ := multiplex Y e (fun i => (u i,m i)) d
    refine ⟨f,fun v => ?_⟩
    rcases v with ⟨i,l,h⟩
    simp only [Rule,r,j,q,s]
    refine ⟨or_iff_not_imp_left.mpr ?_,b _ _ _⟩
    intro g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (not_not.mp g)
    exact a _
  rintro ⟨f,h⟩
  refine ⟨channel f,⟨f 0,fun n => ?_⟩,?_⟩
  · exact ⟨_,_,(h (n,evidence f n)).1.resolve_left (not_not.mpr rfl)⟩
  rintro ⟨i,v⟩
  obtain ⟨u,m,z⟩ := v (failure f i)
  exact (h (i,u,m)).2 z

end SpectrumOrder
end
#print axioms SpectrumOrder.separation

open RealDec FiniteOracle BaireTree RecognitionMode
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {X V : Type}
variable {R : Query X → Prop} {S : Query V → Prop}

def bound (v : Demand) := 4*v.1 + 4*v.2.1.length + 4
def zeroFill (u : Seq) (i : ℕ) := u.getD i 0

def Inspect (R : Query X → Prop) (S : Query V → Prop) (x : (X × V) × Seq × Demand) :=
  Rule R S x.1 (zeroFill x.2.1) x.2.2

theorem enough {f : Oracle} {n : ℕ} {v : Demand} (t : bound v ≤ n) :
    Along (channel (zeroFill (cut f n))) v.2.1 ↔ Along (channel f) v.2.1 := by
  unfold bound at t
  unfold Along channel zeroFill
  exact forall_congr' fun i => forall_congr' fun h => by rw [cut_get f 0 (by omega : 4*i+1 < n)]

theorem inspect_correct (R : Query X → Prop) (S : Query V → Prop)
    (z : X × V) (f : Oracle) (v : Demand) (n : ℕ) (t : bound v ≤ n) :
    Inspect R S (z,cut f n,v) ↔ Rule R S z f v := by
  have a := enough (f := f) t
  unfold bound at t
  simp only [Inspect,Rule,a,evidence,zeroFill,failure,
    cut_get f 0 (by omega : 0 < n),cut_get f 0 (by omega : 4*v.1+2 < n),
    cut_get f 0 (by omega : 4*v.1+3 < n)]

theorem bound_pr : Primrec bound := by
  have p := Primrec.fst (α := ℕ) (β := Seq × ℕ)
  have k := Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd (α := ℕ) (β := Seq × ℕ)))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) p)
    (Primrec.nat_mul.comp (.const 4) k)) (.const 4)

theorem check_pr [Primcodable X] {F U : X → Seq} (f : Primrec F) (u : Primrec U) :
    PrimrecPred fun x => Along (channel (zeroFill (F x))) (U x) := by
  have p := Primrec.fst (α := X) (β := ℕ)
  have i := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) (Primrec.snd (α := X))) (.const 1)
  have a := Primrec.eq.comp ((Primrec.list_getD 0).comp (f.comp p) i)
    ((Primrec.list_getD 0).comp (u.comp p) .snd)
  have e := RatTest.ball (p := fun x k => channel (zeroFill (F x)) k = (U x).getD k 0)
    (Primrec.list_range.comp (Primrec.list_length.comp u)) a
  exact e.of_eq fun x => by simp [Along]

end SpectrumOrder
end
#print axioms SpectrumOrder.inspect_correct

open RealDec FiniteOracle BaireTree RecognitionMode
open scoped Classical
noncomputable section
namespace SpectrumOrder
variable {X V : Type}
variable {R : Query X → Prop} {S : Query V → Prop}

variable [Primcodable X] [Primcodable V]

theorem inspect_pr (a : PrimrecPred R) (b : PrimrecPred S) : PrimrecPred (Inspect R S) := by
  have p := Primrec.fst (α := X × V) (β := Seq × Demand)
  have q := Primrec.snd (α := X × V) (β := Seq × Demand)
  have f := Primrec.fst.comp q
  have v := Primrec.snd.comp q
  have i := Primrec.fst.comp v
  have w := Primrec.snd.comp v
  have h := check_pr f (Primrec.fst.comp w)
  have k := Primrec.nat_mul.comp (.const 4) i
  have z := (Primrec.list_getD 0).comp f (.const 0)
  have j := (Primrec.list_getD 0).comp f (Primrec.nat_add.comp k (.const 2))
  have d := (Primrec.list_getD 0).comp f (Primrec.nat_add.comp k (.const 3))
  have r := a.comp ((Primrec.fst.comp p).pair (z.pair (i.pair w)))
  have s := b.comp ((Primrec.snd.comp p).pair (i.pair (d.pair w)))
  exact ((Primrec.eq.comp (parseN_pr.comp j) w).not.or (h.and r)).and (h.and s).not

def Below (A : X → Oracle → Prop) (B : V → Oracle → Prop) (z : X × V) :=
  ∀ Y, A z.1 Y → B z.2 Y

theorem upper {A : X → Oracle → Prop} {B : V → Oracle → Prop}
    (a : Describes R A) (b : Describes S B) : Coanalytic (Below A B) := by
  refine ⟨_,ready_pr bound_pr (inspect_pr a.1 b.1),fun z => ?_⟩
  have t := exists_congr (ready_path (inspect_correct R S) z)
  rw [Well,t,← separation]
  simp only [Below,← a.2,← b.2,not_exists,not_and,not_not]

def Included (z : Task × Task) := Below Spectrum Spectrum z
def Equal (z : Task × Task) := ∀ Y, Spectrum z.1 Y ↔ Spectrum z.2 Y

theorem inclusion : Coanalytic Included := upper uniform uniform

theorem equality : Coanalytic Equal := by
  have t := inclusion.pre ((Primrec.snd (α := Task) (β := Task)).pair .fst)
  refine (inclusion.and t).congr fun z => ?_
  exact ⟨fun h Y => ⟨h.1 Y,h.2 Y⟩,
    fun h => ⟨fun Y => (h Y).mp,fun Y => (h Y).mpr⟩⟩

theorem at_target (y : Task) :
    Coanalytic (fun x => Included (x,y)) ∧ Coanalytic (fun x => Equal (x,y)) :=
  ⟨inclusion.pre (Primrec.id.pair (.const _)),equality.pre (Primrec.id.pair (.const _))⟩

end SpectrumOrder
end
#print axioms SpectrumOrder.inclusion
#print axioms SpectrumOrder.equality
#print axioms SpectrumOrder.at_target

