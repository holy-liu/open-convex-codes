import FiniteOracle
import SpectrumIndex

/-! # Uniform arithmetic tests for oracle spectra

For a fixed program one can demand arbitrarily long, conflict-free
initial outputs witnessed by finite initial segments of the oracle.
The negative checks concern only the bounded computation at hand.
-/
open RealDec PositiveInfo OracleLevel Filter Nat.Partrec
open scoped Classical
noncomputable section
namespace FiniteOracle
variable {X : Type} [Primcodable X] {Y : ℕ → ℕ}

open NeuralCode
variable {P : Bits → Prop} {c : Machine}

def GoodPart (P : Bits → Prop) (c : Machine) (n : ℕ) (u : Seq) (h : Bits) : Prop :=
  n ≤ u.length ∧ h.length = n ∧ P h ∧
  ∀ i ∈ List.range n, Says c i (h.getD i false) u ∧ ¬Says c i (!(h.getD i false)) u

def Works (P : Bits → Prop) (c : Machine) (Y : ℕ → ℕ) :=
  ∀ n, ∃ u h, Along Y u ∧ GoodPart P c n u h

theorem Works.output (q : Works P c Y) (i : ℕ) : ∃ b, Prints Y c b i := by
  obtain ⟨u,h,a,_,_,_,r⟩ := q (i+1)
  exact ⟨_,u,a,(r i (by simp)).1⟩

theorem Works.single (q : Works P c Y) {i : ℕ} {b t : Bool}
    (a : Prints Y c b i) (d : Prints Y c t i) : b = t := by
  obtain ⟨u,hu,a⟩ := a
  obtain ⟨v,hv,d⟩ := d
  let n := i+1+u.length+v.length
  obtain ⟨w,h,hw,l,_,_,r⟩ := q n
  have e : u <+: w := hu.comparable hw (by unfold n at l; omega)
  have f : v <+: w := hv.comparable hw (by unfold n at l; omega)
  have p := (r i (List.mem_range.mpr (by unfold n; omega))).2
  have k := a.extend e
  have j := d.extend f
  generalize h.getD i false = bit at p
  cases b <;> cases t <;> cases bit <;> first | rfl | exact (p k).elim | exact (p j).elim

theorem Works.sound (q : Works P c Y) : ComputesBranch Y P := by
  choose g t using q.output
  have f : Faithful c Y g := fun i b => ⟨fun z => q.single (t i) z,
    fun z => z ▸ t i⟩
  refine ⟨g,?_,(reports Y g).mp ⟨c,f⟩⟩
  intro n
  obtain ⟨u,h,a,_,l,b,r⟩ := q n
  have e : h = cut g n := by
    apply List.ext_getElem
    · simp [l]
    intro i hi _
    have v := (f i _).mp ⟨u,a,(r i (List.mem_range.mpr (hi.trans_eq l))).1⟩
    simpa [cut,List.getD_eq_getElem?_getD,hi] using v.symm
  change P (cut g n)
  rwa [← e]

end FiniteOracle
end
#print axioms FiniteOracle.Works.sound

open RealDec PositiveInfo OracleLevel Filter Nat.Partrec
open scoped Classical
noncomputable section
namespace FiniteOracle
variable {X : Type} [Primcodable X] {Y : ℕ → ℕ}

open NeuralCode
variable {P : Bits → Prop} {c : Machine} {g : ℕ → Bool}

theorem Faithful.works (a : Faithful c Y g) (h : Branch P g) : Works P c Y := by
  intro n
  have ev : ∀ᶠ k in atTop, ∀ i ∈ List.range n, Says c i (g i) (cut Y k) := by
    apply (eventually_all_finite (List.range n).finite_toSet).mpr
    intro i _
    obtain ⟨u,e,t⟩ := (a i _).mpr rfl
    filter_upwards [eventually_ge_atTop u.length] with k b
    exact t.extend (e.comparable (cut_along _ k) (by simpa using b))
  obtain ⟨k,t,v⟩ := ((eventually_ge_atTop n).and ev).exists
  refine ⟨cut Y k,cut g n,cut_along Y k,by simpa using t,length_cut ..,h n,?_⟩
  intro i hi
  rw [cut_get g false (List.mem_range.mp hi)]
  exact ⟨v i hi,fun p => (Bool.not_eq_self _).mp ((a i _).mp ⟨_,cut_along Y k,p⟩).symm⟩

theorem works_iff : ComputesBranch Y P ↔ ∃ c, Works P c Y := by
  constructor
  · rintro ⟨g,h,t⟩
    obtain ⟨c,a⟩ := (reports Y g).mpr t
    exact ⟨_,a.works h⟩
  exact fun ⟨_,q⟩ => q.sound

theorem good_pr {B : X → Bits → Prop} {C : X → Machine} {N : X → ℕ}
    {U : X → Seq} {H : X → Bits}
    (pr : PrimrecPred (fun x => B x (H x))) (c : Primrec C) (n : Primrec N)
    (u : Primrec U) (h : Primrec H) :
    PrimrecPred fun x => GoodPart (B x) (C x) (N x) (U x) (H x) := by
  unfold GoodPart
  refine (Primrec.nat_le.comp n (Primrec.list_length.comp u)).and
    ((Primrec.eq.comp (Primrec.list_length.comp h) n).and (pr.and ?_))
  refine RatTest.ball (RatTest.rangeP n) ?_
  have p := Primrec.fst (α := X) (β := ℕ)
  have g := (Primrec.list_getD false).comp (h.comp p) .snd
  exact (says_pr (c.comp p) .snd g (u.comp p)).and
    (says_pr (c.comp p) .snd (Primrec.not.comp g) (u.comp p)).not

end FiniteOracle
end
#print axioms FiniteOracle.works_iff
#print axioms FiniteOracle.good_pr

open RealDec PositiveInfo OracleLevel Filter Nat.Partrec
open scoped Classical
noncomputable section
namespace FiniteOracle
variable {X : Type} [Primcodable X] {Y : ℕ → ℕ}

open NeuralCode RecognitionMode SpectrumIndex

abbrev Query (X : Type) := X × ℕ × ℕ × Seq × ℕ
abbrev Oracle := ℕ → ℕ

def Satisfies (R : Query X → Prop) (x : X) (Y : Oracle) :=
  ∃ e, ∀ n, ∃ u m, Along Y u ∧ R (x,e,n,u,m)

def Describes (R : Query X → Prop) (F : X → Oracle → Prop) :=
  PrimrecPred R ∧ ∀ x Y, F x Y ↔ Satisfies R x Y

def Spectrum (p : Task) (Y : Oracle) := test (WithOracle Y) p.1 p.2

def gridTest (x : Query Task) := GoodPart (grids (tag x.1.1 x.1.2) x.2.1.unpair.1)
  (parseN x.2.1.unpair.2) x.2.2.1 x.2.2.2.1 (parseN x.2.2.2.2)

theorem gridTest_pr : PrimrecPred gridTest := by
  have a := Primrec.fst (α := Task) (β := ℕ × ℕ × Seq × ℕ)
  have b := Primrec.snd (α := Task) (β := ℕ × ℕ × Seq × ℕ)
  have e := Primrec.unpair.comp (Primrec.fst.comp b)
  have w := Primrec.snd.comp b
  have l := Primrec.snd.comp w
  have m := (parseN_pr (A := Bits)).comp (Primrec.snd.comp l)
  have t := tag_pr.comp (Primrec.fst.comp a) (Primrec.snd.comp a)
  have q := grids_pr.comp (t.pair ((Primrec.fst.comp e).pair m))
  have z := good_pr (H := fun x : Query Task => parseN x.2.2.2.2)
    (C := fun x : Query Task => parseN x.2.1.unpair.2)
    (N := fun x => x.2.2.1) (U := fun x => x.2.2.2.1)
    (B := fun x : Query Task =>
    grids (tag x.1.1 x.1.2) x.2.1.unpair.1)
    q
    (parseN_pr.comp (Primrec.snd.comp e)) (Primrec.fst.comp w) (Primrec.fst.comp l) m
  exact z

theorem uniform : Describes gridTest Spectrum := by
  refine ⟨gridTest_pr,fun p Y => ?_⟩
  rw [Spectrum,mode (B := ComputesBranch Y) _ _ (BallNet.oracle_branch Y)]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨c,t⟩ := works_iff.mp h
    refine ⟨Nat.pair k (packN c),fun n => ?_⟩
    obtain ⟨u,b,d,r⟩ := t n
    exact ⟨u,packN b,d,by simpa only [gridTest,Nat.unpair_pair,parse_pack] using r⟩
  rintro ⟨e,t⟩
  refine ⟨e.unpair.1,works_iff.mpr ⟨parseN e.unpair.2,fun n => ?_⟩⟩
  obtain ⟨u,m,a,r⟩ := t n
  exact ⟨u,parseN m,a,r⟩


end FiniteOracle
end

#print axioms FiniteOracle.uniform

