import BoardCode
import Mathlib.Logic.Equiv.Fin.Basic

namespace GridCode.Board
open OMA.S_neural_code_convexity_decidable
open Set
open scoped Classical

variable {B H : Type} [Fintype B] [Fintype H] {A : Template B H} {e : ℕ} {L : Lists}


def width (B H : Type) [Fintype B] [Fintype H] (e : ℕ) :=
  Fintype.card B + (e+1) * Fintype.card H

noncomputable def ord (B H : Type) [Fintype B] [Fintype H] (e : ℕ) :
    B ⊕ (Fin (e+1) × H) ≃ Fin (width B H e) :=
  (Equiv.sumCongr (Fintype.equivFin B)
    (((Equiv.refl _).prodCongr (Fintype.equivFin H)).trans finProdFinEquiv)).trans finSumFinEquiv

def baseList (B : Type) [Fintype B] (l : List ℕ) : Word B :=
  fun b => (Fintype.equivFin B b).val ∈ l
def unitList (B H : Type) [Fintype B] [Fintype H] (j : ℕ) (l : List ℕ) : Word H :=
  fun h => Fintype.card B + ((Fintype.equivFin H h).val + Fintype.card H * j) ∈ l

theorem base_mem (l : List ℕ) (b : B) :
    (ord B H e (.inl b)).val ∈ l ↔ baseList B l b := Iff.rfl
theorem unit_mem (l : List ℕ) (i : Fin (e+1)) (h : H) :
    (ord B H e (.inr (i,h))).val ∈ l ↔ unitList B H i.val l h := Iff.rfl

def Template.Valid (A : Template B H) (e : ℕ) (L : Lists) : Prop :=
  (∀ l ∈ ([] :: L), A.Legal e (baseList B l) (fun j => unitList B H j.val l)) ∧
  A.cover {b | ∃ l ∈ ([] :: L), baseList B l = b}

def compliant (A : Template B H) (e : ℕ) : Prop :=
  ∃ L, A.Valid e L ∧ target (width B H e,L)

def unpack (e : ℕ) (b : Word B) (u : Fin (e+1) → Word H) : Fin (width B H e) → Prop :=
  fun j => Sum.elim b (fun p => u p.1 p.2) ((ord B H e).symm j)

theorem read_back (b : Word B) (u : Fin (e+1) → Word H) {l : List ℕ}
    (h : ∀ j, unpack e b u j ↔ j.val ∈ l) :
    b = baseList B l ∧ u = fun j => unitList B H j.val l := by
  constructor
  · funext t
    have p := h (ord B H e (.inl t))
    rw [unpack,Equiv.symm_apply_apply] at p
    exact propext p
  · funext j t
    have p := h (ord B H e (.inr (j,t)))
    rw [unpack,Equiv.symm_apply_apply] at p
    exact propext p

theorem Drawing.output {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (u : Drawing A e D) : compliant A e := by
  let f := fun x => unpack e (u.b x) (u.g x)
  have reg (t : Fin (width B H e)) : Region (fun x => f x t) := by
    unfold f unpack
    rcases (ord B H e).symm t with a|⟨j,a⟩
    · exact u.reg a
    · exact u.reg' j a
  obtain ⟨x,c,d⟩ := u.outside
  have emp : ∀ i, ¬ f x i := by
    intro i
    unfold f unpack
    rw [c,d]
    cases (ord B H e).symm i <;> exact id
  obtain ⟨L,m⟩ := make_list f ⟨_,emp⟩
  refine ⟨L,⟨?_,?_⟩,list_model f reg m⟩
  · intro l h
    obtain ⟨y,p⟩ := m.2 l h
    obtain ⟨b,g⟩ := read_back (u.b y) (u.g y) p
    rw [← b,← g]
    exact u.legal y
  · suffices {b | ∃ l ∈ ([] :: L), baseList B l = b} = range u.b from this.symm ▸ u.all
    ext b
    constructor
    · rintro ⟨l,h,rfl⟩
      obtain ⟨y,p⟩ := m.2 l h
      exact ⟨_,(read_back (u.b y) (u.g y) p).1⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨l,h,p⟩ := m.1 y
      exact ⟨_,h,(read_back (u.b y) (u.g y) p).1.symm⟩

theorem compliant.model (w : compliant A e) : ∃ d, Nonempty (Drawing A e (Eu d)) := by
  obtain ⟨L,⟨h,t⟩,c⟩ := w
  obtain ⟨d,f,reg,m⟩ := model_list (L := L) (n := width B H e) c
  let b (x : Eu d) (a : B) := f x (ord B H e (.inl a))
  let g (x : Eu d) (j : Fin (e+1)) (a : H) := f x (ord B H e (.inr (j,a)))
  have rd {x l} (v : ∀ j, f x j ↔ j.val ∈ l) :
      b x = baseList B l ∧ g x = fun j => unitList B H j.val l :=
    ⟨funext fun a => propext (v _),funext fun j => funext fun a => propext (v _)⟩
  refine ⟨d,⟨⟨b,g,fun _ => reg _,fun _ _ => reg _,?_,?_,?_⟩⟩⟩
  · obtain ⟨x,p⟩ := m.2 [] (List.mem_cons_self ..)
    obtain ⟨bx,gx⟩ := rd p
    refine ⟨x,?_,?_⟩
    · funext a; simp [bx,baseList,blank]
    · funext j a; simp [gx,unitList,blank]
  · intro x
    obtain ⟨l,hl,v⟩ := m.1 x
    rw [(rd v).1,(rd v).2]
    exact h l hl
  · suffices range b = {y | ∃ l ∈ ([] :: L), baseList B l = y} from this.symm ▸ t
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨l,hl,v⟩ := m.1 x
      exact ⟨l,hl,(rd v).1.symm⟩
    · rintro ⟨l,hl,rfl⟩
      obtain ⟨x,v⟩ := m.2 l hl
      exact ⟨x,(rd v).1⟩

#print axioms Drawing.output
#print axioms compliant.model
end GridCode.Board
