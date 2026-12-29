import VectorNames
import SliceField

/-! # Rational samples for the homogeneous sign observations -/
open GridCode GridCode.Board DenseOrbit SliceField CEBalls
open scoped Classical
noncomputable section
namespace RealDec

variable {m : ℕ}

abbrev VecQ (m : ℕ) := (Fin m → RQ) × RQ

def realize (u : VecQ m) : Vect m :=
  (WithLp.toLp 2 (fun i => valQ (u.1 i)),valQ u.2)

theorem val_bot (r : RQ) : valQ r ∈ (⊥ : Subfield ℝ) :=
  Subfield.div_mem _ (Subfield.intCast_mem _ r.1) (Subfield.intCast_mem _ r.2)

theorem of_bot {x : ℝ} (e : x ∈ (⊥ : Subfield ℝ)) : ∃ r : RQ, valQ r = x := by
  have a : x ∈ (Rat.castHom ℝ).fieldRange := (show (⊥ : Subfield ℝ) ≤ _ from bot_le) e
  obtain ⟨q,rfl⟩ := RingHom.mem_fieldRange.mp a
  exact rational q

theorem realize_mem (u : VecQ m) : realize u ∈ vectors ⊥ m :=
  ⟨fun i => val_bot (u.1 i),val_bot u.2⟩

theorem encode_vec {p : Vect m} (hp : p ∈ vectors ⊥ m) : ∃ u : VecQ m, realize u = p := by
  choose x hx using fun i => of_bot (hp.1 i)
  obtain ⟨y,hy⟩ := of_bot hp.2
  exact ⟨(x,y),Prod.ext (by ext i; exact hx i) hy⟩

/-- Pin both directions to the encoding supplied by Primcodable. -/
def parseN {A : Type} [Primcodable A] [Inhabited A] : ℕ → A := CEBalls.unpack
def packN {A : Type} [Primcodable A] : A → ℕ := Encodable.encode
theorem parseN_pr {A : Type} [Primcodable A] [Inhabited A] : Primrec (parseN (A := A)) :=
  CEBalls.unpack_pr
theorem parse_pack {A : Type} [Primcodable A] [Inhabited A] (x : A) :
    parseN (packN x) = x := CEBalls.full x

def sampleVec (m n : ℕ) : Vect m := realize (parseN n : VecQ m)

theorem sample_surj {p : Vect m} (hp : p ∈ vectors ⊥ m) : ∃ n, sampleVec m n = p := by
  obtain ⟨x,rfl⟩ := encode_vec hp
  exact ⟨packN x,by simp [sampleVec,parse_pack]⟩

theorem vec_pr {α : Type} [Primcodable α] {g : α → VecQ m} (h : Primrec g) (i : Fin m) :
    Primrec (fun a => (g a).1 i) :=
  Primrec.fin_app.comp (Primrec.fst.comp h) (Primrec.const i)

theorem height_pos_pr (m : ℕ) : PrimrecPred (fun n => 0 < (sampleVec m n).2) :=
  ((V.zero ground).lt (V.rat ground (Primrec.snd.comp (parseN_pr (A := VecQ m))))).closed

/-- Direct rational multiplication by the reciprocal also covers height
zero. No test for equality between general computable reals is used. -/
theorem samples_computable (m : ℕ) :
    OrbitRead.computablePoints (fun n => Drawing.down (sampleVec m n)) := by
  apply vector_names
  intro i
  have h := parseN_pr (A := VecQ m)
  have a := ground.fdiv_pr.comp (vec_pr h i) (Primrec.snd.comp h)
  apply (Fast.exactQ a.to_comp).congr
  intro n
  change ground.value () (ground.fdiv _ _) =
    (ground.value () ((parseN n : VecQ m).2))⁻¹ * ground.value () ((parseN n : VecQ m).1 i)
  rw [RingData.value_fdiv,div_eq_mul_inv,mul_comm]

#print axioms samples_computable
end RealDec
end
