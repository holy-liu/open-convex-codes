import OrbitRecognition

/-! # Every uniform forbidden-prefix predicate admits strictly increasing indices -/
open NeuralCode Nat.Partrec RealDec ConvexRecognition
namespace InputFamily

theorem mono_const : StrictMono (fun n => (Code.const n).encodeCode) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [Code.const.eq_2,Code.encodeCode.eq_6]
  have t := Nat.right_le_pair Code.succ.encodeCode (Code.const n).encodeCode
  omega

theorem mono_program (c : Nat.Partrec.Code) : StrictMono (fun n => packN (c.curry n)) := by
  intro i j h
  have t := Nat.pair_lt_pair_left Code.id.encodeCode (mono_const h)
  dsimp only at t
  have k : (Code.pair (Code.const i) Code.id).encodeCode <
      (Code.pair (Code.const j) Code.id).encodeCode := by
    simp only [Code.encodeCode.eq_5]
    omega
  have u := Nat.pair_lt_pair_right c.encodeCode k
  simp only [packN,Code.encodeCode_eq,Code.curry,Code.encodeCode.eq_6]
  omega

theorem indexing {P : ℕ → List Bool → Prop}
    (neg : REPred (fun z : ℕ × List Bool => ¬P z.1 z.2)) :
    ∃ j : ℕ → ℕ, Primrec j ∧ StrictMono j ∧ ∀ x, allowedAt (j x) = P x := by
  have a := (Primrec.fst.comp Primrec.unpair).pair
    ((parseN_pr (A := List Bool)).comp (Primrec.snd.comp Primrec.unpair))
  have z := (show Partrec _ from neg).comp a.to_comp
  have t : Computable₂ (fun _ : ℕ => fun _ : Unit => (0:ℕ)) := (Computable.const 0).to₂
  obtain ⟨c,h⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (z.map t))
  refine ⟨fun x => packN (c.curry x),
    Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const _) Primrec.id),
    mono_program c,?_⟩
  intro x
  funext L
  unfold allowedAt
  rw [parse_pack,Code.eval_curry,h]
  simp [Nat.unpair_pair,parse_pack,Part.assert]

end InputFamily
#print axioms InputFamily.mono_program
#print axioms InputFamily.indexing

/-! # Prefix constraints for binary extensions -/
open NeuralCode Nat.Partrec RealDec ConvexRecognition
namespace InputFamily

open BinaryExtension PositiveInfo

abbrev Program := Nat.Partrec.Code
abbrev Problem := Program × List Bool
abbrev Trial := Problem × ℕ × ℕ × ℕ

def respects (c : Program) (l : List Bool) :=
  ∀ i < l.length, ∀ v, v ∈ c.eval i → (l.getD i false).toNat = flip v

theorem bit_pr : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const (1:ℕ)) (Primrec.const 0)).of_eq
    fun b => by cases b <;> rfl

theorem rejects : REPred (fun z : Problem => ¬respects z.1 z.2) := by
  have c : Primrec (fun z : Trial => z.1.1) := Primrec.fst.comp .fst
  have l : Primrec (fun z : Trial => z.1.2) := Primrec.snd.comp .fst
  have i : Primrec (fun z : Trial => z.2.1) := Primrec.fst.comp .snd
  have v : Primrec (fun z : Trial => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have s : Primrec (fun z : Trial => z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have e := Code.primrec_evaln.comp ((s.pair c).pair i)
  have b := bit_pr.comp ((Primrec.list_getD false).comp l i)
  have t := (Primrec.nat_lt.comp i (Primrec.list_length.comp l)).and
    ((Primrec.eq.comp e (Primrec.option_some.comp v)).and
      (Primrec.eq.comp b (flip_pr.comp v)).not)
  apply (PathSplice.plain (Pos.re (A := fun _ => True) t.computablePred.to_re).ex).of_eq
  intro z
  constructor
  · rintro ⟨⟨j,w,k⟩,u,d,f⟩ h
    exact f (h j u w (Code.evaln_sound (k := k) d))
  intro h
  unfold respects at h
  push Not at h
  obtain ⟨j,u,w,d,f⟩ := h
  obtain ⟨k,a⟩ := Code.evaln_complete.mp d
  exact ⟨(j,w,k),u,a,f⟩

theorem paths (c : Program) (g : ℕ → Bool) :
    Branch (respects c) g ↔ BinaryExtension.Path c (fun n => (g n).toNat) := by
  constructor
  · intro b
    refine ⟨fun i => by change (g i).toNat ≤ 1; cases g i <;> decide,fun i v t => ?_⟩
    have u := b (i+1) i (by simp) v t
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn] at u
    exact u
  intro h n i lt v t
  rw [List.getD_eq_getElem _ _ lt,List.getElem_ofFn]
  exact h.2 i v t

end InputFamily
#print axioms InputFamily.rejects
#print axioms InputFamily.paths

/-! # A co-c.e. gate and an independent extension problem -/
open NeuralCode Nat.Partrec RealDec ConvexRecognition
namespace InputFamily

open PositiveInfo

def bits (f : ℕ → ℕ) (i : ℕ) := decide (f i = 1)

theorem to_bits {f : ℕ → ℕ} (h : ∀ i, f i ≤ 1) :
    (fun i => (bits f i).toNat) = f := by
  funext i
  have t := h i
  rcases Nat.eq_zero_or_pos (f i) with b|b
  · simp [bits,b]
  simp [bits,show f i = 1 by omega]

def gate (a : Prop) (c : Program) (L : List Bool) := a ∧ respects c L

theorem gate_path {a : Prop} {c : Program} {g : ℕ → Bool} :
    Branch (gate a c) g ↔ a ∧ BinaryExtension.Path c (fun n => (g n).toNat) := by
  rw [← paths]
  exact ⟨fun h => ⟨(h 0).1,fun n => (h n).2⟩,fun h n => ⟨h.1,h.2 n⟩⟩

theorem gate_live (a : Prop) (c : Program) :
    (∃ g, Branch (gate a c) g) ↔ a := by
  refine ⟨fun ⟨_,h⟩ => (gate_path.mp h).1,fun ha => ?_⟩
  obtain ⟨f,u⟩ := BinaryExtension.inhabited c
  exact ⟨bits f,gate_path.mpr ⟨ha,by rw [to_bits u.1];exact u⟩⟩

theorem gate_effective (a : Prop) (c : Program) :
    ComputesBranch (fun _ => 0) (gate a c) ↔ a ∧ BinaryExtension.solvable c := by
  constructor
  · rintro ⟨g,h,k⟩
    obtain ⟨w,p⟩ := gate_path.mp h
    exact ⟨w,_,RecursiveIn.partrec_of_const (s := Part.some 0) k,p⟩
  rintro ⟨h,f,v,p⟩
  refine ⟨bits f,gate_path.mpr ⟨h,?_⟩,?_⟩
  · rw [to_bits p.1]
    exact p
  have u : (fun n => Part.some (bits f n).toNat) = (fun n => Part.some (f n)) :=
    congrArg (fun g : ℕ → ℕ => fun n => Part.some (g n)) (to_bits p.1)
  rw [u]
  exact Partrec.turingReducible v

theorem gated_indices {A B : ℕ → Prop}
    (a : REPred (fun n => ¬A n)) (b : NeuralCode.Sigma3 B) :
    ∃ j : ℕ → ℕ, Primrec j ∧ StrictMono j ∧ ∀ n,
      ((∃ g, Branch (allowedAt (j n)) g) ↔ A n) ∧
      (ComputesBranch (fun _ => 0) (allowedAt (j n)) ↔ A n ∧ B n) := by
  obtain ⟨f,v,h⟩ := BinaryExtension.hard (ConvexRecognition.normal.mp b)
  have z : REPred (fun u : ℕ × List Bool => ¬respects (f u.1) u.2) :=
    (show Partrec _ from rejects).comp ((v.comp .fst).pair .snd)
  have t := (Pos.re (A := fun _ => True) a).pre
    (Primrec.fst (α := ℕ) (β := List Bool))
  have k : REPred (fun u : ℕ × List Bool => ¬gate (A u.1) (f u.1) u.2) :=
    (PathSplice.plain (t.or (Pos.re z))).of_eq fun u => by unfold gate; tauto
  obtain ⟨j,p,m,r⟩ := indexing (P := fun n => gate (A n) (f n)) k
  refine ⟨j,p,m,fun n => ?_⟩
  rw [r,gate_live,gate_effective,h]
  exact ⟨Iff.rfl,Iff.rfl⟩

end InputFamily
#print axioms InputFamily.gate_live
#print axioms InputFamily.gate_effective
#print axioms InputFamily.gated_indices

