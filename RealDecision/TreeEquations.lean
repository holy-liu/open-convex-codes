import TreeVectors

/-! # One primitive recursive sequence of quadratic equations per closed class -/
open PositiveInfo RealDec RealizationDegrees
open scoped Classical
noncomputable section
namespace PathCodes
open Finset
variable {A : ℕ → Prop} {P : Node → Prop} {x : Vector}

abbrev Gate := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Request := Node × ℕ × ℕ

def gate (q : Node → ℕ → Prop) (w : Request) : Gate :=
  let L := w.1
  let n := w.2.2
  let left := idOf (L++[false])
  let right := idOf (L++[true])
  if n = 0 then (0,0,0,0,0)
  else if n = 1 then (0,0,idOf [],0,1)
  else if n = 2 then (left,right,0,0,0)
  else if n = 3 then (idOf [],left,right,idOf L,0)
  else (0,0,if q L w.2.1 then idOf L else 0,0,0)

def equation (x : Vector) (z : Gate) : Prop :=
  x z.1 * x z.2.1 + (x z.2.2.1 + x z.2.2.2.1 + if z.2.2.2.2 = 0 then 0 else 1) = 0

theorem gate_pr {q : Node → ℕ → Prop} (h : PrimrecRel q) : Primrec (gate q) := by
  have a := Primrec.fst (α := Node) (β := ℕ × ℕ)
  have b := Primrec.snd (α := Node) (β := ℕ × ℕ)
  have n := Primrec.snd.comp b
  have z := Primrec.const (α := Request) (0:ℕ)
  have m i := Primrec.eq.comp n (Primrec.const i)
  have p k := id_pr.comp (Primrec.list_append.comp a (Primrec.const [k]))
  have u := Primrec.ite (h.comp a (Primrec.fst.comp b)) (id_pr.comp a) z
  exact Primrec.ite (m 0) (Primrec.const (0,0,0,0,0)) (Primrec.ite (m 1)
    (Primrec.const (0,0,idOf [],0,1)) (Primrec.ite (m 2)
      ((p false).pair ((p true).pair (Primrec.const (0,0,0)))) (Primrec.ite (m 3)
        ((Primrec.const (idOf [])).pair ((p false).pair ((p true).pair ((id_pr.comp a).pair z))))
        (z.pair (z.pair (u.pair (z.pair z)))))))

theorem binary (z : F) : z+z = 0 ∧ z*z = z ∧ (z+1 = 0 ↔ z = 1) := by
  revert z
  decide

theorem agrees {q : Node → ℕ → Prop} (v : ∀ L, ¬P L ↔ ∃ n, q L n) :
    (∀ w, equation x (gate q w)) ↔ chain P x := by
  constructor
  · intro h
    have zero := h ([],0,0)
    simp [equation,gate,(binary (x 0)).1,(binary (x 0)).2.1] at zero
    have one := h ([],0,1)
    simp [equation,gate,zero,(binary (x (idOf []))).2.2] at one
    refine ⟨zero,one,fun L => ⟨?_,?_,?_⟩⟩
    · simpa [equation,gate,zero] using h (L,0,2)
    · have z := h (L,0,3)
      simp [equation,gate,one,← add_assoc] at z
      exact add_right_cancel (z.trans (binary _).1.symm)
    intro b
    obtain ⟨n,k⟩ := (v L).mp b
    simpa [equation,gate,k,zero] using h (L,n,4)
  rintro ⟨zero,one,t⟩ ⟨L,n,j⟩
  obtain ⟨m,r,s⟩ := t L
  simp only [gate]
  split_ifs <;> simp [equation,zero,one,m,← add_assoc,r,(binary (1:F)).1,(binary (x (idOf L))).1]
  exact s ((v L).mpr ⟨n,by assumption⟩)

theorem encode_tree (h : REPred (fun L => ¬ P L)) :
    ∃ Q : System, ∀ x, Q.Solves x ↔ chain P x := by
  obtain ⟨q,r,v⟩ := GridCode.Board.Check.approx h
  let d := fun n => gate q (parseN n)
  have a : Primrec d := (gate_pr r).comp parseN_pr
  have b := Primrec.snd.comp a
  have c := Primrec.snd.comp b
  have k := Primrec.snd.comp c
  let Q : System :=
    ⟨_,_,_,_,_,Primrec.fst.comp a,Primrec.fst.comp b,Primrec.fst.comp c,
      Primrec.fst.comp k,Primrec.snd.comp k⟩
  refine ⟨Q,fun x => ?_⟩
  rw [← agrees v]
  change (∀ n, equation x (gate q (parseN n))) ↔ _
  exact ⟨fun t w => by simpa only [parse_pack] using t (packN w),fun t _ => t _⟩

theorem systems (h : REPred (fun L => ¬ P L)) :
    ∃ Q : System, ((∃ g, Path P g) ↔ ∃ x, Q.Solves x) ∧
      ∀ A, HasPath A P ↔ ∃ x, Q.Solves x ∧ Palette A x := by
  obtain ⟨Q,u⟩ := encode_tree h
  refine ⟨Q,⟨?_,?_⟩,fun A => ⟨?_,?_⟩⟩
  · exact fun ⟨_,p⟩ => ⟨_,(u _).mpr (mark_valid p)⟩
  · exact fun ⟨_,p⟩ => ⟨_,decode_path ((u _).mp p)⟩
  · exact fun ⟨_,p,w⟩ => ⟨_,(u _).mpr (mark_valid p),mark_palette w⟩
  exact fun ⟨_,p,w⟩ => ⟨_,decode_path ((u _).mp p),decode_palette w⟩

#print axioms systems
end PathCodes
end
