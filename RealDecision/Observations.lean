import RationalVectors
import NormalizedRead
import FiniteSigns

/-! # Finite certificates for observations from c.e. open labels -/
open GridCode GridCode.Board GridCode.Pen TransferCE EffectiveBoard FiniteSigns DenseOrbit
open scoped Classical
noncomputable section
namespace RealDec

variable {D Ω α I : Type} [Primcodable D] [Primcodable α]

theorem Q.select [Finite I] [Primcodable I] {M : RingData D Ω}
    {i : α → I} (p : Primrec i) {P : I → α → Ω → Prop} (h : ∀ j, Q M (P j)) :
    Q M (fun a w => P (i a) a w) := by
  have u (j : I) := (Q.discrete M (Primrec.eq.comp p (Primrec.const j))).imp (h j)
  apply (Q.all u).congr
  intro a w
  exact ⟨fun v => v _ rfl,fun v j e => e ▸ v⟩

def key : Fin 7 → Key := ![.w,.x,.y,.z,.xw,.yw,.zw]

theorem key_surj (k : Key) : ∃ i, key i = k := by
  cases k
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  exact ⟨6,rfl⟩

abbrev Tag := Fin 7 × Bool
abbrev Evidence := Tag × ℕ × ℕ

variable {m e : ℕ} {u : Kit} {s : Size u.k} {S : TestSet}
  {b : Drawing (TransferCE.spec u s S) e (RSpace m)}

def seen (d : Instrument (Vect m)) (t : Tag) (n : ℕ) : Prop :=
  sampleVec m n ∈ d.U (test (axis (key t.1))) t.2

theorem stage_fixed (ce : baseCE b) (t : Tag) :
    ∃ q : ℕ → ℕ → Prop, PrimrecRel q ∧ ∀ n, seen b.plain.dev t n ↔ ∃ k, q n k := by
  let g := test (axis (key t.1))
  have matchU (n : ℕ) : seen b.plain.dev t n ↔ 0 < (sampleVec m n).2 ∧
      Drawing.down (sampleVec m n) ∈ b.plain.signSet g t.2 := Iff.rfl
  by_cases h : g ∈ S
  · obtain ⟨c,l,a⟩ := ce (some (.inl (⟨g,h⟩,t.2)))
    obtain ⟨r,j,v⟩ := GridCode.Board.Check.approx (OrbitRead.membership (samples_computable m) c l)
    refine ⟨fun n k => 0 < (sampleVec m n).2 ∧ r n k,
      ((height_pos_pr m).comp Primrec.fst).and j,?_⟩
    intro n
    rw [matchU,Drawing.signSet,dif_pos h,exists_and_left]
    change (_ ∧ b.b (Drawing.down _) (some (.inl (⟨g,h⟩,t.2)))) ↔ _
    rw [a,v]
  refine ⟨fun _ _ => False,?_,?_⟩
  · exact (Q.const (α := ℕ × ℕ) ground False).closed
  intro n
  simp [matchU,Drawing.signSet,h]

theorem certified (ce : baseCE b) :
    ∃ valid : Evidence → Prop, PrimrecPred valid ∧
      ∀ t n, seen b.plain.dev t n ↔ ∃ k, valid (t,n,k) := by
  choose r j v using stage_fixed ce
  refine ⟨fun w => r w.1 w.2.1 w.2.2,?_,v⟩
  have y (t : Tag) := Q.discrete ground ((j t).comp
    (Primrec.fst.comp (Primrec.snd (α := Tag) (β := ℕ × ℕ))) (Primrec.snd.comp Primrec.snd))
  exact (Q.select Primrec.fst y).closed

#print axioms certified
end RealDec
end
