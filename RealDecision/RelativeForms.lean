import RelativeOpen
import ExtractForms

/-! # Finite observation certificates and relative normalization -/
open GridCode GridCode.Board GridCode.Pen DenseOrbit FiniteSigns SliceField
open EffectiveBoard TransferCE RealDec
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {A : ℕ → Prop} {m e : ℕ} {u : Kit} {s : Size u.k} {S : TestSet}
  {b : Drawing (TransferCE.spec u s S) e (RSpace m)}

def Presented (A : ℕ → Prop) (v : Drawing (TransferCE.spec u s S) e (RSpace m)) :=
  ∀ l, OpenIn A {x | v.b x l}

theorem facts (h : Presented A b) (t : RealDec.Tag) :
    Pos A (fun n => seen b.plain.dev t n) := by
  let g := test (axis (key t.1))
  have matchU (n : ℕ) : seen b.plain.dev t n ↔ 0 < (sampleVec m n).2 ∧
      Drawing.down (sampleVec m n) ∈ b.plain.signSet g t.2 := Iff.rfl
  by_cases v : g ∈ S
  · have r := (h (some (.inl (⟨g,v⟩,t.2)))).trace (sample_names A m)
    apply ((Pos.prim (height_pos_pr m)).and r).congr
    intro n
    rw [matchU,Drawing.signSet,dif_pos v]
    rfl
  exact (Pos.const A False).congr (by intro n; simp [matchU,Drawing.signSet,v])

theorem facts_all (h : Presented A b) :
    ∃ valid : Evidence → Prop, Pos A valid ∧ ∀ t n, seen b.plain.dev t n ↔ ∃ k, valid (t,n,k) := by
  refine ⟨fun z => seen b.plain.dev z.1 z.2.1,?_,by simp⟩
  exact Pos.select (fun t => (facts h t).pre (Primrec.fst.comp Primrec.snd)) Primrec.fst

variable {d : Instrument (Vect m)} {p : Vect m} {q : Forms (Vect m)}
  {valid : Evidence → Prop}

theorem recover_number (pr : Pos A valid)
    (proof : ∀ t n, seen d t n ↔ ∃ k, valid (t,n,k))
    (hp : p ∈ vectors ⊥ m) (uniq : ∃! z, Seven.constraints d p z)
    (given : Seven.constraints d p (erase q))
    (x : Vect m) (hx : x ∈ vectors ⊥ m) (k : Key) :
    row k q x ∈ relativeField A := by
  have t : PrimrecPred (tight p x k) := by
    obtain ⟨vp,rfl⟩ := encode_vec hp
    obtain ⟨vx,rfl⟩ := encode_vec hx
    exact tight_pr _ _ _
  have i := Primrec.fst (α := Unit × ℕ × RQ) (β := List Evidence)
  have l := Primrec.snd (α := Unit × ℕ × RQ) (β := List Evidence)
  have test := (pr.every l).and (Pos.prim (t.comp (l.pair (Primrec.snd.comp i))))
  refine ⟨_,test.ex,?_,?_⟩
  · intro _ n
    obtain ⟨⟨L,r⟩,a,b⟩ := found proof uniq given x k n
    exact ⟨r,L,a,b⟩
  rintro _ n r ⟨L,a,b⟩
  exact b q given.1 (fun o ho => sound_record proof given o (a o ho))

theorem recover_row (pr : Pos A valid)
    (proof : ∀ t n, seen d t n ↔ ∃ k, valid (t,n,k))
    (hp : p ∈ vectors ⊥ m) (uniq : ∃! z, Seven.constraints d p z)
    (given : Seven.constraints d p (erase q)) (k : Key) :
    SliceField.coeff (relativeField A) (row k q).toLinearMap := by
  have h := fun x hx => recover_number pr proof hp uniq given x hx k
  constructor
  · exact h _ ⟨by simp,Subfield.one_mem _⟩
  intro i
  refine h _ ⟨?_,Subfield.zero_mem _⟩
  intro j
  by_cases e : j = i <;> simp [e]

theorem recover_table (h : Presented A b) (hp : p ∈ vectors ⊥ m)
    (uniq : ∃! z, Seven.constraints b.plain.dev p z)
    {r} (hr : Seven.constraints b.plain.dev p r) : table (relativeField A) r := by
  obtain ⟨v,pr,proof⟩ := facts_all h
  have z := recover_row (q := promote r) pr proof hp uniq hr
  exact ⟨z .x,z .y,z .z,z .w⟩

#print axioms recover_table
end PositiveInfo
end
