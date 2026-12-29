import FormBounds
import FastField

/-! # Extracting the normalized coefficients by finite search -/
open GridCode GridCode.Board GridCode.Pen DenseOrbit FiniteSigns
open SliceField EffectiveBoard TransferCE
open scoped Classical
noncomputable section
namespace RealDec

variable {m : ℕ} {d : Instrument (Vect m)}
  {p : Vect m} {q : Forms (Vect m)} {valid : Evidence → Prop}

/-- Every finite observation at a rational point can be recorded with
a checkable positive witness. -/
theorem record (proof : ∀ t n, seen d t n ↔ ∃ k, valid (t,n,k))
    (o : Obs d (vectors ⊥ m)) :
    ∃ a, valid a ∧ ∀ z : Forms (Vect m), condition a z ↔ check o z := by
  obtain ⟨k,⟨⟨b,x⟩,h,t⟩⟩ := o
  obtain ⟨i,rfl⟩ := key_surj k
  obtain ⟨n,rfl⟩ := sample_surj (p := x) t
  obtain ⟨s,u⟩ := (proof (i,b) n).mp h
  exact ⟨_,u,fun _ => Iff.rfl⟩

theorem sound_record (proof : ∀ t n, seen d t n ↔ ∃ k, valid (t,n,k))
    (given : Seven.constraints d p (erase q))
    (a : Evidence) (e : valid a) : condition a q := by
  obtain ⟨⟨i,b⟩,n,k⟩ := a
  have h := (proof (i,b) n).mpr ⟨k,e⟩
  exact checks (Q := vectors ⊥ m) given
    ⟨key i,⟨(b,sampleVec m n),h,realize_mem _⟩⟩

theorem found (proof : ∀ t n, seen d t n ↔ ∃ k, valid (t,n,k))
    (uniq : ∃! z, Seven.constraints d p z)
    (given : Seven.constraints d p (erase q))
    (x : Vect m) (k : Key) (n : ℕ) :
    ∃ v : List Evidence × RQ, (∀ a ∈ v.1, valid a) ∧ tight p x k (v.1,n,v.2) := by
  let f := lin k x
  have c := f.continuous_of_finiteDimensional
  obtain ⟨δ,hδ,b⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := q)) _
    (half_pos (rad_pos n))
  obtain ⟨F,H⟩ := finiteSeven (stable ⊥ m).dense uniq given hδ
  choose recd truthful represent using record proof
  obtain ⟨r,hr⟩ := closeQ (f q) (half_pos (rad_pos n))
  refine ⟨(F.toList.map recd,r),?_,?_⟩
  · intro a ha
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp ha
    exact truthful _
  intro z w t
  have small : dist z q < δ := by
    apply H z w
    intro o ho
    exact (represent o z).mp (t _ (List.mem_map_of_mem (by simpa using ho)))
  have near : dist (f z) (f q) < CEBalls.rad n / 2 := b small
  change dist (valQ r) (f z) < CEBalls.rad n
  exact (dist_triangle_right _ _ (f q)).trans_lt (by linarith)

theorem read_one (pr : PrimrecPred valid)
    (proof : ∀ t n, seen d t n ↔ ∃ k, valid (t,n,k))
    (hp : p ∈ vectors ⊥ m)
    (uniq : ∃! z, Seven.constraints d p z)
    (given : Seven.constraints d p (erase q))
    (x : Vect m) (hx : x ∈ vectors ⊥ m) (k : Key) :
    row k q x ∈ field := by
  have t : PrimrecPred (tight p x k) := by
    obtain ⟨vp,rfl⟩ := encode_vec hp
    obtain ⟨vx,rfl⟩ := encode_vec hx
    exact tight_pr _ _ _
  let ok := fun n : ℕ => fun v : List Evidence × RQ =>
    (∀ a ∈ v.1, valid a) ∧ tight p x k (v.1,n,v.2)
  have dec : PrimrecPred (fun z : ℕ × List Evidence × RQ => ok z.1 z.2) := by
    have s := Primrec.snd (α := ℕ) (β := List Evidence × RQ)
    have l := Primrec.fst.comp s
    exact (pr.forall_mem_list.comp l).and (t.comp (l.pair (Primrec.fst.pair (Primrec.snd.comp s))))
  obtain ⟨f,c,h⟩ := search ok dec.computablePred (found proof uniq given x k)
  apply in_field
  exact ⟨_,Computable.snd.comp c,fun n =>
    (h n).2 q given.1 (fun o ho => sound_record proof given o ((h n).1 o ho))⟩

theorem read_row (pr : PrimrecPred valid)
    (proof : ∀ t n, seen d t n ↔ ∃ k, valid (t,n,k))
    (hp : p ∈ vectors ⊥ m)
    (uniq : ∃! z, Seven.constraints d p z)
    (given : Seven.constraints d p (erase q)) (k : Key) :
    SliceField.coeff field (row k q).toLinearMap := by
  have h := fun x hx => read_one pr proof hp uniq given x hx k
  constructor
  · exact h _ ⟨by simp,Subfield.one_mem _⟩
  intro i
  refine h _ ⟨?_,Subfield.zero_mem _⟩
  intro j
  by_cases e : j = i <;> simp [e]

theorem extract (u : Kit) : Extract field u := by
  intro s S _ m e b ce p hp _ uniq r hr
  obtain ⟨v,pr,proof⟩ := certified ce
  have z := read_row (q := promote r) pr proof hp uniq hr
  exact ⟨z .x,z .y,z .z,z .w⟩

#print axioms read_one
#print axioms extract
end RealDec
end
