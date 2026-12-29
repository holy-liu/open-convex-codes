import SeparateNames
import SemanticGrowth

/-! # Certificates for surjective relabeling of an exact code

We enumerate lists of images of the labels. Verifying one such list
only uses bounded tests on the two displayed codebooks.
-/
open NeuralCode RealDec PathSplice
namespace Incidence
namespace Comparison
abbrev Job := (Instance × Instance) × Row

def rowMatch (p : Instance) (a L M : Row) :=
  ∀ i ∈ List.range p.1, (i ∈ L ↔ a.getD i 0 ∈ M)

def test (p q : Instance) (a : Row) :=
  (∀ i ∈ List.range p.1, a.getD i 0 < q.1) ∧
  (∀ j ∈ List.range q.1, ∃ i ∈ List.range p.1, a.getD i 0 = j) ∧
  (∀ L ∈ [] :: p.2, ∃ M ∈ [] :: q.2, rowMatch p a L M) ∧
  (∀ M ∈ [] :: q.2, ∃ L ∈ [] :: p.2, rowMatch p a L M)

theorem all_pr {X Y : Type} [Primcodable X] [Primcodable Y]
    {f : X → List Y} (a : Primrec f) {P : X × Y → Prop} (b : PrimrecPred P) :
    PrimrecPred (fun x => ∀ i ∈ f x, P (x,i)) :=
  (Q.allList a (Q.discrete RealDec.ground b)).closed

theorem exists_pr {X Y : Type} [Primcodable X] [Primcodable Y]
    {f : X → List Y} (a : Primrec f) {P : X × Y → Prop} (b : PrimrecPred P) :
    PrimrecPred (fun x => ∃ i ∈ f x, P (x,i)) :=
  (Q.anyList a (Q.discrete RealDec.ground b)).closed

theorem rowMatch_pr {X : Type} [Primcodable X] {p : X → Instance} {a L M : X → Row}
    (u : Primrec p) (v : Primrec a) (l : Primrec L) (m : Primrec M) :
    PrimrecPred (fun x => rowMatch (p x) (a x) (L x) (M x)) := by
  have h : Primrec (fun z : X × ℕ => decide (z.2 ∈ L z.1)) :=
    member Primrec.snd (l.comp .fst)
  have k := member ((Primrec.list_getD 0).comp (v.comp .fst) (Primrec.snd (β := ℕ)))
    (m.comp .fst)
  exact (all_pr (Primrec.list_range.comp (Primrec.fst.comp u))
    (Primrec.eq.comp h k)).of_eq fun x => by simp [rowMatch]

theorem test_pr : PrimrecPred (fun z : Job => test z.1.1 z.1.2 z.2) := by
  have p : Primrec (fun z : Job => z.1.1) := Primrec.fst.comp .fst
  have q : Primrec (fun z : Job => z.1.2) := Primrec.snd.comp .fst
  have a : Primrec (fun z : Job => z.2) := Primrec.snd
  have l := Primrec.list_range.comp (Primrec.fst.comp p)
  have m := Primrec.list_range.comp (Primrec.fst.comp q)
  have s := Primrec.list_cons.comp (.const ([] : Row)) (Primrec.snd.comp p)
  have t := Primrec.list_cons.comp (.const ([] : Row)) (Primrec.snd.comp q)
  have f := (Primrec.list_getD 0).comp (a.comp .fst) (Primrec.snd (β := ℕ))
  have b := all_pr l (Primrec.nat_lt.comp f ((Primrec.fst.comp q).comp .fst))
  have e := all_pr m (exists_pr (l.comp .fst) (Primrec.eq.comp
    ((Primrec.list_getD 0).comp (a.comp (Primrec.fst.comp .fst)) .snd)
    (Primrec.snd.comp .fst)))
  have r := all_pr s (exists_pr (t.comp .fst) (rowMatch_pr
    (p.comp (Primrec.fst.comp .fst)) (a.comp (Primrec.fst.comp .fst))
    (Primrec.snd.comp .fst) .snd))
  have w := all_pr t (exists_pr (s.comp .fst) (rowMatch_pr
    (p.comp (Primrec.fst.comp .fst)) (a.comp (Primrec.fst.comp .fst))
    .snd (Primrec.snd.comp .fst)))
  exact b.and (e.and (r.and w))

end Comparison
end Incidence
#print axioms Incidence.Comparison.test_pr

/-! # Exactness of the relabeling certificates -/
open Set NeuralCode PathSplice
namespace Incidence
namespace Comparison

def block (p : Instance) (L : Row) := {i : Fin p.1 | i.val ∈ L}

theorem match_iff {p q : Instance} {f : Fin p.1 → Fin q.1} {a : Row}
    (e : ∀ i : Fin p.1, (f i).val = a.getD i.val 0) (L M : Row) :
    rowMatch p a L M ↔ f ⁻¹' block q M = block p L := by
  constructor
  · intro h
    ext i
    change (f i).val ∈ M ↔ i.val ∈ L
    rw [e]
    exact (h _ (List.mem_range.mpr i.isLt)).symm
  intro h i l
  have v := Set.ext_iff.mp h ⟨i,List.mem_range.mp l⟩
  change (f ⟨i,_⟩).val ∈ M ↔ i ∈ L at v
  rw [e] at v
  exact v.symm

theorem exact_test (p q : Instance) :
    (∃ a, test p q a) ↔ ∃ f, QuotientMap p q f := by
  constructor
  · rintro ⟨a,h,r,b,w⟩
    let f := fun i : Fin p.1 => (⟨a.getD i.val 0,h _ (List.mem_range.mpr i.isLt)⟩ : Fin q.1)
    have e : ∀ i : Fin p.1, (f i).val = a.getD i.val 0 := fun _ => rfl
    refine ⟨f,?_,Set.ext fun W => ?_⟩
    · intro j
      obtain ⟨i,l,y⟩ := r j.val (List.mem_range.mpr j.isLt)
      exact ⟨⟨i,List.mem_range.mp l⟩,Fin.ext y⟩
    constructor
    · rintro ⟨L,u,rfl⟩
      obtain ⟨M,v,t⟩ := b L u
      exact ⟨block q M,⟨M,v,rfl⟩,(match_iff e L M).mp t⟩
    rintro ⟨_,⟨M,v,rfl⟩,rfl⟩
    obtain ⟨L,u,t⟩ := w M v
    exact ⟨L,u,((match_iff e L M).mp t).symm⟩
  rintro ⟨f,r,b⟩
  let a := List.ofFn fun i : Fin p.1 => (f i).val
  have e (i : Fin p.1) : (f i).val = a.getD i.val 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [a])]
    simp [a]
  refine ⟨a,?_,?_,?_,?_⟩
  · intro i l
    let j : Fin p.1 := ⟨i,List.mem_range.mp l⟩
    exact (e j) ▸ (f j).isLt
  · intro j l
    obtain ⟨i,u⟩ := r ⟨j,List.mem_range.mp l⟩
    exact ⟨i.val,List.mem_range.mpr i.isLt,(e i).symm.trans (congrArg Fin.val u)⟩
  · intro L h
    have v : block p L ∈ Codebook p := ⟨L,h,rfl⟩
    rw [b] at v
    obtain ⟨_,⟨M,k,rfl⟩,u⟩ := v
    exact ⟨M,k,(match_iff e L M).mpr u⟩
  intro M h
  have v : f ⁻¹' block q M ∈ Codebook p := by
    rw [b]
    exact ⟨_,⟨M,h,rfl⟩,rfl⟩
  obtain ⟨L,k,u⟩ := v
  exact ⟨L,k,(match_iff e L M).mpr u.symm⟩

end Comparison

def Similar (p q : Instance) := ∃ f, QuotientMap (reduce p) (reduce q) f

theorem similar_re : REPred (fun z : Instance × Instance => Similar z.1 z.2) := by
  have b := PositiveInfo.Pos.re (A := fun _ => True)
    Comparison.test_pr.computablePred.to_re
  have h := plain (b.ex.pre ((reduce_pr.comp .fst).pair (reduce_pr.comp .snd)))
  exact h.of_eq fun _ => Comparison.exact_test _ _

theorem similar_effective (p q : Instance) (h : Similar p q) :
    Effective 3 p ↔ Effective 3 q := by
  obtain ⟨_,e⟩ := h
  exact ((quotient p).effective 3).trans ((e.effective 3).trans ((quotient q).effective 3).symm)

end Incidence
#print axioms Incidence.Comparison.exact_test
#print axioms Incidence.similar_re
#print axioms Incidence.similar_effective

/-! # After incidence reduction every exact surjective relabeling is bijective -/
open Set NeuralCode PathSplice
namespace Incidence

variable {p q : Instance} {f : Fin p.1 → Fin q.1}

theorem QuotientMap.injective (h : QuotientMap p q f)
    (u : Function.Injective (incidence p)) : Function.Injective f := by
  intro i j e
  apply u
  ext W
  obtain ⟨W,a,_⟩ := W
  change i ∈ W ↔ j ∈ W
  rw [h.2] at a
  obtain ⟨U,_,rfl⟩ := a
  simp only [Set.mem_preimage,e]

theorem QuotientMap.inverse (h : QuotientMap p q f) (u : Function.Injective f) :
    ∃ g, QuotientMap q p g := by
  let e := Equiv.ofBijective f ⟨u,h.1⟩
  have r : (Set.preimage e.symm) ∘ (Set.preimage f) = id := by
    funext W
    ext j
    change e (e.symm j) ∈ W ↔ j ∈ W
    rw [e.apply_symm_apply]
  refine ⟨e.symm,e.symm.surjective,?_⟩
  rw [h.2,Set.image_image,show (fun x => e.symm ⁻¹' (f ⁻¹' x)) = id from r,Set.image_id]

theorem Similar.symm (h : Similar p q) : Similar q p := by
  obtain ⟨_,e⟩ := h
  exact e.inverse (e.injective (unique_columns _))

theorem identical (p : Instance) : Similar p p :=
  ⟨id,Function.surjective_id,by simp⟩

theorem separated {G : ℕ × Instance → Prop}
    (g : REPred G) (t : Certified G (Effective 3)) {i : ℕ} (a : Live i) :
    ∃ z : ℕ → ℕ, Primrec z ∧ (∀ n, allowedAt (z n) = allowedAt i) ∧
      ∀ n m, n ≠ m → ∀ p q, G (z n,p) → G (z m,q) → ¬Similar p q := by
  obtain ⟨z,r,e,h⟩ := split_certified g similar_re t similar_effective a
  refine ⟨z,r,e,fun n m ne p q v w y => ?_⟩
  rcases lt_or_gt_of_ne ne with k|k
  · exact h m n k q p w v y.symm
  exact h n m k p q v w y

end Incidence
#print axioms Incidence.QuotientMap.injective
#print axioms Incidence.Similar.symm
#print axioms Incidence.separated

