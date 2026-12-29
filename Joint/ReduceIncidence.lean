import SpectrumOrder

/-! # Removing duplicate incidence columns

Words are taken on Fin p.1, so out-of-range entries of an input row have
no effect. We keep one label per distinct column, sort each output word
by label and keep one copy of each listed word. The implicit empty word
remains part of the interpretation.
-/
open NeuralCode
namespace Incidence

abbrev Row := List ℕ
abbrev Table := List Row
abbrev Column := List Bool

def column (p : Instance) (i : ℕ) : Column :=
  p.2.map fun row => decide (i ∈ row)

def names (p : Instance) : List Column :=
  ((List.range p.1).map (column p)).dedup

def number (p : Instance) (i : ℕ) : ℕ := (names p).idxOf (column p i)

def project (p : Instance) (L : Row) :=
  L.flatMap fun i => if i < p.1 then [number p i] else []

def render (p : Instance) (L : Row) :=
  (List.range (names p).length).filter fun j => decide (j ∈ project p L)

def reduce (p : Instance) : Instance :=
  ((names p).length,(p.2.map (render p)).dedup)

theorem valid (p : Instance) (i : Fin p.1) : number p i < (names p).length :=
  List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr
    (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩))

def rename (p : Instance) (i : Fin p.1) : Fin (reduce p).1 := ⟨number p i,valid p i⟩

theorem entry (p : Instance) (i : Fin p.1) :
    (names p)[(rename p i).val]'(valid p i) = column p i :=
  List.getElem_idxOf (valid p i)

theorem onto (p : Instance) : Function.Surjective (rename p) := by
  intro z
  have h : z.val < (names p).length := z.isLt
  have m : (names p)[z.val] ∈ names p := List.getElem_mem h
  obtain ⟨i,j,v⟩ := List.mem_map.mp (List.mem_dedup.mp m)
  refine ⟨⟨i,List.mem_range.mp j⟩,Fin.ext ?_⟩
  change (names p).idxOf (column p i) = z.val
  rw [v]
  exact (List.nodup_dedup _).idxOf_getElem _ h

theorem same {p : Instance} {i j : Fin p.1} :
    rename p i = rename p j ↔ ∀ L ∈ p.2, (i.val ∈ L ↔ j.val ∈ L) := by
  have e : rename p i = rename p j ↔ column p i = column p j := by
    constructor
    · intro h
      rw [←entry p i,←entry p j]
      congr 1
      exact congrArg Fin.val h
    intro h
    apply Fin.ext
    change (names p).idxOf (column p i) = (names p).idxOf (column p j)
    rw [h]
  simp [e,column,List.map_inj_left]

theorem display {p : Instance} {L : Row} (h : L ∈ [] :: p.2) (i : Fin p.1) :
    (rename p i).val ∈ render p L ↔ i.val ∈ L := by
  simp only [render,List.mem_filter,List.mem_range,show (rename p i).val < (names p).length
    from valid p i,true_and,decide_eq_true_eq,project,List.mem_flatMap]
  constructor
  · rintro ⟨j,m,r⟩
    split at r
    next hj =>
      have y : rename p i = rename p ⟨j,hj⟩ := Fin.ext (List.mem_singleton.mp r)
      rcases List.mem_cons.mp h with rfl|u
      · exact (List.not_mem_nil m).elim
      exact (same.mp y L u).mpr m
    exact (List.not_mem_nil r).elim
  exact fun y => ⟨i.val,y,by rw [if_pos i.isLt];exact List.mem_singleton.mpr rfl⟩

theorem bounded (p : Instance) {L : Row} (h : L ∈ (reduce p).2) :
    ∀ i ∈ L, i < (reduce p).1 := by
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
  exact fun _ t => List.mem_range.mp (List.mem_filter.mp t).1

end Incidence
#print axioms Incidence.onto
#print axioms Incidence.same
#print axioms Incidence.display
#print axioms Incidence.bounded

/-! # Primitive recursion for both steps of the incidence reduction -/
open NeuralCode
namespace Incidence
variable {A X : Type} [Primcodable A] [Primcodable X] [DecidableEq A]

theorem member {f : X → A} {l : X → List A} (hf : Primrec f) (hl : Primrec l) :
    Primrec (fun x => decide (f x ∈ l x)) :=
  (Primrec.nat_lt.decide.comp (Primrec.list_idxOf.comp hf hl)
    (Primrec.list_length.comp hl)).of_eq fun x => by simp [List.idxOf_lt_length_iff]

theorem dedup_pr : Primrec (List.dedup (α := A)) := by
  let step (_ : List A) (p : A × List A) := bif decide (p.1 ∈ p.2) then p.2 else p.1 :: p.2
  have v : Primrec₂ step :=
    Primrec.cond (member (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
      (Primrec.snd.comp .snd)
      (Primrec.list_cons.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
  refine (Primrec.list_foldr Primrec.id (.const []) v).of_eq fun x => ?_
  simp only [step,id_eq]
  induction x with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons,ih,List.dedup_cons]
    by_cases h : a ∈ l <;> simp [h]

omit [DecidableEq A] in
theorem filter_pr {l : X → List A} {q : X → A → Bool}
    (hl : Primrec l) (hq : Primrec₂ q) : Primrec (fun x => (l x).filter (q x)) := by
  simp only [List.filter_eq_foldr]
  exact Primrec.list_foldr (h := fun x p => bif q x p.1 then p.1 :: p.2 else p.2)
    hl (.const []) (Primrec.cond (hq.comp .fst (Primrec.fst.comp .snd))
      (Primrec.list_cons.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
      (Primrec.snd.comp .snd))

theorem column_pr : Primrec₂ column :=
  Primrec.list_map (Primrec.snd.comp .fst) (member (Primrec.snd.comp .fst) .snd)

theorem names_pr : Primrec names :=
  dedup_pr.comp (Primrec.list_map (Primrec.list_range.comp .fst) column_pr)

theorem number_pr : Primrec₂ number := by
  have eq (a : Column) (l : List Column) :
      @List.idxOf Column instBEqOfDecidableEq a l = l.idxOf a := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      by_cases h : b = a
      · rw [@List.idxOf_cons_eq Column instBEqOfDecidableEq _ _ _ l h,List.idxOf_cons_eq _ h]
      rw [@List.idxOf_cons_ne Column instBEqOfDecidableEq _ _ _ l h,List.idxOf_cons_ne _ h,ih]
  exact (Primrec.list_idxOf.comp column_pr (names_pr.comp .fst)).of_eq fun _ => eq _ _

theorem project_pr : Primrec₂ project := by
  have a : Primrec (fun x : (Instance × Row) × ℕ => x.1.1) := Primrec.fst.comp .fst
  have v : Primrec (fun x : (Instance × Row) × ℕ =>
      bif decide (x.2 < x.1.1.1) then [number x.1.1 x.2] else []) :=
    Primrec.cond (Primrec.nat_lt.decide.comp .snd (Primrec.fst.comp a))
      (Primrec.list_cons.comp (number_pr.comp a .snd) (.const [])) (.const [])
  exact Primrec.list_flatMap Primrec.snd
    (v.of_eq fun x => by by_cases h : x.2 < x.1.1.1 <;> simp [h])

theorem render_pr : Primrec₂ render :=
  filter_pr (Primrec.list_range.comp (Primrec.list_length.comp (names_pr.comp .fst)))
    (member .snd (project_pr.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)))

theorem reduce_pr : Primrec reduce :=
  Primrec.pair (Primrec.list_length.comp names_pr)
    (dedup_pr.comp (Primrec.list_map Primrec.snd render_pr))

end Incidence
#print axioms Incidence.dedup_pr
#print axioms Incidence.reduce_pr

/-! # An exact correspondence of atom tables under a surjective relabeling -/
open Set NeuralCode NeuralCode.SizeBound
namespace Incidence

abbrev Codebook (p : Instance) := words p.1 p.2

def QuotientMap (p q : Instance) (f : Fin p.1 → Fin q.1) :=
  Function.Surjective f ∧ Codebook p = Set.preimage f '' Codebook q

theorem quotient (p : Instance) : QuotientMap p (reduce p) (rename p) := by
  have t (L : Row) (h : L ∈ [] :: p.2) :
      rename p ⁻¹' {i | i.val ∈ render p L} = {i | i.val ∈ L} :=
    Set.ext (display h)
  have u (l : Row) : l ∈ [] :: (reduce p).2 ↔ ∃ L ∈ [] :: p.2, render p L = l := by
    have z : render p [] = [] := by simp [render,project]
    simp only [reduce,List.mem_cons,List.mem_dedup,List.mem_map]
    constructor
    · rintro (rfl|⟨L,v,rfl⟩)
      · exact ⟨[],.inl rfl,z⟩
      exact ⟨L,.inr v,rfl⟩
    rintro ⟨L,(rfl|b),rfl⟩
    · exact .inl z
    exact .inr ⟨L,b,rfl⟩
  refine ⟨onto p,Set.ext fun W => ?_⟩
  constructor
  · rintro ⟨l,b,rfl⟩
    exact ⟨_,⟨_,(u _).mpr ⟨l,b,rfl⟩,rfl⟩,t _ b⟩
  rintro ⟨_,⟨l,b,rfl⟩,rfl⟩
  obtain ⟨L,k,rfl⟩ := (u l).mp b
  exact ⟨L,k,(t _ k).symm⟩

def record {n d : ℕ} (V : Fin n → Set (Point d)) (x : Point d) := {i | x ∈ V i}

theorem view {p : Instance} {d : ℕ} {V : Fin p.1 → Set (Point d)} :
    Realizes p V ↔ (∀ i, IsOpen (V i)) ∧ (∀ i, Convex ℝ (V i)) ∧
      Codebook p = Set.range (record V) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Set.ext_iff]
  exact forall_congr' fun W => iff_congr Iff.rfl
    (exists_congr fun _ => Set.ext_iff.symm.trans eq_comm)

namespace QuotientMap
variable {p q : Instance} {f : Fin p.1 → Fin q.1} {d : ℕ}
  {U : Fin q.1 → Set (Point d)} {V : Fin p.1 → Set (Point d)}

theorem realizes (h : QuotientMap p q f) :
    Realizes p (U ∘ f) ↔ Realizes q U := by
  have m : Set.range (record (U ∘ f)) = Set.preimage f '' Set.range (record U) := by
    rw [← Set.range_comp]
    rfl
  rw [view,view,h.2,m, (Set.image_injective.mpr (Set.preimage_injective.mpr h.1)).eq_iff]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact ⟨fun a i => by obtain ⟨j,rfl⟩ := h.1 i;exact a j,fun a j => a _⟩
  exact ⟨fun a i => by obtain ⟨j,rfl⟩ := h.1 i;exact a j,fun a j => a _⟩

theorem factor (h : QuotientMap p q f) (v : Realizes p V) :
    ∃ U, V = U ∘ f ∧ Realizes q U := by
  obtain ⟨r,z⟩ := h.1.hasRightInverse
  have eq : V = (V ∘ r) ∘ f := by
    funext i
    ext x
    have b : record V x ∈ Codebook p := (view.mp v).2.2.symm ▸ Set.mem_range_self _
    rw [h.2] at b
    obtain ⟨W,_,w⟩ := b
    have a (j) : f j ∈ W ↔ x ∈ V j := Set.ext_iff.mp w j
    exact (a i).symm.trans (by rw [← z (f i)];exact a _)
  exact ⟨_,eq,h.realizes.mp (eq ▸ v)⟩
end QuotientMap
end Incidence
#print axioms Incidence.quotient
#print axioms Incidence.QuotientMap.factor

