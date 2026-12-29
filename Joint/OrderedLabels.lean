import OrderedSweep
import LabelCatalogue

/-! # Ordered serialization of an indexed family of labels -/
namespace TraceComp
variable {A B D : Type}

theorem numbers (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last,List.map_append,List.map_map,List.range_succ]
    exact congrArg (· ++ [n]) ih

theorem sum_indices (a b : ℕ) :
    List.finRange (a+b) =
      (List.finRange a).map (fun i => finSumFinEquiv (.inl i)) ++
      (List.finRange b).map (fun j => finSumFinEquiv (.inr j)) := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [numbers,List.range_add,←numbers a,←numbers b,List.map_append]
  simp only [List.map_map,Function.comp_def,finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd]

theorem times_range (a b : ℕ) :
    List.range (a*b) =
      (List.range a).flatMap fun i => (List.range b).map fun j => j+b*i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,List.range_add,List.range_succ,List.flatMap_append,←ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,mul_comm a b,
      add_comm (b*a)]

theorem product_indices (a b : ℕ) :
    List.finRange (a*b) =
      (List.finRange a).flatMap fun i =>
        (List.finRange b).map fun j => finProdFinEquiv (i,j) := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [numbers,times_range,←numbers a,←numbers b,List.flatMap_map,List.map_flatMap]
  simp only [List.map_map]
  rfl

theorem fin_collect (n : ℕ) (g : Fin n → List D) :
    (Catalogue.range n).collect g = (List.finRange n).flatMap g := by
  rw [Catalogue.range,Sweep.collect_bind,Sweep.collect_zero,← numbers,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [dif_pos i.isLt,Sweep.collect_give]

theorem row_indices (p : Catalogue A) (f : A → Bool) :
    p.row f = (List.finRange p.count).flatMap fun i =>
      if f (p.read i) then [i.val] else [] := by
  rw [Catalogue.row,Sweep.list_collect,Sweep.collect_map,Sweep.collect_keep,fin_collect]

end TraceComp
#print axioms TraceComp.sum_indices
#print axioms TraceComp.product_indices
#print axioms TraceComp.row_indices

/-! # Computing an exact row with a variable number of slots -/
namespace TraceComp
open Catalogue
variable {A B X Y : Type}

def layout (a : Catalogue A) (b : Catalogue B) (m : ℕ) :=
  a.plus ((finite m).times b)

def bits (m : ℕ) (f : A → Bool) (g : ℕ → B → Bool) : A ⊕ (Fin m × B) → Bool
  | .inl i => f i
  | .inr (n,j) => g n.val j

theorem row_formula (a : Catalogue A) (b : Catalogue B) (m : ℕ)
    (f : A → Bool) (g : ℕ → B → Bool) :
    (layout a b m).row (bits m f g) =
      a.row f ++ (List.range m).flatMap fun n => (List.finRange b.count).flatMap fun j =>
        if g n (b.read j) then [a.count + (j.val + b.count * n)] else [] := by
  rw [row_indices,row_indices]
  unfold layout
  simp only [Catalogue.plus,Catalogue.times,Catalogue.finite]
  rw [sum_indices,product_indices,← numbers m]
  simp only [List.flatMap_append,List.flatMap_map,List.flatMap_assoc,Equiv.symm_apply_apply,
    Sum.map_inl,Sum.map_inr,bits,id_eq]
  simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd]
  rfl

variable [Primcodable X] [Primcodable Y]

theorem finite_list (l : List A) {g : X → A → List Y}
    (hg : ∀ a, Computable (fun x => g x a)) :
    Computable (fun x => l.flatMap (g x)) := by
  induction l with
  | nil => exact Computable.const _
  | cons a l ih => exact Computable.list_append.comp (hg a) ih

theorem base_row (a : Catalogue A) {f : X → A → Bool}
    (hf : ∀ i, Computable (fun x => f x i)) :
    Computable (fun x => a.row (f x)) := by
  simp only [row_indices]
  apply finite_list
  intro i
  exact iteB (hf _) (.const _) (.const _)

theorem layout_row (a : Catalogue A) (b : Catalogue B)
    {m : X → ℕ} {f : X → A → Bool} {g : X → ℕ → B → Bool}
    (hm : Computable m) (hf : ∀ i, Computable (fun x => f x i))
    (hg : ∀ j, Computable₂ (fun x n => g x n j)) :
    Computable (fun x => (layout a b (m x)).row (bits (m x) (f x) (g x))) := by
  simp only [row_formula]
  apply Computable.list_append.comp (base_row a hf)
  apply interval hm
  apply finite_list
  intro j
  refine iteB (hg _) (one ?_) (.const _)
  exact Primrec.nat_add.to_comp.comp (.const _) (Primrec.nat_add.to_comp.comp (.const _)
    (Primrec.nat_mul.to_comp.comp (.const _) Computable.snd))

end TraceComp
#print axioms TraceComp.row_formula
#print axioms TraceComp.layout_row

/-! # Computability of the incidence bits of a measured face -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice FullImage
open Stencil FaceProgram ExteriorGeometry
namespace TraceComp
variable {J V X B : Type} [Primcodable X] [Primcodable B]
variable {l : List Six}

theorem boolean (t : Bool → B) {p : X → Bool} (hp : Computable p) :
    Computable (fun x => t (p x)) :=
  (iteB hp (.const (t true)) (.const (t false))).of_eq fun x => by cases p x <;> rfl

theorem main (a : Answer J) {c : X → Probe J → V → Bool}
    (hc : ∀ j z, Computable (fun x => c x j z)) (i : MainKey J V l) :
    Computable (fun x => mainBit a (c x) i) := by
  rcases i with _ | (⟨g,b⟩ | ⟨((b|j)|⟨z,i⟩),u⟩)
  · exact Computable.const _
  · exact Computable.const _
  · exact Computable.const _
  · exact Computable.const _
  exact boolean (fun b => a (.panel (i,u) false b)) (hc (i,u) z)

theorem slot (a : Answer J) (i : J) {f : X → ℕ → Probe J → Bool}
    (hf : ∀ j, Computable₂ (fun x n => f x n j)) (u : Slot) :
    Computable₂ (fun x n => slotBit a i (f x n) u) :=
  boolean (fun b => a (.panel (slotProbe i u) false b)) (hf (slotProbe i u))

open Catalogue in
def mainCatalogue (l : List Six) (axes : Catalogue J) (ink : Catalogue V) :
    Catalogue (MainKey J V l) :=
  let tests := fromList l.attach (List.mem_attach l)
  let names := (bool.plus axes.option).plus (ink.times (axes.times bool).option)
  ((tests.times bool).plus (names.times (fromList shifts shifts_all))).option

open Catalogue in
def slotCatalogue : Catalogue Slot :=
  bool.option.times (fromList shifts shifts_all)

theorem encode (l : List Six) (axes : Catalogue J) (ink : Catalogue V)
    (a : Answer J) (i : J) {e : X → ℕ} {c : X → Probe J → V → Bool}
    {f : X → ℕ → Probe J → Bool} (he : Computable e)
    (hc : ∀ j z, Computable (fun x => c x j z))
    (hf : ∀ j, Computable₂ (fun x n => f x n j)) :
    Computable (fun x => (labels l (e x) axes ink).row (emit a i (c x) (f x))) := by
  let g (x : X) := mainBit (l := l) a (c x)
  let r (x : X) (n : ℕ) := slotBit a i (f x n)
  refine (layout_row (mainCatalogue l axes ink) slotCatalogue (f := g) (g := r)
    (Computable.succ.comp he) (main a hc) (slot a i hf)).of_eq ?_
  intro x
  change (labels l (e x) axes ink).row _ = _
  congr 1
  funext m
  rcases m with m | ⟨n,m⟩ <;> rfl

theorem label_count (l : List Six) (axes : Catalogue J) (ink : Catalogue V)
    {e : X → ℕ} (he : Computable e) :
    Computable (fun x => (labels l (e x) axes ink).count) :=
  Primrec.nat_add.to_comp.comp (.const (mainCatalogue l axes ink).count)
    (Primrec.nat_mul.to_comp.comp (Computable.succ.comp he) (.const slotCatalogue.count))

end TraceComp
#print axioms TraceComp.encode
#print axioms TraceComp.label_count

