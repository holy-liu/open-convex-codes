import OrderedLabels

/-! # Primitive recursiveness of ordered list production

A continuation need only be primitive recursive at fixed values of a static
alphabet. The alphabet can include arbitrary functions without an
instance of Primcodable.
-/
namespace TracePR
variable {X Y B : Type} [Primcodable X] [Primcodable Y] [Primcodable B]

theorem iteB {p : X → Bool} {f g : X → B}
    (hp : Primrec p) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => if p x then f x else g x) :=
  (Primrec.cond hp hf hg).of_eq fun x => by cases p x <;> rfl

theorem one {f : X → B} (hf : Primrec f) :
    Primrec (fun x => [f x]) :=
  Primrec.list_cons.comp hf (.const _)

theorem interval {n : X → ℕ} {g : X → ℕ → List B}
    (hn : Primrec n) (hg : Primrec₂ g) :
    Primrec (fun x => (List.range (n x)).flatMap (g x)) :=
  Primrec.list_flatMap (Primrec.list_range.comp hn) hg

theorem span {n : X → ℕ} {g : X → ℕ → List B}
    (hn : Primrec n) (hg : Primrec₂ g) :
    Primrec (fun x => (Sweep.span 0 (n x)).collect (g x)) := by
  simp only [Sweep.collect_zero]
  exact interval hn hg

theorem fixed {A : Type} (s : Sweep A) {g : X → A → List B}
    (hg : ∀ a, Primrec (fun x => g x a)) :
    Primrec (fun x => s.collect (g x)) := by
  induction s with
  | nil => exact Primrec.const []
  | give a =>
    simp only [Sweep.collect_give]
    exact hg a
  | split p q i j =>
    simp only [Sweep.collect_split]
    exact Primrec.list_append.comp (i ()) (j ())

end TracePR
#print axioms TracePR.interval
#print axioms TracePR.fixed

/-! # Varying finite integer arrays

The continuation may be evaluated on any primitive recursive reparameterization
of the input, with each cell of the array individually primitive recursive.
-/
namespace TracePR
variable {I X B : Type} [DecidableEq I] [Primcodable X] [Primcodable B]

theorem tables (l : List I) (d : ℕ) {n : X → ℕ} {g : X → (I → ℕ) → List B}
    (hn : Primrec n)
    (hg : ∀ {Y : Type} [Primcodable Y] (z : Y → X) (m : Y → I → ℕ),
      Primrec z → (∀ i, Primrec (fun y => m y i)) →
      Primrec (fun y => g (z y) (m y))) :
    Primrec (fun x => (Sweep.tables d (Sweep.through (n x)) l).collect (g x)) := by
  induction l generalizing X with
  | nil =>
    simp only [Sweep.tables,Sweep.collect_give]
    exact hg id (fun _ _ => d) .id (fun _ => .const _)
  | cons a l ih =>
    simp only [Sweep.tables,Sweep.collect_bind,Sweep.collect_map]
    apply span (Primrec.succ.comp hn)
    apply ih (hn.comp (Primrec.fst (β := ℕ)))
    intro Y inst z m hz hm
    refine hg (fun y => (z y).1) (fun y => Function.update (m y) a (z y).2)
      (Primrec.fst.comp hz) ?_
    intro i
    by_cases v : i = a
    · simp only [v,Function.update_self]
      exact Primrec.snd.comp hz
    simp only [Function.update_of_ne v]
    exact hm i

end TracePR
#print axioms TracePR.tables

/-! # Computing an exact row with a variable number of slots -/
namespace TracePR
open Catalogue
variable {A B X Y : Type}

open TraceComp (layout bits row_indices row_formula)
variable [Primcodable X] [Primcodable Y]

theorem finite_list (l : List A) {g : X → A → List Y}
    (hg : ∀ a, Primrec (fun x => g x a)) :
    Primrec (fun x => l.flatMap (g x)) := by
  induction l with
  | nil => exact Primrec.const _
  | cons a l ih => exact Primrec.list_append.comp (hg a) ih

theorem base_row (a : Catalogue A) {f : X → A → Bool}
    (hf : ∀ i, Primrec (fun x => f x i)) :
    Primrec (fun x => a.row (f x)) := by
  simp only [row_indices]
  apply finite_list
  intro i
  exact iteB (hf _) (.const _) (.const _)

theorem layout_row (a : Catalogue A) (b : Catalogue B)
    {m : X → ℕ} {f : X → A → Bool} {g : X → ℕ → B → Bool}
    (hm : Primrec m) (hf : ∀ i, Primrec (fun x => f x i))
    (hg : ∀ j, Primrec₂ (fun x n => g x n j)) :
    Primrec (fun x => (layout a b (m x)).row (bits (m x) (f x) (g x))) := by
  simp only [row_formula]
  apply Primrec.list_append.comp (base_row a hf)
  apply interval hm
  apply finite_list
  intro j
  refine iteB (hg _) (one ?_) (.const _)
  exact Primrec.nat_add.comp (.const _) (Primrec.nat_add.comp (.const _)
    (Primrec.nat_mul.comp (.const _) Primrec.snd))

end TracePR
#print axioms TracePR.layout_row

/-! # Primitive recursiveness of the incidence bits of a measured face -/
open GridCode GridCode.Pen GridCode.Board GridCode.Board.Slice FullImage
open Stencil FaceProgram ExteriorGeometry
namespace TracePR
variable {J V X B : Type} [Primcodable X] [Primcodable B]
variable {l : List Six}

theorem boolean (t : Bool → B) {p : X → Bool} (hp : Primrec p) :
    Primrec (fun x => t (p x)) :=
  (iteB hp (.const (t true)) (.const (t false))).of_eq fun x => by cases p x <;> rfl

theorem main (a : Answer J) {c : X → Probe J → V → Bool}
    (hc : ∀ j z, Primrec (fun x => c x j z)) (i : MainKey J V l) :
    Primrec (fun x => mainBit a (c x) i) := by
  rcases i with _ | (⟨g,b⟩ | ⟨((b|j)|⟨z,i⟩),u⟩)
  · exact Primrec.const _
  · exact Primrec.const _
  · exact Primrec.const _
  · exact Primrec.const _
  exact boolean (fun b => a (.panel (i,u) false b)) (hc (i,u) z)

theorem slot (a : Answer J) (i : J) {f : X → ℕ → Probe J → Bool}
    (hf : ∀ j, Primrec₂ (fun x n => f x n j)) (u : Slot) :
    Primrec₂ (fun x n => slotBit a i (f x n) u) :=
  boolean (fun b => a (.panel (slotProbe i u) false b)) (hf (slotProbe i u))

open TraceComp (mainCatalogue slotCatalogue)
theorem encode (l : List Six) (axes : Catalogue J) (ink : Catalogue V)
    (a : Answer J) (i : J) {e : X → ℕ} {c : X → Probe J → V → Bool}
    {f : X → ℕ → Probe J → Bool} (he : Primrec e)
    (hc : ∀ j z, Primrec (fun x => c x j z))
    (hf : ∀ j, Primrec₂ (fun x n => f x n j)) :
    Primrec (fun x => (labels l (e x) axes ink).row (emit a i (c x) (f x))) := by
  let g (x : X) := mainBit (l := l) a (c x)
  let r (x : X) (n : ℕ) := slotBit a i (f x n)
  refine (layout_row (mainCatalogue l axes ink) slotCatalogue (f := g) (g := r)
    (Primrec.succ.comp he) (main a hc) (slot a i hf)).of_eq ?_
  intro x
  change (labels l (e x) axes ink).row _ = _
  congr 1
  funext m
  rcases m with m | ⟨n,m⟩ <;> rfl

theorem label_count (l : List Six) (axes : Catalogue J) (ink : Catalogue V)
    {e : X → ℕ} (he : Primrec e) :
    Primrec (fun x => (labels l (e x) axes ink).count) :=
  Primrec.nat_add.comp (.const (mainCatalogue l axes ink).count)
    (Primrec.nat_mul.comp (Primrec.succ.comp he) (.const slotCatalogue.count))

end TracePR
#print axioms TracePR.encode
#print axioms TracePR.label_count

