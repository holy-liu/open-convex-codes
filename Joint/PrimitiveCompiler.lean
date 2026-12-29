import PrimitiveScan

/-! # Primitive recursive fibers of a finite coloring

The output alphabet can be a finite function space. No specific
encoding of that alphabet is needed.
-/
open GridCode.Board NeuralCode
namespace TracePR
variable {X T U I : Type} [Primcodable X] {c : X → T} {d : X → U}

def Fibers (f : X → T) := ∀ t, PrimrecPred (fun x => f x = t)

theorem Fibers.const (v : T) : Fibers (fun _ : X => v) := by
  intro t
  by_cases h : v = t
  · exact (Primrec.eq.comp (Primrec.const (0:ℕ)) (.const 0)).of_eq fun _ => iff_of_true rfl h
  exact (Primrec.eq.comp (Primrec.const (0:ℕ)) (.const 1)).of_eq fun _ => iff_of_false (by decide) h

theorem Fibers.prod (a : Fibers c) (b : Fibers d) :
    Fibers (fun x => (c x,d x)) := by
  rintro ⟨t,u⟩
  exact ((a t).and (b u)).of_eq fun _ => by simp

theorem Fibers.map [Finite T] (a : Fibers c) (f : T → U) :
    Fibers (fun x => f (c x)) := by
  intro v
  have e (t : T) : PrimrecPred (fun x => c x = t ∧ f t = v) :=
    (a t).and (Fibers.const (f t) v)
  exact (SizeBound.finite_disj _ e).of_eq fun _ => by simp

theorem Fibers.family [Finite I] {f : X → I → T}
    (a : ∀ i, Fibers (fun x => f x i)) : Fibers f := by
  intro g
  exact (Check.all _ (fun i => a i (g i))).of_eq fun _ => funext_iff.symm

theorem Fibers.of_pr [Primcodable T] (v : Primrec c) : Fibers c :=
  fun t => Primrec.eq.comp v (.const t)

theorem Fibers.detect {p : X → Prop} (r : PrimrecPred p) : Fibers p := by
  intro t
  by_cases h : t
  · exact r.of_eq fun _ => by simp [h]
  exact r.not.of_eq fun _ => by simp [h]

theorem Fibers.test {p : X → Prop} [DecidablePred p] (h : PrimrecPred p) :
    Fibers (fun x => decide (p x)) :=
  Fibers.of_pr h.decide

end TracePR
#print axioms TracePR.Fibers.map
#print axioms TracePR.Fibers.family

/-! # Primitive recursive incidence of the fixed background -/
open TracePR
namespace PrefixMachine.Primitive
variable {a b : ℕ → ℕ}

theorem cap_visible (p : Primrec a) : Fibers fun m => cap (a m) := by
  intro t
  exact (Primrec.eq.comp (Primrec.nat_min.comp p (Primrec.const 8))
    (Primrec.const t.val)).of_eq (fun _ => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩)

theorem gauge {u : ℕ → Pos} (p : ∀ i, Primrec fun m => u m i) :
    Fibers (fun m => Gauge.real (u m)) := by
  have l : Fibers (fun m => fun i => cap (u m i)) :=
    Fibers.family fun i => cap_visible (p i)
  have t : Fibers (fun m => fun i j => decide (u m i < u m j)) :=
    Fibers.family fun i => Fibers.family fun j => Fibers.test (Primrec.nat_lt.comp (p i) (p j))
  have w : Fibers (fun m => fun i j => decide (u m i+1 = u m j)) :=
    Fibers.family fun i => Fibers.family fun j =>
      Fibers.test (Primrec.eq.comp (Primrec.succ.comp (p i)) (p j))
  exact (l.prod (t.prod w)).map fun z => Gauge.mk z.1 z.2.1 z.2.2

theorem tile_visible {u : ℕ → Pos} {arm : ℕ → Bool} (p : ∀ i, Primrec fun m => u m i)
    (on : Fibers arm) (T : Table)
    (z : ∀ (f : ℕ → Ref → ℕ), (∀ i, Primrec fun m => f m i) →
      ∀ op, Fibers (fun m => refRead T (f m) op)) :
    Fibers (fun m => tile (arm m) T (u m)) := by
  have l : Fibers (fun m => ports T (valuesAt (u m))) := by
    apply Fibers.family
    intro i
    apply z (fun m => coord (wire i) (valuesAt (u m))) _ (wire i).op
    intro j
    simp only [← pin_index]
    exact p _
  have r : Fibers (fun m => refRead T (references (u m))) :=
    Fibers.family (z (fun m => references (u m)) (fun _ => p _))
  exact ((gauge p).prod (on.prod (l.prod r))).map
    (fun z => Tile.mk z.1 z.2.1 z.2.2.1 z.2.2.2)

theorem blank_visible (p : Primrec a) (q : Primrec b) :
    Fibers (fun m => mock (a m) (b m)) :=
  tile_visible (u := fun m => locate (b m)) (fun i => (Visible.valuation i).comp q)
    (Fibers.test (Primrec.eq.comp ((Visible.valuation row).comp q) p)) off
    (fun _ _ _ => Fibers.const _)

end PrefixMachine.Primitive

open RelayBoard RelayReduction TracePR
open scoped Classical
noncomputable section
namespace TracePR
theorem before {T : Type} [Finite T] {n : ℕ → ℕ} {t : ℕ → T}
    (hn : Primrec n) (z : Fibers t) (q : ℕ) :
    Fibers (fun m => wrap q (n m) (t m)) := by
  have eq (a : ℕ) : Fibers (fun m => n m = a) :=
    Fibers.detect (Primrec.eq.comp hn (Primrec.const a))
  have v (d : ℕ) : Fibers (fun m => band q d (n m)) := Fibers.detect ((band_prim q d).comp hn)
  have y := (eq 1).prod ((eq q).prod (eq (q*q)))
  have w := (v 0).prod ((v 1).prod ((v 2).prod (v 3)))
  exact ((y.prod w).prod z).map fun ⟨⟨⟨a,b,c⟩,d,i,j,l⟩,x⟩ =>
    Cell.mk a b c d i j l (if d then some x else none)

end TracePR
end
open PrefixMachine FullImage
namespace ExactCompiler

theorem background_pr : ∀ t, PrimrecPred (fun a : ℕ × ℕ => ink a.1 a.2 = t) := by
  have z := Primitive.blank_visible (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair)
  have y := TracePR.before (Primrec.snd.comp Primrec.unpair) z q
  intro t
  apply ((y t.read).comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).of_eq
  intro a
  simp only [Nat.unpair_pair,←ink_ok,FiniteBoard.Shade.injective.eq_iff]

end ExactCompiler
#print axioms PrefixMachine.Primitive.blank_visible
#print axioms ExactCompiler.background_pr

/-! # The executable on every index is primitive recursive

The existentially obtained calibration and the common exterior cutoff
are fixed for all indices. The program still computes these fixed data.
The primitive recursion assertion concerns variation with the index.
-/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open EffectiveBoard TransferCE ExactRequest RationalSetup
open RealizationDegrees PositiveInfo RelayBoard PathCodes UniformCodes
open FieldProgram LocalReadout LastTest Stencil FiniteBoard PrefixMachine
namespace ExactCompiler

theorem radius_pr : Primrec PrefixMachine.radius :=
  Primrec.nat_mul.comp (.const 64)
    (Tape.Effective.power.comp (.const 4) .id)

theorem output_pr (l : List Six) (v : Candidate) (C : ℕ) :
    Primrec (output l v C) :=
  TracePR.printed l axes v (some row) Tile.neighbor (Catalogue.fromList axes all_axes)
    tiles C (q^2) (s := size) (w := width) rfl Primrec.id radius_pr background_pr

theorem row_pr (B : ℕ) : Primrec (rowAt B) :=
  Primrec₂.natPair.comp .id (.const (extra B))

attribute [local irreducible] Stencil.make Stencil.vectors certificate raster keys

theorem assemble_pr (l : List Six) : Primrec (assemble l) :=
  let v := calibrated l
  let C := certificate l v
  (output_pr l v C).comp (row_pr (boxSize C))

theorem generate_pr : Primrec generate :=
  assemble_pr vectors

theorem primitive_verified : Primrec generate ∧ ∀ j, ExactBoard.Correct j (generate j) :=
  ⟨generate_pr,correct⟩

end ExactCompiler
#print axioms ExactCompiler.output_pr
#print axioms ExactCompiler.generate_pr
#print axioms ExactCompiler.primitive_verified

