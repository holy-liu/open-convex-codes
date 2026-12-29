import RelativeOpen
import CurveNames

/-! # Reading the finite part of a path-dependent colour sequence -/
open GridCode GridCode.Board GridCode.Pen GridCode.Model GridCode.Board.Slice
open LocalReadout LastTest FullImage RationalSetup EffectiveBoard TransferCE
open FieldProgram PositiveInfo Filter Set Topology
open scoped Classical
noncomputable section
namespace RealizationDegrees
variable {A : ℕ → Prop} {J T : Type} {k : J → ℕ} {r : Rules J T} {s : Size k} {S : TestSet}
  {D : Dirs} {R : ℝ}

def Palette (A : ℕ → Prop) (c : ℕ → T) := ∀ t, Pos A (fun n => c n = t)

theorem Palette.prod {H : Type} {f : ℕ → T} {g : ℕ → H} (u : Palette A f) (v : Palette A g) :
    Palette A (fun n => (f n,g n)) := by
  rintro ⟨a,b⟩
  exact ((u a).and (v b)).congr (fun _ => Prod.mk.injEq .. |>.symm.to_iff)

theorem Palette.event {P : ℕ → Prop} (u : Pos A P) (v : Pos A (fun n => ¬P n)) :
    Palette A P := by
  intro t
  by_cases h : t
  · exact u.congr (fun _ => by simp [h])
  exact v.congr (fun _ => by simp [h])

theorem Palette.decides {P : ℕ → Prop} (p : ComputablePred P) : Palette A P :=
  event (Pos.of_computable p) (Pos.of_computable p.not)

theorem palette (u : Kit) (e : ℕ) {g : ℕ → ℕ} (a : Pos A (fun j => g j = 1))
    (b : Pos A (fun j => g j ≠ 1)) : Palette A (u.cells e 0 g) := by
  have one : Palette A (fun m => u.a.r (Tape.point m)) :=
    fun t => Pos.prim (u.a.fast Tape.point Tape.Effective.valuation t)
  have two : Palette A (fun m => u.b.r (Tape.point m)) :=
    fun t => Pos.prim (u.b.fast Tape.point Tape.Effective.valuation t)
  have p := toComp (Primrec.eq.comp Primrec.id (Primrec.nat_mul.comp
    (Tape.Effective.power.comp (Primrec.const (Tape.factor 2)) (Tape.Effective.valuation 2))
      (Primrec.const (Tape.factor 0 ^ e))))
  have l := toComp (Primrec.eq.comp (Tape.Effective.valuation 0) (Primrec.const e))
  have h := toComp (Primrec.nat_le.comp (Primrec.const 0) (Tape.Effective.valuation 2))
  have v : Palette A (fun m => 0 ≤ Tape.point m 2 ∧ g (Tape.point m 1) = 1) := by
    simp only [Nat.zero_le,true_and]
    exact Palette.event (a.pre (Tape.Effective.valuation 1)) (b.pre (Tape.Effective.valuation 1))
  exact one.prod (two.prod ((Palette.decides p).prod
    ((Palette.decides l).prod ((Palette.decides h).prod v))))

theorem budget_p : Primrec budget := Primrec.nat_add.comp
  (Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2))) (Primrec.const 3)

def Prefix (c : ℕ → T) (z : CEBalls.B × List T) :=
  ∀ i ∈ List.range (budget z.1.2.2 + 1), c i = z.2.getD i (c 0)

theorem prefix_positive [Finite T] [Primcodable T] {c : ℕ → T} (p : Palette A c) :
    Pos A (Prefix c) := by
  have v : Pos A (fun z : ℕ × T => c z.1 = z.2) :=
    Pos.select (fun t => (p t).pre (Primrec.fst (β := T))) Primrec.snd
  have b := Primrec.fst (α := CEBalls.B) (β := List T)
  have k := Primrec.snd.comp (Primrec.snd.comp b)
  exact Pos.all_list (Primrec.list_range.comp (Primrec.succ.comp (budget_p.comp k)))
    (v.pre (Primrec.snd.pair ((Primrec.list_getD _).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))

theorem prefix_exists (c : ℕ → T) (b : CEBalls.B) : ∃ L, Prefix c (b,L) := by
  let n := budget b.2.2 + 1
  let l := List.ofFn (fun i : Fin n => c i)
  refine ⟨l,fun j h => ?_⟩
  have v : j < l.length := by simpa [l,n] using h
  exact (List.getD_eq_getElem l _ v |>.trans (List.getElem_ofFn v)).symm

theorem query_match {a c : ℕ → T} {n : ℕ} (g : ∀ m ≤ budget n, a m = c m)
    (t : T) (x y : ℝ) : LastTest.query n a t x y ↔ LastTest.query n c t x y := by
  unfold LastTest.query
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact forall_congr' fun m => forall_congr' fun h => by rw [g m h]

theorem panel_match {a c : ℕ → T} {n : ℕ} (g : ∀ m ≤ budget n, a m = c m)
    (l : Name J T) (x y : ℝ) : baseCheck s n a l x y ↔ baseCheck s n c l x y := by
  rcases l with ((_ | _) | (_ | _)) | ⟨t,_ | ⟨j,_|_⟩⟩
  all_goals first | exact Iff.rfl | exact query_match g _ _ _

#print axioms palette
#print axioms prefix_positive
end RealizationDegrees
end
