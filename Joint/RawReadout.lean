import GuardedRigidity
import IdleAtlas

/-! # Reading a branch from the unfiltered list of words -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open EffectiveBoard TransferCE ExactRequest RationalSetup
open NeuralCode RealizationDegrees PositiveInfo Set RelayBoard PathCodes UniformCodes
open FieldProgram LocalReadout LastTest ExteriorGeometry
open LocalGuard OrbitRead
open scoped Classical
noncomputable section
namespace RelayReduction
variable {U : Indexed.Family} {q K : ℕ} (u : PairBoard.Device (Indexed.tests U))
variable {s : Size (axes u q)} {S : TestSet} {D : Dirs} {R : ℝ}
  {h : Separate q u.k} {b : Bounds (axes u q) K}

variable (p : Pipeline u h b s S D R)


variable {A : ℕ → Prop} {e d : ℕ}

theorem read_guarded {b : Drawing (template (paint u) s S (mainSlot u)) e (RSpace d)}
    (z : ∀ x, Guards (rules u.indexed) (b.b x,b.g x)) (pr : Prepared s S) (h : SheetReadout.Presented A b) : Solved U e A := by
  obtain ⟨w,_,v⟩ := SheetReadout.orbit (kit u) pr h
  have a := LocalGuard.output z w
  let run := RelayBoard.project (readRun z w) (glyph u)
  have g : u.indexed.goal (run.val (u.k 0 ^ e)) :=
    project_goal (readRun z w) (glyph u) a
  have z : Palette A (fun j => (readRun z w).val (Kit.index e j 0)) := by
    intro t
    apply ((h (some (.inr (color t,.base)))).trace (v e 0)).congr
    intro j
    exact (identifies b w _ (kit u e j 0) t).symm
  have b0 : Palette A (u.readRow (u.forget run) e) :=
    z.map (fun t => u.left (RelayBoard.decode (glyph u) t))
  exact Indexed.read_line (u.extract _ g.1) (u.selected run g) b0

variable [Fintype (paint u)]


def raw (e : ℕ) : NeuralCode.Instance :=
  (width (B (Option u.J) (paint u) S) Slot e,serial (image u p e))

abbrev freeChart (s : Size (axes u q)) (S : TestSet) (D : Dirs) (R : ℝ) :=
  Chart (freeRules (Option u.J) (paint u)) s S (mainSlot u) (fun _ => False) D R

theorem from_raw (pr : Prepared s S) (g : freeChart u s S D R)
    (pos : 0 < e) (pad : floorSize u p ≤ Indexed.radius e) :
    CurveSplit.Rigid (raw u p e) ∧ ∀ A d, ModelIn A d (raw u p e) → Solved U e A := by
  have v := (atlas u p pos pad).check g
  refine ⟨LocalGuard.rigid (marks u q) pr v,?_⟩
  rintro A d ⟨V,reg,o⟩
  have l := CurveSplit.as_lists (p := raw u p e) (U := V) reg
  obtain ⟨b,z,hb⟩ := track (P := Guards (rules u.indexed)) v.guard v.legal
    (fun x i => x ∈ V i) l.1 l.2
  apply read_guarded u (b := b) z pr
  intro j
  have eq : {x | b.b x j} = V ((ord (B (Option u.J) (paint u) S) Slot e) (.inl j)) :=
    Set.ext fun x => Iff.of_eq (hb x j)
  rw [eq]
  exact o _

end RelayReduction
end
#print axioms RelayReduction.from_raw

/-! # The raw serializer works uniformly, even on empty instances -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open EffectiveBoard TransferCE ExactRequest RationalSetup
open NeuralCode RealizationDegrees PositiveInfo Set RelayBoard PathCodes UniformCodes
open FieldProgram LocalReadout LastTest ExteriorGeometry
open LocalGuard
open scoped Classical
noncomputable section
namespace RelayReduction
variable {U : Indexed.Family} {q K : ℕ} (u : PairBoard.Device (Indexed.tests U))
variable {s : Size (axes u q)} {S : TestSet} {D : Dirs} {R : ℝ}
  {h : Separate q u.k} {b : Bounds (axes u q) K}

variable (p : Pipeline u h b s S D R)


variable [Fintype (paint u)]
theorem raw_comp (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) :
    Computable (raw u p) := by
  refine Computable.pair (Check.width_pr _ _).to_comp ?_
  apply ExactRequest.comp (j := id) Computable.id
  have a : Computable (fun z : Job => z.1) := Computable.fst
  obtain ⟨c,k,t⟩ := (((inside hd hr (Indexed.radius_pr.to_comp.comp a)).and
    (interior_test u pr hd hr)).or (external_test u p)).reduce
  apply FieldProgram.pull unbounded_computable
  refine ⟨c,k,fun z => ?_⟩
  rw [← t]
  constructor
  · rintro (⟨x,hx,v⟩|v) M
    · exact ⟨(M,x),le_rfl,Or.inl ⟨hx,v⟩⟩
    exact ⟨(M,0),le_rfl,Or.inr v⟩
  intro v
  obtain ⟨y,_,w|w⟩ := v 0
  · exact Or.inl ⟨_,w.1,w.2⟩
  exact Or.inr w


theorem build_raw {A : ℕ → Prop} {d e : ℕ} (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (geom : freeChart u s S D R)
    (pos : 0 < e) (pad : floorSize u p ≤ Indexed.radius e) (big : 3 ≤ d)
    (sol : Solved U e A) : ModelIn A d (raw u p e) := by
  obtain ⟨x,o,z,v⟩ := sol
  obtain ⟨c,r,l,f⟩ := Indexed.active z o v
  let C : LitRow U e := ⟨c,r,f⟩
  let a := zeroRun u pos C
  have g : u.indexed.goal (a.val (u.k 0 ^ e)) := goal u _ pos (row_on C)
  have va : Palette A a.val := visible_patch u (rest U) l e
  let L := RelayBoard.main q a
  obtain ⟨V,extn,y,m⟩ := p.saturate h pad L (budget (Indexed.radius e))
  let run := V.run h
  have knownPart (n) (hn : n ≤ budget (Indexed.radius e)) : run.val n = known u q e n :=
    (y.same h hn).trans (known_agrees u h pos C hn)
  have real : range (whole s S (mainSlot u) (clip D R) e run 0) = image u p e :=
    combine u s S _ _ pos run knownPart m

  let a' := loose (axes u q) run.val
  obtain ⟨Y,k,t⟩ := geom e a' 0 trivial (fun _ _ j => j)
  have j0 : range (fun x => (Y.b x,Y.g x)) = image u p e := by
    rw [k,t]
    exact real
  have v : ModelIn A d (emit (template (paint u) s S (mainSlot u)) e (image u p e)) := by
    apply serialize Y j0 big
    intro i
    rw [k,t]
    exact relative_chart pr hd hr a' (extn.visible (main_visible h va)) (mainSlot u) e 0 i
  rw [emit,if_pos (ExactRequest.positive Y j0).1] at v
  exact v

theorem raw_spectrum {e : ℕ} (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (geom : freeChart u s S D R)
    (pos : 0 < e) (pad : floorSize u p ≤ Indexed.radius e) :
    CurveSplit.Rigid (raw u p e) ∧
      ∀ A d, ModelIn A d (raw u p e) ↔ 3 ≤ d ∧ Solved U e A := by
  obtain ⟨l,v⟩ := from_raw u p pr geom pos pad
  refine ⟨l,?_⟩
  intro A d
  constructor
  · intro a
    have j := a.ordinary
    rw [ordinary_eq] at j
    exact ⟨l.lower j,v A d a⟩
  rintro ⟨g,t⟩
  exact build_raw u p pr hd hr geom pos pad g t

end RelayReduction
end


#print axioms RelayReduction.raw_comp
#print axioms RelayReduction.raw_spectrum
