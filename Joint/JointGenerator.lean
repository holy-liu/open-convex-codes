import RelayInterior

/-! # From a certificate for the exterior to a single exact code -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice FullImage
open EffectiveBoard TransferCE ExactRequest RationalSetup
open NeuralCode RealizationDegrees PositiveInfo Set RelayBoard PathCodes UniformCodes
open FieldProgram LocalReadout LastTest ExteriorGeometry
open scoped Classical
noncomputable section
namespace RelayReduction
variable {U : Indexed.Family} {q K : ℕ} (u : PairBoard.Device (Indexed.tests U))
variable {s : Size (axes u q)} {S : TestSet} {D : Dirs} {R : ℝ}
  {h : Separate q u.k} {b : Bounds (axes u q) K}

abbrev Pipeline (h : Separate q u.k) (b : Bounds (axes u q) K) (s : Size (axes u q))
    (S : TestSet) (D : Dirs) (R : ℝ) :=
  Programs (ExteriorGeometry.system h b s S (mainSlot u) (clip D R) u.indexed)

variable (p : Pipeline u h b s S D R)

def external (e : ℕ) : Set (Outer (Option u.J) (paint u) S) :=
  (ExteriorGeometry.system h b s S (mainSlot u) (clip D R) u.indexed).table p.cutoff
    (Indexed.radius e)

def image (e : ℕ) : Set (Joint (Option u.J) (paint u) S e) :=
  combined u s S (clip D R) (external u p e) e

variable [Fintype (paint u)]

def generate (e : ℕ) := emit (spec u s S) e (image u p e)

theorem external_test :
    Test (fun z : Job => fun _ =>
      parse (B (Option u.J) (paint u) S) Slot z.1 z.2 ∈
        FullImage.lift S z.1 '' external u p z.1) := by
  have v : Test (fun z : Job => fun _ =>
      ∃ w : Outer (Option u.J) (paint u) S, w ∈ external u p z.1 ∧
      FullImage.lift S z.1 w = parse (B (Option u.J) (paint u) S) Slot z.1 z.2) := by
    apply Test.ex
    intro w
    have c := cpPre (p.table_decidable w)
      ((Computable.const p.cutoff).pair (Indexed.radius_pr.to_comp.comp
        (Computable.fst (α := ℕ) (β := List ℕ))))
    exact (Test.bool c).and (compareWord Computable.fst Primrec.snd
      (b := fun _ _ => w.1) (g := fun _ _ _ => w.2)
      (fun _ => Test.const _) (fun _ => Test.const _))
  exact v

theorem generate_comp (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts) :
    Computable (generate u p) := by
  apply ExactRequest.machine (j := id) Computable.id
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

def floorSize := cap K (farBound q (20*K) p.cutoff)

theorem build {A : ℕ → Prop} {d e : ℕ} (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (geom : Chart (rules u.indexed) s S (mainSlot u) (fun _ => False) D R)
    (pos : 0 < e) (pad : floorSize u p ≤ Indexed.radius e) (big : 3 ≤ d)
    (sol : Solved U e A) : ModelIn A d (generate u p e) := by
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
  have top : (rules u.indexed).goal (run.val (axes u q (mainSlot u) ^ e)) := by
    change (rules u.indexed).goal ((V.run h).val (axes u q (mainSlot u) ^ e))
    rw [extn.same (Reach.pow (mainSlot u) e)]
    exact main_goal h a (i := 0) (e := e) g
  obtain ⟨Y,k,t⟩ := geom e run 0 top (fun _ _ j => j)
  have j0 : (fun x => (Y.b x,Y.g x)) = whole s S (mainSlot u) (clip D R) e run 0 := by
    rw [k,t]; rfl
  unfold generate
  apply serialize Y (by rw [j0,real]) big
  intro i
  rw [k,t]
  exact relative_chart pr hd hr run (extn.visible (main_visible h va)) (mainSlot u) e 0 i

theorem spectrum {e : ℕ} (pr : Prepared s S) (hd : D ∈ pts) (hr : R ∈ pts)
    (geom : Chart (rules u.indexed) s S (mainSlot u) (fun _ => False) D R)
    (pos : 0 < e) (pad : floorSize u p ≤ Indexed.radius e) :
    CurveSplit.Rigid (generate u p e) ∧
      ∀ A d, ModelIn A d (generate u p e) ↔ 3 ≤ d ∧ Solved U e A := by
  have l := rigid u pr (image u p e)
  refine ⟨l,?_⟩
  intro A d
  constructor
  · intro a
    have j := a.ordinary
    rw [ordinary_eq] at j
    exact ⟨l.lower j,read_model u pr _ a⟩
  rintro ⟨g,t⟩
  exact build u p pr hd hr geom pos pad g t

end RelayReduction
end

#print axioms RelayReduction.generate_comp
#print axioms RelayReduction.spectrum

