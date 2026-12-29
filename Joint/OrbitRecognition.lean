import RecoverableCompiler

/-! # Bounded search for a relabeling certificate -/
open NeuralCode
namespace Incidence.Comparison

def images (k : ℕ) : ℕ → List Row :=
  Nat.rec [[]] (fun _ u => (List.range k).flatMap (fun j => u.map (j :: ·)))

theorem images_pr : Primrec₂ images := by
  let A := ℕ × (ℕ × List Row)
  have k : Primrec (fun z : (A × ℕ) × Row => z.1.2 :: z.2) :=
    Primrec.list_cons.comp (Primrec.snd.comp .fst) .snd
  have m : Primrec (fun z : A × ℕ => z.1.2.2.map (fun b => z.2 :: b)) :=
    Primrec.list_map (g := fun z : A × ℕ => fun b : Row => z.2 :: b)
      (Primrec.snd.comp (Primrec.snd.comp .fst)) k
  have n : Primrec (fun z : A => (List.range z.1).flatMap
      (fun j => z.2.2.map (j :: ·))) :=
    Primrec.list_flatMap (g := fun z : A => fun j : ℕ => z.2.2.map (j :: ·))
      (Primrec.list_range.comp .fst) m
  exact Primrec.nat_rec (g := fun k : ℕ => fun t : ℕ × List Row =>
    (List.range k).flatMap (fun j => t.2.map (j :: ·))) (.const [[]]) n

theorem enum {k n : ℕ} (f : Fin n → Fin k) :
    List.ofFn (fun i => (f i).val) ∈ images k n := by
  induction n with
  | zero => simp [images]
  | succ n ih =>
    rw [List.ofFn_succ]
    exact List.mem_flatMap.mpr ⟨(f 0).val,List.mem_range.mpr (f 0).isLt,
      List.mem_map.mpr ⟨_,ih (fun i => f i.succ),rfl⟩⟩

theorem bounded_test (p q : Instance) :
    (∃ a ∈ images q.1 p.1, test p q a) ↔ ∃ f, QuotientMap p q f := by
  constructor
  · rintro ⟨a,_,h⟩
    exact (exact_test _ _).mp ⟨a,h⟩
  rintro ⟨f,r,b⟩
  let a := List.ofFn fun i : Fin p.1 => (f i).val
  have e (i : Fin p.1) : (f i).val = a.getD i.val 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [a])]
    simp [a]
  refine ⟨a,enum f,?_,?_,?_,?_⟩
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

theorem quotient_pr : PrimrecPred (fun z : Instance × Instance =>
    ∃ f, QuotientMap z.1 z.2 f) :=
  (exists_pr (images_pr.comp (Primrec.fst.comp .snd) (Primrec.fst.comp .fst))
    test_pr).of_eq fun _ => bounded_test _ _

end Incidence.Comparison

namespace Incidence

theorem similar_pr : PrimrecRel Similar :=
  Comparison.quotient_pr.comp ((reduce_pr.comp .fst).pair (reduce_pr.comp .snd))

theorem Similar.width {p q : Instance} (h : Similar p q) :
    columns p = columns q := by
  obtain ⟨f,g⟩ := h
  have z := Nat.card_congr (Equiv.ofBijective f ⟨g.injective (unique_columns _),g.1⟩)
  rwa [Nat.card_fin,Nat.card_fin,minimal,minimal] at z

end Incidence
#print axioms Incidence.similar_pr
#print axioms Incidence.Similar.width

/-! # Recovery and recognition up to arbitrary relabeling after incidence reduction -/
open NeuralCode Incidence Set
namespace ExactCompiler

def inOrbit (p : Instance) := ∃ j, Similar p (distinct j)

theorem recover_similar {p : Instance} {j : ℕ} (h : Similar p (distinct j)) : recover p = j :=
  recover_ok h.width

theorem orbit_test (p : Instance) : inOrbit p ↔ Similar p (distinct (recover p)) := by
  constructor
  · rintro ⟨j,h⟩
    rw [recover_similar h]
    exact h
  exact fun h => ⟨_,h⟩

theorem inOrbit_pr : PrimrecPred inOrbit :=
  (similar_pr.comp Primrec.id (distinct_pr.comp recover_pr)).of_eq (fun p => (orbit_test p).symm)

theorem separate_all {i j : ℕ} : Similar (distinct i) (distinct j) ↔ i = j := by
  constructor
  · exact fun h => distinct_growth.injective h.width
  rintro rfl
  exact identical _

theorem orbit_unique (p : Instance) (h : inOrbit p) :
    ∃! j, Similar p (distinct j) :=
  ⟨_,(orbit_test p).mp h,fun _ t => (recover_similar t).symm⟩

end ExactCompiler
#print axioms ExactCompiler.recover_similar
#print axioms ExactCompiler.inOrbit_pr
#print axioms ExactCompiler.separate_all
#print axioms ExactCompiler.orbit_unique

/-! # Every presentation in the recognized class has the full specification -/
open Set NeuralCode CurveSplit
namespace Incidence

variable {p q : Instance} {f : Fin p.1 → Fin q.1}

theorem QuotientMap.pull_geometry (h : QuotientMap p q f) (g : Geometry q) : Geometry p := by
  refine ⟨fun d => (h.ordinary d).trans (g.1 d),fun d V b => ?_⟩
  obtain ⟨U,rfl,z⟩ := h.factor b
  obtain ⟨⟨A,B,m,n,⟨P,w,r,t⟩,j⟩,v⟩ := g.2 d U z
  constructor
  · refine ⟨f ⁻¹' A,f ⁻¹' B,mt h.1.preimage_subset_preimage_iff.mp m,
      mt h.1.preimage_subset_preimage_iff.mp n,?_⟩
    rw [atom_eq h.1,atom_eq h.1]
    exact ⟨⟨P,w,r,t⟩,j⟩
  obtain ⟨k,e⟩ := h.1.hasRightInverse
  apply project_crossing (f := k)
  have eq : (U ∘ f) ∘ k = U := funext fun i => congrArg U (e i)
  rwa [eq]

theorem QuotientMap.pull_correct {j : ℕ} (h : QuotientMap p q f)
    (v : ExactBoard.Correct j q) : ExactBoard.Correct j p :=
  ⟨fun a => h.pull_geometry (v.1 a),
    fun d => (h.ordinary d).trans (v.2.1 d),
    fun d => (h.effective d).trans (v.2.2.1 d),
    fun Y d => (h.oracle Y d).trans (v.2.2.2 Y d)⟩

theorem Similar.correct {j : ℕ} (h : Similar p q)
    (v : ExactBoard.Correct j q) : ExactBoard.Correct j p := by
  obtain ⟨_,k⟩ := h
  exact (quotient p).pull_correct (k.pull_correct (ExactCompiler.normalize_correct v))

end Incidence

namespace ExactCompiler
open Incidence

theorem orbit_correct {p : Instance} (h : inOrbit p) : ExactBoard.Correct (recover p) p :=
  ((orbit_test p).mp h).correct (retrievable.2.2.2.2 _).2

end ExactCompiler
#print axioms Incidence.QuotientMap.pull_geometry
#print axioms Incidence.Similar.correct
#print axioms ExactCompiler.orbit_correct

/-! # The recoverable variant still has quadratic counts in the integer input -/
open GridCode GridCode.Board GridCode.Pen GridCode.Board.Slice ExteriorGeometry FullImage
open NeuralCode Incidence Set Stencil
namespace ExactCompiler

attribute [local irreducible] Stencil.make Stencil.vectors certificate raster keys

theorem spread_estimate (l : List Six) (h : RationalSetup.Prepared size (tests l)) (j : ℕ) :
    let C := certificate l (calibrated l)
    let e := ramp (boxSize C) (keys l 0).count j
    let p := Incidence.reduce (spread l j)
    IdentityBlock p (e+1) ∧ Incidence.rows p ≤ (e+1) * Nat.card (SlotCount.Data (tests l)) ∧
      p.1 ≤ (keys l 0).count + (e+1) * 12 := by
  let v := calibrated l
  let C := certificate l v
  let e := ramp (boxSize C) (keys l 0).count j
  obtain ⟨b,p,_⟩ := ramp_ok (boxSize C) (keys l 0).count j
  have pad : ExactBoard.padding C ≤ PrefixMachine.radius e := le_trans (box_eq C).symm.le p
  have z := compatible l v
  have a : accept l width v.1 v.2 = true :=
    Stencil.built (s := size) (Stencil.termination (s := size) l rfl) rfl
  obtain ⟨d,_,u⟩ := (accept_ok (s := size) (q := width) rfl).mp a
  have print := faithful z b pad
  have w : IdentityBlock (spread l j) (e+1) :=
    SlotCount.block h.ready d.rich u print (ExactBoard.atlas z b pad)
  refine ⟨w.descend (quotient _),?_,?_⟩
  · exact ((quotient (spread l j)).row_count.symm.le).trans (SlotCount.count print)
  have t := Nat.card_le_card_of_surjective _ (Incidence.onto (spread l j))
  rw [Nat.card_fin,Nat.card_fin] at t
  exact t.trans ((label_count l v C e).le.trans (Nat.add_le_add (Nat.sub_le ..) le_rfl))

theorem distinct_size :
    ∃ A B C : ℕ, ∀ j, let n := (B+j)^2+j+1
      IdentityBlock (distinct j) n ∧
      n ≤ Incidence.rows (distinct j) ∧ Incidence.rows (distinct j) ≤ n*C ∧
      n ≤ columns (distinct j) ∧ columns (distinct j) ≤ A + n*12 := by
  let K := (keys vectors 0).count
  let S := boxSize (certificate vectors (calibrated vectors))
  refine ⟨K,stride S K,Nat.card (SlotCount.Data (tests vectors)),fun j => ?_⟩
  have t := spread_estimate vectors Stencil.ready j
  rw [← ramp_formula]
  exact ⟨t.1,t.1.bounds.1,t.2.1,t.1.bounds.2,(distinct_columns _).le.trans t.2.2⟩

end ExactCompiler
#print axioms ExactCompiler.distinct_size

