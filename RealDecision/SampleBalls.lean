import SupportTest
import RationalVectors

/-! # Enumerating rational inner balls with finitely verifiable witnesses -/
open RealInnerProductSpace QuantCover.Lattice RatTest CEBalls RealDec
open GridCode.Board.Check Set Metric
open scoped Classical
noncomputable section
namespace SampleAccess
variable {d : ℕ} {U : Set (Space d)} {x : ℕ → Space d} {A : ℕ → Prop}

/-- Both the positive observation and the evaluation of the name of the
point have finite witnesses. This lets a finite list use different running
times for different samples. -/
theorem token_test (c : OrbitRead.computablePoints x) (p : REPred A) :
    ∃ good : ℕ → Token → Prop, PrimrecRel good ∧
      (∀ k t, good k t → A t.1 ∧ dist (loc d t.2.1) (x t.1) ≤ rad k) ∧
      ∀ k j, A j → ∃ t, good k t ∧ t.1 = j := by
  obtain ⟨f,hf,a⟩ := c
  have g : ComputablePred (fun z : (ℕ × ℕ) × Loc => f z.1 = z.2) :=
    cpComp (Primrec.eq (α := Loc)).computablePred ((hf.comp Computable.fst).pair Computable.snd)
  obtain ⟨R,b,e⟩ := approx p
  obtain ⟨S,s,u⟩ := approx g.to_re
  let good := fun k : ℕ => fun t : Token =>
    R t.1 t.2.2.unpair.1 ∧ S ((t.1,k),t.2.1) t.2.2.unpair.2
  refine ⟨good,?_,?_,?_⟩
  · have t := Primrec.snd (α := ℕ) (β := Token)
    have j := Primrec.fst.comp t
    have l := Primrec.snd.comp t
    have i := Primrec.unpair.comp (Primrec.snd.comp l)
    exact (b.comp j (Primrec.fst.comp i)).and
      (s.comp ((j.pair Primrec.fst).pair (Primrec.fst.comp l)) (Primrec.snd.comp i))
  · intro k t h
    have eq : f (t.1,k) = t.2.1 := (u ((t.1,k),t.2.1)).mpr ⟨_,h.2⟩
    refine ⟨(e _).mpr ⟨_,h.1⟩,?_⟩
    rw [← eq]
    exact a _ _
  intro k j m
  obtain ⟨n,v⟩ := (e j).mp m
  obtain ⟨w,q⟩ := (u ((j,k),f (j,k))).mp rfl
  exact ⟨(j,f (j,k),Nat.pair n w),by simpa [good] using And.intro v q,rfl⟩

def admitBall (d : ℕ) (good : ℕ → Token → Prop) (b : B) : Prop :=
  ∃ w : ℕ × List Token, w.2 ≠ [] ∧ (∀ t ∈ w.2, good w.1 t) ∧ tests d (b,w)

theorem enumerate_balls (d : ℕ) {good : ℕ → Token → Prop} (p : PrimrecRel good) :
    REPred (admitBall d good) := by
  have b := Primrec.snd (α := B) (β := ℕ × List Token)
  have l := Primrec.snd.comp b
  have k := Primrec.fst.comp b
  have a := Primrec.fst (α := Trial) (β := Token)
  have r := Q.allList l (Q.discrete ground (p.comp (k.comp a) Primrec.snd))
  have test := (Primrec.eq.comp l (Primrec.const [])).not.and (r.closed.and (tests_pr d))
  let w := fun z : B => fun n : ℕ =>
    let b := parseN n (A := ℕ × List Token)
    b.2 ≠ [] ∧ (∀ t ∈ b.2, good b.1 t) ∧ tests d (z,b)
  have v : PrimrecRel w := test.comp (Primrec.fst.pair (parseN_pr.comp Primrec.snd))
  apply (enumerate v).of_eq
  intro z
  constructor
  · rintro ⟨n,h⟩
    exact ⟨parseN n,h⟩
  rintro ⟨b,h⟩
  exact ⟨packN b,by simpa [w,parse_pack] using h⟩

theorem to_balls (a : Samples U) (op : IsOpen U) (cv : Convex ℝ U) :
    ∃ P : B → Prop, REPred P ∧
      ∀ y, y ∈ U ↔ ∃ b, P b ∧ dist y (center d b) < radius b := by
  obtain ⟨x,c,A,p,safe,den⟩ := a
  obtain ⟨good,h,g,total⟩ := token_test c p
  refine ⟨_,enumerate_balls d h,?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨n,v,k,near,big⟩ := small_ball op hy
    obtain ⟨L,ne,active,support⟩ := supports (rad_pos k) big den
    obtain ⟨t,ht⟩ := exists_nat_one_div_lt (show 0 < rad k / 4 from by have := rad_pos k; positivity)
    change rad t < rad k / 4 at ht
    have ex (j : ℕ) : ∃ w : Token, j ∈ L → good t w ∧ w.1 = j := by
      by_cases e : j ∈ L
      · obtain ⟨w,q⟩ := total t j (active _ e)
        exact ⟨w,fun _ => q⟩
      exact ⟨default,fun u => (e u).elim⟩
    choose T hT using ex
    refine ⟨(n,v,k),⟨(t,L.map T),?_,?_,?_⟩,near⟩
    · exact fun m => ne (List.map_eq_nil_iff.mp m)
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact (hT _ hj).1
    intro u hu
    obtain ⟨j,hj,e⟩ := support u hu
    refine ⟨T j,List.mem_map_of_mem hj,?_⟩
    have a := (g _ _ (hT j hj).1).2
    rw [(hT _ hj).2,dist_comm] at a
    change rad k + rad t < ⟪u,loc d (T j).2.1 - point d n v⟫
    exact perturb hu _ a (by linarith)
  rintro ⟨b,⟨⟨k,L⟩,ne,yes,bound⟩,hy⟩
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ ne
  apply inside op cv ⟨_,safe _ (g _ _ (yes j hj)).1⟩ _ (show y ∈ ball (center d b) (radius b) from hy)
  intro u hu
  obtain ⟨t,vt,e⟩ := bound u hu
  obtain ⟨m,w⟩ := g _ _ (yes t vt)
  exact ⟨_,safe _ m,perturb hu _ w e⟩

#print axioms to_balls
end SampleAccess
end
