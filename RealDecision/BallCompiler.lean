import ArithmeticBridge

/-! # Enumerating projected open regions by certified balls -/
open GridCode GridCode.Board GridCode.Board.Slice TransferCE Filter Topology Set Metric
open scoped Classical
noncomputable section
namespace FieldProgram
open RatTest

/-- Each approximation is sound. Every positive point has an entire
neighbourhood in all sufficiently late approximations. -/
def Patch (U : Tri → Prop) :=
  ∃ f : ℕ → Tri → Prop, Test (fun n p => f n p.2) ∧
    (∀ n x, f n x → U x) ∧
    ∀ x, U x → ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, f n y

variable {d : ℕ}
def project3 (h : 3 ≤ d) : RSpace d →ₗ[ℝ] Tri :=
  let v (i : Fin d) := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  (v ⟨0,by omega⟩).prod ((v ⟨1,by omega⟩).prod (v ⟨2,by omega⟩))

theorem onto (h : 3 ≤ d) : Function.Surjective (project3 h) := by
  rintro ⟨x,y,z⟩
  exact ⟨WithLp.toLp 2 fun i : Fin d => if i.val = 0 then x else if i.val = 1 then y else z,rfl⟩

theorem contract (h : 3 ≤ d) (x y : RSpace d) :
    dist (project3 h x) (project3 h y) ≤ dist x y := by
  rw [Prod.dist_eq,Prod.dist_eq]
  exact max_le (PiLp.dist_apply_le x y ⟨0,by omega⟩)
    (max_le (PiLp.dist_apply_le x y ⟨1,by omega⟩) (PiLp.dist_apply_le x y ⟨2,by omega⟩))

abbrev Tag := ℕ × CEBalls.B

def center (b : CEBalls.B) : Tri :=
  (axisQ b.1 b.2.1 0,axisQ b.1 b.2.1 1,axisQ b.1 b.2.1 2)

theorem xyz (i : ℕ) : Term (fun z : Tag => fun _ => axisQ z.2.1 z.2.2.1 i) := by
  have b := Primrec.snd (α := ℕ) (β := CEBalls.B)
  have v := Primrec.fst.comp (Primrec.snd.comp b)
  have g := Primrec.option_getD.comp (Primrec.list_getElem?.comp v (Primrec.const i))
    (Primrec.const (0,0))
  have m := Term.one.div ((Term.nat (Primrec.fst.comp b).to_comp).add Term.one)
  simpa only [RatTest.axisQ,RatTest.scaleQ,List.getD_eq_getElem?_getD] using
    (((Term.nat (Primrec.fst.comp g).to_comp).mul m).sub
      ((Term.nat (Primrec.snd.comp g).to_comp).mul m))

theorem cube : Test (fun z : Tag => fun p => dist p.2 (center z.2) < CEBalls.rad z.2.2.2) := by
  have r := Term.one.div ((Term.nat (α := Tag)
    (Computable.snd.comp (Computable.snd.comp Computable.snd))).add Term.one)
  have t (i : ℕ) : Test (fun z : Tag => fun p =>
      dist (coord p (i+1)) (axisQ z.2.1 z.2.2.1 i) < CEBalls.rad z.2.2.2) := by
    have a := (Term.var (i+1)).sub (xyz i)
    apply (((Term.zero.sub r).lt a).and (a.lt r)).congr
    intro z p
    rw [Real.dist_eq,abs_lt,zero_sub]
    rfl
  apply ((t 0).and ((t 1).and (t 2))).congr
  intro z p
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
  rfl

theorem spatial {α : Type} [Primcodable α] {P : α → Tri → Prop}
    (h : ComputablePred unbounded) (u : Test (fun a p => P a p.2)) :
    ComputablePred (fun a => ∀ x, P a x) := by
  obtain ⟨c,hc,t⟩ := u.not.reduce
  apply (cpPre h hc).not.of_eq
  intro a
  rw [← t a]
  constructor
  · intro g x
    by_contra k
    exact g fun M => ⟨(M,x),le_rfl,k⟩
  rintro g f
  obtain ⟨p,_,e⟩ := f 0
  exact e (g _)

theorem machine {P : Tag → Prop} (h : ComputablePred P) :
    ∃ c : Nat.Partrec.Code, ∀ z : Tag, (c.eval (Encodable.encode z)).Dom ↔ P z := by
  let f := fun n : ℕ => P (CEBalls.unpack n)
  have hf : ComputablePred f := cpPre h CEBalls.unpack_pr.to_comp
  have r := hf.to_re
  unfold REPred at r
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (r.map (g := fun _ _ => (0 : ℕ)) (by apply Computable₂.mk; exact Computable.const _)))
  refine ⟨c,fun z => ?_⟩
  rw [hc]
  simp [Part.map,Part.assert,f,CEBalls.full]

theorem covered {U : Tri → Prop} {f : ℕ → Tri → Prop}
    (sound : ∀ n x, f n x → U x)
    (localU : ∀ x, U x → ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, f n y)
    (h : 3 ≤ d) (x : RSpace d) :
    U (project3 h x) ↔ ∃ b : CEBalls.B,
      (∀ y, dist y (center b) < CEBalls.rad b.2.2 → f b.2.2 y) ∧
      dist x (point d b.1 b.2.1) < CEBalls.rad b.2.2 := by
  constructor
  · intro u
    obtain ⟨N,v⟩ := localU _ u
    obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp v
    have t : Tendsto CEBalls.rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn,m⟩ := ((eventually_ge_atTop N).and
      (t.eventually_lt_const (half_pos hr))).exists
    have pos : 0 < CEBalls.rad n := by unfold CEBalls.rad; positivity
    obtain ⟨l,hl⟩ := ((CEBalls.shrinking d).eventually_lt_const pos).exists
    obtain ⟨s,hs⟩ := exists_nat_gt ‖x‖
    obtain ⟨v,_,_,a⟩ := CEBalls.sample hs.le l
    refine ⟨(l,v,n),?_,by rw [dist_comm]; exact a.trans_lt hl⟩
    intro y hy
    change dist y (project3 h (point d l v)) < CEBalls.rad n at hy
    apply k (show y ∈ ball (project3 h x) r from ?_) n hn
    rw [Metric.mem_ball]
    have b := (contract h (point d l v) x).trans_lt (a.trans_lt hl)
    linarith [dist_triangle y (project3 h (point d l v)) (project3 h x)]
  rintro ⟨b,k,v⟩
  exact sound _ _ (k _ ((contract h x _).trans_lt v))

theorem certify (oracle : ComputablePred unbounded) {w : ℕ}
    (U : Fin w → Tri → Prop) (patch : ∀ i, Patch (U i)) (h : 3 ≤ d) :
    ∃ c : Nat.Partrec.Code, ∀ x : RSpace d, ∀ i,
      U i (project3 h x) ↔ x ∈ CEBalls.region c d i.val := by
  unfold Patch at patch
  choose f t good loc using patch
  let ok := fun z : Tag => ∀ y : Tri, dist y (center z.2) < CEBalls.rad z.2.2.2 →
    ∀ i : Fin w, z.1 = i.val → f i z.2.2.2 y
  have cp : ComputablePred ok := by
    unfold ok
    apply spatial oracle
    apply cube.imp
    apply Test.all
    intro i
    have tag : ComputablePred (fun z : Tag => z.1 = i.val) :=
      (Primrec.eq.comp Primrec.fst (Primrec.const _)).computablePred
    exact (Test.bool tag).imp ((t i).pre (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  obtain ⟨c,hc⟩ := machine cp
  refine ⟨c,fun x i => ?_⟩
  rw [covered (good i) (loc i) h]
  constructor
  · rintro ⟨b,v,a⟩
    refine ⟨b,(hc _).mpr ?_,a⟩
    intro y hy j e
    have eq : i = j := Fin.ext e
    subst j
    exact v y hy
  rintro ⟨b,v,a⟩
  exact ⟨b,fun y hy => (hc _).mp v y hy i rfl,a⟩

#print axioms certify
end FieldProgram
end

