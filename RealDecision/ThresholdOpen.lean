import Thresholds

/-! # Reading open sets from a sequence of weak threshold answers -/
open QuantCover QuantCover.Lattice RatTest Filter Topology Set
open CEBalls RealDec
open scoped Classical
noncomputable section
namespace Threshold
variable {l d R M K n : ℕ} {C : Set (Set (Fin l))} {F : Fin l → Space d → ℝ}

open PositiveInfo

def live (R : ℕ) (F : Fin l → Space d → ℝ) (i : Fin l) :=
  Metric.ball (0 : Space d) ((R:ℝ)+1) ∩ {x | 0 < F i x}

def covered (d R : ℕ) (b : CEBalls.B) :=
  ‖NeuralCode.center d b‖ + rad b.2.2 < (R:ℝ)+1

theorem positive_cover (A : ℕ → Prop) (d R : ℕ) : Pos A (covered d R) := by
  have a := center_names A d
  have r := Named.radial (A := A) (Primrec.snd.comp (Primrec.snd (α := ℕ)
    (β := Vertex × ℕ)))
  have c := ((Named.nat (A := A) (Primrec.const R)).add Named.one).sub r
  have z : Coordinates A (fun _ : CEBalls.B => (0:Space d)) := fun _ => Named.zero
  apply ((a.dist_square z).lt (c.mul c)).congr
  intro b
  have v : rad b.2.2 ≤ 1 := by
    unfold rad
    exact div_le_self (by norm_num) (by simp)
  have w : 0 ≤ (R:ℝ)+1-rad b.2.2 := by linarith [Nat.cast_nonneg (α := ℝ) R]
  rw [dist_zero_right,←sq,sq_lt_sq₀ (norm_nonneg _) w,lt_sub_iff_add_lt]
  rfl

variable {f : ℕ → Bool}

theorem closed_answers (h : ∀ j, Says F j (f j)) (i : Fin l) (b : CEBalls.B) :
    (f (packN (i.val,b)) = true → rad b.2.2 ≤ F i (NeuralCode.center d b)) ∧
    (rad b.2.2 < F i (NeuralCode.center d b) → f (packN (i.val,b)) = true) := by
  have u := h (packN (i.val,b))
  simp only [Says,request,parse_pack] at u
  have z := u i rfl
  cases w : f (packN (i.val,b))
  · simp [discrepancy,w] at z
    exact ⟨by simp,fun g => (z.not_gt g).elim⟩
  simp [discrepancy,w] at z
  exact ⟨fun _ => z,fun _ => rfl⟩

theorem read_open {A : ℕ → Prop} (h : Data F C R M K)
    (s : ∀ j, Says F j (f j)) (p : Pos A (fun z : ℕ × Bool => f z.1 = z.2)) (i : Fin l) :
    OpenIn A (live R F i) := by
  have v := (Primrec.const (α := CEBalls.B) i.val).pair Primrec.id
  have mark := p.pre ((Primrec.encode.comp v).pair (Primrec.const true))
  have lip (x y) : |F i x - F i y| ≤ dist x y := by
    simpa [Real.dist_eq] using (h.lipschitz i).dist_le_mul x y
  refine ⟨_,mark.and (positive_cover A d R),fun x => ⟨?_,?_⟩⟩
  · rintro ⟨a,t⟩
    have w := mem_ball_zero_iff.mp a
    change 0 < F i x at t
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt
      (half_pos (lt_min (sub_pos.mpr w) t))
    change rad k < min ((R:ℝ)+1-‖x‖) (F i x) / 2 at hk
    obtain ⟨n,y,m⟩ := SampleAccess.rational_near x (rad_pos k)
    let b : CEBalls.B := (n,y,k)
    let z := NeuralCode.center d b
    change dist z x < rad k at m
    refine ⟨b,⟨(closed_answers s i b).2 ?_,?_⟩,?_⟩
    · change rad k < F i z
      linarith [(abs_le.mp (lip z x)).1,min_le_right ((R:ℝ)+1-‖x‖) (F i x)]
    · change ‖z‖ + rad k < (R:ℝ)+1
      linarith [norm_sub_norm_le z x,dist_eq_norm z x,min_le_left ((R:ℝ)+1-‖x‖) (F i x)]
    exact (dist_comm _ _).trans_lt m
  rintro ⟨b,⟨m,w⟩,v⟩
  let y := NeuralCode.center d b
  have g := (closed_answers s i b).1 m
  change ‖y‖ + rad b.2.2 < (R:ℝ)+1 at w
  change dist x y < rad b.2.2 at v
  change rad b.2.2 ≤ F i y at g
  exact ⟨mem_ball_zero_iff.mpr (by linarith [norm_sub_norm_le x y,dist_eq_norm x y]),
    show 0 < F i x by linarith [(abs_le.mp (lip x y)).1]⟩

/-- The explicit realization in the proof of QuantCover.realization,
with the actual family of sets retained for the naming argument. -/
theorem live_realizes {L : Words} (h : Data F (code l L) R M K) :
    NeuralCode.Realizes (l,L) (live R F) := by
  let U := live R F
  have empty : ∅ ∈ code l L := ⟨[],List.mem_cons_self ..,by ext; simp [word]⟩
  refine ⟨fun i => Metric.isOpen_ball.inter (isOpen_lt continuous_const (h.lipschitz i).continuous),
    fun i => (convex_ball _ _).inter ?_,?_⟩
  · intro p hp q hq a b ha hb e
    exact lt_of_lt_of_le (lt_min hp hq) (h.shape _ _ _ _ _ ha hb e)
  intro w
  constructor
  · intro hw
    obtain ⟨x,n,p,z⟩ := h.present w hw
    refine ⟨x,?_⟩
    intro i
    constructor
    swap
    · intro a
      exact Classical.byContradiction fun b => (not_lt_of_ge (z i b)) a.2
    intro m
    have hm := h.positive.1
    exact ⟨mem_ball_zero_iff.mpr (by linarith),lt_of_lt_of_le (by positivity) (p _ m)⟩
  rintro ⟨x,t⟩
  have hW : w = {i | x ∈ U i} := Set.ext t
  subst w
  by_contra bad
  have ne : {i | x ∈ U i}.Nonempty := nonempty_iff_ne_empty.mpr (fun q => bad (q.symm ▸ empty))
  obtain ⟨j,hj⟩ := ne
  have hx := hj.1
  have t : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, x ∈ U i → r < F i x := by
    apply eventually_all.mpr
    intro i
    by_cases g : x ∈ U i
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < F i x from g.2))] with v a _
      exact a
    exact Eventually.of_forall fun _ e => (g e).elim
  obtain ⟨r,hr,b⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and t).exists
  obtain ⟨i,hi,a⟩ := h.absent _ bad x (mem_ball_zero_iff.mp hx).le r hr b
  exact hi ⟨hx,pos_of_mul_pos_right (hr.trans_le a) (by positivity)⟩

#print axioms live_realizes
#print axioms read_open
end Threshold
end
