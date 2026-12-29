import RigidRead

/-! # One common scale from seven pairs of sign labels -/
open GridCode GridCode.Pen Filter RigidRead Set
open scoped Classical
noncomputable section
namespace Seven
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {S : TestSet} {d : Instrument E} {h : Coord}

def Pins (S : TestSet) (h : Coord) := test h ∈ S ∧ Addition S (up h) (up h)
def Link (S : TestSet) (h : Coord) :=
  Pins S h ∧ Pins S (h+W) ∧ Addition S (up h) (up W)

def Layout (S : TestSet) := Pins S W ∧ Link S X ∧ Link S Y ∧ Link S Z

theorem layout : ∀ᶠ S in atTop, Layout S := by
  have p (g : Coord) : ∀ᶠ S in atTop, Pins S g :=
    (listed (test g)).and (calibrate g g)
  have l (g : Coord) : ∀ᶠ S in atTop, Link S g :=
    (p g).and ((p (g+W)).and (calibrate g W))
  exact (p W).and ((l X).and ((l Y).and (l Z)))

theorem normalize (pr : d.Profiles S) (n : h ≠ 0) (c : Pins S h)
    {g : Dual E} (m : Weak d (test h) g) (x : E) (ne : g x ≠ 0) :
    d.read h = ((g x)⁻¹ * d.read h x) • g := by
  have v : g ((g x)⁻¹ • x) = 1 := by simp [ne]
  simpa only [map_smul,smul_eq_mul] using pin pr n c.2 m v

theorem zeros (pr : d.Profiles S) (n : h ≠ 0) (c : Pins S h) {g : Dual E}
    (m : Weak d (test h) g) {x : E} (z : d.read h x = 0) (ne : d.read h ≠ 0) :
    g x = 0 := by
  by_contra k
  have e := normalize pr n c m x k
  rw [z,mul_zero,zero_smul] at e
  exact ne e

def fits (d : Instrument E) (h : Coord) (g w : Dual E) :=
  Weak d (test h) g ∧ Weak d (test (h+W)) (g+w)

theorem linked (pr : d.Profiles S) (l : Link S h)
    {p v : E} (pos : 0 < d.read W p) (wv : d.read W v = 1)
    (z : d.read h v = 0) (nz : d.read h ≠ 0)
    {g w : Dual E} (m : fits d h g w) (e : d.read W = d.read W p • w) :
    d.read h = d.read W p • g := by
  have add : d.read (h+W) = d.read h + d.read W := l.2.2 E d pr
  have a : d.read (h+W) v = 1 := by rw [add,LinearMap.add_apply,z,wv,zero_add]
  have nh : h ≠ 0 := fun e => nz (by simp [e])
  have nhw : h+W ≠ 0 := by
    intro e
    rw [e,Device.read_zero,LinearMap.zero_apply] at a
    norm_num at a
  have b := zeros pr nh l.1 m.1 z nz
  have wv' : w v = (d.read W p)⁻¹ := by
    have q := DFunLike.congr_fun e v
    rw [wv,LinearMap.smul_apply,smul_eq_mul] at q
    exact (eq_inv_of_mul_eq_one_right q.symm)
  have t : (g+w) v = (d.read W p)⁻¹ := by rw [LinearMap.add_apply,b,zero_add,wv']
  have j := normalize pr nhw l.2.1 m.2 v (t.symm ▸ inv_ne_zero pos.ne')
  rw [t,inv_inv,a,mul_one,add,smul_add] at j
  exact add_right_cancel (j.trans (congrArg (d.read W p • g + ·) e.symm))

abbrev Quad (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Dual E × Dual E × Dual E × Dual E

def constraints (d : Instrument E) (p : E) (q : Quad E) :=
  q.2.2.2 p = 1 ∧ Weak d (test W) q.2.2.2 ∧
  fits d X q.1 q.2.2.2 ∧ fits d Y q.2.1 q.2.2.2 ∧ fits d Z q.2.2.1 q.2.2.2

theorem seven (pr : d.Profiles S) (c : Layout S) {m n : ℕ} (l : Lifts d S m n)
    {p : E} (hp : p ∈ d.U (test W) true) :
    ∃! q, constraints d p q := by
  have w : d.read W l.frame.vw = 1 := l.frame.w_vw
  have nw : W ≠ 0 := by
    intro e
    rw [e,Device.read_zero,LinearMap.zero_apply] at w
    norm_num at w
  have pos : 0 < d.read W p := d.sign_read nw hp
  have a (h : Coord) (nh : h ≠ 0) :
      Weak d (test h) ((d.read W p)⁻¹ • d.read h) := by
    intro b x hx
    have t := d.sign_read nh hx
    cases b
    · exact (mul_neg_of_pos_of_neg (inv_pos.mpr pos) t).le
    exact (mul_pos (inv_pos.mpr pos) t).le
  have valid (h : Coord) (lk : Link S h) (z : d.read h l.frame.vw = 0)
      (nz : d.read h ≠ 0) :
      fits d h ((d.read W p)⁻¹ • d.read h) ((d.read W p)⁻¹ • d.read W) := by
    have add : d.read (h+W) = d.read h + d.read W := lk.2.2 E d pr
    refine ⟨a h (fun e => nz (by simp [e])),?_⟩
    rw [← smul_add,← add]
    apply a
    intro e
    have j := DFunLike.congr_fun add l.frame.vw
    rw [e,Device.read_zero,LinearMap.zero_apply,LinearMap.add_apply,z,w] at j
    norm_num at j
  have non (h : Coord) (v : E) (hv : d.read h v = 1) : d.read h ≠ 0 := by
    intro e
    rw [e,LinearMap.zero_apply] at hv
    norm_num at hv
  have nx := non X l.frame.vx l.frame.x_vx
  have ny := non Y l.frame.vy l.frame.y_vy
  have nz := non Z l.frame.a l.frame.za
  let t := (d.read W p)⁻¹
  refine ⟨(t • d.read X,t • d.read Y,t • d.read Z,t • d.read W),
    ⟨inv_mul_cancel₀ pos.ne',a W nw,valid X c.2.1 l.frame.x_vw nx,
      valid Y c.2.2.1 l.frame.y_vw ny,valid Z c.2.2.2 l.frame.z_vw nz⟩,?_⟩
  rintro ⟨x,y,z,u⟩ ⟨one,mu,mx,my,mz⟩
  have eq : d.read W = d.read W p • u := pin pr nw c.1.2 mu one
  have ex := linked pr c.2.1 pos w l.frame.x_vw nx mx eq
  have ey := linked pr c.2.2.1 pos w l.frame.y_vw ny my eq
  have ez := linked pr c.2.2.2 pos w l.frame.z_vw nz mz eq
  have iden (b v : Dual E) (e : b = d.read W p • v) : v = t • b := by
    rw [e,inv_smul_smul₀ pos.ne']
  exact Prod.ext (iden _ _ ex) (Prod.ext (iden _ _ ey) (Prod.ext (iden _ _ ez) (iden _ _ eq)))

#print axioms layout
#print axioms seven
end Seven
end

