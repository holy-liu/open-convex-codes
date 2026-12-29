import SliceField
import OpenLabels

/-! # The reverse direction needs only finitely many normalized coefficients -/
open GridCode GridCode.Board GridCode.Pen DenseOrbit EffectiveBoard TransferCE
open RationalSetup FieldProgram Seven Set
open scoped Classical
noncomputable section
namespace SliceField

variable {m e : ℕ} {K : Subfield ℝ}

def coeff (K : Subfield ℝ) (f : Dual (Vect m)) :=
  f (0,1) ∈ K ∧ ∀ i : Fin m, f (EuclideanSpace.single i 1,0) ∈ K

def table (K : Subfield ℝ) (q : Quad (Vect m)) :=
  coeff K q.1 ∧ coeff K q.2.1 ∧ coeff K q.2.2.1 ∧ coeff K q.2.2.2

theorem coeff.known {f : Dual (Vect m)} (h : coeff K f) :
    Known K (vectors K m) f := by
  rintro ⟨x,y⟩ ⟨a,b⟩
  let g : RSpace m →ₗ[ℝ] ℝ := f.comp (LinearMap.inl ℝ _ _)
  let B := EuclideanSpace.basisFun (Fin m) ℝ
  have l : g x ∈ K := by
    rw [← B.sum_repr x,map_sum]
    apply K.sum_mem
    intro i _
    rw [map_smul,smul_eq_mul]
    apply K.mul_mem
    · exact a i
    rw [show B i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply _ _ i]
    exact h.2 i
  rw [show (x,y) = (x,(0:ℝ)) + y • ((0,1) : Vect m) by ext <;> simp,
    map_add,map_smul,smul_eq_mul]
  exact K.add_mem l (K.mul_mem b h.1)

theorem coeff.common {f g : Dual (Vect m)} (h : coeff K f) {z : ℝ}
    (nz : z ≠ 0) (e : g = z • f) : Known K (scaled K m z⁻¹) g := by
  rintro _ ⟨x,hx,rfl⟩
  rw [e,LinearMap.smul_apply,map_smul,smul_inv_smul₀ nz]
  exact h.known x hx

variable {S : TestSet} {d : Instrument (Vect m)}

theorem rationalPoint (pr : d.Profiles S) (lay : Layout S) :
    ∃ p ∈ vectors ⊥ m, p ∈ d.U (test W) true := by
  have l := lay.1.1
  let x : Large := (((0,0,1,0),0),0)
  obtain ⟨y,_,v,matchV,h,_,_⟩ := pr.forth _ l _ l _ l x
  have t : y ∈ d.U (test W) true := (matchV _ l _).mpr (by rw [h]; exact zero_lt_one)
  exact (stable ⊥ m).dense.exists_mem_open (d.opens _ _) ⟨y,t⟩

theorem coefficients {n k : ℕ} (pr : d.Profiles S) (lay : Layout S)
    (l : Lifts d S n k) {p : Vect m} (hp : p ∈ d.U (test W) true)
    {q : Quad (Vect m)} (v : constraints d p q) (c : table K q) :
    ∃ t : ℝ, 0 < t ∧ Axes K (scaled K m t) d := by
  have w : d.read W l.frame.vw = 1 := l.frame.w_vw
  have nw : W ≠ 0 := by
    intro e
    rw [e,Device.read_zero,LinearMap.zero_apply] at w
    norm_num at w
  have pos : 0 < d.read W p := d.sign_read nw hp
  have non (h : Coord) (v : Vect m) (hv : d.read h v = 1) : d.read h ≠ 0 := by
    intro e
    rw [e,LinearMap.zero_apply] at hv
    norm_num at hv
  have nx := non X l.frame.vx l.frame.x_vx
  have ny := non Y l.frame.vy l.frame.y_vy
  have nz := non Z l.frame.a l.frame.za
  rcases v with ⟨one,mu,mx,my,mz⟩
  have eq := RigidRead.pin pr nw lay.1.2 mu one
  have ex := linked pr lay.2.1 pos w l.frame.x_vw nx mx eq
  have ey := linked pr lay.2.2.1 pos w l.frame.y_vw ny my eq
  have ez := linked pr lay.2.2.2 pos w l.frame.z_vw nz mz eq
  exact ⟨_,inv_pos.mpr pos,c.1.common pos.ne' ex,c.2.1.common pos.ne' ey,
    c.2.2.2.common pos.ne' eq,c.2.2.1.common pos.ne' ez⟩

/-- Given a rational normalization point, the unique solution of the seven
sign constraints has its 4*(m+1) entries in K. -/
def Extract (K : Subfield ℝ) (u : Kit) :=
  ∀ (s : Size u.k) (S : TestSet), Prepared s S → ∀ m e,
  ∀ b : Drawing (TransferCE.spec u s S) e (RSpace m), baseCE b →
  ∀ p ∈ vectors ⊥ m, p ∈ b.plain.dev.U (test W) true →
    (∃! q, constraints b.plain.dev p q) →
    ∀ q, constraints b.plain.dev p q → table K q

theorem recovery (u : Kit) (compute : Computes K) (get : Extract K u) :
    Recovery u := by
  intro s S prep m e b h
  have pr := b.plain.profiles
  obtain ⟨l⟩ := prep.ready.lifts _ _ pr b.plain.bright
  obtain ⟨p,rp,hp⟩ := rationalPoint pr prep.layout
  have uniq := Seven.seven pr prep.layout l hp
  obtain ⟨q,hq⟩ := uniq.exists
  have c := get s S prep m e b h p rp hp uniq q hq
  obtain ⟨t,pos,axes⟩ := coefficients pr prep.layout l hp hq c
  exact ⟨_,atlas pos axes compute⟩

theorem classification (oracle : ComputablePred FieldProgram.unbounded)
    (u : Kit) [Fintype u.T] (compute : Computes K) (get : Extract K u) :
    (ManyTwo target ∧ ∀ d ≥ 3, ManyTwo (fixed d)) ∧
    ((∀ d ≥ 3, Many (CEBalls.effective d)) ∧ Many (fun z => ∃ d, CEBalls.effective d z)) :=
  ⟨ordinaryClassification oracle,effectiveWithRecovery u oracle (recovery u compute get)⟩

#print axioms coefficients
#print axioms recovery
#print axioms classification
end SliceField
end

