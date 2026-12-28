import PenSource

/-! # Finite sign profiles force positively oriented dependence. -/
namespace GridCode.Pen
open Set Filter Topology
open scoped Classical

abbrev Dual (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] := A →ₗ[ℝ] ℝ

structure Device (A E : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  D : Set E
  dom : IsOpen D
  cd : Convex ℝ D
  U : Dual A → Bool → Set E
  f : Dual A → Dual E
  opens : ∀ j b, IsOpen (U j b)
  sides : ∀ j b, Convex ℝ (U j b)
  sign : ∀ {j b x}, x ∈ U j b → Sign b (f j x)

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem listed (h : Dual A) : ∀ᶠ S : Finset (Dual A) in atTop, h ∈ S := by
  filter_upwards [eventually_ge_atTop ({h} : Finset (Dual A))] with _ hs using
    hs (Finset.mem_singleton_self h)

theorem listedFamily {J : Type} [Finite J] (h : J → Dual A) :
    ∀ᶠ S : Finset (Dual A) in atTop, ∀ j, h j ∈ S :=
  eventually_all.mpr fun i => listed (h i)

namespace Device

variable (d : Device A E)

def Matches (S : Finset (Dual A)) (x : E) (v : A) : Prop :=
  ∀ h ∈ S, ∀ b, x ∈ d.U h b ↔ Sign b (h v)

structure Profiles (S : Finset (Dual A)) : Prop where
  back : ∀ x ∈ d.D, ∃ v, d.Matches S x v
  forth : ∀ v, ∃ x ∈ d.D, d.Matches S x v

theorem miss {x : E} {h : Dual A} (hx : d.f h x = 0) (b : Bool) : x ∉ d.U h b := by
  intro m
  have e := d.sign m
  cases b <;> simp [Sign,hx] at e

theorem Matches.zero {S : Finset (Dual A)} {x : E} {v : A} (m : d.Matches S x v)
    {h : Dual A} (hs : h ∈ S) (hx : d.f h x = 0) : h v = 0 :=
  only_dark _ (fun p => d.miss hx true ((m h hs true).mpr p))
    (fun p => d.miss hx false ((m h hs false).mpr p))

theorem pencil {h k : Dual A} {S : Finset (Dual A)} (pr : d.Profiles S)
    (listed : ∀ i, row h k i ∈ S) :
    Signs d.D (d.U ∘ row h k) (d.f ∘ row h k) := by
  refine ⟨d.cd,fun _ _ => d.opens _ _,fun _ _ => d.sides _ _,fun p => d.sign p,?_⟩
  intro x hx i pt nt
  obtain ⟨v,m⟩ := pr.back x hx
  have mi (i : I) := m _ (listed i)
  have z := only_dark _ (fun p => pt ((mi i true).mpr p)) (fun p => nt ((mi i false).mpr p))
  rcases radial z with dark|⟨b,ray⟩
  · left
    intro j b t
    have e := (mi j b).mp t
    cases b <;> simp [Sign,dark] at e
  exact Or.inr ⟨b,fun j ne => (mi j _).mpr (ray j ne)⟩

theorem corners {h k : Dual A} {S : Finset (Dual A)} (pr : d.Profiles S)
    (listed : ∀ i, row h k i ∈ S) (hk : Pair h k) :
    ∃ q, Witness d.D (d.U ∘ row h k) q := by
  have g (r : V) : ∃ p ∈ d.D, ∀ i, p ∈ d.U (row h k i) (corner r i) := by
    obtain ⟨v,hx,ky⟩ := hk (cx r) (cy r)
    obtain ⟨x,hx',m⟩ := pr.forth v
    exact ⟨x,hx',fun i => (m _ (listed i) _).mpr (samples hx ky i)⟩
  choose q a b using g
  exact ⟨q,fun r => ⟨a r,b r⟩⟩

variable [FiniteDimensional ℝ E]

theorem combine {h k : Dual A} {S : Finset (Dual A)} (pr : d.Profiles S)
    (listed : ∀ i, row h k i ∈ S) (hk : Pair h k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ d.f (h+k) = a • d.f h + b • d.f k := by
  obtain ⟨q,w⟩ := d.corners pr listed hk
  simpa only [Function.comp_apply,row0,row1,row2] using (d.pencil pr listed).relation d.dom w

end Device
#print axioms Device.combine
end GridCode.Pen
