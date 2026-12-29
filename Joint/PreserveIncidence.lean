import ReduceIncidence

/-! # Realization equivalence in every dimension and for every oracle -/
open Set NeuralCode PositiveInfo
namespace Incidence.QuotientMap
variable {p q : Instance} {f : Fin p.1 → Fin q.1} (h : QuotientMap p q f)

include h in
theorem ordinary (d : ℕ) : Ordinary d p ↔ Ordinary d q :=
  ⟨fun ⟨_,v⟩ => by obtain ⟨U,_,w⟩ := h.factor v;exact ⟨U,w⟩,
    fun ⟨U,w⟩ => ⟨U ∘ f,h.realizes.mpr w⟩⟩

include h in
theorem model (A : ℕ → Prop) (d : ℕ) : ModelIn A d p ↔ ModelIn A d q := by
  constructor
  · rintro ⟨V,v,o⟩
    obtain ⟨U,rfl,w⟩ := h.factor v
    refine ⟨U,w,fun i => ?_⟩
    obtain ⟨j,rfl⟩ := h.1 i
    exact o j
  rintro ⟨U,v,o⟩
  exact ⟨U ∘ f,h.realizes.mpr v,fun j => o (f j)⟩

include h in
theorem oracle (Y : ℕ → ℕ) (d : ℕ) : WithOracle Y d p ↔ WithOracle Y d q := by
  rw [PositiveInfo.oracle_iff,PositiveInfo.oracle_iff,h.model]

include h in
theorem effective (d : ℕ) : NeuralCode.Effective d p ↔ NeuralCode.Effective d q := by
  rw [←zero_oracle,←zero_oracle,h.oracle]

end Incidence.QuotientMap
#print axioms Incidence.QuotientMap.ordinary
#print axioms Incidence.QuotientMap.oracle
#print axioms Incidence.QuotientMap.effective

/-! # Fragmented atoms and nonsemianalytic crossings survive identification -/
open Set NeuralCode CurveSplit
namespace Incidence
variable {m n d : ℕ} {f : Fin m → Fin n} {U : Fin n → Set (Point d)}

theorem actual {W : Set (Fin m)} {P : Set (Point d)}
    (a : Fragmented (atom (U ∘ f) W ∩ P)) :
    ∃ Z, W = f ⁻¹' Z := by
  obtain ⟨x,h,_⟩ := Set.Nonempty.of_image (Set.Infinite.nonempty a)
  exact ⟨record U x,Set.ext h⟩

theorem atom_eq (h : Function.Surjective f) (Z : Set (Fin n)) :
    atom (U ∘ f) (f ⁻¹' Z) = atom U Z :=
  Set.ext fun x => (h.forall (p := fun i => i ∈ Z ↔ x ∈ U i)).symm

theorem fragments (h : Function.Surjective f) (a : DisconnectedAtoms (U ∘ f)) :
    DisconnectedAtoms U := by
  obtain ⟨A,B,nm,mn,⟨P,k,r,t⟩,j⟩ := a
  obtain ⟨W,rfl⟩ := actual r
  obtain ⟨Z,rfl⟩ := actual t
  rw [atom_eq h] at r t
  rw [atom_eq h,atom_eq h] at j
  exact ⟨W,Z,fun e => nm (Set.preimage_mono e),fun e => mn (Set.preimage_mono e),
    ⟨P,k,r,t⟩,j⟩

theorem project_crossing (a : Crossings (U ∘ f)) : Crossings U := by
  obtain ⟨i,j,_,g,r,u,k⟩ := a
  refine ⟨f i,f j,?_,g,r,u,k⟩
  intro h
  obtain ⟨_,p,v⟩ := Filter.Frequently.exists u.1
  exact v (by change _ ∈ U (f j);rw [← h];exact p)

theorem QuotientMap.geometry {p q : Instance} {a : Fin p.1 → Fin q.1}
    (h : QuotientMap p q a) (g : Geometry p) : Geometry q := by
  refine ⟨fun k => (h.ordinary k).symm.trans (g.1 k),fun k V b => ?_⟩
  obtain ⟨u,t⟩ := g.2 k (V ∘ a) (h.realizes.mpr b)
  exact ⟨fragments h.1 u,project_crossing t⟩

end Incidence
#print axioms Incidence.fragments
#print axioms Incidence.QuotientMap.geometry

