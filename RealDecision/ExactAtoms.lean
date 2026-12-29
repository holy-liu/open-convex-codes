import Fragmentation

/-! # Two exact atoms, with their labels and the section made explicit -/
open Filter GridCode GridCode.Board.Drawing QuantCover.Lattice Set
open scoped Classical
noncomputable section
namespace CurveSplit
variable {d n : ℕ} {F : Frame (H d)} {G : Set (H d)}
    {U : Fin n → Set (Space d)} {W Z : Set (Fin n)}

/-- An exact word fixes both present and absent labels. -/
def atom (U : Fin n → Set (Space d)) (W : Set (Fin n)) : Set (Space d) :=
  {u | ∀ j, j ∈ W ↔ u ∈ U j}

theorem atom_read {s : Seed F G} (i : Fin n)
    {m : ℕ} (p : s.X m ∈ hom (atom U W)) :
    i ∈ W ↔ s.X m ∈ hom (U i) :=
  (p.2 i).trans ⟨fun h => ⟨p.1,h⟩,fun h => h.2⟩

theorem visits.copies {s : Seed F G} (v : visits s (atom U W)) {i i' : Fin n}
    (a : Copies F (U i) (U i')) : i ∈ W ↔ i' ∈ W := by
  obtain ⟨m,p⟩ := Frequently.exists v
  exact (atom_read i p).trans ((a.same _ (s.zX _)).trans (atom_read i' p).symm)

theorem sub_label {i j : Fin n} (a : i ∈ W) (b : j ∉ W) :
    atom U W ⊆ U i \ U j :=
  fun _ m => ⟨(m i).mp a,fun t => b ((m j).mpr t)⟩

theorem recurrent_word (s : Seed F G) (U : Fin n → Set (Space d)) (I J : Set (Fin n))
    (h : ∃ᶠ m : ℕ in atTop, 0 < (s.X m).2 ∧
      (∃ i ∈ I, down (s.X m) ∈ U i) ∧ (¬ ∃ j ∈ J, down (s.X m) ∈ U j)) :
    ∃ W : Set (Fin n), visits s (atom U W) ∧
      (∃ i ∈ I, i ∈ W) ∧ ∀ j ∈ J, j ∉ W := by
  have r : ∃ᶠ m : ℕ in atTop, ∃ W : Set (Fin n), s.X m ∈ hom (atom U W) ∧
      (∃ i ∈ I, i ∈ W) ∧ ∀ j ∈ J, j ∉ W := by
    apply h.mono
    rintro m ⟨a,i,p⟩
    exact ⟨{j | down (s.X m) ∈ U j},⟨a,fun _ => Iff.rfl⟩,i,fun j b c => p ⟨j,b,c⟩⟩
  obtain ⟨W,v⟩ := frequently_exists.mp r
  obtain ⟨_,_,g⟩ := v.exists
  exact ⟨W,v.mono fun _ a => a.1,g⟩

def ManyPieces (U : Fin n → Set (Space d)) : Prop :=
  ∃ (F : Frame (H d)) (G : Set (H d)) (s : Seed F G), 0 < F.vy.2 ∧
    ∃ W Z : Set (Fin n), (¬ W ⊆ Z) ∧ (¬ Z ⊆ W) ∧
      visits s (atom U W) ∧ visits s (atom U Z) ∧
      Fragmented (atom U W ∩ plane s) ∧ Fragmented (atom U Z ∩ plane s) ∧
      (d = 3 → Fragmented (atom U W) ∧ Fragmented (atom U Z))

theorem certify (s : Seed F G) (hy : 0 < F.vy.2)
    (v : visits s (atom U W)) (w : visits s (atom U Z))
    {i i' j j' : Fin n} (a : Copies F (U i) (U i')) (b : Copies F (U j) (U j'))
    (iW : i ∈ W) (iZ : i ∉ Z) (jZ : j ∈ Z) (jW : j ∉ W) :
    ManyPieces U := by
  have vx : visits s (U i \ U j) :=
    Frequently.mono v fun _ t => ⟨t.1,sub_label iW jW t.2⟩
  have wx : visits s (U j \ U i) :=
    Frequently.mono w fun _ t => ⟨t.1,sub_label jZ iZ t.2⟩
  obtain ⟨r,rr⟩ := fragmented_atom s hy a b (sub_label iW jW)
    (sub_label ((v.copies a).mp iW) (mt (v.copies b).mpr jW)) v wx
  obtain ⟨t,tt⟩ := fragmented_atom s hy b a (sub_label jZ iZ)
    (sub_label ((w.copies b).mp jZ) (mt (w.copies a).mpr iZ)) w vx
  exact ⟨_,_,s,hy,W,Z,fun l => iZ (l iW),fun l => jW (l jZ),v,w,r,t,fun e => ⟨rr e,tt e⟩⟩

#print axioms certify
end CurveSplit
end
