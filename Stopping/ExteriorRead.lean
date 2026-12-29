import ExteriorCertificate

/-! # Exterior words detect unbounded colours

A finite observation on a word detects a positive colour test together
with a missing base colour. This rules out the all-colours region. The
unique responsible integer is one of the actual sampled addresses.
-/
open GridCode GridCode.Model GridCode.Board GridCode.Board.Slice GridCode.Pen
open FullImage LocalSamples
open scoped Classical
noncomputable section
namespace ExteriorRead
variable {J T : Type} {k : J → ℕ} {r : Rules J T} {S : TestSet}

def Visits (f : Tri → Large) :=
  ∀ n m : ℕ, n < m → ∃ x, x ∉ box f n ∧
    let p := (f x).1.1
    0 < W p ∧ X p / W p = (m : ℝ) ∧ Y p / W p = (m : ℝ)^2

def sees (P : T → Prop) (w : Outer J T S) :=
  ∃ t z, P t ∧ w.1 (some (.inr (color t,.base))) ∧ ¬ w.1 (some (.inr (color z,.base)))

theorem center (d : Width) (m : ℕ) (h : 0 < m) : Thin d m ((m:ℝ)^2) := by
  induction m, h using Nat.le_induction with
  | base => simpa using thin_seed d
  | succ m _ ih =>
    rw [Nat.cast_succ,show ((m:ℝ)+1)^2 = (m:ℝ)^2 + 2*m + 1 by ring]
    exact thin_step d ih

theorem hue_iff (d : Width) (a : ℕ → T) (m : ℕ) (h : 0 < m) (t : T) :
    Hue d a t m ((m:ℝ)^2) ↔ a m = t := by
  have v := center d m h
  have l : (m:ℝ)^2 - 1/100 + d.e ≤ tangent m m := by
    unfold tangent
    nlinarith [d.small]
  constructor
  · intro b
    exact of_not_not fun ne => l.not_gt (b.2 _ h ne)
  rintro rfl
  refine ⟨v,fun n hn g => ?_⟩
  by_contra! z
  exact g (congrArg a ((determined v hn z).symm.trans (determined v h l)))

variable (s : Size k) (S : TestSet) (i : J) (f : Tri → Large) (a : Run k r) (P : T → Prop)

theorem detect [Finite J] [Finite T] {x : Tri} (h : sees P (small s S i f a 0 x)) :
    ∃ m ∈ reads (T := T) k S (f x), 1 ≤ m ∧ P (a.val m) := by
  obtain ⟨t,z,pt,b,c⟩ := h
  let p := (f x).1.1
  let v := X p / W p
  let y := Y p / W p - 1/100 + s.d.e
  change 0 < W p ∧ Color a.val t v y at b
  change ¬(0 < W p ∧ Color a.val z v y) at c
  have d := (colour_floor _ _ _ _).mp b.2
  have e : ¬(1 ≤ nearest v → a.val (nearest v) ≠ z → tangent (nearest v) v < y) :=
    fun q => c ⟨b.1,(colour_floor _ _ _ _).mpr ⟨d.1,q⟩⟩
  push Not at e
  have eq : a.val (nearest v) = t := by
    by_contra ne
    exact e.2.2.not_gt (d.2 e.1 ne)
  refine ⟨nearest v,?_,e.1,eq.symm ▸ pt⟩
  let _ := Fintype.ofFinite (B J T S)
  exact Finset.mem_image_of_mem (lookup (T := T) k S (f x))
    (Finset.mem_univ (some (.inr (color t,.base))))

theorem witness (v : Visits f) (n m : ℕ) (l : n < m) (h : P (a.val m))
    (o : ∃ z, ¬P z) :
    ∃ x, x ∉ box f n ∧ sees P (small s S i f a 0 x) := by
  obtain ⟨x,b,w,g,d⟩ := v n m l
  obtain ⟨z,hz⟩ := o
  let p := (f x).1.1
  have one (t : T) : (small s S i f a 0 x).1 (some (.inr (color t,.base))) ↔ a.val m = t := by
    change 0 < W p ∧ Hue s.d a.val t (X p / W p) (Y p / W p) ↔ _
    rw [and_iff_right w,g,d,hue_iff _ _ _ (by omega)]
  exact ⟨x,b,_,z,h,(one _).mpr rfl,fun c => hz ((one _).mp c ▸ h)⟩

#print axioms detect
#print axioms witness
end ExteriorRead
end
