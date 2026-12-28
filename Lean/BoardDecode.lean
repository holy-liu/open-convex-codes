import BoardSpec
import Mathlib.Analysis.LocallyConvex.Separation

namespace GridCode.Board
open Pen Model Set
open scoped Classical
variable {J T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Instrument E} {k : J → ℕ} {s : Size k} {r : Rules J T} {S : TestSet}
    {U : Panel (Name J T) E}

theorem sep {A : Bool → Set E} (reg : ∀ b, IsOpen (A b) ∧ Convex ℝ (A b))
    (dis : Disjoint (A false) (A true)) :
    ∃ f : Dual (E × ℝ), ∀ (b : Bool) (x : E × ℝ), x ∈ hom (A b) → Sign b (f x) := by
  obtain ⟨f,t,neg,pos⟩ := geometric_hahn_banach_open_open (reg false).2 (reg false).1
    (reg true).2 (reg true).1 dis
  let g : Dual (E × ℝ) := f.toLinearMap.comp (LinearMap.fst ℝ E ℝ) -
    t • (LinearMap.snd ℝ E ℝ)
  refine ⟨g,?_⟩
  rintro b ⟨u,w⟩ ⟨(wp : 0 < w),a⟩
  change w⁻¹ • u ∈ A b at a
  change Sign b (f u - t * w)
  cases b
  · have y := neg _ a
    rw [map_smul,smul_eq_mul,inv_mul_lt_iff₀ wp] at y
    exact sub_neg.mpr (by rwa [mul_comm])
  · have y := pos _ a
    rw [map_smul,smul_eq_mul,lt_inv_mul_iff₀ wp] at y
    exact sub_pos.mpr (by rwa [mul_comm])

namespace Drawing
variable {i : J} {e : ℕ} (u : Drawing (spec s S r i) e E)

def signSet (h : Dual Large) (b : Bool) : Set E :=
  if v : h ∈ S then {x | u.b x (.inl (⟨h,v⟩,b))} else ∅

theorem signReg (h : Dual Large) (b : Bool) : IsOpen (u.signSet h b) ∧ Convex ℝ (u.signSet h b) := by
  rw [signSet]
  split
  · exact u.reg _
  · exact ⟨isOpen_empty,convex_empty⟩

theorem apart (h : Dual Large) : Disjoint (u.signSet h false) (u.signSet h true) := by
  apply disjoint_left.mpr
  intro x n p
  obtain ⟨v,a,hb,_⟩ := (u.legal x).1
  by_cases hs : h ∈ S
  · simp only [signSet,dif_pos hs,mem_ofPred_eq,hb,mainWord,Sign] at n p
    exact lt_asymm n p
  · simp [signSet,hs] at n

noncomputable def dev : Instrument (E × ℝ) where
  D := hom (univ : Set E)
  dom := (cone_hom isOpen_univ convex_univ).op
  cd := open_convex (cone_hom isOpen_univ convex_univ)
  U := fun h b => hom (u.signSet h b)
  f := fun h => (sep (u.signReg h) (u.apart h)).choose
  opens := fun h b => (cone_hom (u.signReg h b).1 (u.signReg h b).2).op
  sides := fun h b => open_convex (cone_hom (u.signReg h b).1 (u.signReg h b).2)
  sign := fun {h b x} m => (sep (u.signReg h) (u.apart h)).choose_spec b x m

def pane : Panel (Name J T) (E × ℝ) :=
  fun b l => hom {x | u.b x (.inr (b,l))}

def flagPane (j : Fin (e+1)) : Panel (Option Bool) (E × ℝ) :=
  fun b l => hom {x | u.g x j (b,l)}

noncomputable def down (x : E × ℝ) : E := x.2⁻¹ • x.1

theorem matchWord {x : E × ℝ} (hx : x ∈ u.dev.D) {p : Large} {a : Run k r}
    (hb : u.b (down x) = mainWord s S a p) : u.dev.Matches S x p := by
  intro h hs b
  change (0 < x.2 ∧ down x ∈ u.signSet h b) ↔ _
  simp only [signSet,dif_pos hs,mem_ofPred_eq,hb,mainWord,and_iff_right hx.1]

theorem reads {x : E × ℝ} (hx : x ∈ u.dev.D) {p : Large} {a : Run k r}
    (hb : u.b (down x) = mainWord s S a p) : Reads s u.pane x p a := by
  intro t l
  change (0 < x.2 ∧ u.b (down x) (.inr (t,l))) ↔ _
  rw [and_iff_right hx.1,hb]
  rfl

theorem flags {x : E × ℝ} (hx : x ∈ u.dev.D) {p : Large} {j : ℕ} {l : Fin (e+1)}
    (g : u.g (down x) l = slotWord s i j p) (t : Option Bool) (z : Shift) :
    x ∈ u.flagPane l t z ↔ shade (slotField s i j t) z p.1.1 := by
  change (0 < x.2 ∧ u.g (down x) l (t,z)) ↔ _
  rw [and_iff_right hx.1,g]
  rfl

theorem allPoints (p : Large) :
    ∃ x ∈ u.dev.D, u.dev.Matches S x p ∧
      (x ∈ u.pane carrier .base ↔ shade (Thin s.d) .base p.1.1) := by
  obtain ⟨_,⟨x,rfl⟩,h,c⟩ := u.all p
  refine ⟨(x,1), (mk_hom x).mpr (mem_univ _),?_,(mk_hom x).trans c⟩
  intro v hv b
  apply (mk_hom x).trans
  rw [signSet,dif_pos hv]
  exact h ⟨v,hv⟩ b

theorem profiles : u.dev.Profiles S where
  back x hx := by
    obtain ⟨p,a,b,_⟩ := (u.legal (down x)).1
    exact ⟨p,u.matchWord hx b⟩
  forth p := (u.allPoints p).imp fun _ h => ⟨h.1,h.2.1⟩

theorem present : Models s S u.dev (mainField s (r := r)) u.pane where
  pr := u.profiles
  cone t l := cone_hom (u.reg (.inr (t,l))).1 (u.reg (.inr (t,l))).2
  inside _ _ _ h := ⟨h.1,mem_univ _⟩
  covers := s.points
  matchAt x hx := by
    obtain ⟨p,a,b,_⟩ := (u.legal (down x)).1
    exact ⟨p,u.matchWord hx b,a,u.reads hx b⟩

theorem marked (l : Fin (e+1)) : Models s S u.dev (slotField s i) (u.flagPane l) where
  pr := u.profiles
  cone t z := cone_hom (u.reg' l (t,z)).1 (u.reg' l (t,z)).2
  inside _ _ _ h := ⟨h.1,mem_univ _⟩
  covers := slot_points s i
  matchAt x hx := by
    obtain ⟨p,a,j,b,g⟩ := (u.legal (down x)).slot l
    exact ⟨p,u.matchWord hx b,j,u.flags hx g⟩

end Drawing
#print axioms Drawing.present
#print axioms Drawing.marked
end GridCode.Board
