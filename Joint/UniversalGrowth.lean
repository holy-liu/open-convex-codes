import UniformSwitch
import UniformEscape

/-! # From an index for a graph to an index for collisions -/
open NeuralCode RealDec PathSplice Incidence
namespace NameFamily

abbrev Output := ℕ × Instance
def graph (e : ℕ) (x : Output) := accepts e x

def shared (e : ℕ) := collision (graph e) (fun z => Similar z.1 z.2)

theorem pre_re {X Y : Type} [Primcodable X] [Primcodable Y]
    {A : Y → Prop} {f : X → Y} (h : REPred A) (p : Primrec f) :
    REPred (fun x => A (f x)) :=
  (show Partrec _ from h).comp p.to_comp

def allGraphs (z : Output) := graph z.1.unpair.1 (z.1.unpair.2,z.2)

theorem allGraphs_re : REPred allGraphs := by
  have a : Primrec (fun z : Output => z.1.unpair) := Primrec.unpair.comp .fst
  have p : Primrec (fun z : Output => (z.1.unpair.1,(z.1.unpair.2,z.2))) :=
    (Primrec.fst.comp a).pair ((Primrec.snd.comp a).pair Primrec.snd)
  have h := pre_re (accepts_re (X := Output)) p
  exact h.of_eq fun _ => Iff.rfl

theorem regroup : Primrec (fun z : ℕ × (ℕ × ℕ) =>
    (Nat.pair z.1 z.2.1,Nat.pair z.1 z.2.2)) := by
  have f : Primrec₂ Nat.pair := Primrec.encode
  have a : Primrec (fun z : ℕ × (ℕ × ℕ) => z.1) := Primrec.fst
  exact (f.comp a (Primrec.fst.comp .snd)).pair (f.comp a (Primrec.snd.comp .snd))

theorem shared_re : REPred (fun z : ℕ × (ℕ × ℕ) => shared z.1 z.2) := by
  have r := pre_re (collision_re allGraphs_re similar_re) regroup
  exact r.of_eq fun _ => by simp only [shared,collision,allGraphs,Nat.unpair_pair]

theorem shared_index : ∃ d : ℕ → ℕ, Primrec d ∧ ∀ e z, accepts (d e) z ↔ shared e z := by
  obtain ⟨w,v⟩ := index_of_re shared_re
  refine ⟨selfIndex (parseN w),self_pr.comp (.const _) .id,fun e z => ?_⟩
  rw [accepts,selfIndex,parse_pack,Nat.Partrec.Code.eval_curry]
  exact v (e,z)

theorem safe {e u v : ℕ} (t : Certified (graph e) (Effective 3))
    (l : Solvable v ↔ ¬Solvable u) {p q : ℕ} (a : Like p u) (b : Like q v) :
    ¬shared e (p,q) := by
  rintro ⟨⟨A,B⟩,h,k,w⟩
  have x := ((t p a.1).2 A h).trans (a.2 _)
  have y := ((t q b.1).2 B k).trans (b.2 _)
  exact (iff_not_self (a := Solvable u))
    (x.symm.trans ((similar_effective A B w).trans (y.trans l)))

end NameFamily
#print axioms NameFamily.shared_index
#print axioms NameFamily.safe

/-! # A primitive recursive array for all valid output relations at once -/
open NeuralCode PathSplice Incidence Filter Set
namespace NameFamily

theorem growth {G : ℕ × Instance → Prop} {z : ℕ → ℕ}
    (t : Certified G (Effective 3)) {i : ℕ} (a : PathSplice.Live i)
    (r : ∀ n, allowedAt (z n) = allowedAt i) (b : Apart G z) :
    Function.Injective z ∧ Grows G z := by
  have m (n : ℕ) : ∃ p, G (z n,p) :=
    (t _ (by unfold PathSplice.Live;rw [r];exact a)).1
  refine ⟨?_,m,b,count_exceptions b,every_interval b,?_⟩
  · intro x y h
    by_contra e
    obtain ⟨p,v⟩ := m x
    exact b x y e p p v (h ▸ v) (identical p)
  intro k
  obtain ⟨l,v⟩ := (count_exceptions b k).1.bddAbove
  refine eventually_atTop.mpr ⟨l+1,fun n u p w => ?_⟩
  by_contra! h
  exact (Nat.not_succ_le_self l) (u.trans (v (show n ∈ exceptions G z k from ⟨p,w,by omega⟩)))

theorem joint_escape :
    ∃ Z : Family, Uniform Z ∧ ∀ e i, Certified (graph e) (Effective 3) →
      PathSplice.Live i → Function.Injective (Z e i) ∧
        (∀ n, allowedAt (Z e i n) = allowedAt i) ∧ Grows (graph e) (Z e i) := by
  obtain ⟨u,s,_⟩ := opposite 0
  obtain ⟨v,t,l⟩ := opposite u
  obtain ⟨z,p,h⟩ := universal s t
  obtain ⟨d,r,k⟩ := shared_index
  refine ⟨fun e => z (d e),?_,fun e i vld a => ?_⟩
  · exact p.comp (((r.comp (Primrec.fst.comp .fst)).pair (Primrec.snd.comp .fst)).pair .snd)
  have x : Excludes (d e) u v := fun _ _ b c y => safe vld l b c ((k e _).mp y)
  obtain ⟨w,b⟩ := h (d e) i x a
  have q : Apart (graph e) (z (d e) i) := by
    intro n m ne A B f g y
    rcases lt_or_gt_of_ne ne with j|j
    · exact b m n j ((k e _).mpr ⟨(B,A),g,f,y.symm⟩)
    exact b n m j ((k e _).mpr ⟨(A,B),f,g,y⟩)
  obtain ⟨y,u⟩ := growth vld a w q
  exact ⟨y,w,u⟩

theorem array {G : ℕ × Instance → Prop} (g : REPred G)
    (t : Certified G (Effective 3)) :
    ∃ z : ℕ → ℕ → ℕ, Primrec₂ z ∧ ∀ i, PathSplice.Live i →
      Function.Injective (z i) ∧ (∀ n, allowedAt (z i n) = allowedAt i) ∧ Grows G (z i) := by
  obtain ⟨Z,p,h⟩ := joint_escape
  obtain ⟨e,l⟩ := index_of_re g
  have w : graph e = G := funext fun x => propext (l x)
  refine ⟨Z e,?_,fun i a => ?_⟩
  · exact p.comp (((Primrec.const e).pair .fst).pair .snd)
  simpa only [w] using h e i (w.symm ▸ t) a

end NameFamily
#print axioms NameFamily.joint_escape
#print axioms NameFamily.array

