import Mathlib.Computability.PartrecCode

/-! # A syntactic sufficient test for the full binary class

The first and second flags overapproximate the possibility of termination
and of returning zero. A false flag certifies impossibility. A true flag
carries no conclusion. In particular no unbounded search is executed.
-/
namespace PathCheck
open Nat.Partrec
abbrev Mask := Bool × Bool

def pairBits (a b : Mask) : Mask := (a.1 && b.1,a.2 && b.2)
def compBits (a b : Mask) : Mask := (a.1 && b.1,a.2 && b.1)
def precBits (a b : Mask) : Mask := (a.1,a.2 || b.2)
def seekBits (a : Mask) : Mask := (a.2,a.2)

def flags (c : Nat.Partrec.Code) : Mask :=
  c.recOn (true,true) (true,false) (true,true) (true,true)
    (fun _ _ => pairBits) (fun _ _ => compBits) (fun _ _ => precBits)
    (fun _ => seekBits)

theorem paired {a b : Nat.Partrec.Code} {n t : ℕ} (h : t ∈ (a.pair b).eval n) :
    ∃ u ∈ a.eval n, ∃ v ∈ b.eval n, Nat.pair u v = t := by
  rw [Nat.Partrec.Code.eval] at h
  change t ∈ ((a.eval n).map Nat.pair).bind (fun f => (b.eval n).map f) at h
  simp only [Part.mem_bind_iff,Part.mem_map_iff] at h
  obtain ⟨_,⟨u,j,rfl⟩,v,k,vv⟩ := h
  exact ⟨u,j,v,k,vv⟩

theorem found {a : Nat.Partrec.Code} {n t : ℕ} (h : t ∈ (a.rfind').eval n) :
    ∃ u, 0 ∈ a.eval u := by
  rw [Nat.Partrec.Code.eval,Nat.unpaired,Part.mem_map_iff] at h
  obtain ⟨j,w,_⟩ := h
  have z := Nat.rfind_spec w
  simp only [Part.map_eq_map,Part.mem_map_iff,decide_eq_true_eq] at z
  obtain ⟨_,b,rfl⟩ := z
  exact ⟨_,b⟩

theorem sound (c : Nat.Partrec.Code) {n t : ℕ} (h : t ∈ c.eval n) :
    (flags c).1 = true ∧ (t = 0 → (flags c).2 = true) := by
  induction c generalizing n t with
  | zero | left | right => exact ⟨rfl,fun _ => rfl⟩
  | succ =>
    change t ∈ Part.some n.succ at h
    exact ⟨rfl,fun b => (Nat.succ_ne_zero n ((Part.mem_some_iff.mp h).symm.trans b)).elim⟩
  | pair a b x y =>
    obtain ⟨u,g,v,k,rfl⟩ := paired h
    refine ⟨Bool.and_eq_true_iff.mpr ⟨(x g).1,(y k).1⟩,fun z => ?_⟩
    have t := congrArg Nat.unpair z
    rw [Nat.unpair_pair] at t
    exact Bool.and_eq_true_iff.mpr ⟨(x g).2 (congrArg Prod.fst t),(y k).2 (congrArg Prod.snd t)⟩
  | comp a b x y =>
    obtain ⟨u,g,k⟩ := (Part.mem_bind_iff (f := b.eval n) (g := a.eval) (b := t)).mp h
    exact ⟨Bool.and_eq_true_iff.mpr ⟨(x k).1,(y g).1⟩,
      fun z => Bool.and_eq_true_iff.mpr ⟨(x k).2 z,(y g).1⟩⟩
  | prec a b x y =>
    obtain ⟨i,j,rfl⟩ : ∃ i j, n = Nat.pair i j := ⟨_,_,(Nat.pair_unpair n).symm⟩
    induction j generalizing t with
    | zero =>
      rw [Nat.Partrec.Code.eval_prec_zero] at h
      exact ⟨(x h).1,fun z => Bool.or_eq_true_iff.mpr (.inl ((x h).2 z))⟩
    | succ j ih =>
      rw [Nat.Partrec.Code.eval_prec_succ,Part.bind_eq_bind,Part.mem_bind_iff] at h
      obtain ⟨u,g,k⟩ := h
      exact ⟨(ih g).1,fun z => Bool.or_eq_true_iff.mpr (.inr ((y k).2 z))⟩
  | rfind' a x =>
    obtain ⟨u,g⟩ := found h
    exact ⟨(x g).2 rfl,fun _ => (x g).2 rfl⟩

def silent (j : ℕ) := !(flags (Nat.Partrec.Code.ofNatCode j)).1

theorem quiet {j : ℕ} (h : silent j = true) (n : ℕ) :
    ¬ ((Nat.Partrec.Code.ofNatCode j).eval n).Dom := by
  rintro d
  obtain ⟨t,g⟩ := Part.dom_iff_mem.mp d
  simp only [silent,(sound _ g).1,Bool.not_true,reduceCtorEq] at h

end PathCheck
#print axioms PathCheck.sound
#print axioms PathCheck.quiet

/-! # The sufficient test is primitive recursive -/
namespace PathCheck
open Nat.Partrec

theorem flags_pr : Primrec flags := by
  have a : Primrec (fun x : Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code × Mask × Mask =>
        x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have b : Primrec (fun x : Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code × Mask × Mask =>
        x.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  unfold flags
  apply Nat.Partrec.Code.primrec_recOn Primrec.id
    (.const (true,true)) (.const (true,false)) (.const (true,true)) (.const (true,true))
    (pr := fun _ _ _ => pairBits) (co := fun _ _ _ => compBits)
    (pc := fun _ _ _ => precBits) (rf := fun _ _ => seekBits)
  · exact Primrec.pair (Primrec.and.comp (Primrec.fst.comp a) (Primrec.fst.comp b))
      (Primrec.and.comp (Primrec.snd.comp a) (Primrec.snd.comp b))
  · exact Primrec.pair (Primrec.and.comp (Primrec.fst.comp a) (Primrec.fst.comp b))
      (Primrec.and.comp (Primrec.snd.comp a) (Primrec.fst.comp b))
  · exact Primrec.pair (Primrec.fst.comp a)
      (Primrec.or.comp (Primrec.snd.comp a) (Primrec.snd.comp b))
  exact Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

theorem decode_pr : Primrec Nat.Partrec.Code.ofNatCode :=
  Nat.Partrec.Code.ofNatCode_eq ▸ Primrec.ofNat Nat.Partrec.Code

theorem silent_pr : Primrec silent :=
  Primrec.not.comp (Primrec.fst.comp (flags_pr.comp decode_pr))

end PathCheck
#print axioms PathCheck.silent_pr

