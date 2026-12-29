import GraphEvidence

/-! # Computing a finite initial segment of the oracle graph -/
open OracleLevel RealDec
open scoped Classical
noncomputable section
namespace PositiveInfo
variable {A : ℕ → Prop} {α : Type} [Primcodable α] {f h : ℕ →. ℕ} {Y : ℕ → ℕ}

def Total (Y g : ℕ → ℕ) := Nat.RecursiveIn {answer Y} (answer g)

namespace Total
variable {u v : ℕ → ℕ}

theorem prim (h : Primrec u) : Total Y u :=
  RecursiveIn.iff_nat.mp h.to_comp.partrec.recursiveIn

theorem self : Total Y Y := .oracle _ rfl

theorem comp (c : Total Y v) (a : Total Y u) : Total Y (fun n => v (u n)) := by
  unfold Total at *
  apply (c.comp a).of_eq
  exact fun n => Part.bind_some (u n) (answer v)

theorem pair (a : Total Y u) (c : Total Y v) : Total Y (fun n => Nat.pair (u n) (v n)) := by
  unfold Total at *
  apply (a.pair c).of_eq
  intro n
  apply Part.eq_some_iff.mpr
  rw [combined,Nat.unpair_pair]
  exact ⟨Part.mem_some _,Part.mem_some _⟩

theorem binary {g : ℕ → ℕ → ℕ} (h : Primrec₂ g) (a : Total Y u) (b : Total Y v) :
    Total Y (fun n => g (u n) (v n)) := by
  have p := prim (Y := Y) (h.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair))
  simpa only [Nat.unpair_pair] using p.comp (a.pair b)

theorem loop {g : ℕ → ℕ} (a : Total Y v) (h : ∀ n, g (n+1) = v (Nat.pair n (g n))) :
    Total Y g := by
  have d := (prim (Y := Y) (Primrec.const (g 0)))
  have w := a.comp (prim (Primrec.snd.comp Primrec.unpair))
  have r : Total Y (fun p => g p.unpair.2) := by
    unfold Total at *
    apply (d.prec w).of_eq
    intro n
    change step (answer (fun _ => g 0)) (answer (fun j => v j.unpair.2))
      n.unpair.1 n.unpair.2 = Part.some (g n.unpair.2)
    generalize n.unpair.2 = k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (step _ _ _ k).bind (fun i => Part.some (v (Nat.pair _ (Nat.pair k i)).unpair.2)) = _
      rw [ih,Part.bind_some,Nat.unpair_pair,h]
  have k := r.comp (prim (pair_pr.comp (Primrec.const 0) Primrec.id))
  simpa only [Nat.unpair_pair,id_eq] using k

end Total

def initial (Y : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => Nat.pair n (Y n) :: initial Y n

theorem initial_total : Total Y (fun n => packN (initial Y n)) := by
  have i := Primrec.fst.comp Primrec.unpair
  have v := Primrec.snd.comp Primrec.unpair
  have a := Total.prim (Y := Y) i
  have b := a.pair (Total.self.comp a)
  have c : Primrec₂ (fun x y : ℕ => packN (x :: (parseN y : List ℕ))) :=
    Primrec₂.mk (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst (parseN_pr.comp Primrec.snd)))
  apply Total.loop (Total.binary c b (Total.prim v))
  intro n
  simp [initial,parse_pack]

theorem initial_valid (n : ℕ) : Good (supply Y) (n,initial Y n) := by
  induction n with
  | zero => simp [initial,Good]
  | succ n ih =>
    intro i e
    rcases List.mem_cons.mp e with rfl|h
    · simp [supply]
    exact ih _ h

theorem initial_mem {i n : ℕ} (h : supply Y i) (w : i.unpair.1 < n) :
    i ∈ initial Y n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [initial,List.mem_cons]
    rcases (Nat.le_of_lt_succ w).eq_or_lt with e|e
    · left
      unfold supply at h
      rw [← e,←h,Nat.pair_unpair]
    exact Or.inr (ih e)

open Filter

theorem fed (Y : ℕ → ℕ) : Tendsto (fun n => (n,initial Y n)) atTop (feed (supply Y)) := by
  intro S e
  obtain ⟨k,L,h,v⟩ := e
  have b : ∀ᶠ n in atTop, ∀ i ∈ L, i ∈ initial Y n :=
    (eventually_all_finite L.finite_toSet).mpr (fun i m =>
      (eventually_gt_atTop i.unpair.1).mono fun _ => initial_mem (h i m))
  exact ((eventually_ge_atTop k).and b).mono fun n t =>
    v (n,initial Y n) (initial_valid n) t.1 (fun _ => t.2 _)

#print axioms initial_total
#print axioms fed
end PositiveInfo
end
