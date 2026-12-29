import RegisterUnique
import PrefixTiles

/-! # One global table must explain all the local tests -/
namespace PrefixMachine

theorem vary {A : Type} (f : Pos → A) (keep : Ax → Bool)
    (h : ∀ i, keep i → ∀ x, f (bump i x) = f x)
    {x y : Pos} (eq : ∀ i, keep i = false → x i = y i) : f x = f y := by
  let patch (u : Pos) (i : Ax) := if keep i then u i else x i
  have c (u : Pos) : f (patch u) = f (patch 0) := by
    apply coords (fun t => f (patch t) = f (patch 0)) rfl _ u
    intro i t ih
    by_cases a : keep i
    · have b : patch (bump i t) = bump i (patch t) := by
        funext j
        by_cases l : j = i
        · subst j
          simp [patch,bump,a]
        simp [patch,bump,l]
      rw [b,h i a,ih]
    have b : patch (bump i t) = patch t := by
      funext j
      by_cases l : j = i
      · subst j
        simp [patch,a]
      simp [patch,bump,l]
    rw [b,ih]
  have l : patch x = x := by funext j; simp [patch]
  have r : patch y = y := by
    funext j
    by_cases u : keep j
    · simp [patch,u]
    simp [patch,u,eq j (by simpa using u)]
  exact l ▸ r ▸ (c x).trans (c y).symm

abbrev root (e : ℕ) := vector e 0 0 0
def site (e : ℕ) (x : Var → ℕ) (z : Ref → ℕ) := vector e e x z

structure Tiling (u : Pos → Tile) : Prop where
  first : (u 0).First
  next : ∀ i x, Tile.Next i (u x) (u (bump i x))

namespace Tiling
variable {u : Pos → Tile} {e : ℕ} (h : Tiling u)

include h in
theorem gauge (x : Pos) : (u x).v = Gauge.real x :=
  Gauge.unique (fun p => (u p).v) h.first (fun i y => (h.next i y).1) x

include h in
theorem active (a : (u (root e)).Goal) (x : Var → ℕ) (z : Ref → ℕ) :
    (u (site e x z)).gate := by
  have j : (u (site e x z)).armed = (u (root e)).armed := by
    apply vary (fun p => (u p).armed) (fun i => decide (i ≠ row))
    · exact fun i t y => (h.next i y).2.2.1 (of_decide_eq_true t)
    intro i n
    simp at n
    subst i
    rfl
  unfold Tile.gate
  rw [h.gauge,Gauge.same,j,a]
  simp [site,vector,row,lock]

include h in
theorem source (e : ℕ) (x : Var → ℕ) (z : Ref → ℕ) (p : Port) :
    (u (site e x z)).localBits p = (u (site e x 0)).localBits p := by
  apply vary (fun y => (u y).localBits p) (fun i => match i with | .inr (.inr _) => true | _ => false)
  · rintro (i|i|i) t y
    · contradiction
    · contradiction
    exact (h.next (aux i) y).2.2.2 p
  rintro (i|i|i) t <;> first | rfl | contradiction | cases i <;> rfl

def contents (u : Pos → Tile) (e : ℕ) : Table :=
  fun o a b c d => (u (site e 0 ![a,b,c,d])).reference o

include h in
theorem target (e : ℕ) (x : Var → ℕ) (z : Ref → ℕ) (op : Tag) :
    (u (site e x z)).reference op = refRead (contents u e) z op := by
  have t : ![z 0,z 1,z 2,z 3] = z := by funext j; fin_cases j <;> rfl
  unfold refRead contents
  rw [t]
  apply vary (fun y => (u y).reference op) (fun i => match i with | .inr (.inl _) => true | _ => false)
  · rintro (i|i|i) l y
    · contradiction
    · exact (h.next (work i) y).2.2.2 op
    contradiction
  rintro (i|i|i) l <;> first | rfl | contradiction | cases i <;> rfl

include h in
theorem explains (a : (u (root e)).Goal) (x : Var → ℕ) :
    (u (site e x 0)).localBits = ports (contents u e) x := by
  funext p
  let z := coord (wire p) x
  have l := (h.next row (site e x z)).2.1 (h.active a x z)
  have w := l.2 p ((Tile.aligned_iff (h.gauge _) p).mpr rfl)
  exact (h.source e x z p).symm.trans (w.trans (h.target e x z _))

include h in
theorem sound (a : (u (root e)).Goal) : (book e (contents u e)).Sound := by
  apply (universal _ _).mp
  intro x
  have v := (h.next row (site e x 0)).2.1 (h.active a x 0)
  have w := v.1
  rw [Tile.view_eq (T := contents u e) (h.gauge _) (h.explains a x)] at w
  exact w

def path (u : Pos → Tile) (e n : ℕ) : Bool :=
  (u (site e (fun j => if j = 0 then n else 0) 0)).localBits bitPort

include h in
theorem extracts (a : (u (root e)).Goal) : Avoids e.unpair.1 (path u e) := by
  have eq : path u e = read (contents u e) := by
    funext n
    rw [path,h.explains a,bits]
    rfl
  rw [eq]
  exact Forced.avoids (h.sound a)

end Tiling
end PrefixMachine
#print axioms PrefixMachine.Tiling.extracts
