import SquareBalance

/-! # A fixed alphabet of records for a square of arbitrary side length -/
open scoped Classical
noncomputable section
namespace PathCodes
open Finset
namespace System
variable (Q : System) {m : ℕ}

structure Record where
  raw : F
  a : F
  b : F
  u : F
  v : F
  forward : F
  back : F
  curr : F
  next : F

instance : Finite Record :=
  Finite.of_injective (fun r : Record =>
    (r.raw,r.a,r.b,r.u,r.v,r.forward,r.back,r.curr,r.next)) (by
      intro r s
      cases r
      cases s
      simp)


abbrev Address := ℕ × ℕ × ℕ

def addr (e t l : ℕ) := Nat.pair e (Nat.pair t l)
def index (n : ℕ) : Address := (n.unpair.1,n.unpair.2.unpair)
@[simp] theorem index_addr (e t l : ℕ) : index (addr e t l) = (e,t,l) := by simp [addr,index]

def record (m : ℕ) (X : Shares) (H : Edges) (e t l : ℕ) : Record :=
  if t < m*m ∧ l ≤ m*m then
    ⟨X e t,X (Q.a e) (t%m),X (Q.b e) (t/m),X (Q.u e) (t%m),X (Q.v e) (t%m),
     if l < m*m then H e t l else 0,if l < m*m then H e l t else 0,
     accum H e t l,if l < m*m then accum H e t (l+1) else 0⟩
  else ⟨0,0,0,0,0,0,0,0,0⟩

def render (m : ℕ) (X : Shares) (H : Edges) (n : ℕ) : Record :=
  Q.record m X H (index n).1 (index n).2.1 (index n).2.2

@[simp] theorem render_addr (X : Shares) (H : Edges) (e t l : ℕ) :
    Q.render m X H (addr e t l) = Q.record m X H e t l := by
  simp [render]

def link (m e t l n : ℕ) (r s : Record) :=
  t < m*m → l ≤ m*m →
  (l = 0 → r.curr = 0) ∧
  (l < m*m → r.next = r.curr + (r.forward-r.back)) ∧
  (l < m*m → n = addr e l t → r.back = s.forward) ∧
  (l < m*m → n = addr e t (l+1) → r.next = s.curr) ∧
  (l = m*m → r.curr = piece (t%m) (t/m) r.a r.b r.u r.v (Q.bit e)) ∧
  (n = addr (Q.a e) (t%m) 0 → r.a = s.raw) ∧
  (n = addr (Q.b e) (t/m) 0 → r.b = s.raw) ∧
  (n = addr (Q.u e) (t%m) 0 → r.u = s.raw) ∧
  (n = addr (Q.v e) (t%m) 0 → r.v = s.raw)

def net (m n o : ℕ) (r s : Record) :=
  (n = o → r = s) ∧ Q.link m (index n).1 (index n).2.1 (index n).2.2 o r s

def Valid (m : ℕ) (C : ℕ → Record) := ∀ n o, Q.net m n o (C n) (C o)

theorem inside {t : ℕ} (p : 0 < m) (h : t < m*m) : t%m < m*m ∧ t/m < m*m := by
  have k : m ≤ m*m := Nat.le_mul_of_pos_right _ p
  exact ⟨(Nat.mod_lt _ p).trans_le k,((Nat.div_lt_iff_lt_mul p).mpr h).trans_le k⟩

theorem valid (p : 0 < m) {X : Shares} {H : Edges} (h : Q.Balanced m X H) :
    Q.Valid m (Q.render m X H) := by
  intro n o
  refine ⟨fun y => by rw [y],?_⟩
  generalize z : index n = w
  rw [render,z]
  rcases w with ⟨e,t,l⟩
  intro ht hl
  obtain ⟨a,b⟩ := inside p ht
  simp only [record,if_pos (And.intro ht hl)]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    simp [accum]
  · intro u
    simp [u,accum,flow,sum_range_succ]; abel
  · rintro u rfl
    simp [u,render,record,ht,ht.le]
  · rintro u rfl
    simp [u,render,record,ht,show l+1 ≤ m*m from u]
  · rintro rfl
    exact h e t ht
  all_goals (rintro rfl; simp [render,record,a,b])

#print axioms valid
end System
end PathCodes
end
