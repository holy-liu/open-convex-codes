import FrozenRoot

/-! # A finite local certificate for an activated row

A list of samples need only satisfy the balance equations at the
vertices actually read. No path, infinite solution, or global balance
promise is part of the certificate.
-/
open scoped Classical
noncomputable section
namespace PathCodes.System
open Finset
variable (Q : System) {m : ℕ}
variable {E : Finset ℕ} {x : Vector} {X : Shares} {H : Edges} {r e t : ℕ}

theorem local_edges (p : r < m) (h : t < m*m → accum H e t (m*m) = Q.weight m X e t) (a : e ∈ E) (ht : t < m*m)
    (b : t%m ≠ r) (c : t/m ≠ r) (l : ℕ) :
    Q.repaired m r E x X H e t l = H e t l ∧ Q.repaired m r E x X H e l t = H e l t := by
  have z : t ≠ hub m r := fun g => b (by rw [g,hub_mod p])
  have f : trim E H e = H e := if_pos a
  have u : accum (trim E H) e t (m*m) = accum H e t (m*m) := by
    simp only [accum,flow,f]
  simp only [repaired,correct,Q.weight_eq a b c,f,u,h ht,sub_self,ite_self,z,if_false,add_zero]
  trivial

theorem local_record (p : r < m) (h : t < m*m → accum H e t (m*m) = Q.weight m X e t) (a : e ∈ E)
    (b : t%m ≠ r) (c : t/m ≠ r) (g : t ≠ r) (l : ℕ) :
    Q.record m (Q.adjusted m r E x X) (Q.repaired m r E x X H) e t l =
      Q.record m X H e t l := by
  by_cases ht : t < m*m
  · have u := Q.local_edges (x := x) p h a ht b c
    have v (n : ℕ) : accum (Q.repaired m r E x X H) e t n = accum H e t n := by
      apply sum_congr rfl
      intro j _
      rw [flow,(u j).1,(u j).2]
      rfl
    have i : ∀ n ∈ Q.retained E, Q.adjusted m r E x X n (t%m) = X n (t%m) :=
      fun n h => Q.adjust_eq h b
    have j : ∀ n ∈ Q.retained E, Q.adjusted m r E x X n (t/m) = X n (t/m) :=
      fun n h => Q.adjust_eq h c
    unfold record
    rw [i _ (by simp [retained,mem_image_of_mem Q.a a]),
      j _ (by simp [retained,mem_image_of_mem Q.b a]),
      i _ (by simp [retained,mem_image_of_mem Q.u a]),
      i _ (by simp [retained,mem_image_of_mem Q.v a]),Q.adjust_eq (by simp [retained,a]) g,
      (u l).1,(u l).2,v,v]
  simp only [record,ht,false_and,if_false]

def readXBox (m : ℕ) (E : Finset ℕ) (Y : E → Fin (m*m) → F) : Shares := fun i j =>
  if a : i ∈ E then if b : j < m*m then Y ⟨i,a⟩ ⟨j,b⟩ else 0 else 0

def readHBox (m : ℕ) (E : Finset ℕ) (K : E → Fin (m*m) → Fin (m*m) → F) : Edges :=
  fun i j l => if a : i ∈ E then if b : j < m*m then
    if c : l < m*m then K ⟨i,a⟩ ⟨j,b⟩ ⟨l,c⟩ else 0 else 0 else 0

def xs (m : ℕ) (E : Finset ℕ) (X : Shares) :=
  readXBox m E (fun i j => X i.val j.val)

def hs (m : ℕ) (E : Finset ℕ) (H : Edges) :=
  readHBox m E (fun i j k => H i.val j.val k.val)

theorem small_x (a : e ∈ E) (b : t < m*m) : xs m E X e t = X e t := by
  simp [xs,readXBox,a,b]

theorem small_h (a : e ∈ E) (b : t < m*m) {l} (c : l < m*m) :
    hs m E H e t l = H e t l := by simp [hs,readHBox,a,b,c]

theorem small_sum (a : e ∈ E) (b : t < m*m) {l} (c : l ≤ m*m) :
    accum (hs m E H) e t l = accum H e t l := by
  apply sum_congr rfl
  intro j hj
  have z := (mem_range.mp hj).trans_le c
  rw [flow,small_h a b z,small_h a z b]
  rfl

theorem small_weight (p : 0 < m) (a : e ∈ E) (b : t < m*m) :
    Q.weight m (xs m (Q.retained E) X) e t = Q.weight m X e t := by
  obtain ⟨i,j⟩ := inside p b
  unfold weight
  dsimp only
  rw [small_x (by simp [retained,mem_image_of_mem Q.a a]) i,
    small_x (by simp [retained,mem_image_of_mem Q.b a]) j,
    small_x (by simp [retained,mem_image_of_mem Q.u a]) i,
    small_x (by simp [retained,mem_image_of_mem Q.v a]) i]

theorem small_record (p : 0 < m) (a : e ∈ E) (t l : ℕ) :
    Q.record m (xs m (Q.retained E) X) (hs m E H) e t l = Q.record m X H e t l := by
  unfold record
  split
  · next h =>
      obtain ⟨i,j⟩ := inside p h.1
      rw [small_x (by simp [retained,a]) h.1,
        small_x (by simp [retained,mem_image_of_mem Q.a a]) i,
        small_x (by simp [retained,mem_image_of_mem Q.b a]) j,
        small_x (by simp [retained,mem_image_of_mem Q.u a]) i,
        small_x (by simp [retained,mem_image_of_mem Q.v a]) i,small_sum a h.1 h.2]
      by_cases z : l < m*m
      · simp only [if_pos z,small_h a z h.1,small_h a h.1 z,small_sum a h.1 z]
      simp only [if_neg z]
  rfl

end PathCodes.System
open GridCode GridCode.Board GridCode.Pen GridCode.Tape GridCode.Tape.Effective
open EffectiveBoard OrbitRead PositiveInfo RealizationDegrees PairBoard
open PathCodes.Indexed PathCodes PathCodes.System PairBoard.Device
namespace UniformCodes
open Finset
variable {U : Family} {A : ℕ → Prop} {e : ℕ}

def sites (e : ℕ) (V : Finset ℕ) := V.image (fun j => j-delay e)
def blocks (e : ℕ) (V : Finset ℕ) :=
  insert (idOf []) ((sites e V).image (fun n => (index n).1))

def quota (e : ℕ) (X : Shares) := ∀ j ≤ e, X (idOf []) j = want j

def localOK (Q : System) (m : ℕ) (X : Shares) (H : Edges) (n : ℕ) :=
  let i := (index n).1
  let t := (index n).2.1
  t < m*m → accum H i t (m*m) = Q.weight m X i t

def Check (U : Family) (e : ℕ) (V : Finset ℕ) (L : ℕ → Letter) (X : Shares) (H : Edges) :=
  quota e X ∧ (∀ n ∈ sites e V, localOK (U.Q e) (e+1) X H n) ∧
    ∀ j ∈ V, line e ((U.Q e).render (e+1) X H) j = L j

/-- Only finite function types are quantified here. For the root and
the touched equation blocks we store a square of share entries.
Only touched blocks and the root need edge data. -/
def Cert (U : Family) (e : ℕ) (V : Finset ℕ) (L : ℕ → Letter) :=
  let Q := U.Q e
  let m := e+1
  let E := blocks e V
  ∃ (Y : ↥(Q.retained E) → Fin (m*m) → F) (K : ↥E → Fin (m*m) → Fin (m*m) → F),
    Check U e V L (readXBox m (Q.retained E) Y) (readHBox m E K)

theorem lines_same {C D : ℕ → Record} (g : ∀ j ≤ e, (line e C j).2.1)
    (w : ∀ j ≤ e, (line e D j).2.1) (j) (b : C (j-delay e) = D (j-delay e)) :
    line e C j = line e D j := by
  refine Prod.ext rfl (Prod.ext (propext ⟨fun t => w _ t.1,fun t => g _ t.1⟩) ?_)
  change (if delay e ≤ j then C (j-delay e) else blankR) =
    (if delay e ≤ j then D (j-delay e) else blankR)
  rw [b]

theorem truncate_live (C : LitRow U e) (V : Finset ℕ) :
    ∃ X H, Check U e V (line e C.val) (xs (e+1) ((U.Q e).retained (blocks e V)) X)
      (hs (e+1) (blocks e V) H) := by
  obtain ⟨C,⟨X,H,h,rfl⟩,g⟩ := C
  let Q := U.Q e
  let E := blocks e V
  let m := e+1
  let a := idOf []
  have l : a ∈ Q.retained E := by simp [retained,E,blocks,a]
  have i (n) (hn : n ∈ sites e V) : (index n).1 ∈ E :=
    mem_insert_of_mem (mem_image_of_mem _ hn)
  have base (j) (hj : j ≤ e) : xs m (Q.retained E) X a j = want j := by
    have rj : j < (e+1)*(e+1) :=
      (Nat.lt_succ_of_le hj).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    rw [small_x l rj]
    simpa [loc,System.record,rj,a] using (g j hj).2
  refine ⟨X,H,base,?_,?_⟩
  · intro n hn t
    exact (small_sum (H := H) (i n hn) t le_rfl).trans
      ((h _ _ t).trans (Q.small_weight (X := X) (Nat.succ_pos _) (i n hn) t).symm)
  intro j hj
  have b : Q.render m (xs m (Q.retained E) X) (hs m E H) (j-delay e) =
      Q.render m X H (j-delay e) :=
    Q.small_record (Nat.succ_pos _) (i _ (mem_image_of_mem _ hj)) _ _
  have w (j) (hj : j ≤ e) : (line e (Q.render m (xs m (Q.retained E) X) (hs m E H)) j).2.1 := by
    have rj : j < m*m :=
      (Nat.lt_succ_of_le hj).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    refine ⟨hj,?_⟩
    rw [loc,render_addr,System.record,if_pos ⟨rj,by omega⟩]
    exact base _ hj
  exact lines_same w g j b

theorem from_live (C : LitRow U e) (V : Finset ℕ) : Cert U e V (line e C.val) := by
  obtain ⟨X,H,h⟩ := truncate_live C V
  exact ⟨fun i j => X i.val j.val,fun i j k => H i.val j.val k.val,h⟩

theorem extend_checked {V : Finset ℕ} {L : ℕ → Letter} {X : Shares} {H : Edges}
    (cert : Check U e V L X H)
    (b : 3*V.card ≤ e) (t : Solved U e A) :
    ∃ D : LitRow U e, Palette A D.val ∧ ∀ j ∈ V, line e D.val j = L j := by
  obtain ⟨x,o,z,k⟩ := t
  obtain ⟨g,h,v₀⟩ := cert
  let Q := U.Q e
  let m := e+1
  let I := V.image (fun j => j-delay e)
  have c : I.card ≤ V.card := card_image_le
  obtain ⟨r,p,v⟩ := spare I (show 3*I.card < m by unfold m; omega)
  let a := idOf []
  let E := insert a (I.image (fun n => (index n).1))
  let Y := Q.adjusted m r E x X
  let K := Q.repaired m r E x X H
  let D := Q.render m Y K
  have l : a ∈ Q.retained E := by simp [retained,E]
  have w (j) (hj : j ≤ e) : j < m*m :=
    (Nat.lt_succ_of_le hj).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have orig (j) (hj : j ≤ e) : X a j = want j := g j hj
  have sm : total m (trim (Q.retained E) X) a = 1 := by
    have s (j) (hj : j ∈ range m) : trim (Q.retained E) X a j = want j :=
      (congrFun (show trim (Q.retained E) X a = X a from if_pos l) j).trans
        (orig j (Nat.le_of_lt_succ (mem_range.mp hj)))
    rw [System.total,sum_congr rfl s]
    unfold want
    simp [m]
  have equal (j) : Y a j = X a j := by
    have oa : x a = 1 := o
    simp [Y,adjusted,carriers,oa,sm]
    exact congrFun (show System.trim (Q.retained E) X a = X a from if_pos l) j
  have ready (j) (hj : j ≤ e) : (line e D j).2.1 := by
    refine ⟨hj,?_⟩
    change (Q.render m Y K (addr a j 0)).raw = want j
    simp [System.record,w j hj,equal,orig j hj]
  have f := Q.adjusted_visible k m r E X
  have y := Q.corrected_access f (accessible_trim A E H) m (hub m r)
  refine ⟨⟨D,⟨_,_,Q.repair p E X H z,rfl⟩,ready⟩,Q.render_palette f y _,?_⟩
  intro j hj
  have s : j-delay e ∈ I := mem_image_of_mem _ hj
  obtain ⟨a₁,a₂,a₃⟩ := v _ s
  have obs : D (j-delay e) = Q.render m X H (j-delay e) :=
    Q.local_record (X := X) (H := H) (E := E) (x := x)
      (e := (index (j-delay e)).1) (t := (index (j-delay e)).2.1)
      p (h (j-delay e) s) (mem_insert_of_mem (mem_image_of_mem (fun n => (index n).1) s))
      a₂ a₃ a₁ (index (j-delay e)).2.2
  have init (j) (hj : j ≤ e) : (line e (Q.render m X H) j).2.1 := by
    refine ⟨hj,?_⟩
    change (Q.render m X H (addr a j 0)).raw = want j
    simp [System.record,w j hj,orig j hj]
  exact (lines_same ready init j obs).trans (v₀ _ hj)

theorem complete_cert {V : Finset ℕ} {L : ℕ → Letter} (cert : Cert U e V L)
    (b : 3*V.card ≤ e) (t : Solved U e A) :
    ∃ D : LitRow U e, Palette A D.val ∧ ∀ j ∈ V, line e D.val j = L j := by
  obtain ⟨_,_,z⟩ := cert
  exact extend_checked z b t

#print axioms from_live
#print axioms complete_cert
end UniformCodes
end

