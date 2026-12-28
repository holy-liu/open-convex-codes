import TapeIterate

namespace GridCode.Tape
open Filter
open scoped Classical

open List.Vector
abbrev Vec (n : ℕ) := List.Vector ℕ n
abbrev Axes (n : ℕ) := Fin n → ℕ

variable {n m : ℕ}

noncomputable def dataAt (a : Axes n) (x : Point) := ofFn (fun i => x (a i))

def extend (i : ℕ) (a : Axes n) : Axes (n+1) := Fin.cons i a

@[simp] theorem data_get (a : Axes n) (x : Point) (i : Fin n) :
    (dataAt a x).get i = x (a i) := get_ofFn _ _

@[simp] theorem data_head (a : Axes (n+1)) (x : Point) :
    (dataAt a x).head = x (a 0) := head_ofFn _

@[simp] theorem data_tail (a : Axes (n+1)) (x : Point) :
    (dataAt a x).tail = dataAt (fun i => a i.succ) x := tail_ofFn _

theorem data_cons (a : Axes n) (x : Point) (i : ℕ) :
    dataAt (extend i a) x = x i ::ᵥ dataAt a x := by
  rw [← cons_head_tail (dataAt (extend i a) x),data_head,data_tail]
  simp [extend]

theorem small_data (a : Axes n) : Small (dataAt a) := by
  have ev := eventually_all.mpr (fun i => Small.coord (a i))
  filter_upwards [ev] with j h x
  exact List.Vector.ext fun i => by rw [data_get,data_get,h i x]

theorem data_update (a : Axes n) {i : ℕ} (fresh : ∀ t, a t ≠ i) (x : Point) (m : ℕ) :
    dataAt a (x.update i m) = dataAt a x := by
  apply List.Vector.ext
  intro t
  rw [data_get,data_get,update_at (fresh t)]

def Graph (f : Vec n → ℕ) : Prop :=
  ∀ (a : Axes n) (j : ℕ), Force (fun x => f (dataAt a x) = x j)

namespace Graph

theorem comp {f : Vec n → ℕ} {g : Fin n → Vec m → ℕ}
    (hf : Graph f) (hg : ∀ i, Graph (g i)) :
    Graph (fun v => f (ofFn fun i => g i v)) := by
  intro a j
  let M := Finset.univ.sup a + j + 1
  let t := fun i : Fin n => M + i.val
  have inj : Function.Injective t := fun _ _ h => Fin.ext (Nat.add_left_cancel h)
  let S := Finset.univ.image t
  have fresh : ∀ u < M, u ∉ S := by
    intro u hu e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
    unfold t at hu
    omega
  have newA (i : Fin m) : a i ∉ S := by
    apply fresh
    have h := Finset.le_sup (f := a) (Finset.mem_univ i)
    unfold M
    omega
  have newJ := fresh j (by unfold M; omega)
  have agree {x y} (p : Outside S x y) : dataAt a y = dataAt a x := by
    apply List.Vector.ext
    intro i
    rw [data_get,data_get,p _ (newA i)]
  have h := (hf t j).and (Force.all _ (fun i => hg i a (t i)))
  apply (h.batch S).of_iff
  intro x
  constructor
  · rintro ⟨y,eq,v,r⟩
    have w : dataAt t y = ofFn (fun i => g i (dataAt a x)) := by
      apply List.Vector.ext
      intro i
      rw [data_get,get_ofFn,← r i,agree eq]
    rwa [w,eq j newJ] at v
  · intro v
    let values := fun i => g i (dataAt a x)
    obtain ⟨y,eq,vy⟩ := paste S x (Function.extend t values (fun _ => 0))
    have aux (i : Fin n) : y (t i) = values i :=
      (vy (t i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans (inj.extend_apply _ _ i)
    have w : dataAt t y = ofFn values := List.Vector.ext fun i => by
      rw [data_get,get_ofFn,aux]
    refine ⟨y,eq,?_,?_⟩
    · rw [w,eq j newJ]; exact v
    · intro i; rw [agree eq,aux]

end Graph
#print axioms Graph.comp
end GridCode.Tape
