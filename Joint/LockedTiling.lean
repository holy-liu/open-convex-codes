import CoherentTable

/-! # A canonical tiling, with all path information behind the lock -/
namespace PrefixMachine

def off : Table := fun _ _ _ _ _ => false

def shield (e : ℕ) (T : Table) (x : Pos) :=
  if x row = e ∧ x lock = e then T else off

def draw (e : ℕ) (T : Table) (x : Pos) : Tile :=
  tile (decide (x row = e)) (shield e T x) x

def blank (e : ℕ) (x : Pos) : Tile := tile (decide (x row = e)) off x

def idle (x : Pos) : Tile := tile false off x

theorem tile_step (x : Pos) (i : Ax) {a b : Bool} {T U : Table}
    (safe : (tile a T x).OK)
    (arm : i ≠ row → b = a) (same : i ≠ row → i ≠ lock → U = T) :
    Tile.Next i (tile a T x) (tile b U (bump i x)) := by
  refine ⟨Gauge.step x i,safe,arm,?_⟩
  rcases i with i|i|i
  · trivial
  · rw [same (by simp [row]) (by simp [lock])]
    have eq : references (bump (work i) x) = references x := by
      funext j
      exact other_axis _ (by simp [aux,work])
    intro op
    change refRead T (references (bump (work i) x)) op = refRead T (references x) op
    rw [eq]
  rw [same (by simp [row]) (by simp [lock])]
  have eq : valuesAt (bump (aux i) x) = valuesAt x := by
    funext j
    exact other_axis _ (by simp [aux,work])
  intro p
  change ports T (valuesAt (bump (aux i) x)) p = ports T (valuesAt x) p
  rw [eq]

theorem draw_tiling {e : ℕ} {T : Table} (s : (book e T).Sound) : Tiling (draw e T) := by
  refine ⟨Gauge.first,fun i x => tile_step x i ?_ ?_ ?_⟩
  · apply tile_ok
    intro a l
    have r := of_decide_eq_true a
    rw [shield,if_pos ⟨r,l.symm.trans r⟩,r]
    exact s
  · intro d
    rw [other_axis _ (Ne.symm d)]
  intro r l
  rw [shield,shield,other_axis _ (Ne.symm r),other_axis _ (Ne.symm l)]

theorem idle_tiling : Tiling idle :=
  ⟨Gauge.first,fun i x => tile_step x i (tile_ok _ _ _ (by simp)) (fun _ => rfl) (fun _ _ => rfl)⟩

theorem hidden (e : ℕ) (T : Table) (x : Pos) (g : x row = e → x lock ≠ e) :
    draw e T x = blank e x := by
  unfold draw blank shield
  rw [if_neg (fun m => g m.1 m.2)]

theorem blank_step (e : ℕ) (x : Pos) (g : x row = e → x lock ≠ e) (i : Ax) :
    Tile.Next i (blank e x) (blank e (bump i x)) := by
  apply tile_step
  · apply tile_ok
    intro a l
    exact (g (of_decide_eq_true a) (l.symm.trans (of_decide_eq_true a))).elim
  · intro h
    rw [other_axis _ (Ne.symm h)]
  exact fun _ _ => rfl

theorem reached (e : ℕ) (T : Table) : (draw e T (root e)).Goal :=
  decide_eq_true rfl

theorem read_draw (e : ℕ) (T : Table) : Tiling.path (draw e T) e = read T := by
  funext n
  rw [Tiling.path,draw,shield,if_pos ⟨rfl,rfl⟩]
  rfl

theorem realizes (e : ℕ) (g : ℕ → Bool) :
    (∃ u, Tiling u ∧ (u (root e)).Goal ∧ Tiling.path u e = g) ↔ Avoids e.unpair.1 g := by
  constructor
  · rintro ⟨u,v,a,rfl⟩
    exact v.extracts a
  intro a
  exact ⟨draw e (exactTable g),draw_tiling (Exact.sound e g a),reached _ _,read_draw _ _⟩

end PrefixMachine
#print axioms PrefixMachine.realizes
#print axioms PrefixMachine.blank_step
