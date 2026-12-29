import LabelCatalogue
import RelayFinite

/-! # An executable alphabet for the relay bits -/
open GridCode.Board RelayBoard
namespace FiniteBoard
variable {T : Type}

structure Shade (T : Type) where
  root : Bool
  first : Bool
  second : Bool
  base : Bool
  low : Bool
  high : Bool
  top : Bool
  data : Option T
  deriving DecidableEq, Inhabited

def Shade.read (c : Shade T) : Cell T :=
  ⟨c.root,c.first,c.second,c.base,c.low,c.high,c.top,c.data⟩

theorem Shade.onto : Function.Surjective (Shade.read (T := T)) := by
  classical
  rintro ⟨a,b,c,d,e,f,g,z⟩
  exact ⟨⟨decide a,decide b,decide c,decide d,decide e,decide f,decide g,z⟩,by simp [Shade.read]⟩

theorem Shade.injective : Function.Injective (Shade.read (T := T)) := by
  rintro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩
  simp [Shade.read]

def alphabet (c : Catalogue T) : Catalogue (Shade T) :=
  let b := Catalogue.bool
  let r := b.times (b.times (b.times (b.times (b.times (b.times (b.times c.option))))))
  r.image (fun ⟨a,b,c,d,e,f,g,t⟩ => ⟨a,b,c,d,e,f,g,t⟩)
    (fun ⟨a,b,c,d,e,f,g,t⟩ => ⟨⟨a,b,c,d,e,f,g,t⟩,rfl⟩)

def bandB (q d n : ℕ) := decide (q^d ∣ n ∧ ¬ q^(d+1) ∣ n)

@[simp] theorem bandB_ok (q d n : ℕ) : bandB q d n = true ↔ band q d n := decide_eq_true_iff

def tint (q n : ℕ) (base lo hi top : Bool) (p : Option T) : Shade T :=
  ⟨decide (n=1),decide (n=q),decide (n=q*q),bandB q 0 n && base,bandB q 1 n && lo,
    bandB q 2 n && hi,bandB q 3 n && top,if bandB q 0 n then p else none⟩

structure Layer (T : Type) where
  base : Bool
  roof : Bool
  paint : ℕ → Option T

namespace Layer

def signal (a : Layer T) (n : ℕ) := a.roof || (a.paint n).isSome
def draw (a : Layer T) (q n : ℕ) : Shade T :=
  tint q n a.base (a.signal (n/q)) (a.signal (n/(q*q))) a.roof (a.paint n)

variable {J : Type} {k : J → ℕ} {r : Rules J T} {a : Layer T} {s : Sheet k r}
def Copies (a : Layer T) (s : Sheet k r) (n : ℕ) :=
  (a.base = true ↔ s.bottom) ∧ (a.roof = true ↔ s.roof) ∧ a.paint n = s.paint n

theorem Copies.signal {n : ℕ} (c : a.Copies s n) : a.signal n = true ↔ s.signal n := by
  rw [Layer.signal,Bool.or_eq_true,c.2.1,c.2.2,Option.isSome_iff_exists,Sheet.signal]

theorem drawn {q n : ℕ} (u : a.Copies s n) (v : a.Copies s (n/q))
    (w : a.Copies s (n/(q*q))) : (a.draw q n).read = s.draw q n := by
  classical
  simp only [draw,tint,Shade.read,Sheet.draw,Bool.and_eq_true,decide_eq_true_eq,
    bandB_ok,u.1,u.2.1,u.2.2,v.signal,w.signal]
end Layer
end FiniteBoard
#print axioms FiniteBoard.Shade.onto
#print axioms FiniteBoard.Shade.injective
#print axioms FiniteBoard.Layer.drawn

/-! # Checking only the edges between painted addresses -/
open GridCode.Board RelayBoard
namespace FiniteBoard

variable {J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool}

structure Law (js : List J) (edge : J → T → T → Bool) (r : Rules J T) : Prop where
  all : ∀ j, j ∈ js
  ok : ∀ j a b, edge j a b = true ↔ r.edge j a b

def pairOK (edge : J → T → T → Bool) (i : J) : Option T → Option T → Bool
  | some a,some b => edge i a b
  | _,_ => true

theorem pair_ok (h : Law js edge r) (i : J) (a b : Option T) :
    pairOK edge i a b = true ↔ ∀ x y, a = some x → b = some y → r.edge i x y := by
  cases a <;> cases b <;> simp [pairOK,h.ok]

theorem elsewhere {I V : Type} [DecidableEq I] {s : Sweep V} {l : List I} {d : V}
    {f : I → V} (h : f ∈ Sweep.tables d s l) (i : I) (e : i ∉ l) : f i = d := by
  induction l generalizing f with
  | nil =>
    obtain rfl := (Sweep.mem_give ..).mp h
    rfl
  | cons a l ih =>
    rw [Sweep.tables,Sweep.mem_bind] at h
    obtain ⟨b,_,g⟩ := h
    obtain ⟨u,w,rfl⟩ := Sweep.mem_map.mp g
    rw [Function.update_of_ne (show i ≠ a from fun t => e (List.mem_cons.mpr (Or.inl t)))]
    exact ih w (fun m => e (List.mem_cons_of_mem a m))

namespace Layer

def check (js : List J) (k : J → ℕ) (edge : J → T → T → Bool) (l : List ℕ) (s : Layer T) :=
  !(s.base && s.roof) && l.all fun n => n == 0 ||
    js.all (fun j => pairOK edge j (s.paint n) (s.paint (k j*n)))

def raw (c : Catalogue T) (l : List ℕ) :=
  (Sweep.bits.cross (Sweep.bits.cross (Sweep.tables none c.option.enum l))).map
    (fun ⟨a,b,p⟩ => Layer.mk a b p)

def candidates (js : List J) (k : J → ℕ) (edge : J → T → T → Bool)
    (c : Catalogue T) (l : List ℕ) := (raw c l).keep (check js k edge l)

variable {l : List ℕ} {c : Catalogue T} {a : Layer T}

def Legal (k : J → ℕ) (r : Rules J T) (a : Layer T) :=
  ¬(a.base = true ∧ a.roof = true) ∧
    ∀ i n, 0 < n → ∀ x y, a.paint n = some x → a.paint (k i*n) = some y → r.edge i x y

theorem outside (u : a ∈ raw c l) {n : ℕ} (e : n ∉ l) : a.paint n = none := by
  obtain ⟨⟨_,_,p⟩,g,rfl⟩ := Sweep.mem_map.mp u
  exact elsewhere (Sweep.mem_cross.mp (Sweep.mem_cross.mp g).2).2 n e

theorem check_ok (h : Law js edge r) (u : a ∈ raw c l) :
    check js k edge l a = true ↔ Legal k r a := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.all_eq_true,
    Bool.or_eq_true,beq_iff_eq,pair_ok h]
  constructor
  · rintro ⟨g,t⟩
    refine ⟨g,fun i n hn x y p q => ?_⟩
    by_cases v : n ∈ l
    · exact ((t n v).resolve_left hn.ne') i (h.all i) x y p q
    rw [outside u v] at p
    contradiction
  rintro ⟨g,t⟩
  exact ⟨g,fun n _ => or_iff_not_imp_left.mpr fun v i _ => t i n (Nat.pos_of_ne_zero v)⟩

def sheet (a : Layer T) (g : Legal k r a) : Sheet k r where
  bottom := a.base
  roof := a.roof
  paint := a.paint
  legal := g.2
  total b t := False.elim (g.1 ⟨b,t⟩)

theorem sound (h : Law js edge r) (u : a ∈ candidates js k edge c l) :
    ∃ s : Sheet k r, s.simple ∧ (∃ M, s.bounded M) ∧ ∀ n, a.Copies s n := by
  obtain ⟨g,z⟩ := Sweep.mem_keep.mp u
  have w := (check_ok h g).mp z
  exact ⟨sheet a w,w.1,⟨l.sum,fun n p => outside g (fun f => p.not_ge
    (List.le_sum_of_mem f))⟩,fun _ => ⟨Iff.rfl,Iff.rfl,rfl⟩⟩
end Layer
end FiniteBoard
#print axioms FiniteBoard.Layer.sound

/-! # Every sheet needed for a component admits a sparse representative -/
open GridCode.Board RelayBoard
namespace FiniteBoard.Layer
variable {I J T : Type} {k : J → ℕ} {r : Rules J T} {js : List J}
    {edge : J → T → T → Bool}

theorem full (h : Law js edge r) (c : Catalogue T) (l : List ℕ) (s : Sheet k r)
    (g : s.simple) : ∃ a ∈ candidates js k edge c l, (a.base = true ↔ s.bottom) ∧
      (a.roof = true ↔ s.roof) ∧ ∀ n ∈ l, a.paint n = s.paint n := by
  classical
  obtain ⟨p,b,v⟩ := Sweep.tables_full (l := l) (s := c.option.enum) none s.paint
    (fun _ _ => c.option.full _)
  let a : Layer T := ⟨decide s.bottom,decide s.roof,p⟩
  have u : a ∈ raw c l := Sweep.mem_map.mpr
    ⟨(a.base,a.roof,p),Sweep.mem_cross.mpr ⟨Sweep.mem_bits _,Sweep.mem_cross.mpr
      ⟨Sweep.mem_bits _,b⟩⟩,rfl⟩
  have e : a.base = true ↔ s.bottom := decide_eq_true_iff
  have f : a.roof = true ↔ s.roof := decide_eq_true_iff
  have q (n : ℕ) (t : T) (ht : a.paint n = some t) : s.paint n = some t := by
    by_cases i : n ∈ l
    · rw [← v n i]; exact ht
    rw [outside u i] at ht
    contradiction
  refine ⟨a,Sweep.mem_keep.mpr ⟨u,(check_ok h u).mpr ?_⟩,e,f,v⟩
  exact ⟨fun z => g ⟨e.mp z.1,f.mp z.2⟩,
    fun i n hn x y b d => s.legal i n hn x y (q _ _ b) (q _ _ d)⟩

def uses (q n : ℕ) : List ℕ :=
  (if bandB q 0 n then [n] else []) ++
  (if bandB q 1 n then [n/q] else []) ++
  (if bandB q 2 n then [n/(q*q)] else [])

def keys (q : ℕ) (m : I → ℕ) (l : List I) :=
  (l.flatMap (fun i => uses q (m i))).eraseDups

theorem reads {q n : ℕ} {s : Sheet k r} {a : Layer T}
    (b : a.base = true ↔ s.bottom) (v : a.roof = true ↔ s.roof)
    (p : ∀ u ∈ uses q n, a.paint u = s.paint u) : (a.draw q n).read = s.draw q n := by
  classical
  have z : band q 0 n → a.paint n = s.paint n := fun c =>
    p n (by simp [uses,c])
  have g : band q 1 n → (a.signal (n/q) = true ↔ s.signal (n/q)) := fun c =>
    Copies.signal ⟨b,v,p _ (by simp [uses,c])⟩
  have w : band q 2 n → (a.signal (n/(q*q)) = true ↔ s.signal (n/(q*q))) := fun c =>
    Copies.signal ⟨b,v,p _ (by simp [uses,c])⟩
  simp only [draw,tint,Shade.read,Sheet.draw,Bool.and_eq_true,decide_eq_true_eq,bandB_ok,b,v,
    and_congr_right g,and_congr_right w]
  by_cases t : band q 0 n <;> simp [t,z]

theorem complete (h : Law js edge r) (c : Catalogue T) (q : ℕ) (m : I → ℕ) (l : List I)
    (s : Sheet k r) (g : s.simple) :
    ∃ a ∈ candidates js k edge c (keys q m l), ∀ i ∈ l, (a.draw q (m i)).read = s.draw q (m i) := by
  obtain ⟨a,u,b,v,p⟩ := full h c (keys q m l) s g
  exact ⟨a,u,fun i e => reads b v (fun x t => p x (List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨i,e,t⟩)))⟩
end FiniteBoard.Layer
#print axioms FiniteBoard.Layer.full
#print axioms FiniteBoard.Layer.complete

