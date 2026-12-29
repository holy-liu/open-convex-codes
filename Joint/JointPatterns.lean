import LazySweep
import RationalWitness

/-! # A common horizon for all realizable sign patterns

At every node compute the eventual truth of the current conjunction.
If that truth is false, a single cutoff discards the entire subtree.
The transfer theorem preserves all readings jointly at a single point.
-/
namespace RealEngine
variable {A : Type}

def horizon (f : A → Program) : List A → Program → ℕ
  | [],p => stop p
  | i::l,p =>
    let z := future (collapse p)
    if z.2 then max z.1 (max (horizon f l (conj p (f i))) (horizon f l (conj p (inv (f i)))))
    else z.1

noncomputable section
def Same (f : A → Program) (l : List A) (t : ℝ) (x : XYZ) (u : ℝ) (y : XYZ) :=
  ∀ i ∈ l, (atP t x (f i) ↔ atP u y (f i))

theorem transfer (f : A → Program) (l : List A) {p : Program} {t u : ℝ} {x : XYZ}
    (a : (horizon f l p:ℝ) ≤ t) (b : (horizon f l p:ℝ) ≤ u) (h : atP t x p) :
    ∃ y : XYZ, atP u y p ∧ Same f l t x u y := by
  induction l generalizing p with
  | nil =>
    obtain ⟨y,j⟩ := (stable p a b).mp ⟨x,h⟩
    exact ⟨y,j,by simp [Same]⟩
  | cons i l ih =>
    rw [horizon] at a b
    by_cases q : (future (collapse p)).2 = true
    · simp only [q,if_true,Nat.cast_max,max_le_iff] at a b
      by_cases m : atP t x (f i)
      · obtain ⟨y,j,d⟩ := ih a.2.1 b.2.1 ((at_conj ..).mpr ⟨h,m⟩)
        obtain ⟨v,w⟩ := (at_conj ..).mp j
        refine ⟨y,v,?_⟩
        intro k z
        rcases List.mem_cons.mp z with rfl|e
        · exact iff_of_true m w
        exact d k e
      obtain ⟨y,j,d⟩ := ih a.2.2 b.2.2 ((at_conj ..).mpr ⟨h,(at_inv ..).mpr m⟩)
      obtain ⟨v,w⟩ := (at_conj ..).mp j
      refine ⟨y,v,?_⟩
      intro k z
      rcases List.mem_cons.mp z with rfl|e
      · exact iff_of_false m ((at_inv ..).mp w)
      exact d k e
    simp only [q] at a
    exact (q ((eventual_event p t a).mp ((event_at ..).mpr ⟨x,h⟩))).elim

theorem transfer_any (f : A → Program) (l : List A) {t u : ℕ}
    (a : horizon f l (yes true) ≤ t) (b : horizon f l (yes true) ≤ u) (x : XYZ) :
    ∃ y : XYZ, Same f l t x u y := by
  obtain ⟨y,_,m⟩ := transfer f l (t := t) (u := u)
    (by exact_mod_cast a) (by exact_mod_cast b) ((at_yes t x true).mpr rfl)
  exact ⟨y,m⟩
end
end RealEngine
#print axioms RealEngine.transfer
#print axioms RealEngine.transfer_any

/-! # Pruning exact sign patterns for fixed parameters or any natural parameter -/
namespace RealEngine
variable {A : Type} [DecidableEq A]

def scan (ok : Program → Bool) (f : A → Program) : List A → Program → Sweep (A → Bool)
  | [],p => Sweep.guard (ok p) (fun _ => .give (fun _ => false))
  | i::l,p => Sweep.guard (ok p) (fun _ =>
      .split (fun _ => (scan ok f l (conj p (f i))).map (fun g => Function.update g i true))
             (fun _ => (scan ok f l (conj p (inv (f i)))).map (fun g => Function.update g i false)))

noncomputable section
def ExactTest (ok : Program → Bool) (B : ℝ → Prop) :=
  ∀ p, ok p = true ↔ ∃ t, B t ∧ ∃ x, atP t x p

def Records (f : A → Program) (l : List A) (t : ℝ) (x : XYZ) (z : A → Bool) :=
  ∀ i ∈ l, z i = true ↔ atP t x (f i)

variable {ok : Program → Bool} {B : ℝ → Prop} {f : A → Program} {l : List A} {p : Program}

theorem exactNat (n : ℕ) : ExactTest (fun p => test p n) (fun t => t = n) := by
  intro p
  simp [test_ok]

theorem exactSome : ExactTest someNat (fun t => ∃ n : ℕ, t = n) := by
  intro p
  rw [someNat_ok]
  exact ⟨fun ⟨n,x,h⟩ => ⟨n,⟨n,rfl⟩,x,h⟩,fun ⟨_,⟨n,rfl⟩,x,h⟩ => ⟨n,x,h⟩⟩

theorem exactQuick (n : ℕ) : ExactTest (fun p => quick p n) (fun t => t = n) := by
  simp only [quick_eq]
  exact exactNat n

theorem exactQuickSome : ExactTest quickSome (fun t => ∃ n : ℕ, t = n) := by
  rw [show quickSome = someNat from funext quickSome_eq]
  exact exactSome

theorem update_record {i : A} {t : ℝ} {x : XYZ} {z : A → Bool} {b : Bool}
    (m : Records f l t x z) (h : b = true ↔ atP t x (f i)) :
    Records f (i::l) t x (Function.update z i b) := by
  intro k a
  by_cases g : k = i
  · simpa only [g,Function.update_self] using h
  rw [Function.update_of_ne g]
  exact m k ((List.mem_cons.mp a).resolve_left g)

theorem scan_sound (e : ExactTest ok B) {z : A → Bool} (h : z ∈ scan ok f l p) :
    ∃ t, B t ∧ ∃ x, atP t x p ∧ Records f l t x z := by
  induction l generalizing p z with
  | nil =>
    rw [scan,Sweep.mem_guard] at h
    obtain ⟨t,g,x,b⟩ := (e p).mp h.1
    exact ⟨t,g,x,b,by simp [Records]⟩
  | cons i l ih =>
    rw [scan,Sweep.mem_guard,Sweep.mem_split] at h
    rcases h.2 with h|h
    · obtain ⟨y,d,rfl⟩ := Sweep.mem_map.mp h
      obtain ⟨t,g,x,b,r⟩ := ih d
      obtain ⟨k,w⟩ := (at_conj ..).mp b
      exact ⟨t,g,x,k,update_record r (iff_of_true rfl w)⟩
    obtain ⟨y,d,rfl⟩ := Sweep.mem_map.mp h
    obtain ⟨t,g,x,b,r⟩ := ih d
    obtain ⟨k,w⟩ := (at_conj ..).mp b
    exact ⟨t,g,x,k,update_record r (iff_of_false (by decide) ((at_inv ..).mp w))⟩

theorem scan_full (e : ExactTest ok B) (f : A → Program) (l : List A)
    {t : ℝ} {x : XYZ} (b : B t) (h : atP t x p) :
    ∃ z ∈ scan ok f l p, Records f l t x z := by
  induction l generalizing p with
  | nil =>
    refine ⟨fun _ => false,?_,by simp [Records]⟩
    exact (Sweep.mem_guard ..).mpr ⟨(e p).mpr ⟨t,b,x,h⟩,rfl⟩
  | cons i l ih =>
    have o := (e p).mpr ⟨t,b,x,h⟩
    by_cases d : atP t x (f i)
    · obtain ⟨z,y,r⟩ := ih ((at_conj ..).mpr ⟨h,d⟩)
      refine ⟨Function.update z i true,?_,update_record r (iff_of_true rfl d)⟩
      rw [scan,Sweep.mem_guard,Sweep.mem_split]
      exact ⟨o,Or.inl (Sweep.mem_map.mpr ⟨z,y,rfl⟩)⟩
    obtain ⟨z,y,r⟩ := ih ((at_conj ..).mpr ⟨h,(at_inv ..).mpr d⟩)
    refine ⟨Function.update z i false,?_,update_record r (iff_of_false (by decide) d)⟩
    rw [scan,Sweep.mem_guard,Sweep.mem_split]
    exact ⟨o,Or.inr (Sweep.mem_map.mpr ⟨z,y,rfl⟩)⟩

theorem scan_iff {P : (A → Bool) → Prop}
    (e : ExactTest ok B) (f : A → Program) (l : List A) (p : Program)
    (ext : ∀ z w, (∀ i ∈ l, z i = w i) → (P z ↔ P w)) :
    (∃ z ∈ scan ok f l p, P z) ↔ ∃ t, B t ∧ ∃ x, atP t x p ∧ ∃ z, Records f l t x z ∧ P z := by
  constructor
  · rintro ⟨z,h,v⟩
    obtain ⟨t,b,x,h,r⟩ := scan_sound e h
    exact ⟨t,b,x,h,z,r,v⟩
  rintro ⟨t,b,x,h,z,r,v⟩
  obtain ⟨w,g,u⟩ := scan_full e f l b h
  exact ⟨w,g,(ext z w fun i a => Bool.eq_iff_iff.mpr ((r i a).trans (u i a).symm)).mp v⟩

end
end RealEngine
#print axioms RealEngine.scan_iff

