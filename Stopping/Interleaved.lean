import PrefixShift

/-! # One recoding for a uniformly computable sequence of points

Even positions diagonalize against the named points. Odd positions
carry the old path. A finite delay hides any requested bounded window
of direct forbidden-string queries.
-/
open NeuralCode Nat.Partrec RealDec PositiveInfo PathCodes RealizationDegrees
open scoped Classical
noncomputable section
namespace Interleaved

def odd (g : ℕ → Bool) (j : ℕ) := g (2*j+1)
def data (L : List Bool) :=
  (List.range (L.length / 2)).map (fun j => L.getD (2*j+1) false)

theorem data_pr : Primrec data := by
  have l := Primrec.nat_div.comp (Primrec.list_length (α := Bool)) (Primrec.const 2)
  exact Primrec.list_map (RatTest.rangeP l) (Primrec₂.mk
    ((Primrec.list_getD false).comp Primrec.fst (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))))

theorem at_initial (g : ℕ → Bool) {j m : ℕ} (h : j < m) :
    (PathCodes.initial g m).getD j false = g j := by
  unfold PathCodes.initial
  rw [history_read h,history_length]

theorem project (g : ℕ → Bool) (n : ℕ) :
    data (PathCodes.initial g n) = PathCodes.initial (odd g) (n/2) := by
  unfold data
  rw [initial_length,initial_eq (odd g)]
  apply List.ext_getElem
  · simp
  intro j _ h
  rw [List.length_ofFn] at h
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn,at_initial g (by omega)]
  rfl

variable (G : ℕ × ℕ → Bool) (K : ℕ)

def good (i : ℕ) (L : List Bool) :=
  L.length ≤ K ∨
    (∀ j < L.length / 2, G (j,2*j) ≠ L.getD (2*j) false) ∧
    DelayedTree.node i 0 (data L) = true

def weave (g : ℕ → Bool) (n : ℕ) :=
  if n % 2 = 0 then !(G (n/2,2*(n/2))) else g (n/2)

theorem paths (i : ℕ) (g : ℕ → Bool) :
    PathCodes.Path (good G K i) g ↔
      (∀ j, G (j,2*j) ≠ g (2*j)) ∧ PathCodes.Path (allowedAt i) (odd g) := by
  rw [← DelayedTree.same_paths i 0]
  have step (n : ℕ) (l : K < 2*n) (a : PathCodes.Path (good G K i) g) :
      (∀ j < n, G (j,2*j) ≠ g (2*j)) ∧
      DelayedTree.node i 0 (PathCodes.initial (odd g) n) = true := by
    have b := a (2*n)
    rw [good,initial_length,project,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at b
    obtain ⟨f,h⟩ := b.resolve_left (not_le.mpr l)
    exact ⟨fun j q => by simpa only [at_initial g (show 2*j < 2*n by omega)] using f j q,h⟩
  constructor
  · intro a
    constructor
    · intro j
      exact (step (j+K+1) (by omega) a).1 j (by omega)
    intro n
    have b := (step (n+K+1) (by omega) a).2
    have t := DelayedTree.hereditary _ _ _ b n
    rwa [show (PathCodes.initial (odd g) (n+K+1)).take n = PathCodes.initial (odd g) n
      from take_history (by omega)] at t
  rintro ⟨e,p⟩ n
  rw [good,initial_length,project]
  refine Or.inr ⟨fun j h => ?_,p _⟩
  rw [at_initial _ (by omega)]
  exact e _

theorem weave_ok (i : ℕ) {g} (h : PathCodes.Path (allowedAt i) g) :
    PathCodes.Path (good G K i) (weave G g) := by
  rw [paths]
  have eq : odd (weave G g) = g := by
    funext j
    simp only [odd,weave,show (2*j+1)%2 ≠ 0 by omega,if_false,show (2*j+1)/2 = j by omega]
  rw [eq]
  exact ⟨fun j => by simp [weave],h⟩

theorem palette (c : Computable G) {A : ℕ → Prop} {g} (a : Palette A g) :
    Palette A (weave G g) := by
  have d := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  have t : Palette A (fun n => G (n/2,2*(n/2))) := by
    intro b
    exact Pos.re (FieldProgram.cpPre (Primrec.eq (α := Bool)).computablePred
      ((c.comp (d.pair (Primrec.nat_mul.comp (Primrec.const 2) d)).to_comp).pair
        (Computable.const b))).to_re
  exact Palette.select (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
    (Primrec.const 0)) (t.map Bool.not) (a.pre d)

theorem spectrum (c : Computable G) (i : ℕ) (Y : ℕ → ℕ) :
    ComputesBranch Y (good G K i) ↔ ComputesBranch Y (allowedAt i) := by
  rw [← branch_oracle,← branch_oracle]
  constructor
  · rintro ⟨g,p,q⟩
    exact ⟨_,((paths _ _ _ _).mp p).2,q.pre (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))⟩
  rintro ⟨g,p,q⟩
  exact ⟨_,weave_ok G K _ p,palette G c q⟩

theorem enumerable (c : Computable G) :
    REPred (fun z : ℕ × List Bool => ¬good G K z.1 z.2) := by
  have e : REPred (fun z : (ℕ × ℕ) × Bool => G z.1 = z.2) :=
    (FieldProgram.cpPre (Primrec.eq (α := Bool)).computablePred
      ((c.comp Computable.fst).pair Computable.snd)).to_re
  obtain ⟨q,r,b⟩ := GridCode.Board.Check.approx e
  have l := Primrec.snd (α := ℕ) (β := List Bool)
  have t := Primrec.list_length.comp l
  have a := Primrec.fst (α := ℕ × List Bool) (β := ℕ)
  have k := Primrec.snd (α := (ℕ × List Bool) × ℕ) (β := ℕ)
  have m := Primrec.nat_mul.comp (Primrec.const 2) k
  have u := (Primrec.list_getD false).comp (l.comp (a.comp Primrec.fst)) m
  have d := RatTest.bex (p := fun z j => q ((j,2*j),z.1.2.getD (2*j) false) z.2)
    (RatTest.rangeP ((Primrec.nat_div.comp t (Primrec.const 2)).comp a))
    (r.comp ((k.pair m).pair u) (Primrec.snd.comp Primrec.fst))
  have id : Primrec (fun z : ℕ × List Bool => Nat.pair z.1 0) :=
    (Primrec₂.mk (show Primrec (fun z : ℕ × ℕ => Nat.pair z.1 z.2) from Primrec.encode)).comp
      Primrec.fst (Primrec.const _)
  have f := DelayedTree.prim.comp ((id.pair (data_pr.comp l)).comp a)
  have h := (Primrec.nat_lt.comp (Primrec.const K) (t.comp a)).and (d.or f.not)
  apply (ConvexRecognition.semi h.computablePred).of_eq
  intro z
  simp only [DelayedTree.accepts,Nat.unpair_pair,List.mem_range,good,not_or,not_le,not_and_or,
    not_forall,not_not]
  constructor
  · rintro ⟨t,h,(⟨j,p,v⟩|w)⟩
    · exact ⟨h,Or.inl ⟨j,p,(b _).mpr ⟨t,v⟩⟩⟩
    exact ⟨h,Or.inr w⟩
  rintro ⟨h,⟨j,p,v⟩|w⟩
  · obtain ⟨t,y⟩ := (b ((j,2*j),z.2.getD (2*j) false)).mp v
    exact ⟨t,h,Or.inl ⟨j,p,y⟩⟩
  exact ⟨0,h,Or.inr w⟩

def sample (j : ℕ) := PathCodes.initial (fun n => G (j,n)) (2*(j+K+1))

theorem sample_comp (c : Computable G) : Computable (sample G K) := by
  let step := fun j (a : ℕ × List Bool) => a.2 ++ [G (j,a.1)]
  have cs : Computable₂ step :=
    Computable₂.mk (Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (Computable.list_cons.comp (c.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
        (Computable.const [])))
  have n := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const K)))
  apply (Computable.nat_rec n.to_comp (Computable.const []) cs).of_eq
  intro j
  unfold sample
  change Nat.rec (motive := fun _ => List Bool) ([] : List Bool) (fun y IH => step j (y,IH)) (2*(j+K+1)) = _
  generalize 2 * (j+K+1) = m
  induction m with
  | zero => rfl
  | succ m ih => rw [initial_succ,← ih]

theorem missing (i j : ℕ) : ¬good G K i (sample G K j) := by
  unfold good sample
  rw [initial_length]
  rintro h
  have w := (h.resolve_left (by omega)).1 j (by omega)
  rw [at_initial _ (by omega)] at w
  exact w rfl

theorem uniform_time (c : Computable G) {r : ℕ → ℕ} (p : Primrec r)
    (q : ∀ i, allowedAt (r i) = good G K i) :
    ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ i j t, N (i,j) ≤ t →
      Code.evaln t (parseN (r i)) (packN (sample G K j)) ≠ Option.none := by
  let P := fun x : ℕ × ℕ => fun t =>
    Code.evaln t (parseN (r x.1)) (packN (sample G K x.2)) ≠ Option.none
  have f := Computable.fst (α := ℕ × ℕ) (β := ℕ)
  have d := (parseN_pr (A := Code)).to_comp.comp (p.to_comp.comp (Computable.fst.comp f))
  have l := Primrec.encode.to_comp.comp ((sample_comp G K c).comp (Computable.snd.comp f))
  have a := Code.primrec_evaln.to_comp.comp ((Computable.snd.pair d).pair l)
  have fast : ComputablePred (fun z : (ℕ × ℕ) × ℕ => P z.1 z.2) :=
    FieldProgram.cpPre (Primrec.eq (α := Option ℕ)).not.computablePred (a.pair (Computable.const Option.none))
  have ex (x : ℕ × ℕ) : ∃ n, P x n := by
    have h := missing G K x.1 x.2
    rw [← q,allowedAt,not_not] at h
    obtain ⟨y,z⟩ := Part.dom_iff_mem.mp h
    obtain ⟨t,w⟩ := Code.evaln_complete.mp z
    exact ⟨t,Option.ne_none_iff_exists'.mpr ⟨y,w⟩⟩
  refine ⟨_,Computable.find (P := P) fast ex,fun i j t b => ?_⟩
  obtain ⟨y,h⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec (ex (i,j)))
  exact Option.ne_none_iff_exists'.mpr ⟨y,Code.evaln_mono (x := y) b h⟩

/-- One compiler for a whole computable list. The bound is uniform in
the input and the requested point. No maximum over all points is asserted. -/
theorem avoid_sequence (c : Computable G) :
    ∃ (r : ℕ → ℕ) (N : ℕ × ℕ → ℕ), Primrec r ∧ Computable N ∧ ∀ i,
      ((∃ g, Branch (allowedAt (r i)) g) ↔ ∃ g, Branch (allowedAt i) g) ∧
      (∀ Y, ComputesBranch Y (allowedAt (r i)) ↔ ComputesBranch Y (allowedAt i)) ∧
      (∀ L, L.length ≤ K → allowedAt (r i) L) ∧
      ∀ j t, N (i,j) ≤ t →
        Code.evaln t (parseN (r i)) (packN (sample G K j)) ≠ Option.none := by
  obtain ⟨r,p,q⟩ := indices_of_family (P := good G K) (enumerable G K c)
  obtain ⟨N,b,u⟩ := uniform_time G K c p q
  refine ⟨r,N,p,b,fun i => ?_⟩
  rw [q]
  refine ⟨?_,spectrum G K c i,fun _ l => Or.inl l,u i⟩
  simp only [← branch_iff]
  exact ⟨fun ⟨g,h⟩ => ⟨_,((paths G K i g).mp h).2⟩,fun ⟨_,h⟩ => ⟨_,weave_ok G K i h⟩⟩

#print axioms paths
#print axioms spectrum
#print axioms enumerable
#print axioms uniform_time
#print axioms avoid_sequence
end Interleaved

/- Bounded executable checks for the two front ends. Code.zero
terminates immediately on input 0 with a positive time budget. -/
section
open RealDec Nat.Partrec
#guard DelayedTree.node (packN Code.zero) 2 [true,true]
#guard !(DelayedTree.node (packN Code.zero) 2 [true,true,true])
#guard PrefixShift.marker (fun _ : Fin 1 => fun _ => true) 2 == [false,false,false,false]
#guard PrefixShift.check [false,false,false,false] (packN Code.zero) [true,true]
#guard !(PrefixShift.check [false,false,false,false] (packN Code.zero) [true,true,true,true])
#guard PrefixShift.check [false,false,false,false] (packN Code.zero) [false,false,false,false]
#guard !(PrefixShift.check [false,false,false,false] (packN Code.zero) [false,false,false,false,true])
end
