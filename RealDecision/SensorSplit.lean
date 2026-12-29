import EffectiveBoard

/-! # Persistent disagreement of two geometric progressions

The board has one live lane. The probes for constantly 0 and constantly
1 have different compulsory signals. On the live lane at least one of
these signals must be absent, according to the stabilized bit. -/
open Filter GridCode GridCode.Board GridCode.Tape Nat.Partrec
open scoped Classical
noncomputable section
namespace EffectiveBoard.Kit
variable (u : Kit) (a : PartialRun u.k u.law)

def constID (v : ℕ) := Encodable.encode (Code.const v)

theorem constant_signal (v : ℕ) : ∀ᶠ t in atTop,
    signal (decide (v=0)) ((xyz (constID v) 0 t 0,xyz (constID v) 0 t 1),
      xyz (constID v) 0 t 2) := by
  have h : v ∈ (program (constID v)).eval 0 := by
    rw [program,constID,CEBalls.full,Code.eval_const]
    exact Part.mem_some _
  obtain ⟨n,hn⟩ := Code.evaln_complete.mp h
  filter_upwards [eventually_ge_atTop n] with t ht
  simp [signal,xyz,Option.mem_def.mp (Code.evaln_mono ht hn)]

theorem probes : ∀ᶠ t in atTop,
    u.a.o (u.atCell a (constID 0) 0 t).1 ∧ u.b.o (u.atCell a (constID 1) 0 t).2.1 := by
  have ca := u.copied a u.a.r Prod.fst a.init.1 (fun _ _ _ h => h.1) u.smallA
  have cb := u.copied a u.b.r (fun z => z.2.1) a.init.2 (fun _ _ _ h => h.2.1) u.smallB
  filter_upwards [constant_signal 0,constant_signal 1] with t h k
  have r := u.a.force _ ca (xyz (constID 0) 0 t) h
  have s := u.b.force _ cb (xyz (constID 1) 0 t) k
  rw [u.coordinate] at r s
  exact ⟨r,s⟩

/-- One fixed output test separates two rows for all large times. -/
theorem split_signal {e : ℕ} (goal : u.law.goal (a.val (u.k 0 ^ e)))
    (tail : ∀ᶠ n in atTop, Reach u.k n → ¬u.bad (a.val n)) :
    ∃ j : ℕ, ∃ o : u.T → Prop, ∀ᶠ t in atTop,
      o (u.atCell a j 0 t) ∧ ¬o (u.atCell a e 0 t) := by
  obtain ⟨k,hk⟩ := u.startLive a goal tail
  by_cases b : u.bit (u.atCell a e 0 k)
  · refine ⟨constID 1,fun z => u.b.o z.2.1,?_⟩
    filter_upwards [u.probes a,eventually_ge_atTop k] with t h le
    obtain ⟨lane,live,w⟩ := u.persist a (hk 0) le
    exact ⟨h.2,fun s => (u.up a e 0 t).2.2.2.2.2 lane live |>.2 s (w.mp b)⟩
  refine ⟨constID 0,fun z => u.a.o z.1,?_⟩
  filter_upwards [u.probes a,eventually_ge_atTop k] with t h le
  obtain ⟨lane,live,w⟩ := u.persist a (hk 0) le
  exact ⟨h.1,fun s => b (w.mpr (((u.up a e 0 t).2.2.2.2.2 lane live).1 s))⟩

#print axioms split_signal
end EffectiveBoard.Kit
end
