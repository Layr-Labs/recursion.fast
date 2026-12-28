import PrivateRoot

namespace Packed674.Columns14.Tagged
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
open Unified.Emit
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

def trial_terminal : XIR :=
  trial_indexed (trial_ingest (Input.stagedSetup (bitPrepare (.seq setLimits SharedChain.stage)))) Install.finish

theorem private_setup (i : Fin 3) :
    let p := Input.stagedSetup (bitPrepare (.seq setLimits SharedChain.stage)) i
    SafeStage p ∧ hasOut p = false := by
  let pre := bitPrepare (.seq setLimits SharedChain.stage)
  have st : SafeStage (pre i) ∧ hasOut (pre i) = false := by
    obtain ⟨a,b,_⟩ := setLimits_static 0
    obtain ⟨c,d,_⟩ := SharedChain.stage_static
    obtain ⟨e,f,_⟩ := bitInputs_static i 0
    unfold pre bitPrepare
    split
    · exact ⟨(a.seq c).seq e,by simp [hasOut,b,d,f]⟩
    · exact ⟨e,f⟩
  unfold pre at st
  exact ⟨st.1.seq (Input.rebuild_static i 0).1, by
    simp only [Input.stagedSetup, hasOut, st.2, (Input.rebuild_static i 0).2.1, Bool.or_self]⟩

-- Keep arithmetic on the component bounds independent of the program trees.
private theorem setup_bound (f : XIR → ℕ) (seq : ∀ p q, f (.seq p q) = f p + f q + 1)
    {lim scan input low top : ℕ}
    (hl : f setLimits ≤ lim) (hs : f SharedChain.stage ≤ scan)
    (hi : ∀ i, f (bitInputs i) ≤ input)
    (ha : f (Input.rebuild 0) ≤ low) (hb : f (Input.rebuild 1) ≤ low)
    (hc : f (Input.rebuild 2) ≤ top) :
    let setup := Input.stagedSetup (bitPrepare (.seq setLimits SharedChain.stage))
    f (setup 0) + f (setup 1) + f (setup 2) ≤
      (input + low + 1) + (input + low + 1) + (lim + scan + 1 + input + 1 + top + 1) := by
  simp only [Input.stagedSetup, bitPrepare, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, seq]
  have add {a b c d : ℕ} (h : a ≤ b) (k : c ≤ d) : a + c + 1 ≤ b + d + 1 :=
    Nat.succ_le_succ (Nat.add_le_add h k)
  exact Nat.add_le_add (Nat.add_le_add (add (hi 0) ha) (add (hi 1) hb))
    (add (add (add hl hs) (hi 2)) hc)

theorem trial_resources : TerminalOk trial_terminal ∧ sizeIR trial_terminal ≤ 793000 := by
  refine trial_probe_resources _ _ (fun i => (private_setup i).1) (fun i => (private_setup i).2)
    (Install.finish_static 0).1 (fun t => (Install.finish_static t).2.1) ?_ ?_
  · have top : sizeIR (Input.rebuild 2) ≤ 16730 := (Input.build_static 2 0).2.2.2.1
    have h := setup_bound sizeIR (fun _ _ => rfl) (setLimits_static 0).2.2.1
      SharedChain.stage_static.2.2.1 (fun i => (bitInputs_static i 0).2.2.1)
      (Input.rebuild_static 0 0).2.2.1 (Input.rebuild_static 1 0).2.2.1 top
    exact (Nat.add_le_add h (Install.finish_static 0).2.2.1).trans (by decide)
  · intro t
    have h := setup_bound (fun p => Lvm.X.cost p t) (fun _ _ => rfl)
      (setLimits_static t).2.2.2 (SharedChain.stage_static.2.2.2 t)
      (fun i => (bitInputs_static i t).2.2.2)
      (Input.rebuild_static 0 t).2.2.2 (Input.rebuild_static 1 t).2.2.2
      (Input.rebuild_static 2 t).2.2.2
    exact (Nat.add_le_add h (Install.finish_static t).2.2.2).trans (by omega)

/-- Resource certificate on the full contract input domain, independent of
the semantic recovery proof on accepting logs. -/
theorem trial_computes (outside : Digest → Proof → Log → Option Wit) :
    Computes (Unified.Machine.machine trial_terminal) (Unified.Machine.E trial_terminal outside) XB.fuel6B :=
  Unified.Machine.computes trial_terminal trial_resources.1 outside

-- Reuse the checked normalization and emission sizes across the three layers.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem private_size : sizeIR trial_terminal = 466350 := by
  have norm (k : Fin 3) : sizeIR (normalization k) = 69120 :=
    (normalization_static k 0).2.2.2.1
  have seq (a b : XIR) : sizeIR (.seq a b) = sizeIR a + sizeIR b + 1 := rfl
  simp only [trial_terminal, trial_indexed, trial_pipeline, trial_level, indexedIngest,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte,
    trial_ingest, Input.stagedSetup, Input.rebuild, lower, Install.finish, finishUsing,
    seq, norm, measured.1]
  decide +kernel

theorem private_program_size : (Unified.Machine.machine trial_terminal).body.size ≤ progCap :=
  Unified.Machine.program_size trial_terminal (by rw [private_size]; decide)

theorem private_program_words :
    (Unified.Machine.machine trial_terminal).body.size = 1027085 := by
  rw [Unified.Machine.program_words, private_size]
end Packed674.Columns14.Tagged
