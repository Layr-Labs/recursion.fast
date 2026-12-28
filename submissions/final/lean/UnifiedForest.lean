import SparsePack006
import SparsePack000

namespace Packed674.FiatShamir
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
open Lvm6.Inner4Ary.Whir4Ext
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal

abbrev Pair := Hdr4 × Hdr4

def seedPair (hdr : ByteArray) : Pair :=
  let h : Unified.Header := ⟨Unified.readDigestAt hdr 8, Unified.readDigestAt hdr 40,
    Unified.readDigestAt hdr 72, hdr⟩
  (Unified.nodeHeader h, Unified.treeHeader h)

noncomputable def argument (_b : ℕ) (x : Pair) := Unified.program x.1 x.2

noncomputable def argumentSpec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (b : ℕ) (x : Pair) :
    Spec (argument b x) (fun h => h = [])
      (fun ok h => ok = true → Unified.recovered x.1 x.2 h ∧ Unified.descentEvidence h) ε4 0 0 :=
  Unified.program_spec hSL hSP x.1 x.2

theorem no_grind (b : ℕ) (x : Pair) {h : List Ev}
    (hr : (argument b x).Reachable h) : grindBits h = 0 :=
  Lvm6.Whir.reach_noGrind_zero (Unified.program_noGrind x.1 x.2) [] h
    (VerifierProgram.reach_nil_iff.2 hr)

def ValidSeedHdr4 (hdr : ByteArray) (b : ℕ) (x : Pair) : Prop :=
  hdr.data.getD 7 0 = 50 ∧ hdr.size = Unified.headerBytes ∧ b = 0 ∧ x = seedPair hdr

noncomputable abbrev terminalFormat : TranscriptFormat where
  Header := Pair
  program := argument
  postcondition := fun _ x h => Unified.recovered x.1 x.2 h ∧ Unified.descentEvidence h
  spec := argumentSpec
  noGrind := no_grind
  valid := ValidSeedHdr4
  tag := 50
  seedTag := fun h => h.1
  schedule := fun _ => Unified.schedule
  seedEven := by
    intro hdr b x h
    rw [h.2.1]
    decide
  unique := by
    intro hdr b x b' x' h h'
    exact ⟨h.2.2.1.trans h'.2.2.1.symm, h.2.2.2.trans h'.2.2.2.symm⟩

abbrev NI4 := Transcript.NI4 terminalFormat
abbrev IsNode4 := Transcript.IsNode4 terminalFormat

noncomputable abbrev jointPotential := Transcript.potential terminalFormat

theorem jointPotential_empty : jointPotential [] = 0 := Transcript.potential_empty terminalFormat

theorem jointPotential_step (L : Log) (q : ByteArray) (hl : L.length < logCap) (hb : ¬ FullBad4 L)
    (small : jointPotential L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, jointPotential (L ++ [(q, a)]) ≤ (jointPotential L + ε4_nn) * 2 ^ 256 :=
  Transcript.potential_step terminalFormat L q hl hb small hq

end Packed674.FiatShamir
