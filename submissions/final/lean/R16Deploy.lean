-- R16 deployment boundary. Uses R14Node's actual circuit, program and 76+32 tables.
-- Static checks are propositions from the success branch, never an evaluation oracle.
import R15Copy
import R16Data
import R16Tiles
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace Lvm6.H19.Deploy
open RecursionFast Lvm Lvm.Loop Lvm.Typed Lvm6.Node.Dep Lvm6.Node.R14
open Lvm6.Node.Mb

structure Payload where
  lay : Lay
  pt : V.PT

def decode (lh ph : String) : Option Payload :=
  (LayData.LayP.ofHex lh).map fun p => ⟨layOfP24 p, V.PT.ofHex ph⟩

def actual := decode Data19.layout Data19.classes

def Payload.ti (d : Payload) := tiOfLM24 d.lay (progMbT24 d.lay)

def ptrOK (l : Lay) : Bool :=
  let p := pSF24 l ⟨nK, 0⟩
  decide (p.k = 1681612 ∧ p.e = 0)

def baseOK (d : Payload) : Bool :=
  ptrOK d.lay && staticOkT24 d.ti d.pt

theorem bound (d : Payload) (ok : baseOK d = true) :
    StaticFacts24 d.ti d.pt ∧ pSF24 d.lay ⟨nK, 0⟩ = ⟨1681612, 0⟩ := by
  obtain ⟨hp, hg⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨staticOkT24_sound _ _ _ hg, ?_⟩
  unfold ptrOK at hp
  cases h : pSF24 d.lay ⟨nK, 0⟩
  simp [h] at hp
  obtain ⟨rfl,rfl⟩ := hp
  rfl

theorem cached_sig (d : Payload) (ok : baseOK d = true) :
    soOf24 d.lay = (Q.qsig6 sigI sigIl sbC ⟨1681612, 0⟩).1 := by
  rw [soOf24, (bound d ok).2]

theorem seeds_in_trace : seedBlocks24.all (fun i => decide (i < 4352)) = true := by decide +kernel

def eval (d : Payload) := V.Tiles.fast d.pt ((V.Tiles.prepare d.pt).map V.Tiles.speed)

theorem eval_eq (d : Payload) : eval d = d.pt.eval8 :=
  V.Tiles.fast_eq d.pt

#print axioms bound
#print axioms cached_sig
#print axioms seeds_in_trace
#print axioms eval_eq
end Lvm6.H19.Deploy
