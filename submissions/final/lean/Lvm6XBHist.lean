import LvmXOut
import PackedBundle0131
import CombinedEnd
import PackedBundle0123Part1
import BipartitePotential
section
set_option autoImplicit false
namespace Lvm6.XB
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open Lvm6.X
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open Lvm6.Subfield32.Snd (schemeB16 atS_schemeB16)
open Multiproof.TruncatedMerkle
section Sch
variable (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
def srcsB : List Src :=
  srcsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B)) 840 1
    (opsOf (levsB P17B) (sched6B P17B))
end Sch
end Lvm6.XB
end
section
set_option autoImplicit false
namespace Lvm6.BipBridge
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Snd (schemeB16 atS_schemeB16)
open Lvm6.Params17BS (mchgDrawC mchgDrawKq queryT)
open Lvm6.Whir (drawDig)
open scoped NNReal ENNReal
theorem notStateHit_of_notFullBad {L : Log} (h : ¬ FullBad L) : ¬ StateHit L := by
  rintro ⟨i, j, hij, hj, hs⟩
  refine not_inWins_of_not_fullBad h hij (List.getElem?_eq_getElem (by omega))
    (List.getElem?_eq_getElem hj) ?_
  unfold stateIn at hs
  split_ifs at hs with hc
  refine ⟨hc.2, 0, Lvm.FS.mem_refOffsets_zero _, by omega, ?_⟩
  have e := (Option.some.inj hs).symm
  rw [e]
  apply Vector.ext
  intro k hk
  simp [Lvm.FS.win, Lvm.FS.dg, Lvm.FS.qb]
def sepChainIdx : ℕ → ℕ
  | 0 => 2
  | 1 => 237
  | _ => 283
end Lvm6.BipBridge
end
