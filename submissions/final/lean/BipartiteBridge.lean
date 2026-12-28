-- Shared chain indices and log separation for the packed extractor.
import BipartiteRead
import BipartiteVReplay
import Lvm6XBHist
import CombinedEnd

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

/-- Exact FS chain position of the bind (`.smp`) query immediately following commitment `i ∈ {0, 1, 2}`
at Step-16 `1-SP` (`T0-3L-S6D4-Mid`, `M_32 = 21`, `nChB = 324`). -/
def sepChainIdx : ℕ → ℕ
  | 0 => 2
  | 1 => 237
  | _ => 283

end Lvm6.BipBridge
