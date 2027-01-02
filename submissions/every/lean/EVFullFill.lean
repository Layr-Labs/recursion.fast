import EVFillWire
import SmallCapsMsg2

set_option autoImplicit false
set_option maxRecDepth 24000

namespace EVFullFill

open Lvm6 Lvm6.X EVFill2 EVFillWire
open Multiproof.SmallCaps2 (vS2)

theorem messages_match : Multiproof.SmallCaps2.msgs2 = EvChain.msgs2 := rfl

theorem scan_targets : Multiproof.SmallCaps2.nCh2 = EvChain.chainCut2 := by
  change Multiproof.SmallCaps2.msgs2.length + 1 = EvChain.chainCut2
  rw [messages_match]
  exact EvChain.counts.1

theorem scan_limited {i : Nat} (h : i < EvChain.chainCut2) :
    i < Multiproof.SmallCaps2.nCh2 := by rw [scan_targets]; exact h

def sourceList : List Src :=
  srcsOp (V.capOfL vS2.levs) (V.occL vS2.levs)
    (fun i => (vS2.levs.getD i default).t) [] (V.widths vS2.sched)
    (V.hdrLen vS2) 1 (opsOf vS2.levs vS2.sched)

theorem sources_match : sourceList = allSrc := rfl

theorem source_extent : sourceList.length = (opsOf vS2.levs vS2.sched).length := by
  unfold sourceList
  exact length_srcsOp _ _ _ _ _ _ _ _

theorem requestLo (start : Nat) (hs : start = 4127) :
    reqs2L.all (fun r => decide (start ≤ r.1)) = true := by
  rw [hs]
  decide +kernel

theorem requestOK (xs : List Src) (start n : Nat) (hs : start = 4127)
    (hd : xs.drop start = fillSources2) (hn : n = 1106) :
    reqs2L.all (fun r => srcOKAt 156920 n (xs.getD r.1 default)) = true := by
  rw [all_getD_drop xs default start (srcOKAt 156920 n) reqs2L (requestLo start hs), hd, hs, hn]
  decide +kernel

theorem requests_valid :
    expected.all (fun r => srcOKAt 156920 Multiproof.SmallCaps2.nCh2
        (sourceList.getD r.1 default)) = true := by
  rw [sources_match, fill_checks.2.2.2.1]
  exact requestOK allSrc startEV _ fill_checks.1 fill_checks.2.1 scan_targets

def actualCopies : List (Bool × Nat × Nat) :=
  expected.flatMap (fun r => cpOf (sourceList.getD r.1 default) r.2)

theorem deployed_map : actualCopies.map relocated = copiesEV := by
  unfold actualCopies
  rw [sources_match, fill_checks.2.2.2.1,
      flatMap_getD_drop allSrc default startEV cpOf reqs2L (requestLo startEV fill_checks.1),
      fill_checks.2.1]
  exact relocated_ok.1

theorem copy_checks :
    copiesEV.all (cpOK 33554432 67108864) = true ∧
    sortedLt (copiesEV.map fun e => e.2.2) = true ∧
    copiesEV.length = 54 ∧ reqs2L.length = 27 := by decide +kernel

theorem fill_checked :
    (actualCopies.map relocated).all (cpOK 33554432 67108864) = true ∧
    ((actualCopies.map relocated).map (fun e => e.2.2)).Nodup ∧
    expected.all (fun r => srcOKAt 156920 Multiproof.SmallCaps2.nCh2
        (sourceList.getD r.1 default)) = true ∧
    sourceList.length = (opsOf vS2.levs vS2.sched).length ∧
    actualCopies.length = 54 ∧ expected.length = 27 := by
  have hl := congrArg List.length deployed_map
  rw [List.length_map] at hl
  rw [deployed_map]
  refine ⟨copy_checks.1, relocated_ok.2.2.1, requests_valid, source_extent,
    hl.trans copy_checks.2.2.1, ?_⟩
  rw [fill_checks.2.2.2.1]
  exact copy_checks.2.2.2

end EVFullFill
