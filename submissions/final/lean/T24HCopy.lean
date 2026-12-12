/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): what an accepting T24
  shape-B history gives each copy (the per-copy inputs of PR #78's `NodeB.nodeB` at T24).

  * `wire_view24`: copy `t`'s wiring relation on its view (PR #78's `wire_view`), from `TGoodB`'s.
  * **`extB24_copies`**: from the T24 extraction predicate `Lvm6.VB.T24H.ExtB (iBfast24 Ti x) h` (and the start-up
    facts `capInB24`, `Ti.mbT = mbTOf24 P wa wv`, `P.sb = sbC`): the extracted stack `pick6 IDB h = q`, a `p_B` of
    length `phiVarsE`, `acc_A` true, and for each copy `t < 2` the view's T24 sponge relation `SGood24`, its wiring
    relation, and the `hbus` premise of Codex's `readdOk_of_chk24` (`hbus_view24`). These are PR #78's `copyAcc`
    inputs at T24 (`ReaddOk` from `readdOk_of_chk24`), i.e. what `nodeB24` passes to a T24 `copyAcc24`.

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24HCert

set_option autoImplicit false

namespace Lvm6.NodeB.T24H

open RecursionFast Lvm LeanVM.Protocol LeanVM.Parameters Lvm6.Ty Lvm6.Node.Mb
open LeanVM.Protocol.Compile (Ev)
open Lvm6.Node.T24 (seedBlocks24 capTaus24 mbTOf24 streamIdx24 recOff24)
open Lvm6.V.T24B (capInB24)
open Lvm6.Ty.TInst6 (comCell)

/-- Copy `t`'s wiring relation on its view (PR #78's `wire_view` at T24). -/
theorem wire_view24 {Ti : TInst6} {pwA : ℕ → FK} {pwB : E2 → ℕ → FK} {pB : List E2} {q : Stack}
    (hW : ∀ t < 2, WiringRelE Ti.Q Ti.lay (PhB.T24H.zzB Ti pwA pwB pB (PhB.toPairBS q) t))
    {t : ℕ} (ht : t < 2) :
    WiringRelE Ti.Q Ti.lay (Ti.zOf L6 (PhB.pwOfB Ti pwA pwB pB t)
      (PhB.T24H.toPairB24 (viewB24 t q)).1 (PhB.T24H.toPairB24 (viewB24 t q)).2) := by
  have := hW t ht
  unfold PhB.T24H.zzB PhB.T24H.pOfB at this
  have e : PhB.toPairBS q = toPairB q := rfl
  rwa [e, NodeB.R11F.view_sOfB24 ht] at this

/-- **What an accepting T24 shape-B history gives each copy** (the inputs of PR #78's `copyAcc` at T24). -/
theorem extB24_copies {Ti : TInst6} {x : Hdr} {h : List Ev}
    (hE : VB.T24H.ExtB (V.T24B.iBfast24 Ti x) h) (P : MbPar) (wa wv : ℕ → ℕ) (hT : Ti.mbT = mbTOf24 P wa wv)
    (hsb : P.sb = Lvm6.Node.Dep.sbC) (hG : capInB24 Ti = true) :
    ∃ q ∈ Whir.IDBc.cands h, X.pick6 Whir.IDB h = q ∧ ∃ pB : List E2, pB.length = phiVarsE ∧
      PhB.AccOkA Ti (V.accFix x) ∧ ∀ t < 2,
        SP.SGood24 (viewB24 t q) ∧
        WiringRelE Ti.Q Ti.lay (Ti.zOf L6 (PhB.pwOfB Ti (V.T24B.iBfast24 Ti x).pwA ((V.T24B.iBfast24 Ti x).pwB pB) pB t)
          (PhB.T24H.toPairB24 (viewB24 t q)).1 (PhB.T24H.toPairB24 (viewB24 t q)).2) ∧
        (∀ k (hk : k < capTaus24.length), ∀ y < 2 ^ capTaus24[k],
          ∃ i, ∃ hi : i < seedBlocks24.length, ∃ x' < 2 ^ mbBlk6,
            comCell L6 (colOf 24 (viewB24 t q)) (colOf 18 fun n ↦ viewB24 t q (recOff24 + n)) false
                (alignW P capTaus24[k] (wa k) + y) =
              FK.toBF64 (FK.x ^ (P.sb + 2 ^ mbBlk6 * seedBlocks24[i] + 1 * x')) ∧
            comCell L6 (colOf 24 (viewB24 t q)) (colOf 18 fun n ↦ viewB24 t q (recOff24 + n)) false
                (alignW P capTaus24[k] (wv k) + y) =
              comCell L6 (colOf 24 (viewB24 t q)) (colOf 18 fun n ↦ viewB24 t q (recOff24 + n)) false
                (streamIdx24 (2 ^ mbBlk6 * seedBlocks24[i]) + x')) := by
  obtain ⟨hp, q, hq, pB, hlen, hS, ⟨_hτ, hW, hM⟩, hA⟩ := hE
  refine ⟨q, hq, Cert.pick6_eq (I := Whir.IDBc) hp hq, pB, hlen, hA, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · exact NodeB.R11F.sGood24_view hS ht
  · exact wire_view24 hW ht
  · exact PhBTab.T24H.hbus_view24 Ti P wa wv hT hsb hG ht q hM

end Lvm6.NodeB.T24H
