import G3C24NodeRuns
import G3C24Integration
import Lvm6NodeFinD
import Lvm6Cert

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 250000

namespace Lvm6.Node.T24

open RecursionFast Lvm Lvm.FS Lvm.Replay Lvm.T Lvm.Typed Lvm.QSig Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har
open LeanVM.Parameters
open Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.Split24 Lvm6.Ty
open Lvm6.V.T24 (shV24)
open Lvm6.V.T24N

theorem instPw24 (Ti : TInst6) (x : Hdr) :
    (instN Ti x).2.1 = pwOf Ti (Lvm6.hdrBytes x) := by
  rw [instN, Cert.pwOfW_eq, Cert.pwOfA_toArray]

theorem staticFactsOk24 {Ti : TInst6} {P : V.PT} (h : StaticFacts24 Ti P) : Ti.Ok :=
  ⟨h.layout, h.one⟩

theorem headerBytes_native24 (π : ByteArray) :
    V.hdrBytes P17T24 π = (Lvm.Replay.bl π).take (V.hdrLen shV24) :=
  V.hdrBytes_eq P17T24 π

theorem nodePub24 {Ti : TInst6} {P : V.PT} (h : StaticFacts24 Ti P) : PubCells Ti := by
  have hn := h.nodeLayout
  simp only [nodeLayB3T24, Bool.and_eq_true] at hn
  exact pubCellsB_sound h.layout hn.1.1.1.2

theorem nodeZero24 {Ti : TInst6} {P : V.PT} (h : StaticFacts24 Ti P) (pw : ℕ → FK) (q : Stack) :
    (memTi Ti L6 pw (toPair24 q)).k zC = 0 := by
  have hn := h.nodeLayout
  simp only [nodeLayB3T24, Bool.and_eq_true] at hn
  have hc : Ti.lay.cst = cstOf6T24 := of_decide_eq_true hn.1.1.1.1.2
  change (Ti.lay.cst? zC).getD _ = 0
  unfold Lay.cst?
  rw [hc, cstOf6T24]
  have hf : decide (zC ≤ zC ∧ zC < zC + ([0] : List FK).length) = true := by decide
  rw [List.find?_cons_of_pos (p := fun r : ℕ × List FK => decide (r.1 ≤ zC ∧ zC < r.1 + r.2.length))
    (a := (zC, [0])) hf]
  rfl

#print axioms nodePub24
#print axioms nodeZero24

end Lvm6.Node.T24
