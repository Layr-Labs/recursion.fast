import G3R24Program
import G3R24Bits
import Lvm6NodeFinD

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

namespace Lvm6.Node.T24

open RecursionFast LeanVM.Parameters
open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.QLink Lvm.QSig
open Lvm6.Node.Dep Lvm6.Q Lvm6.QD Lvm6.BF

/-- `node6E` at the deployed cells. -/
def nB24 (lay : Lay) : BM NodeOut24 := node6EB24 (tiOf24 lay) (pubCOf lay) ainC yInC ownC ownYC gateC

/-- `Q_link`'s pointer. -/
def pL24 (lay : Lay) (p : Ptr) : Ptr := p.adv (nB24 lay p).2

/-- `Q_sig`'s pointer. -/
def pS24 (lay : Lay) (p : Ptr) : Ptr := (pL24 lay p).adv (qlink6 P6T24 opens24 lay6 (pL24 lay p)).2

/-- The `σ_leaf` copy's pointer. -/
def pY24 (lay : Lay) (p : Ptr) : Ptr := (pS24 lay p).adv ((qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) (pS24 lay p)).2

/-- CC's pointer. -/
def pC24 (lay : Lay) (p : Ptr) : Ptr := (pL24 lay p).adv (famR24 (pL24 lay p)).2

/-- **The families of the deployed circuit at their pointers.** -/
theorem famQ24_parts {c : Ctx} {M : Mem} {lay : Lay} {T : List Lvm.M3.Tab} {p : Ptr} (h : OkAt c M (famQ24 lay T) p) :
    OkAt c M (nB24 lay) p ∧ OkAt c M (qlink6 P6T24 opens24 lay6) (pL24 lay p) ∧
      OkAt c M (qsig6 sigI sigIl sbC) (pS24 lay p) ∧ OkAt c M (sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) (pY24 lay p) ∧
      OkAt c M (ccGo24 (nB24 lay p).1 lay T ccbC gateC) (pC24 lay p) := by
  obtain ⟨h1, h2⟩ := Dep.ok_bind' (m := nB24 lay) (f := fun o ↦ famR24 >>= fun _ ↦ ccGo24 o lay T ccbC gateC) h
  obtain ⟨h3, h4⟩ := Dep.ok_bind' (m := famR24) (f := fun _ ↦ ccGo24 (nB24 lay p).1 lay T ccbC gateC) h2
  obtain ⟨h5, h6⟩ := Dep.ok_bind' (m := qlink6 P6T24 opens24 lay6) (f := fun _ ↦
    (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦ sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h3
  obtain ⟨h7, h8⟩ := Dep.ok_bind' (m := qsig6 sigI sigIl sbC >>= fun _ ↦ pure ())
    (f := fun _ ↦ sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h6
  obtain ⟨h9, -⟩ := Dep.ok_bind' (m := qsig6 sigI sigIl sbC) (f := fun _ ↦ (pure () : BM Unit)) h7
  exact ⟨h1, h5, h9, h8, h4⟩

/-- **`hQ` and the `σ_leaf` signature** on the deployed circuit (CA's `childLink6`; the static facts at `P17`
discharged). The hypotheses are `childLink6`'s input facts: the stream, table and position-bit cells (`QIn6`),
the flags, the `KS` aliases and the signature bits at `Q_sig`'s pointer. -/
theorem famQ24_link {c : Ctx} {M : Mem} {lay : Lay} {T : List Lvm.M3.Tab} {p : Ptr} {ws : List Word}
    (h : OkAt c M (famQ24 lay T) p) (hin : QIn6 P6T24 opens24 lay6 ws M) (hws : 2 ^ 18 ≤ ws.length)
    {N : ℕ} (hinj : GInj N) (hN : c.cells .K ≤ N) (hNs : sbC + 2 ^ 18 ≤ N)
    (hinj' : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    (hg : M.k sigI.flag = 1) (hks : SigKSin sigI M.k)
    (hbits : SigBits sigI (qsig6 sigI sigIl sbC (pS24 lay p)).1.1 M.k)
    (hgl : M.k sigIl.flag = 1) (hksL : SigKSinC sigIl M.k)
    (hbitsL : SigBitsC sigIl (qsig6 sigI sigIl sbC (pS24 lay p)).1.2.pa M.k) :
    QLinkConcl P6T24 (digAt M.k sigI.cL) ws ∧ LaneLink6 P6T24 (digAt M.k sigI.cL) ws ∧
      ChildHdr6 (digAt M.k sigI.vk) (digAt M.k sigI.cL) (decode6 P6T24 ws) ∧
      SigOk (digAt M.k sigI.vk) (digAt M.k sigI.md) (sigAt' M.k sigI.sg) = true ∧
      SigOk (digAt M.k sigIl.vk) (traceDigest []) (sigAtP M.k sigIl.sg) = true := by
  obtain ⟨-, hL, hS, -, -⟩ := famQ24_parts h
  have hs : streamOkL6 P6T24 = true := plan24_eq.symm ▸ R8T24.streamOk_P17T24
  have ho : opensOK P6T24 opens24 = true := by rw [plan24_eq, openings24_eq]; exact R8T24.opensOK_P17T24
  have hq : qOk6 P6T24 opens24 lay6 = true := by
    rw [plan24_eq, openings24_eq]
    exact R8T24.qOk_P17T24 lay6 (by decide) (by decide) (by decide)
  have hc : 2 ≤ P6T24.length ∧ (P6T24.getD 0 default).len = 7 ∧
      152 ≤ (P6T24.getD 1 default).len ∧ 56 + (P6T24.getD 1 default).len ≤ 8 * 2 ^ lay6.m := by
    unfold P6T24 planT24
    rw [List.length_cons, List.length_cons]
    exact ⟨Nat.le_add_left 2 _, by decide, by decide, by decide⟩
  exact childLink6 hs hc.1 ho hq hin hws hinj hN hNs hL.1 hL.2 hc.2.1 hc.2.2.1 hc.2.2.2 (by decide)
    sigI_cL (by decide) hS hg hks hbits hinj' hgl hksL hbitsL

attribute [local irreducible] node6EB24 qlink6 in
theorem pSF24_parts (lay : Lay) (p : Ptr) : pSF24 lay p = pS24 lay p := by
  rw [pSF24_eq]
  unfold preSB24 pS24 pL24 nB24
  exact Ptr.adv_append _ _ _

def PowRowsHold24 (lay : Lay) (z : ℕ → FK) : Prop :=
  ∀ a ∈ powAns24, ∃ bw, ∀ r ∈ (powBlk a.2 bw a.1).rows, ARowHolds lay z 0 r

theorem powG64B24 : (P6T24.all fun e ↦ match e.k with
    | .fs _ g => decide (g ≤ 64)
    | _ => true) = true := by
  decide +kernel

theorem powG64_24 {i : ℕ} (hi : i < P6T24.length) {st g : ℕ} (hk : (P6T24.getD i default).k = .fs st g) :
    g ≤ 64 := by
  have hm : P6T24.getD i default ∈ P6T24 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have h := List.all_eq_true.mp powG64B24 _ hm
  rw [hk] at h
  exact of_decide_eq_true h

/-- **`pow` from the PoW rows**: the rows of every answer's block and the stream cells give `PowLanes6`. -/
theorem powLanes24_of_rows {lay : Lay} {z : ℕ → FK} {ws : List Word} (hrows : PowRowsHold24 lay z)
    (hstream : ∀ j < 2 ^ 18, (memOf lay z).k (sbC + j) = laneK ws j)
    (hw : hashedLen6 P6T24 ≤ 8 * ws.length) (hwl : ws.length ≤ 2 ^ 18) : PowLanes6 P6T24 ws := by
  intro i hi st g hk
  by_cases hg0 : g = 0
  · subst hg0
    exact (ws.getD _ 0).isLt
  have hmem : (sbC + Lvm6.Q.ansLane6 P6T24 i, g) ∈ powAns24 := by
    rw [powAns24, powAnsOf_eq]
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [hk]
    simp only [ite_eq_left (Nat.one_le_iff_ne_zero.mpr hg0)]
  obtain ⟨bw, hb⟩ := hrows _ hmem
  have h1 := powRange_sem lay z 0 g (powG64_24 hi hk) (fun j ↦ .word (bw + j) 0)
    (.cell ⟨.K, sbC + Lvm6.Q.ansLane6 P6T24 i + 2, []⟩) (fun j ↦ ⟨bw + j, 0, rfl⟩) rfl hb
  have h2 : kToNat ((memOf lay z).k (sbC + (Lvm6.Q.ansLane6 P6T24 i + 2))) < 2 ^ (64 - g) := h1
  have hb4 : Lvm6.Q.ansLane6 P6T24 i + 4 ≤ ws.length := Lvm6.Q.ansLane6_bound (plan24_eq.symm ▸ R8T24.streamOk_P17T24) hw hi
  rw [hstream _ (by omega)] at h2
  exact h2

#print axioms famQ24_parts
#print axioms famQ24_link
#print axioms powLanes24_of_rows

end Lvm6.Node.T24
