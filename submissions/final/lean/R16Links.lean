-- H19 specialization of Mickey Johnnysson / CryptoOps #140. Original upstream credits in the package.
import R16Rows
import R16Phases
import R15Chain
import Lvm6NodeChild

set_option autoImplicit false
set_option maxRecDepth 7000

namespace Lvm6.Node.R14

open RecursionFast Lvm Lvm.T Lvm6.Q Lvm.Replay

theorem P6T24_get0 : P6T24.getD 0 default = ⟨.q0, 7⟩ := rfl

theorem P6T24_get1 : P6T24.getD 1 default = ⟨.fs 0 0, seedLen P17T24⟩ := rfl

theorem P6T24_two : 2 ≤ P6T24.length := by
  change 2 ≤ (planT24 P17T24).length
  rw [planT24, List.length_cons, List.length_cons]
  omega

theorem hdrLen24 : hdrLen P17T24 = 824 := rfl

theorem seedSize24 {c : Digest} {tr : Trace} (hL : LinkOk6 P6T24 c tr) : (qOf tr 1).size = 856 := by
  have h := (hL.2 1 (by rw [hL.1]; exact P6T24_two)).1
  rw [h]
  exact rfl

theorem hdrOf6_length24 {c : Digest} {tr : Trace} (hL : LinkOk6 P6T24 c tr) : (Lvm6.Q.hdrOf6 tr).length = 824 := by
  rw [Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, seedSize24 hL]

theorem bodyTo_P6T24_two (tr : Trace) : bodyTo tr P6T24 2 = Lvm6.Q.hdrOf6 tr := by
  rw [bodyTo_succ, bodyTo_succ, P6T24_get0, P6T24_get1]
  simp [bodyTo, contrib6, Lvm6.Q.hdrOf6]

theorem bodyTo_P6T24_from (tr : Trace) : ∀ j, ∃ rest, bodyTo tr P6T24 (j + 2) = Lvm6.Q.hdrOf6 tr ++ rest
  | 0 => ⟨[], by rw [bodyTo_P6T24_two, List.append_nil]⟩
  | j + 1 => by
    obtain ⟨r, hr⟩ := bodyTo_P6T24_from tr j
    exact ⟨r ++ _, by rw [show j + 1 + 2 = (j + 2) + 1 by omega, bodyTo_succ, hr, List.append_assoc]⟩

/-- **The reassembled proof is `HDR ‖ BODY`**: its bytes start with the seed's `HDR`. -/
theorem bl_reassemble24 (tr : Trace) : ∃ rest, bl (reassemble6 P6T24 tr) = Lvm6.Q.hdrOf6 tr ++ rest := by
  rw [reassemble6, bl_mk]
  have h := bodyTo_P6T24_from tr (P6T24.length - 2)
  rwa [show P6T24.length - 2 + 2 = P6T24.length by have := P6T24_two; omega] at h

theorem extract_hdr24 {c : Digest} {tr : Trace} (hL : LinkOk6 P6T24 c tr) :
    bl ((reassemble6 P6T24 tr).extract 0 (hdrLen P17T24)) = Lvm6.Q.hdrOf6 tr := by
  obtain ⟨rest, h⟩ := bl_reassemble24 tr
  rw [show hdrLen P17T24 = 0 + (Lvm6.Q.hdrOf6 tr).length by rw [hdrOf6_length24 hL, hdrLen24]]
  exact Lvm6.Q.bl_extract_body (by rw [List.drop_zero, h]) rfl

/-- **CA3 open item 1.** -/
theorem hdrOk_of_childHdr24 {vk c : Digest} {tr : Trace} (hL : LinkOk6 P6T24 c tr)
    (hH : ChildHdr6 vk c tr) :
    V.hdrOkWith leafStmtF nodeStmtF (2 ^ P17T24.logN) vk c ((reassemble6 P6T24 tr).extract 0 (hdrLen P17T24)) =
      true := by
  have hbl := extract_hdr24 hL
  simp only [ChildHdr6] at hH
  obtain ⟨hm, hb, hn, hz, hv, hc⟩ := hH
  generalize (reassemble6 P6T24 tr).extract 0 (hdrLen P17T24) = x at hbl ⊢
  have hlog : (2 : ℕ) ^ P17T24.logN = 2 ^ 17 := rfl
  have e1 : ((List.range 8).all fun i => x.get! i == V.magic6.getD i 0) = true := by
    refine List.all_eq_true.mpr fun i hi => ?_
    have hi8 := List.mem_range.mp hi
    rw [get!_bl, hbl, beq_iff_eq, magic_getD hm hi8]
    rfl
  have e2 : decide (Lvm.digestAt x 88 = vk) = true := by
    rw [digestAt_dig32, hbl]; exact decide_eq_true hv
  have e3 : (Lvm.u64At x 8 == 0 || Lvm.u64At x 8 == 1) = true := by
    rw [u64At_le8, hbl]; rcases hb with h | h <;> simp [h]
  have e4 : (Lvm.u64At x 16 == 2 ^ P17T24.logN) = true := by
    rw [u64At_le8, hbl, hn, hlog]; exact beq_self_eq_true _
  have e5 : (Lvm.u64At x 8 != 0 || decide (Lvm.digestAt x 56 = Lvm.zeroDigest)) = true := by
    rw [u64At_le8, digestAt_dig32, hbl]
    by_cases h0 : le8 (Lvm6.Q.hdrOf6 tr) 8 = 0
    · simp [h0, hz h0]
    · simp [h0]
  have e6 : decide (c = V.stmtWith leafStmtF nodeStmtF x) = true := by
    rw [V.stmtWith, u64At_le8, u64At_le8, digestAt_dig32, digestAt_dig32, hbl, leafStmtF_eq, nodeStmtF_eq]
    exact decide_eq_true hc
  simp only [V.hdrOkWith, e1, e2, e3, e4, e5, e6, Bool.and_self]

/-- **CA3 open item 2.** -/
theorem isS_of_childHdr24 {vk c : Digest} {tr : Trace} (hL : LinkOk6 P6T24 c tr)
    (hH : ChildHdr6 vk c tr) : isS (reassemble6 P6T24 tr) = true := by
  obtain ⟨rest, h⟩ := bl_reassemble24 tr
  have h0 : (bl (reassemble6 P6T24 tr)).getD 0 0 = 0x53 := by
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hdrOf6_length24 hL]; omega),
      ← List.getD_eq_getElem?_getD, magic_getD hH.1 (by omega)]
    rfl
  unfold isS
  rw [data_getD, h0]
  rfl


#print axioms hdrOk_of_childHdr24
#print axioms isS_of_childHdr24

end Lvm6.Node.R14

set_option autoImplicit false

namespace Lvm6.Node.R14

open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.QSig
open LeanVM.Parameters
open Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Mb Lvm6.Ty
open Lvm6.Node.Ti (regBase6)

section Guard

variable (lay : Lay) (P : V.PT)

local notation "Ti" => (tiOfLM24 lay (progMbT24 lay))
local notation "bs" => regBase6 lay YSrc.sflat
local notation "bg" => regBase6 lay YSrc.sigma

theorem sig_cell24 (h : StaticFacts24 Ti P) (pw : ℕ → FK) (q : Stack) {j : ℕ} (hj : j < 2 * 597) :
    (memTi Ti L6 pw (toPair24 q)).k (sgC + j) = FK.ofBF64 (q (recOff24 + (QD.sB + j))) := by
  have hg : GrdFacts Ti (cellPar6 bs bg) := grdB_sound h.layout h.grounded
  obtain ⟨hc, hw⟩ := (cells6 hg).2 j hj
  rw [memTi_cell hc hw]
  obtain ⟨hd, _, hr⟩ := V.tyLayOkRB_regs h.tyRegions
  have hj' : j < 2 ^ QD.sigLog := by simp only [QD.sigLog]; omega
  have hsrc : (Ti).src? (bg + j) = some .sigma :=
    src?_of_mem (r := ⟨bg, QD.sigLog, .sigma⟩) hd hr (y := bg + j)
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj' _⟩
  have eh : (Ti).sigmaW (bg + j) = QD.sB + j := regW6_affine (mbPar24 lay) hd hr rfl hj'
  have hn : QD.sB + j < 2 ^ 18 := by simp only [QD.sB]; omega
  simp only [TInst6.zOf, hsrc, eh, comCell_rec24 q hn]

private theorem sigAt'_rebase (v : ℕ → FK) (a : ℕ) : sigAt' (fun j => v (a + j)) 0 = sigAt' v a := by
  simp only [sigAt', digAt, Nat.zero_add, Nat.add_zero, Nat.add_assoc]

theorem stored_signatures24 (h : StaticFacts24 Ti P) (pw : ℕ → FK) (q : Stack) :
    sigAt' (memTi Ti L6 pw (toPair24 q)).k sgC = Cert.childSig24 q ∧
    sigAt' (memTi Ti L6 pw (toPair24 q)).k (sgC + 597) = Cert.leafSig24 q := by
  constructor
  · rw [Cert.childSig24, ← sigAt'_rebase]
    refine sigAt'_congr fun j hj => ?_
    simp only [Nat.zero_add, Cert.sigWord24, streamIdx24, Nat.add_zero]
    rw [sig_cell24 lay P h pw q (by omega)]
    rw [Nat.add_comm recOff24]
  · rw [Cert.leafSig24, ← sigAt'_rebase]
    refine sigAt'_congr fun j hj => ?_
    simp only [Nat.zero_add, Cert.sigWord24, streamIdx24]
    rw [Nat.add_assoc, sig_cell24 lay P h pw q (by omega)]
    rw [show recOff24 + (QD.sB + (597 + j)) = QD.sB + 597 + j + recOff24 by omega]

end Guard

#print axioms sig_cell24
#print axioms stored_signatures24

end Lvm6.Node.R14

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

namespace Lvm6.Node.R14

open RecursionFast LeanVM.Parameters
open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.QLink Lvm.Q2
open Lvm6.BF Lvm6.Q Lvm6.QD Lvm6.QK Lvm6.Ty Lvm6.KSP Lvm6.Node.Dep Lvm6.Node.Asm
open Lvm6.Ty.TInst6 (comCell)

theorem ginj14 {Ti : TInst6} (hA : Asm14.AsmOk6 Ti) : GInj (max ((ctxOf Ti.Q).cells .K) (sbC + 2 ^ 18)) := by
  intro a b ha hb hab
  have hm : max ((ctxOf Ti.Q).cells .K) (sbC + 2 ^ 18) ≤ 2 ^ 64 - 1 :=
    max_le hA.cellsLt.le (by simp only [sbC]; norm_num)
  exact Lvm.FK.FKx_pow_inj (lt_of_lt_of_le ha hm) (lt_of_lt_of_le hb hm) hab

structure KSAlias24 (v : ℕ → FK) (X Yl : ℕ → ℕ → K) : Prop where
  xs : ∀ r < 912, ∀ l < 17, v (xsC + 17 * r + l) = FK.ofBF64 (X r l)
  ys : ∀ r < 449, ∀ l < 4, v (ysC + 4 * r + l) = FK.ofBF64 (Yl l (7168 + r))
  ysl : ∀ r < 400, ∀ l < 4, v (ysC + 4 * 2 ^ 10 + 4 * r + l) = FK.ofBF64 (Yl l (7680 + r))
  md : ∀ l < 4, v (mdC + l) = FK.ofBF64 (Yl l (lkB - 1))

theorem ksAlias_of_static24 {lay : Lay} {P : V.PT}
    (h : StaticFacts24 (tiOfLM24 lay (progMbT24 lay)) P) (pw : ℕ → FK) (q : Stack) :
    KSAlias24 (memTi (tiOfLM24 lay (progMbT24 lay)) L6 pw (toPair24 q)).k (SP.xOf24 q) (SP.yOf24 q) := by
  have hTargets : ∀ f ∈ ksP24.fams, f.tb + (f.w - 1) * f.ts + f.rows ≤ 2 ^ 24 := by decide
  have hs := ksAliasPB_sound L6 pw (toPair24 q) h.ksAlias
  have hs' (f : KSFam) (hf : f ∈ ksP24.fams) (r : ℕ) (hr : r < f.rows) (l : ℕ) (hl : l < f.w) :
      (memTi (tiOfLM24 lay (progMbT24 lay)) L6 pw (toPair24 q)).k (f.c0 + f.w * r + l) =
        FK.ofBF64 (q (f.tgt r l)) := by
    have hm := Nat.mul_le_mul_right f.ts (show l ≤ f.w - 1 by omega)
    have hfit := hTargets f hf
    rw [hs f hf r hr l hl, comCell_main24 q (by unfold KSFam.tgt; omega)]
  have hx : ksT24.xFam ksCD ∈ ksP24.fams := by simp [ksP24, KSTgt.params]
  have hy : ksT24.yFam ksCD ∈ ksP24.fams := by simp [ksP24, KSTgt.params]
  have hyl : ksT24.ylFam ksCD ∈ ksP24.fams := by simp [ksP24, KSTgt.params]
  have hmd : ksT24.mdFam ksCD ∈ ksP24.fams := by simp [ksP24, KSTgt.params]
  refine ⟨fun r hr l hl => ?_, fun r hr l hl => ?_, fun r hr l hl => ?_, fun l hl => ?_⟩
  · have ht := hs' _ hx r hr l hl
    refine ht.trans ?_
    congr 2
    simp only [KSTgt.xFam_tgt, ksT24, SP.xOf24]
    ring
  · have ht := hs' _ hy r hr l hl
    refine ht.trans ?_
    congr 2
    simp only [KSTgt.yFam_tgt, ksT24, SP.yOf24]
    ring
  · have ht := hs' _ hyl r hr l hl
    refine ht.trans ?_
    congr 2
    simp only [KSTgt.ylFam_tgt, ksT24, SP.yOf24]
    ring
  · have ht := hs' _ hmd 0 (by decide) l hl
    simp only [Nat.mul_zero, Nat.add_zero] at ht
    refine ht.trans ?_
    congr 2
    simp only [KSTgt.mdFam_tgt, ksT24, SP.yOf24]
    ring

theorem spongeLink24 {q : Stack} (h : SP.SGood24 q) :
    Lvm.KG.SpongeLink 13 (rowsBK2 lkB 7567 8032) (SP.spOf24 q) (fun i l => SP.yOf24 q l i)
      (Lvm.KG.ksMsg 7168 (SP.mOf24 q) (SP.xOf24 q)) := by
  have hl := h.2.2
  unfold SP.LinkRel24 at hl
  have hrows : SP.contRowsP placement24 = rowsBK2 lkB 7567 8032 := by
    decide +kernel
  rw [hrows, SP.ksSplit_eq] at hl
  exact hl

variable {v : ℕ → FK} {ks : ℕ → K} {X Yl Mx : ℕ → ℕ → K}

theorem sigKS_of_alias24 (hout : Lvm.KG.OutRel 13 25 ks Yl)
    (hlink : Lvm.KG.SpongeLink 13 (rowsBK2 lkB 7567 8032) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 7168 Mx X))
    (hA : KSAlias24 v X Yl) : SigKSin sigI v ∧ SigKSinC sigIl v := by
  have hn := W.nStepRowsC_eq
  refine ⟨W.sigKSin6 (by norm_num [lkB]) hout hlink (fun r hr l hl ↦ hA.xs r (by omega) l hl)
    (fun r hr l hl ↦ hA.ys r (by omega) l hl) (fun t ht l hl ↦ ?_) (fun l hl ↦ hA.ys 447 (by norm_num) l hl)
    (fun l hl ↦ hA.ys 448 (by norm_num) l hl),
    W.sigKSinC6 (by norm_num [lkB]) hout hlink (fun r hr l hl ↦ ?_) (fun r hr l hl ↦ hA.ysl r (by omega) l hl)
      (fun t ht l hl ↦ ?_)⟩
  · have := hA.ys (430 + t) (by omega) l hl
    rw [show ysC + 4 * (430 + t) + l = sigI.yc + 4 * t + l by simp only [sigI]; omega,
      show 7168 + (430 + t) = 7168 + 430 + t by omega] at this
    exact this
  · have := hA.xs (512 + r) (by omega) l hl
    rw [show xsC + 17 * (512 + r) + l = sigIl.xs + 17 * r + l by simp only [sigIl, sigI]; omega] at this
    exact this
  · have := hA.ysl (383 + t) (by omega) l hl
    rw [show ysC + 4 * 2 ^ 10 + 4 * (383 + t) + l = sigIl.yc + 4 * t + l by simp only [sigIl, sigI, hn]; omega,
      show 7680 + (383 + t) = 7680 + 383 + t by omega] at this
    exact this


theorem wsOf_eq24 (lay : Lay) (P : V.PT) (h : StaticFacts24 (tiOfLM24 lay (progMbT24 lay)) P)
    (pw : ℕ → FK) (q : Stack) :
    wsOf (memTi (tiOfLM24 lay (progMbT24 lay)) L6 pw (toPair24 q)) =
      (List.range (2 ^ 18)).map (Cert.words24 q) := by
  unfold wsOf
  refine List.map_congr_left fun j hj => ?_
  rw [stream_cell24 lay P h pw q (List.mem_range.mp hj)]
  rw [Nat.add_comm recOff24 j]
  exact Cert.streamWord24_eq q j

theorem msgLanes24 (lay : Lay) (P : V.PT) (h : StaticFacts24 (tiOfLM24 lay (progMbT24 lay)) P)
    (pw : ℕ → FK) (q : Stack) :
    ∀ i < 7168, ∀ l < 17,
      (SP.mOf24 q i l).toBitVec.toNat =
        lw (wsOf (memTi (tiOfLM24 lay (progMbT24 lay)) L6 pw (toPair24 q))) (17 * i + l) := by
  intro i hi l hl
  have hj : 17 * i + l < 2 ^ 18 := by omega
  rw [wsOf_eq24 lay P h pw q, lw]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  unfold SP.mOf24 Cert.words24 Lvm6.X.stW
  rw [Nat.add_comm]
  rfl

theorem linkHdrSig24 {M : Mem} {I : SigIn} {ws : List Word}
    (hQ : QLinkConcl P6T24 (digAt M.k I.cL) ws ∧ LaneLink6 P6T24 (digAt M.k I.cL) ws ∧
      ChildHdr6 (digAt M.k I.vk) (digAt M.k I.cL) (decode6 P6T24 ws) ∧
      SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true)
    (hout : Lvm.KG.OutRel 13 25 ks Yl)
    (hlink : Lvm.KG.SpongeLink 13 (rowsBK2 lkB 7567 8032) ks (fun i l => Yl l i) (Lvm.KG.ksMsg 7168 Mx X))
    (hM : ∀ i < 7168, ∀ l < 17, (Mx i l).toBitVec.toNat = lw ws (17 * i + l))
    (hmd : ∀ l < 4, M.k (I.md + l) = FK.ofBF64 (Yl l (lkB - 1))) :
    LinkOk6 P6T24 (digAt M.k I.cL) (decode6 P6T24 ws) ∧
      ChildHdr6 (digAt M.k I.vk) (digAt M.k I.cL) (decode6 P6T24 ws) ∧
      SigOk (digAt M.k I.vk) (traceDigest (decode6 P6T24 ws)) (sigAt' M.k I.sg) = true := by
  obtain ⟨⟨hlk, hpad⟩, hLL, hH, hsig⟩ := hQ
  have hs : streamOkL6 P6T24 = true := plan24_eq.symm ▸ R15.Schedule.streamOk_P17T24
  have hp : 0 < P6T24.length := by
    show 0 < (planT24 P17T24).length
    rw [planT24, List.length_cons]
    omega
  have hd := W.traceDigest6 (by norm_num [lkB]) hout hlink hs hp hLL hpad lkB_eq hM
  have hc : digAt M.k I.md = traceDigest (decode6 P6T24 ws) := (W.digAt_of_cells6 hmd).trans hd
  exact ⟨hlk, hH, hc ▸ hsig⟩

theorem copied_leaf_sig24 {c : Ctx} {M : Mem} {lay : Lay} {T : List Lvm.M3.Tab} {p : Ptr}
    (h : OkAt c M (famQ24 lay T) p) (hg : M.k (pbC + 1) = 1) :
    sigAtP M.k sigIl.sg = sigAt' M.k (sgC + 597) :=
  sigLeafCopy6_spec (famQ24_parts h).2.2.2.1 hg

#print axioms ksAlias_of_static24
#print axioms sigKS_of_alias24
#print axioms wsOf_eq24
#print axioms linkHdrSig24
#print axioms copied_leaf_sig24

end Lvm6.Node.R14
set_option maxRecDepth 9000
set_option maxHeartbeats 250000

namespace Lvm6.Node.R14

open RecursionFast Lvm Lvm.FS Lvm.Replay Lvm.T Lvm.Typed Lvm.QSig Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har
open LeanVM.Parameters
open Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Ty

open Lvm6.V.T24N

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

end Lvm6.Node.R14

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 300000

namespace Lvm6.Node.R14

open RecursionFast Lvm Lvm.FS Lvm.Replay Lvm.T Lvm.Typed Lvm.QSig Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har
open LeanVM.Parameters
open Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Ty

open Lvm6.V.T24N

attribute [local irreducible] P6T24 progMbT24 Cert.trace24

section Deployed

variable (lay : Lay) (P : V.PT) (hg : StaticFacts24 (tiOfLM24 lay (progMbT24 lay)) P)
local notation "Ti" => (tiOfLM24 lay (progMbT24 lay))
local notation "hb24" => (typedBusFacts_progMbT24 lay)

include hg in
/-- The actual node proof gives the linked child, the two stored signatures and the checked PoW lanes. -/
theorem nodeLinked24 (x : Hdr) (q : Stack) (hb : x.b = 1) (hs : SP.SGood24 q)
    (ht : TGoodE Ti L6 (hb24).depth (pwOf Ti (Lvm6.hdrBytes x)) (toPair24 q)) :
    LinkOk6 P6T24 x.c' (Cert.trace24 q) ∧ ChildHdr6 x.vk x.c' (Cert.trace24 q) ∧
      SigOk x.vk (traceDigest (Cert.trace24 q)) (Cert.childSig24 q) = true ∧
      SigOk x.vk (traceDigest []) (Cert.leafSig24 q) = true ∧
      PowOK6 P6T24 (Cert.trace24 q) := by
  set pw := pwOf Ti (Lvm6.hdrBytes x)
  set M := memTi Ti L6 pw (toPair24 q)
  have hOk := nodeRows24 lay P hg pw q ht
  have hp := nodePub24 hg
  have hfl : M.k (pbC + 1) = 1 := flag_cell hp L6 x (toPair24 q) hb
  obtain ⟨hin, hbits, hbitsL, hpow⟩ := nodeInputs24 lay P pw q hg ht hfl
  have hptr : soOf24 lay = (qsig6 sigI sigIl sbC (pS24 lay ⟨nK, 0⟩)).1 := by
    rw [soOf24, pSF24_parts]
  rw [hptr] at hbits hbitsL
  have hA := ksAlias_of_static24 hg pw q
  have hks := sigKS_of_alias24 hs.2.1 (spongeLink24 hs) hA
  have hInj : GInj (max ((ctxOf (Ti).Q).cells .K) (sbC + 2 ^ 18)) := ginj14 hg.asm
  have hLink := famQ24_link (c := ctxOf (Ti).Q) (M := M) (lay := lay) (T := (Ti).mbT)
    (p := ⟨nK, 0⟩) (ws := wsOf M) hOk hin (wsOf_length M).ge hInj
    (le_max_left _ _) (le_max_right _ _) pow_inj1024 hfl hks.1 hbits hfl hks.2 hbitsL
  have hS := linkHdrSig24 (M := M) (I := sigI) ⟨hLink.1, hLink.2.1, hLink.2.2.1, hLink.2.2.2.1⟩
    hs.2.1 (spongeLink24 hs) (msgLanes24 lay P hg pw q) hA.md
  have hpow' := powOK6_of_lanes streamOk24 hLink.2.1.size hpow
  have hw : decode6 P6T24 (wsOf M) = Cert.trace24 q := by
    rw [wsOf_eq24 lay P hg pw q, Cert.trace24]
  have hkey : digAt M.k sigI.vk = x.vk := key_cells hp L6 x (toPair24 q)
  have hcp : digAt M.k sigI.cL = x.c' := cp_cells hp L6 x (toPair24 q)
  obtain ⟨hsg, hsl⟩ := stored_signatures24 lay P hg pw q
  have hSL : sigAtP M.k sigIl.sg = Cert.leafSig24 q := (copied_leaf_sig24 hOk hfl).trans hsl
  have hright := hLink.2.2.2.2
  change SigOk (digAt M.k sigI.vk) (traceDigest []) (sigAtP M.k sigIl.sg) = true at hright
  rw [hkey, hSL] at hright
  rw [hkey, hcp, hw, show sigI.sg = sgC from rfl, hsg] at hS
  exact ⟨hS.1, hS.2.1, hS.2.2, hright, hw ▸ hpow'⟩


end Deployed

#print axioms nodeLinked24

end Lvm6.Node.R14
