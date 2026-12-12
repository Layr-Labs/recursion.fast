import G3C24NodeRead
import G3C24Out
import G3R24NodeInputs
import G3R24SpongeInputs

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

namespace Lvm6.Node.T24

open RecursionFast LeanVM.Parameters
open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.QLink Lvm.Q2
open Lvm6.BF Lvm6.Q Lvm6.QD Lvm6.QK Lvm6.Ty Lvm6.KSP Lvm6.Node.Dep Lvm6.Node.Asm
open Lvm6.Ty.TInst6 (comCell)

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
  have hs : streamOkL6 P6T24 = true := plan24_eq.symm ▸ R8T24.streamOk_P17T24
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

end Lvm6.Node.T24
