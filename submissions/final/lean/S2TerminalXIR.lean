import S2Root
import S2Install

/-! ## S2TerminalXIR: Compact looped 2-layer `S2` witness normalization (`normalizationLoop2L`,
`sizeIR ≤ 5,250`, saving `-125,800` words over the 62×-unrolled `normalization2L`), `finishLoop2L`
(`sizeIR ≤ 78,000`), `trial_terminal2L` (`sizeIR ≤ 380,000 ≤ 487,841`), full resource/fuel
certificate (`trial_resources2L`, `trial_computes2L`), and `private_program_size2L` proved
structurally without `decide +kernel`. -/

namespace Packed674.S2.TerminalXIR2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674.S2 Packed674.S2.RowFold2L Packed674.S2.Projection2L Packed674.S2.Terminal2L
open Packed674.S2.Input2L Packed674.S2.Install2L Packed674.S2.Decoder2L
open Packed674.S2.Pipeline2L Packed674.S2.Root2L Packed674.S2.SharedChain2L Packed674.S2.JointScan2L
open Packed674.Unified Packed674.Unified.Emit
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-! ### 1. Dynamic contiguous word-copy loop (`copyStep2L`, `copyIn2L`, `copyOut2L`) -/

def copyStep2L : XIR :=
  .seq (.load 198 199) (.seq (.store 200 198)
    (.blk [.const 201 1, .op .add 199 199 201, .op .add 200 200 201]))

def copyIn2L : XIR :=
  .seq (.blk [.const 201 0, .op .add 199 205 201,
              .const 200 (toWord (slot2L 62)), .const 197 (toWord (degree2L 0 + 1))])
       (.loopK 196 197 (toWord (degree2L 0 + 1)) copyStep2L)

def copyOut2L : XIR :=
  .seq (.blk [.const 199 (toWord (slot2L 63)), .const 201 0,
              .op .add 200 206 201, .const 197 (toWord dim2L)])
       (.loopK 196 197 (toWord dim2L) copyStep2L)

theorem copyIn2L_static (t : Nat) :
    WF copyIn2L ∧ NoLoopT copyIn2L ∧ hasOut copyIn2L = false ∧
    sizeIR copyIn2L ≤ 45 ∧ cost copyIn2L t ≤ 400000 ∧
    ∀ z, 202 < z → ¬ Writes copyIn2L z := by
  have h1 : WF copyIn2L := by
    simp +decide [copyIn2L, copyStep2L, WF, Writes, Prim.dst, cTmp, regs]
  have h2 : NoLoopT copyIn2L := by simp [copyIn2L, copyStep2L, NoLoopT]
  have h3 : hasOut copyIn2L = false := by simp [copyIn2L, copyStep2L, hasOut]
  have h4 : sizeIR copyIn2L ≤ 45 := by
    simp [copyIn2L, copyStep2L, sizeIR, blkSteps]
  have h5 : cost copyIn2L t ≤ 400000 := by
    simp [copyIn2L, copyStep2L, cost, blkSteps, toNat_toWord (by decide : degree2L 0 + 1 < 2^64), degree2L]
    decide
  have h6 : ∀ z, 202 < z → ¬ Writes copyIn2L z := by
    intro z hz
    simp [copyIn2L, copyStep2L, Writes, Prim.dst, cTmp]
    omega
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem copyOut2L_static (t : Nat) :
    WF copyOut2L ∧ NoLoopT copyOut2L ∧ hasOut copyOut2L = false ∧
    sizeIR copyOut2L ≤ 45 ∧ cost copyOut2L t ≤ 600000 ∧
    ∀ z, 202 < z → ¬ Writes copyOut2L z := by
  have h1 : WF copyOut2L := by
    simp +decide [copyOut2L, copyStep2L, WF, Writes, Prim.dst, cTmp, regs]
  have h2 : NoLoopT copyOut2L := by simp [copyOut2L, copyStep2L, NoLoopT]
  have h3 : hasOut copyOut2L = false := by simp [copyOut2L, copyStep2L, hasOut]
  have h4 : sizeIR copyOut2L ≤ 45 := by
    simp [copyOut2L, copyStep2L, sizeIR, blkSteps]
  have h5 : cost copyOut2L t ≤ 600000 := by
    simp [copyOut2L, copyStep2L, cost, blkSteps, toNat_toWord (by decide : dim2L < 2^64), dim2L, bits2L]
    decide
  have h6 : ∀ z, 202 < z → ¬ Writes copyOut2L z := by
    intro z hz
    simp [copyOut2L, copyStep2L, Writes, Prim.dst, cTmp]
    omega
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private structure CopyState (src dst n : Nat) (M0 : Mem) (j : Nat) (s : St) : Prop where
  inv : X.Inv s.M
  size : s.M.size = M0.size
  pSrc : rd s.M 199 = toWord (src + j)
  pDst : rd s.M 200 = toWord (dst + j)
  copied : ∀ i < j, rd s.M (dst + i) = rd M0 (src + i)
  outside : ∀ z, regs ≤ z → (z < dst ∨ dst + j ≤ z) → rd s.M z = rd M0 z
  keepHi : ∀ z, 202 < z → z < regs → rd s.M z = rd M0 z

private theorem copyStep2L_sem (I : Array Word) (src dst n : Nat) (M0 : Mem)
    (hsrc_lo : regs ≤ src) (hdst_lo : regs ≤ dst)
    (hdisj : src + n ≤ dst ∨ dst + n ≤ src)
    (hsrc_hi : src + n < XB.mem6B) (hdst_hi : dst + n < XB.mem6B)
    (hmem : XB.mem6B ≤ M0.size)
    (j : Nat) (s : St) (hj : j < n) (h : CopyState src dst n M0 j s) :
    CopyState src dst n M0 (j + 1) (decS 196 (semXIR I copyStep2L s)) := by
  have hlim : XB.mem6B < 2^64 := by decide
  have h1 := load_sem I s h.inv (d := 198) (by decide) (by decide) h.pSrc (by omega)
  generalize hu_eq : semXIR I (.load 198 199) s = u at h1
  obtain ⟨hv198, fu, hu⟩ := h1
  have hu_sz : u.M.size = M0.size := by rw [← hu_eq, size_sem, h.size]
  have hu200 : rd u.M 200 = toWord (dst + j) := (fu 200 (by decide)).trans h.pDst
  have hu199 : rd u.M 199 = toWord (src + j) := (fu 199 (by decide)).trans h.pSrc
  have h2 := store_sem I u hu (by decide : 200 ≠ cTmp) (by decide : 198 ≠ cTmp)
    hu200 (by omega) (by omega) (by rw [hu_sz]; omega)
  generalize hv_eq : semXIR I (.store 200 198) u = v at h2
  obtain ⟨hv_wr, fv, hv⟩ := h2
  have hv_sz : v.M.size = M0.size := by rw [← hv_eq, size_sem, hu_sz]
  let adv : List Prim := [.const 201 1, .op .add 199 199 201, .op .add 200 200 201]
  have hw_inv : X.Inv (semXIR I (.blk adv) v).M := inv_sem I (by simp [adv, WF, Prim.dst]) hv
  have hw_rd : rd (semXIR I (.blk adv) v).M = kcEval adv (rd v.M) :=
    kc_blk_rd (by simp [adv, Prim.dst]) I v hv.1
  have hstep_eq : semXIR I copyStep2L s = semXIR I (.blk adv) v := by
    rw [copyStep2L, semXIR_seq, hu_eq, semXIR_seq, hv_eq]
  rw [hstep_eq]
  have hfr_mem (z : Nat) (hz : regs ≤ z) (hne : z ≠ dst + j) :
      rd (decS 196 (semXIR I (.blk adv) v)).M z = rd s.M z := by
    have hz196 : 196 ≠ z := by unfold regs at hz; omega
    have hz201 : z ≠ 201 := by unfold regs at hz; omega
    have hz200 : z ≠ 200 := by unfold regs at hz; omega
    have hz199 : z ≠ 199 := by unfold regs at hz; omega
    have hz198 : z ≠ 198 := by unfold regs at hz; omega
    have hzct : z ≠ cTmp := by unfold regs cTmp at *; omega
    rw [rd_decS hz196, hw_rd]
    simp [adv, kcEval, kcStep, upd, hz200, hz199, hz201]
    exact (fv z hne hzct).trans (fu z hz198)
  have hsrc_orig : rd s.M (src + j) = rd M0 (src + j) :=
    h.outside (src + j) (by omega) (by omega)
  constructor
  · exact inv_decS hw_inv (by decide)
  · rw [size_decS, size_sem, hv_sz]
  · rw [rd_decS (by decide : 196 ≠ 199), hw_rd]
    simp [adv, kcEval, kcStep, upd, XOp.eval]
    rw [fv 199 (by unfold regs at hdst_lo; omega) (by decide), hu199]
    simp [toWord, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [rd_decS (by decide : 196 ≠ 200), hw_rd]
    simp [adv, kcEval, kcStep, upd, XOp.eval]
    rw [fv 200 (by unfold regs at hdst_lo; omega) (by decide), hu200]
    simp [toWord, BitVec.ofNat_add, BitVec.add_assoc]
  · intro i hi
    by_cases heq : i = j
    · subst heq
      have hne196 : 196 ≠ dst + i := by unfold regs at hdst_lo; omega
      have hne200 : dst + i ≠ 200 := by unfold regs at hdst_lo; omega
      have hne199 : dst + i ≠ 199 := by unfold regs at hdst_lo; omega
      have hne201 : dst + i ≠ 201 := by unfold regs at hdst_lo; omega
      rw [rd_decS hne196, hw_rd]
      simp [adv, kcEval, kcStep, upd, hne200, hne199, hne201]
      exact hv_wr.trans (hv198.trans hsrc_orig)
    · exact (hfr_mem (dst + i) (by omega) (by omega)).trans (h.copied i (by omega))
  · intro z hz ho
    exact (hfr_mem z hz (by omega)).trans (h.outside z hz (by omega))
  · intro z hz1 hz2
    rw [rd_decS (by omega : 196 ≠ z), hw_rd]
    simp [adv, kcEval, kcStep, upd, show z ≠ 200 by omega, show z ≠ 199 by omega,
      show z ≠ 201 by omega]
    exact (fv z (by omega) (by unfold cTmp; omega)).trans
      ((fu z (by omega)).trans (h.keepHi z hz1 hz2))

private theorem copyIn2L_sem (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (src : Nat) (hsrc : rd s.M 205 = toWord src)
    (hlo : regs ≤ src) (hhi : src + (degree2L 0 + 1) ≤ slot2L 62) :
    let t := semXIR I copyIn2L s
    X.Inv t.M ∧ t.M.size = s.M.size ∧
    (∀ i < degree2L 0 + 1, rd t.M (slot2L 62 + i) = rd s.M (src + i)) ∧
    (∀ z, regs ≤ z → (z < slot2L 62 ∨ slot2L 62 + (degree2L 0 + 1) ≤ z) → rd t.M z = rd s.M z) ∧
    (∀ z, 202 < z → z < regs → rd t.M z = rd s.M z) := by
  let initBlk : List Prim := [.const 201 0, .op .add 199 205 201,
    .const 200 (toWord (slot2L 62)), .const 197 (toWord (degree2L 0 + 1))]
  have hu : X.Inv (semXIR I (.blk initBlk) s).M := inv_sem I (by simp [initBlk, WF, Prim.dst]) hs
  have hur : rd (semXIR I (.blk initBlk) s).M = kcEval initBlk (rd s.M) := kc_blk_rd (by simp [initBlk, Prim.dst]) I s hs.1
  have hu_sz : (semXIR I (.blk initBlk) s).M.size = s.M.size := size_sem ..
  generalize hu_eq : semXIR I (.blk initBlk) s = u at hu hur hu_sz
  have hu197 : rd u.M 197 = toWord (degree2L 0 + 1) := by
    rw [hur]; simp [initBlk, kcEval, kcStep, upd]
  have hu199 : rd u.M 199 = toWord (src + 0) := by
    rw [hur]; simp [initBlk, kcEval, kcStep, upd, XOp.eval, hsrc]
  have hu200 : rd u.M 200 = toWord (slot2L 62 + 0) := by
    rw [hur]; simp [initBlk, kcEval, kcStep, upd]
  have hu_out (z : Nat) (hz' : 202 < z) : rd u.M z = rd s.M z := by
    rw [hur]; simp [initBlk, kcEval, kcStep, upd, show z ≠ 197 by omega, show z ≠ 200 by omega,
      show z ≠ 199 by omega, show z ≠ 201 by omega]
  have hst0 : CopyState src (slot2L 62) (degree2L 0 + 1) s.M 0
      ⟨entryK 196 197 (toWord (degree2L 0 + 1)) u.M, u.o⟩ := by
    refine ⟨inv_entryK hu (by decide), by simp only [size_entryK, hu_sz],
      (entryK_frame u.M (by decide) (by decide)).trans hu199,
      (entryK_frame u.M (by decide) (by decide)).trans hu200,
      fun _ hi => False.elim (by omega),
      fun z hz' _ => (entryK_frame u.M (by unfold regs at hz'; omega) (by unfold regs cTmp at *; omega)).trans
        (hu_out z (by unfold regs at hz'; omega)),
      fun z hz1 _ => (entryK_frame u.M (by omega) (by unfold cTmp; omega)).trans (hu_out z hz1)⟩
  have hlim : slot2L 62 + (degree2L 0 + 1) < XB.mem6B := by decide
  have hreg_dst : regs ≤ slot2L 62 := by decide
  have hrun := loopK_run I (c := 196) (n := 197) copyStep2L
    (CopyState src (slot2L 62) (degree2L 0 + 1) s.M) u hu (by decide) (by decide) (by decide)
    hu197 (by decide : degree2L 0 + 1 < 2^64) hst0
    (copyStep2L_sem I src (slot2L 62) (degree2L 0 + 1) s.M hlo hreg_dst (.inl hhi)
      (by omega) hlim hz)
  rw [copyIn2L, semXIR_seq, hu_eq]
  exact ⟨hrun.inv, hrun.size, hrun.copied, hrun.outside, hrun.keepHi⟩

private theorem copyOut2L_sem (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (dst : Nat) (hdst : rd s.M 206 = toWord dst)
    (hlo : regs ≤ dst) (hhi : dst + dim2L ≤ slot2L 63) :
    let t := semXIR I copyOut2L s
    X.Inv t.M ∧ t.M.size = s.M.size ∧
    (∀ i < dim2L, rd t.M (dst + i) = rd s.M (slot2L 63 + i)) ∧
    (∀ z, regs ≤ z → (z < dst ∨ dst + dim2L ≤ z) → rd t.M z = rd s.M z) ∧
    (∀ z, 202 < z → z < regs → rd t.M z = rd s.M z) := by
  let initBlk : List Prim := [.const 199 (toWord (slot2L 63)), .const 201 0,
    .op .add 200 206 201, .const 197 (toWord dim2L)]
  have hu : X.Inv (semXIR I (.blk initBlk) s).M := inv_sem I (by simp [initBlk, WF, Prim.dst]) hs
  have hur : rd (semXIR I (.blk initBlk) s).M = kcEval initBlk (rd s.M) := kc_blk_rd (by simp [initBlk, Prim.dst]) I s hs.1
  have hu_sz : (semXIR I (.blk initBlk) s).M.size = s.M.size := size_sem ..
  generalize hu_eq : semXIR I (.blk initBlk) s = u at hu hur hu_sz
  have hu197 : rd u.M 197 = toWord dim2L := by
    rw [hur]; simp [initBlk, kcEval, kcStep, upd]
  have hu199 : rd u.M 199 = toWord (slot2L 63 + 0) := by
    rw [hur]; simp [initBlk, kcEval, kcStep, upd]
  have hu200 : rd u.M 200 = toWord (dst + 0) := by
    rw [hur]; simp [initBlk, kcEval, kcStep, upd, XOp.eval, hdst]
  have hu_out (z : Nat) (hz' : 202 < z) : rd u.M z = rd s.M z := by
    rw [hur]; simp [initBlk, kcEval, kcStep, upd, show z ≠ 197 by omega, show z ≠ 200 by omega,
      show z ≠ 199 by omega, show z ≠ 201 by omega]
  have hst0 : CopyState (slot2L 63) dst dim2L s.M 0
      ⟨entryK 196 197 (toWord dim2L) u.M, u.o⟩ := by
    refine ⟨inv_entryK hu (by decide), by simp only [size_entryK, hu_sz],
      (entryK_frame u.M (by decide) (by decide)).trans hu199,
      (entryK_frame u.M (by decide) (by decide)).trans hu200,
      fun _ hi => False.elim (by omega),
      fun z hz' _ => (entryK_frame u.M (by unfold regs at hz'; omega) (by unfold regs cTmp at *; omega)).trans
        (hu_out z (by unfold regs at hz'; omega)),
      fun z hz1 _ => (entryK_frame u.M (by omega) (by unfold cTmp; omega)).trans (hu_out z hz1)⟩
  have hlim : slot2L 63 + dim2L < XB.mem6B := by decide
  have hreg_src : regs ≤ slot2L 63 := by decide
  have hrun := loopK_run I (c := 196) (n := 197) copyStep2L
    (CopyState (slot2L 63) dst dim2L s.M) u hu (by decide) (by decide) (by decide)
    hu197 (by decide : dim2L < 2^64) hst0
    (copyStep2L_sem I (slot2L 63) dst dim2L s.M hreg_src hlo (.inr hhi)
      hlim (by omega) hz)
  rw [copyOut2L, semXIR_seq, hu_eq]
  exact ⟨hrun.inv, hrun.size, hrun.copied, hrun.outside, hrun.keepHi⟩

/-! ### 2. Looped 62-lane normalization (`normalizationLoop2L`, `sizeIR ≤ 5,250`) -/

def normWork2L : XIR :=
  .seq (Basis.grid (slot2L 62) (degree2L 0 + 1) (slot2L 63) dim2L)
       (Basis.butterfly bits2L Basis.tableBase (slot2L 63))

def normAdv2L : XIR :=
  .blk [.const 203 (toWord (degree2L 0 + 1)), .op .add 205 205 203,
        .const 203 (toWord dim2L), .op .add 206 206 203]

def normBody2L : XIR :=
  .seq copyIn2L (.seq normWork2L (.seq copyOut2L normAdv2L))

def normalizationLoop2L : XIR :=
  .seq Basis.table
    (.seq (.blk [.const 205 (toWord (destination2L 0 0)),
                 .const 206 (toWord buffer2L),
                 .const 208 (toWord 62)])
          (.loopK 209 208 (toWord 62) normBody2L))

theorem normWork2L_static (t : Nat) :
    WF normWork2L ∧ NoLoopT normWork2L ∧ hasOut normWork2L = false ∧
    sizeIR normWork2L = 2064 ∧ cost normWork2L t = conversionCost2L ∧
    ∀ z, 202 < z → ¬ Writes normWork2L z := by
  obtain ⟨hl, hn, hm, _⟩ := basis2L_limits
  obtain ⟨aw, al, ao, az, ac, af⟩ := Basis.grid_static (slot2L 62) (degree2L 0 + 1) (slot2L 63) dim2L hn hm
  obtain ⟨hw, hh, ho, hz, hc, hf⟩ := Basis.butterfly_static bits2L Basis.tableBase (slot2L 63) hl
  refine ⟨⟨aw, hw⟩, ⟨al, hh⟩, ?_, ?_, ?_, ?_⟩
  · simp [normWork2L, hasOut, ao, ho]
  · rw [normWork2L, sizeIR, az, hz]
  · rw [normWork2L, cost, ac, hc, conversionCost2L]; omega
  · intro z h; exact not_or.mpr ⟨af z (by omega), hf z h⟩

theorem normalizationLoop2L_static (t : Nat) :
    WF normalizationLoop2L ∧ NoLoopT normalizationLoop2L ∧ hasOut normalizationLoop2L = false ∧
    sizeIR normalizationLoop2L ≤ 5250 ∧ cost normalizationLoop2L t ≤ 284500000000 := by
  obtain ⟨tw, tl, hto, tz, tc, _⟩ := Basis.table_static
  obtain ⟨iw, il, io, iz, ic, if_⟩ := copyIn2L_static t
  obtain ⟨ww, wl, wo, wz, wc, wf_⟩ := normWork2L_static t
  obtain ⟨ow, ol, oo, oz, oc, of_⟩ := copyOut2L_static t
  have nw209 : ¬ Writes normBody2L 209 := by
    refine not_or.mpr ⟨if_ 209 (by decide), not_or.mpr ⟨wf_ 209 (by decide),
      not_or.mpr ⟨of_ 209 (by decide), ?_⟩⟩⟩
    simp +decide [normAdv2L, Writes, Prim.dst]
  have bw : WF normBody2L := ⟨iw, ww, ow, by simp [normAdv2L, WF, Prim.dst]⟩
  have bn : NoLoopT normBody2L := ⟨il, wl, ol, trivial⟩
  have bo : hasOut normBody2L = false := by simp [normBody2L, normAdv2L, hasOut, io, wo, oo]
  refine ⟨⟨tw, by simp [WF, Prim.dst], by decide, by decide, nw209, bw⟩,
    ⟨tl, trivial, bn⟩, by simp [normalizationLoop2L, hasOut, hto, bo], ?_, ?_⟩
  · have ha : sizeIR normAdv2L ≤ 10 := by decide
    have hlen : blkSteps ([Prim.const 205 (toWord (destination2L 0 0)),
      Prim.const 206 (toWord buffer2L), Prim.const 208 (toWord 62)]).length = 5 := rfl
    simp only [normalizationLoop2L, normBody2L, sizeIR, hlen, tz, wz]
    omega
  · have ha : cost normAdv2L t ≤ 10 := by simp [normAdv2L, cost, blkSteps]
    have hlen : blkSteps ([Prim.const 205 (toWord (destination2L 0 0)),
      Prim.const 206 (toWord buffer2L), Prim.const 208 (toWord 62)]).length = 5 := rfl
    have hbd : 57176 + 62 * (conversionCost2L + 1000020) + 100 ≤ 284500000000 := by decide
    have h62 : (toWord 62).toNat = 62 := by decide
    simp only [normalizationLoop2L, normBody2L, cost, hlen, tc, wc, h62]
    clear tw tl hto tz tc iw il io iz if_ ww wl wo wz wc wf_ ow ol oo oz of_ nw209 bw bn bo hlen h62
    linarith

attribute [local irreducible] Basis.grid Basis.butterfly Basis.table copyIn2L copyOut2L normWork2L normAdv2L normBody2L semXIR

private structure NormState (T : Tup E2 5) (M0 : Mem) (k : Nat) (s : St) : Prop where
  inv : X.Inv s.M
  size : s.M.size = M0.size
  table : Basis.HasTable s.M
  pSrc : rd s.M 205 = toWord (destination2L 0 k)
  pDst : rd s.M 206 = toWord (slot2L k)
  done : ∀ i < k, ∀ j < dim2L, rdK s.M (slot2L i + j) = gridValue2L (decoded2L T) i j
  srcOk : ∀ a < 64, ∀ j ≤ degree2L 0, rdK s.M (destination2L 0 a + j) =
    projK2L a ((lanesPoly2L T (a / 2)).coeff j)

private theorem normBody2L_sem (T : Tup E2 5) (I : Array Word) (M0 : Mem)
    (hmem : XB.mem6B ≤ M0.size) (hd : DegLE (degree2L 0) T)
    (k : Nat) (s : St) (hk : k < 62) (h : NormState T M0 k s) :
    NormState T M0 (k + 1) (decS 209 (semXIR I normBody2L s)) := by
  obtain ⟨hl, _, _, hp, hq, ht, he⟩ := basis2L_limits
  have hlow_k : regs ≤ destination2L 0 k := hp.trans (dest2L_mono 0 (Nat.zero_le k))
  have hhi_k : destination2L 0 k + (degree2L 0 + 1) ≤ slot2L 62 := by
    have h1 := (dest2L_mono 0 (show k + 1 ≤ 64 by omega)).trans hq
    rw [dest2L_step] at h1
    have h2 : Basis.tableBase ≤ slot2L 62 := by decide
    omega
  have hsz_s : XB.mem6B ≤ s.M.size := h.size.symm ▸ hmem
  have h1 := copyIn2L_sem I s h.inv hsz_s (destination2L 0 k) h.pSrc hlow_k hhi_k
  generalize hu_eq : semXIR I copyIn2L s = u at h1
  obtain ⟨hu, hu_sz, hu_cp, hu_out, hu_hi⟩ := h1
  have hu_mem : XB.mem6B ≤ u.M.size := by rw [hu_sz, h.size]; exact hmem
  have hgr_lim : slot2L 63 + dim2L < 2^64 := by decide
  have hgr_sz : slot2L 63 + dim2L ≤ u.M.size := (by decide : slot2L 63 + dim2L ≤ XB.mem6B).trans hu_mem
  have hcoeff (j : Nat) (hj : j < degree2L 0 + 1) :
      rdK u.M (slot2L 62 + j) = (decoded2L T k).coeff j := by
    dsimp only [rdK]
    rw [hu_cp j hj]
    exact (h.srcOk k (by omega) j (by omega)).trans (by rw [decoded2L, Solver.component_coeff])
  have hdeg : (decoded2L T k).natDegree < degree2L 0 + 1 :=
    Nat.lt_succ_of_le ((Solver.component_deg _ _).trans (hd _))
  have hgrid := Basis.grid_sem (slot2L 62) (degree2L 0 + 1) (slot2L 63) dim2L I u hu
    (by decide) (by decide) hgr_lim hgr_sz (decoded2L T k) hdeg hcoeff
  have hgrid_sz : (semXIR I (Basis.grid (slot2L 62) (degree2L 0 + 1) (slot2L 63) dim2L) u).M.size = u.M.size :=
    size_sem ..
  generalize hg_eq : semXIR I (Basis.grid (slot2L 62) (degree2L 0 + 1) (slot2L 63) dim2L) u = g at hgrid hgrid_sz
  obtain ⟨hg, hg_ev, hg_fr⟩ := hgrid
  have hg_mem : XB.mem6B ≤ g.M.size := by rw [hgrid_sz]; exact hu_mem
  have hg_tab : Basis.HasTable g.M := by
    intro v hv i hi
    have hb1 : 189 < Basis.tableBase + 16 * v + i := by
      have : 189 < Basis.tableBase := by decide
      omega
    have hb2 : Basis.tableBase + 16 * v + i < slot2L 62 := by
      have : Basis.tableBase + 256 ≤ buffer2L := ht
      have : buffer2L ≤ slot2L 62 := Nat.le_add_right ..
      omega
    have hb3 : Basis.tableBase + 16 * v + i < slot2L 63 := by
      have : slot2L 62 ≤ slot2L 63 := slot2L_mono (by decide)
      omega
    have hreg : regs ≤ Basis.tableBase + 16 * v + i := by
      have : regs ≤ Basis.tableBase := by decide
      omega
    exact (congrArg wK ((hg_fr _ hb1 (.inl hb3)).trans (hu_out _ hreg (.inl hb2)))).trans (h.table v hv i hi)
  have hbut := Basis.butterfly_sem bits2L Basis.tableBase (slot2L 63) I g hg
    (Y := fun j => (decoded2L T k).eval (Lvm6.Subfield32.point j))
    hl (by decide) (by decide) (by decide) hg_mem hg_tab hg_ev
  have hbut_sz : (semXIR I (Basis.butterfly bits2L Basis.tableBase (slot2L 63)) g).M.size = g.M.size :=
    size_sem ..
  have hbut_wf := (Basis.butterfly_static bits2L Basis.tableBase (slot2L 63) hl).1
  have hbut_nw := (Basis.butterfly_static bits2L Basis.tableBase (slot2L 63) hl).2.2.2.2.2
  have hbut_205 : rd (semXIR I (Basis.butterfly bits2L Basis.tableBase (slot2L 63)) g).M 205 = rd g.M 205 :=
    frame I _ g hbut_wf hg 205 (by decide) (hbut_nw 205 (by decide))
  have hbut_206 : rd (semXIR I (Basis.butterfly bits2L Basis.tableBase (slot2L 63)) g).M 206 = rd g.M 206 :=
    frame I _ g hbut_wf hg 206 (by decide) (hbut_nw 206 (by decide))
  generalize hb_eq : semXIR I (Basis.butterfly bits2L Basis.tableBase (slot2L 63)) g = b at hbut hbut_sz hbut_205 hbut_206
  obtain ⟨hb, hb_co, hb_fr, _⟩ := hbut
  have hb_mem : XB.mem6B ≤ b.M.size := by rw [hbut_sz]; exact hg_mem
  have hb_205 : rd b.M 205 = toWord (destination2L 0 k) :=
    hbut_205.trans ((hg_fr 205 (by decide) (.inl (by decide))).trans ((hu_hi 205 (by decide) (by decide)).trans h.pSrc))
  have hb_206 : rd b.M 206 = toWord (slot2L k) :=
    hbut_206.trans ((hg_fr 206 (by decide) (.inl (by decide))).trans ((hu_hi 206 (by decide) (by decide)).trans h.pDst))
  have hslot_lo : regs ≤ slot2L k := (by decide : regs ≤ buffer2L).trans (Nat.le_add_right ..)
  have hslot_hi : slot2L k + dim2L ≤ slot2L 63 := by
    rw [← slot2L_step]; exact slot2L_mono (by omega)
  have h3 := copyOut2L_sem I b hb hb_mem (slot2L k) hb_206 hslot_lo hslot_hi
  generalize hw_eq : semXIR I copyOut2L b = w at h3
  obtain ⟨hw, hw_sz, hw_cp, hw_out, hw_hi⟩ := h3
  have hw_205 : rd w.M 205 = toWord (destination2L 0 k) := (hw_hi 205 (by decide) (by decide)).trans hb_205
  have hw_206 : rd w.M 206 = toWord (slot2L k) := (hw_hi 206 (by decide) (by decide)).trans hb_206
  let advPs : List Prim := [.const 203 (toWord (degree2L 0 + 1)), .op .add 205 205 203,
        .const 203 (toWord dim2L), .op .add 206 206 203]
  have hf_inv : X.Inv (semXIR I (.blk advPs) w).M := inv_sem I (by simp [advPs, WF, Prim.dst]) hw
  have hf_rd : rd (semXIR I (.blk advPs) w).M = kcEval advPs (rd w.M) :=
    kc_blk_rd (by simp [advPs, Prim.dst]) I w hw.1
  have hbody_eq : semXIR I normBody2L s = semXIR I (.blk advPs) w := by
    unfold normBody2L normWork2L normAdv2L
    rw [semXIR_seq, hu_eq, semXIR_seq, semXIR_seq, semXIR_seq, hg_eq, hb_eq, hw_eq]
  rw [hbody_eq]
  have hfr_adv (z : Nat) (hz' : regs ≤ z) :
      rd (decS 209 (semXIR I (.blk advPs) w)).M z = rd w.M z := by
    rw [rd_decS (by unfold regs at hz'; omega), hf_rd]
    simp [advPs, kcEval, kcStep, upd, show z ≠ 206 by unfold regs at hz'; omega,
      show z ≠ 203 by unfold regs at hz'; omega, show z ≠ 205 by unfold regs at hz'; omega]
  have hfr_before (z : Nat) (hz' : regs ≤ z) (hlo_s : z < slot2L k) :
      rd (decS 209 (semXIR I (.blk advPs) w)).M z = rd s.M z := by
    have hz62 : z < slot2L 62 := lt_of_lt_of_le hlo_s (slot2L_mono (by omega))
    have hz63 : z < slot2L 63 := lt_of_lt_of_le hlo_s (slot2L_mono (by omega))
    exact (hfr_adv z hz').trans ((hw_out z hz' (.inl hlo_s)).trans
      ((hb_fr z hz' (.inl hz63)).trans ((hg_fr z (by unfold regs at hz'; omega) (.inl hz63)).trans
        (hu_out z hz' (.inl hz62)))))
  constructor
  · exact inv_decS hf_inv (by decide)
  · rw [size_decS, size_sem, hw_sz, hbut_sz, hgrid_sz, hu_sz, h.size]
  · intro v hv i hi
    have hreg : regs ≤ Basis.tableBase + 16 * v + i :=
      (by decide : regs ≤ Basis.tableBase).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    have hlt : Basis.tableBase + 16 * v + i < slot2L k := by
      have : buffer2L ≤ slot2L k := Nat.le_add_right ..
      omega
    exact (congrArg wK (hfr_before _ hreg hlt)).trans (h.table v hv i hi)
  · rw [rd_decS (by decide : 209 ≠ 205), hf_rd]
    simp [advPs, kcEval, kcStep, upd, XOp.eval]
    rw [hw_205, dest2L_step]; simp [toWord, BitVec.ofNat_add]
  · rw [rd_decS (by decide : 209 ≠ 206), hf_rd]
    simp [advPs, kcEval, kcStep, upd, XOp.eval]
    rw [hw_206, slot2L_step]; simp [toWord, BitVec.ofNat_add]
  · intro i hi j hj
    by_cases heq : i = k
    · subst heq
      have hreg : regs ≤ slot2L i + j := hslot_lo.trans (Nat.le_add_right ..)
      dsimp only [rdK]
      rw [hfr_adv _ hreg, hw_cp j hj]
      exact hb_co j hj
    · have hi' : i < k := by omega
      have hreg : regs ≤ slot2L i + j := (by decide : regs ≤ buffer2L).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
      have hlt : slot2L i + j < slot2L k := by
        have hstep := slot2L_mono (show i + 1 ≤ k by omega)
        rw [slot2L_step] at hstep; omega
      exact (congrArg wK (hfr_before _ hreg hlt)).trans (h.done i hi' j hj)
  · intro a ha j hj
    have hreg : regs ≤ destination2L 0 a + j := (hp.trans (dest2L_mono 0 (Nat.zero_le a))).trans (Nat.le_add_right ..)
    have hlt : destination2L 0 a + j < slot2L k := by
      have h1 := (dest2L_mono 0 (show a + 1 ≤ 64 by omega)).trans hq
      rw [dest2L_step] at h1
      have : buffer2L ≤ slot2L k := Nat.le_add_right ..
      omega
    exact (congrArg wK (hfr_before _ hreg hlt)).trans (h.srcOk a ha j hj)

theorem normalizationLoop2L_sem (T : Tup E2 5) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hd : DegLE (degree2L 0) T) (atMem : DecodedAt2L 0 T s.M) :
    let t := semXIR I normalizationLoop2L s
    X.Inv t.M ∧ ∀ i < 62, ∀ j < dim2L, rdK t.M (slot2L i + j) = gridValue2L (decoded2L T) i j := by
  obtain ⟨_, _, _, hp, hq, _, _⟩ := basis2L_limits
  have htab := Basis.table_sem I s hs hz
  have htab_sz : (semXIR I Basis.table s).M.size = s.M.size := size_sem ..
  generalize ht_eq : semXIR I Basis.table s = a at htab htab_sz
  obtain ⟨ha, htable, htf, _⟩ := htab
  let initPs : List Prim := [.const 205 (toWord (destination2L 0 0)),
    .const 206 (toWord buffer2L), .const 208 (toWord 62)]
  let b := semXIR I (.blk initPs) a
  have hb : X.Inv b.M := inv_sem I (by simp [initPs, WF, Prim.dst]) ha
  have hbr : rd b.M = kcEval initPs (rd a.M) := kc_blk_rd (by simp [initPs, Prim.dst]) I a ha.1
  have hb_sz : b.M.size = s.M.size := (size_sem ..).trans htab_sz
  have hb_mem (z : Nat) (hz' : regs ≤ z) : rd b.M z = rd a.M z := by
    rw [hbr]; simp [initPs, kcEval, kcStep, upd, show z ≠ 208 by unfold regs at hz'; omega,
      show z ≠ 206 by unfold regs at hz'; omega, show z ≠ 205 by unfold regs at hz'; omega]
  have hst0 : NormState T s.M 0 ⟨entryK 209 208 (toWord 62) b.M, b.o⟩ := by
    refine ⟨inv_entryK hb (by decide), by simp only [size_entryK, hb_sz], ?_, ?_, ?_,
      fun _ hi => False.elim (by omega), ?_⟩
    · intro v hv i hi
      have hreg : regs ≤ Basis.tableBase + 16 * v + i :=
        (by decide : regs ≤ Basis.tableBase).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
      exact (congrArg wK ((entryK_frame _ (by unfold regs at hreg; omega)
        (by unfold regs cTmp at *; omega)).trans (hb_mem _ hreg))).trans (htable v hv i hi)
    · rw [entryK_frame _ (by decide) (by decide), hbr]; simp [initPs, kcEval, kcStep, upd]
    · rw [entryK_frame _ (by decide) (by decide), hbr]; simp [initPs, kcEval, kcStep, upd, slot2L]
    · intro k hk j hj
      have hreg : regs ≤ destination2L 0 k + j :=
        (hp.trans (dest2L_mono 0 (Nat.zero_le k))).trans (Nat.le_add_right ..)
      have hlt : destination2L 0 k + j < Basis.tableBase := by
        have h1 := (dest2L_mono 0 (show k + 1 ≤ 64 by omega)).trans hq
        rw [dest2L_step] at h1; omega
      exact (congrArg wK ((entryK_frame _ (by unfold regs at hreg; omega)
        (by unfold regs cTmp at *; omega)).trans ((hb_mem _ hreg).trans
          (htf _ hreg (.inl hlt))))).trans (atMem k hk j hj)
  have hb208 : rd b.M 208 = toWord 62 := by rw [hbr]; simp [initPs, kcEval, kcStep, upd]
  have hrun := loopK_run I (c := 209) (n := 208) normBody2L (NormState T s.M) b hb
    (by decide) (by decide) (by decide) hb208 (by decide : 62 < 2^64) hst0
    (normBody2L_sem T I s.M hz hd)
  rw [normalizationLoop2L, semXIR_seq, ht_eq, semXIR_seq]
  exact ⟨hrun.inv, hrun.done⟩

/-! ### 3. Compact `finishLoop2L` (`sizeIR ≤ 78,000`) and `trial_terminal2L` (`sizeIR ≤ 385,000 ≤ 487,841`) -/

def finishLoop2L : XIR :=
  .seq normalizationLoop2L (.seq install2L (.seq Unified.Emit.unpack Unified.Emit.emit))

attribute [local irreducible] normalizationLoop2L install2L Unified.Emit.unpack Unified.Emit.emit decodeWit Unified.Emit.packet

theorem finishLoop2L_static (t : Nat) :
    SafeStage finishLoop2L ∧ outs finishLoop2L t ≤ outCap ∧ sizeIR finishLoop2L ≤ 78000 ∧
    Lvm.X.cost finishLoop2L t ≤ 285000000000 := by
  obtain ⟨wf, nl, no, sz, ct⟩ := normalizationLoop2L_static t
  obtain ⟨a, b, c, d, e⟩ := install2L_static t
  obtain ⟨ew, en, ec, eo⟩ := Unified.Emit.bounded t
  have uw : WF Unified.Emit.unpack := by
    unfold Unified.Emit.unpack; exact ⟨XB.wf_unpackIR _ _, XB.wf_unpackIR _ _⟩
  have un : NoLoopT Unified.Emit.unpack := by
    unfold Unified.Emit.unpack; exact ⟨XB.noLoopT_unpackIR _ _, XB.noLoopT_unpackIR _ _⟩
  have fixed : NoLoopT finishLoop2L := ⟨nl, b, un, en⟩
  refine ⟨⟨⟨wf, a, uw, ew⟩, fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' fixed s⟩, ?_, ?_, ?_⟩
  · simp only [finishLoop2L, outs, no_outputs _ _ no, no_outputs _ _ c, Unified.Emit.unpack,
      XB.outs_unpackIR, zero_add]
    exact eo
  · have hu : sizeIR Unified.Emit.unpack ≤ 200 := by
      simp only [Unified.Emit.unpack, sizeIR, XB.sizeIR_unpackIR]; decide
    have he := Unified.Emit.measured.1
    rw [finishLoop2L, sizeIR, sizeIR, sizeIR]
    omega
  · have hu : Lvm.X.cost Unified.Emit.unpack t ≤ 50000000 := by
      simp only [Unified.Emit.unpack, Lvm.X.cost, XB.cost_unpackIR, XB.halfStrideB]; decide
    rw [finishLoop2L, Lvm.X.cost, Lvm.X.cost, Lvm.X.cost]
    omega

noncomputable section

theorem finishLoop2L_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (T : Tup E2 5)
    (hd : DegLE (degree2L 0) T) (atMem : DecodedAt2L 0 T s.M)
    {vk c : Digest} {h : Header} (ok : Unified.Emit.Checked vk c (recover2L T) h) :
    decodeWit (semXIR I finishLoop2L s).o.toList = some (Unified.Emit.output (recover2L T) h) := by
  let a := semXIR I normalizationLoop2L s
  let b := semXIR I install2L a
  let z := semXIR I Unified.Emit.unpack b
  obtain ⟨ha, data⟩ := normalizationLoop2L_sem T I s hs hz hd atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hb, heap⟩ := install2L_sem T I a ha size data
  have room : XB.mem6B ≤ b.M.size := by unfold b; rw [size_sem]; exact size
  have no : b.o = #[] := by
    unfold b a
    rw [sem_o _ _ _ (install2L_static 0).2.2.1, sem_o _ _ _ (normalizationLoop2L_static 0).2.2.1, empty]
  obtain ⟨hz', out, got⟩ := Unified.Emit.unpack_sem I b hb room _ heap
  rw [Unified.Emit.packet_padded] at got
  have read : parse (child z.M tB6 (tB6 + 34875)).π = some h := by rw [got]; exact ok.read
  have eq := node_sem I z hz' tB6 (tB6 + 34875) (by decide)
    (by change tB6 + 34875 < 2^40; decide) (by decide) (by decide)
  rw [binding _ _ _ h read, got, out, no, Array.toList_empty, List.nil_append] at eq
  rw [finishLoop2L, semXIR_seq, semXIR_seq, semXIR_seq, Unified.Emit.emit]
  change decodeWit (semXIR I (nodeOut tB6 (tB6 + 34875)) z).o.toList = _
  rw [eq]
  exact decodeWit_witWords _ (fits_of_rel ok.rel)

end

def trial_terminal2L : XIR :=
  indexed2L (ingest2L (stagedSetup2L (bitPrepare2L (.seq Machine.setLimits stage2L)))) finishLoop2L

private theorem setup_size2L :
    let pre := bitPrepare2L (.seq Machine.setLimits stage2L)
    sizeIR (stagedSetup2L pre 0) + sizeIR (stagedSetup2L pre 1) ≤ 270000 := by
  have := (Machine.setLimits_static 0).2.2.1
  have := stage2L_static.2.2.1
  have := (bitInputs2L_static 0 0).2.2.1
  have := (bitInputs2L_static 1 0).2.2.1
  have := (rebuild2L_static 0 0).2.2.1
  have h1 : sizeIR (rebuild2L 1) ≤ 15000 := (build2L_static 1 0).2.2.2.1
  simp only [stagedSetup2L, bitPrepare2L, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, sizeIR]
  omega

theorem trial_resources2L : TerminalOk trial_terminal2L ∧ sizeIR trial_terminal2L ≤ 487841 := by
  have bounds := finishLoop2L_static
  let pre := bitPrepare2L (.seq Machine.setLimits stage2L)
  have st (i : Fin 2) : SafeStage (pre i) ∧ hasOut (pre i) = false := by
    obtain ⟨a, b, _⟩ := Machine.setLimits_static 0
    obtain ⟨c, d, _⟩ := stage2L_static
    obtain ⟨e, f, _⟩ := bitInputs2L_static i 0
    unfold pre bitPrepare2L
    split
    · exact ⟨(a.seq c).seq e, by simp [hasOut, b, d, f]⟩
    · exact ⟨e, f⟩
  have setup (i : Fin 2) : SafeStage (stagedSetup2L pre i) ∧ hasOut (stagedSetup2L pre i) = false :=
    ⟨(st i).1.seq (rebuild2L_static i 0).1, by
      simp only [stagedSetup2L, hasOut, (st i).2, (rebuild2L_static i 0).2.1, Bool.or_self]⟩
  have n : sizeIR (stagedSetup2L pre 0) + sizeIR (stagedSetup2L pre 1) ≤ 270000 := setup_size2L
  have m := (bounds 0).2.2.1
  have htok : TerminalOk trial_terminal2L :=
    (probe_resources2L (stagedSetup2L pre) finishLoop2L (fun i => (setup i).1)
      (fun i => (setup i).2) (bounds 0).1 (fun t => (bounds t).2.1) (by omega) (by
        intro t
        have := (bitInputs2L_static 0 t).2.2.2
        have := (bitInputs2L_static 1 t).2.2.2
        have := (rebuild2L_static 0 t).2.2.2
        have := (rebuild2L_static 1 t).2.2.2
        have := (bounds t).2.2.2
        have := (Machine.setLimits_static t).2.2.2
        have := stage2L_static.2.2.2 t
        simp only [stagedSetup2L, pre, bitPrepare2L, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, Lvm.X.cost]
        omega)).1
  refine ⟨htok, ?_⟩
  have hsc0 := (JointScan2L.scan_static 0).2.2.1
  have hsc1 := (JointScan2L.scan_static 1).2.2.1
  have hcol := (columns2L_budget 0).2
  have hix := (index2L_static 0).1
  have hing0 := (ingest2L_static (stagedSetup2L pre) 0 (setup 0).1 (setup 0).2).2.2.1
  have hing1 := (ingest2L_static (stagedSetup2L pre) 1 (setup 1).1 (setup 1).2).2.2.1
  change sizeIR (indexed2L (ingest2L (stagedSetup2L pre)) finishLoop2L) ≤ 487841
  simp only [indexed2L, pipeline2L, level2L, indexedIngest2L,
    show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, show (1 : Fin 2).val = 1 from rfl, Fin.val_zero, sizeIR]
  omega

/-- Resource certificate on the full contract input domain, independent of
the semantic recovery proof on accepting logs. -/
theorem trial_computes2L (outside : Digest → Proof → Log → Option Wit) :
    Computes (Unified.Machine.machine trial_terminal2L)
      (Unified.Machine.E trial_terminal2L outside) XB.fuel6B :=
  Unified.Machine.computes trial_terminal2L trial_resources2L.1 outside

theorem private_program_size2L :
    (Unified.Machine.machine trial_terminal2L).body.size ≤ progCap :=
  Unified.Machine.program_size trial_terminal2L trial_resources2L.2

end Packed674.S2.TerminalXIR2L
