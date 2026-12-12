import G3C24Pub
import T24HNode
import Lvm6NodeBCopy

/-!
From Shape B's per-copy interface to the actual T24 node rows.
The table-free instance is only an adapter for the parent's wiring lemmas.
The program, memory, read check and CC gadget all use the original instance.
-/
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

namespace Lvm6.Node.T24

open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.QSig Lvm.QLink Lvm.Har
open LeanVM.Parameters
open Lvm6.Q Lvm6.QD Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.Mb Lvm6.Ty
open Lvm6.NodeB (noMb noMb_τ tgoodE_noMb nonReadd_noMb)
open Lvm6.NodeB.T24H (CopyIn24)
open Lvm6.Node.Ti (progOfSt st0Q)

-- Both projections are taken from the prefix that allocates the cap reads.
def copyWords24 (lay : Lay) :=
  wordsOf (mbPar24 lay) (capCellsF (progOfSt (preQ24 lay st0Q).2)) lay

def copyWa24 (lay : Lay) (k : ℕ) : ℕ := ((copyWords24 lay).getD k (0, 0)).1
def copyWv24 (lay : Lay) (k : ℕ) : ℕ := ((copyWords24 lay).getD k (0, 0)).2

theorem copyTables24 (lay : Lay) :
    (tiOfLM24 lay (progMbT24 lay)).mbT = mbTOf24 (mbPar24 lay) (copyWa24 lay) (copyWv24 lay) := rfl

attribute [local irreducible] seedBlocks24 capTaus24 P6T24 opens24 progMbT24

variable (lay : Lay) (P : V.PT)
local notation "Circuit" => (tiOfLM24 lay (progMbT24 lay))

/-- Reconstruct all reads using the lookup on the Shape B stack and the seed cells
of this view. In particular, no mini-bus run on the individual view is needed. -/
theorem copyReadd24 (h : StaticFacts24 Circuit P) (Pm : MbPar) (wa wv : ℕ → ℕ)
    (hT : (Circuit).mbT = mbTOf24 Pm wa wv) (hsb : Pm.sb = sbC)
    (x : Hdr) (q : Stack) (hc : CopyIn24 Circuit Pm wa wv x q) :
    ReaddOk (Circuit).Q (memTi Circuit L6 (pwOf Circuit (Lvm6.hdrBytes x)) (toPair24 q)) := by
  obtain ⟨_, _, _, hW, hbus, _⟩ := hc
  set pw := pwOf Circuit (Lvm6.hdrBytes x)
  have hw := grdB_sound h.layout h.grounded
  have hn := nonReadd_noMb Circuit pw (toPair24 q) hw.wf hw.twinsOk hw.noE3 (staticFactsOk24 h) hW
  refine readdOk_of_chk24 Circuit L6 pw (toPair24 q).1 (toPair24 q).2 Pm wa wv hT h.asm.readd hbus ?_ hn
  intro i hi j hj
  have hb : seedBlocks24[i] < 2 ^ 14 :=
    of_decide_eq_true (List.all_eq_true.mp mbGeometry24.2.2.1 _ (List.getElem_mem hi))
  have hs : 2 ^ mbBlk6 * seedBlocks24[i] + j < 2 ^ 18 := by
    norm_num [mbBlk6] at hb hj ⊢
    omega
  rw [hsb, Nat.one_mul, Nat.add_assoc]
  refine ⟨(Nat.add_lt_add_left hs _).trans_le h.asm.streamIn, ?_⟩
  change (memTi Circuit L6 pw (toPair24 q)).k (sbC + _) = _
  rw [stream_cell24 lay P h pw q hs, comCell_main24 q]
  · simp only [streamIdx24]
    rw [← Nat.add_assoc, Nat.add_comm recOff24 (2 ^ mbBlk6 * seedBlocks24[i])]
  · have : recOff24 = 3670016 := rfl
    simp only [streamIdx24, this]
    norm_num [mbBlk6] at hs ⊢
    omega

/-- The segments include the CC computation for the real T24 tables. -/
theorem copyRows24 (h : StaticFacts24 Circuit P) (pw : ℕ → FK) (q : Stack)
    (hW : WiringRelE (Circuit).Q lay ((Circuit).zOf L6 pw (toPair24 q).1 (toPair24 q).2))
    (hrd : ReaddOk (Circuit).Q (memTi Circuit L6 pw (toPair24 q))) :
    OkAt (ctxOf (Circuit).Q) (memTi Circuit L6 pw (toPair24 q)) (famQ24 lay (Circuit).mbT) ⟨nK, 0⟩ := by
  have hw := grdB_sound h.layout h.grounded
  exact segs_of_tgoodE (famQ24 lay (Circuit).mbT) nK 0 (noMb Circuit) L6 (noMb_τ _ _) pw (toPair24 q)
    (progMbT24_program lay) hw.wf hw.twinsOk hw.noE3 ⟨h.layout, h.one⟩ hrd
    (tgoodE_noMb Circuit pw (toPair24 q) hW)

/-- The external lanes of G3R24NodeInputs depend only on wiring and the node flag. -/
theorem copyInputs24 (pw : ℕ → FK) (q : Stack)
    (h : StaticFacts24 Circuit P)
    (hW : WiringRelE (Circuit).Q lay ((Circuit).zOf L6 pw (toPair24 q).1 (toPair24 q).2))
    (hflag : (memTi Circuit L6 pw (toPair24 q)).k lay6.fg = 1) :
    let Ti := Circuit
    let M := memTi Ti L6 pw (toPair24 q)
    let so := soOf24 lay
    QIn6 P6T24 opens24 lay6 (wsOf M) M ∧
      SigBits sigI so.1 M.k ∧ SigBitsC sigIl so.2.pa M.k ∧
      PowLanes6 P6T24 (wsOf M) := by
  let Ti := Circuit
  let M := memTi Ti L6 pw (toPair24 q)
  let z := Ti.zOf L6 pw (toPair24 q).1 (toPair24 q).2
  have hGrd := grdB_sound h.layout h.grounded
  have hok : Ti.Ok := ⟨h.layout, h.one⟩
  have hrows : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE (noMb Ti) L6 (noMb_τ _ _) pw (toPair24 q) hok hGrd.noE3
      (tgoodE_noMb Ti pw (toPair24 q) hW) hblk
  have hl := h.nodeLayout
  simp only [nodeLayB3T24, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨hp, hq⟩, -⟩, -⟩, hb⟩, -⟩ := hl
  have hb' := bitsAux24_sound hb
  have hc : lay.cst = [(zC, [0]), (qtC, qltData6 P6T24 lay6)] := by
    have ht := of_decide_eq_true hq
    simpa only [tiOfLM24, cstOf6T24, qltData6F_eq] using ht
  have hs : ∀ j < 2 ^ 18, M.k (sbC + j) = laneK (wsOf M) j :=
    fun j hj ↦ (laneK_wsOf M hj).symm
  have hp' : PowRowsHold24 lay z := by
    intro a ha
    obtain ⟨bw, hmem⟩ := powAuxInB24_sound hp a ha
    exact ⟨bw, hrows _ hmem⟩
  have hw : hashedLen6 P6T24 ≤ 8 * (wsOf M).length := by
    rw [plan24_eq, R8T24.blocks_P17T24.1, wsOf_length]
    decide
  exact ⟨⟨hflag, hs, fun _ hx ↦ qlt_of_cst_aux hc z hx, posBits24_of hb' hrows⟩,
    sigBits24P hb' hrows, sigBitsC24P hb' hrows,
    powLanes24_of_rows hp' hs hw (wsOf_length M).le⟩

end Lvm6.Node.T24
