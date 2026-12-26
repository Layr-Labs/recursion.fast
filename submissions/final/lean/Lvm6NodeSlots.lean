import Lvm6NodeDeploy
import Lvm6NodeQ
import Lvm6TySpecP
import LvmVFastQ
import Lvm6QAccept
import SmallCapsPow
import Lvm6NodeChildOk
import LvmE2QPow

section
-- Lvm6NodeWire
-- New for lvm6 (WP NODE3). The wiring bridge (NODE §7 (ii)): the typed relation `TGoodE` of an instance whose
-- program is a gadget's (`toProgramF`) gives that gadget's segments and assertions at the program's first
-- pointer, so every `HsA` conclusion of the gadget holds on the memory read off the candidate's words.

/-!
# `TGoodE ⟹ SegsHold ∧ SegsAssert` (WP NODE3, item 5)

* **`segs_of_tgoodE`**: for `Ti.Q = toProgramF nK nE m`, with the program and twin checks (`wf`, `twinsOk`), no
  `E3` row (`NoE3`), the instance check `Ti.Ok` and the mini-bus obligation `ReaddOk`, the first conjunct of
  `TGoodE` (the relation at `E2`) gives `SegsHold` and `SegsAssert` of `m`'s segments at `⟨nK, nE⟩` on
  `memOf Ti.lay (Ti.zOf …)`. Season 1's `holds_of_wiringT` (through `wiringRelE_iff`), then
  `toProgram_holds`/`toProgram_asserts`.
* **`hsA_of_tgoodE`**: an `HsA` fact of `m` (in the program's context) holds of `m`'s output there.
* **`hsA_first_of_tgoodE`**: for a program that runs `m` first (`m >>= f`), an `HsA` fact of `m` holds of some
  output; with `node6E_har` this gives the tree, sponge, link and typed conclusions on the deployed program.

The static facts (`wf`, `twinsOk`, `NoE3`, `Ti.Ok`) are the guard's (`staticOk6`); `ReaddOk` is the mini-bus's.
-/

set_option autoImplicit false

namespace Lvm6.Node

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm.Har Lvm.E2V Lvm.Q2 LeanVM.Protocol
open Lvm6.Ty (TInst6 TGoodE WiringRelE NoE3 wiringRelE_iff)
open Lvm6.QK
open Lvm6.QD

/-- The memory a candidate pair's words define (`memOf` of `zOf`). -/
noncomputable def memTi (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec) : Mem :=
  memOf Ti.lay (Ti.zOf L pw p.1 p.2)

/-- **The wiring bridge**: the typed relation gives the gadget's segments and assertions. -/
theorem segs_of_tgoodE {α : Type} (m : BM α) (nK nE : ℕ) (Ti : TInst6) (L : Lvm.M3.Lay)
    (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)
    (hQ : Ti.Q = Lvm.VF.toProgramF nK nE m) (hwf : Ti.Q.wf = true) (htw : Ti.Q.twinsOk = true)
    (hE3 : NoE3 Ti.Q Ti.lay) (hok : Ti.Ok) (hrd : ReaddOk Ti.Q (memTi Ti L pw p))
    (hg : TGoodE Ti L pw p) :
    SegsHold (ctxOf Ti.Q) (memTi Ti L pw p) ⟨nK, nE⟩ (m ⟨nK, nE⟩).2 ∧
      SegsAssert (memTi Ti L pw p) ⟨nK, nE⟩ (m ⟨nK, nE⟩).2 := by
  have hone : Ti.zOf L pw p.1 p.2 Ti.lay.one = 1 := by
    unfold TInst6.zOf
    rw [hok.2]
  have hT := (wiringRelE_iff hok.1 hE3).mp hg
  obtain ⟨hH, hA⟩ := holds_of_wiringT Ti.Q Ti.lay _ hwf htw hok.1 hone hT hrd
  have hQ' : Ti.Q = toProgram nK nE m := by rw [hQ, Lvm.VF.toProgramF_eq]
  rw [hQ'] at hH hA ⊢
  exact ⟨(toProgram_holds nK nE m _).mp hH, (toProgram_asserts nK nE m _).mp hA⟩

/-- **An `HsA` fact of the program's gadget holds** on a good pair's memory. -/
theorem hsA_of_tgoodE {α : Type} (m : BM α) (nK nE : ℕ) (Ti : TInst6) (L : Lvm.M3.Lay)
    (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)
    (hQ : Ti.Q = Lvm.VF.toProgramF nK nE m) (hwf : Ti.Q.wf = true) (htw : Ti.Q.twinsOk = true)
    (hE3 : NoE3 Ti.Q Ti.lay) (hok : Ti.Ok) (hrd : ReaddOk Ti.Q (memTi Ti L pw p))
    (hg : TGoodE Ti L pw p) {P : α → Prop} (h : HsA (ctxOf Ti.Q) (memTi Ti L pw p) m P) :
    P (m ⟨nK, nE⟩).1 := by
  obtain ⟨hH, hA⟩ := segs_of_tgoodE m nK nE Ti L pw p hQ hwf htw hE3 hok hrd hg
  exact h _ hH hA

/-- An `HsA` fact of the first part of a composed gadget. -/
theorem hsA_bind_fst {c : Ctx} {M : Mem} {α β : Type} {m : BM α} {f : α → BM β} {P : α → Prop}
    (h : HsA c M m P) : HsA c M (m >>= f) fun _ ↦ ∃ a, P a := by
  refine hsA_bind h fun a ha ↦ ?_
  intro _ _ _
  exact ⟨a, ha⟩

/-- **The first part of the program**: an `HsA` fact of `m` holds of some output when `Ti.Q` runs `m >>= f`. -/
theorem hsA_first_of_tgoodE {α β : Type} (m : BM α) (f : α → BM β) (nK nE : ℕ) (Ti : TInst6) (L : Lvm.M3.Lay)
    (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)
    (hQ : Ti.Q = Lvm.VF.toProgramF nK nE (m >>= f)) (hwf : Ti.Q.wf = true) (htw : Ti.Q.twinsOk = true)
    (hE3 : NoE3 Ti.Q Ti.lay) (hok : Ti.Ok) (hrd : ReaddOk Ti.Q (memTi Ti L pw p))
    (hg : TGoodE Ti L pw p) {P : α → Prop} (h : HsA (ctxOf Ti.Q) (memTi Ti L pw p) m P) : ∃ a, P a :=
  hsA_of_tgoodE (m >>= f) nK nE Ti L pw p hQ hwf htw hE3 hok hrd hg (P := fun _ ↦ ∃ a, P a) (hsA_bind_fst h)

end Lvm6.Node

end

-- New for lvm6 (WP NODE3, item 4). The deployed circuit's families from its segments: `famQ6`'s rows and
-- assertions at a pointer split into `node6E`'s (at any typed instance on the same layout), `Q_link`'s, `Q_sig`'s,
-- the `σ_leaf` copy's and CC's, at explicit pointers; CA's `childLink6` then gives `hQ` and the `σ_leaf` signature.

/-!
# The SLOT conclusions on the deployed circuit (WP NODE3)

* **`ty6_congr`, `node6E_congr`**: the typed gadgets read their instance only through its layout (`pubBase`,
  `sflatBase`; `qacc6` ignores the program), so `node6E` on the exporter's `tiOf lay` is `node6E` on any instance
  with layout `lay`, in particular the one whose program is `progQ6 lay` itself.
* **`famQ6_parts`**: `Ok` of `famQ6 lay` at `p` gives `Ok` of each family at its pointer (`pL`, `pS`, `pY`, `pC`).
* **`powLanes6_of_rows`**: `PowLanes6 P6 ws` (NODE2's `pow` input) from the PoW blocks' rows (`PowRowsHold`) and
  the stream cells; the grind bound `g ≤ 64` of every plan entry is static (`powG64B_P17`).
* **`famQ6_link`**: CA's `childLink6` at the deployed cells (`lay6`, `sigI`, `sigIl`; the static facts at `P17`
  discharged: `streamOkP17`, `opensOKP17`, `qOkP17`, `cdConsts_P17`, `sigI.cL = lay6.cp`): `hQ` of
  `childOk_of_node` and the `σ_leaf` signature, from `childLink6`'s input facts only.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.QK.W LeanVM.Parameters
open Lvm6.Ty (TInst6)

/-! ## The typed gadgets read the layout only -/

theorem qacc6_congr (Q Q' : Program) : qacc6 Q = qacc6 Q' := rfl

theorem ty6_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay) : ty6 Ti = ty6 Ti' := by
  funext pubC ain yIn own ownY a gate
  simp only [ty6, wire6, pubBase, onesOf, h, qacc6_congr Ti.Q Ti'.Q]

theorem node6E_congr {Ti Ti' : TInst6} (h : Ti.lay = Ti'.lay) : node6E Ti = node6E Ti' := by
  funext pubC ain yIn own ownY gate
  simp only [node6E, ty6_congr h]

/-! ## The families at their pointers -/

theorem ok_bind' {c : Ctx} {M : Mem} {α β : Type} {m : BM α} {f : α → BM β} {p : Ptr}
    (h : SegsHold c M p ((m >>= f) p).2 ∧ SegsAssert M p ((m >>= f) p).2) :
    (SegsHold c M p (m p).2 ∧ SegsAssert M p (m p).2) ∧
      (SegsHold c M (p.adv (m p).2) (f (m p).1 (p.adv (m p).2)).2 ∧
        SegsAssert M (p.adv (m p).2) (f (m p).1 (p.adv (m p).2)).2) := by
  obtain ⟨h1, h2⟩ := h
  rw [hold_bind] at h1
  rw [assert_bind] at h2
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `node6E` at the deployed cells. -/
def n6 (lay : Lay) : BM NodeOutE := node6E (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC

/-- `Q_link`'s pointer. -/
def pL (lay : Lay) (p : Ptr) : Ptr := p.adv (n6 lay p).2

/-- `Q_sig`'s pointer. -/
def pS (lay : Lay) (p : Ptr) : Ptr := (pL lay p).adv (layerLink (pL lay p)).2

/-- The `σ_leaf` copy's pointer. -/
def pY (lay : Lay) (p : Ptr) : Ptr := (pS lay p).adv ((qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) (pS lay p)).2

/-- CC's pointer. -/
def pC (lay : Lay) (p : Ptr) : Ptr := (pL lay p).adv (famR (pL lay p)).2

/-- A gadget's rows and assertions hold at `q`. -/
abbrev OkAt (c : Ctx) (M : Mem) {α : Type} (m : BM α) (q : Ptr) : Prop :=
  SegsHold c M q (m q).2 ∧ SegsAssert M q (m q).2

/-- **The families of the deployed circuit at their pointers.** -/
theorem famQ6_parts {c : Ctx} {M : Mem} {lay : Lay} {p : Ptr} (h : OkAt c M (famQ6 lay) p) :
    OkAt c M (n6 lay) p ∧ OkAt c M (layerLink) (pL lay p) ∧
      OkAt c M (qsig6 sigI sigIl sbC) (pS lay p) ∧ OkAt c M (sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) (pY lay p) ∧
      OkAt c M (ccGo (n6 lay p).1 lay ccbC gateC) (pC lay p) := by
  obtain ⟨h1, h2⟩ := ok_bind' (m := n6 lay) (f := fun o ↦ famR >>= fun _ ↦ ccGo o lay ccbC gateC) h
  obtain ⟨h3, h4⟩ := ok_bind' (m := famR) (f := fun _ ↦ ccGo (n6 lay p).1 lay ccbC gateC) h2
  obtain ⟨h5, h6⟩ := ok_bind' (m := layerLink) (f := fun _ ↦
    (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦ sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h3
  obtain ⟨h7, h8⟩ := ok_bind' (m := qsig6 sigI sigIl sbC >>= fun _ ↦ pure ())
    (f := fun _ ↦ sigLeafCopy6 dstC (sgC + 597) (pbC + 1)) h6
  obtain ⟨h9, -⟩ := ok_bind' (m := qsig6 sigI sigIl sbC) (f := fun _ ↦ (pure () : BM Unit)) h7
  exact ⟨h1, h5, h9, h8, h4⟩

/-- **`node6E` on a typed instance with the deployed layout** (for `node6E_har`). -/
theorem famQ6_node {c : Ctx} {M : Mem} {Ti : TInst6} {p : Ptr} (h : OkAt c M (famQ6 Ti.lay) p) :
    OkAt c M (node6E Ti (pubCOf Ti.lay) ainC yInC ownC ownYC gateC) p := by
  have e : node6E Ti = node6E (tiOf Ti.lay) := node6E_congr rfl
  rw [e]
  exact (famQ6_parts h).1

/-! ## `Q_link` and `Q_sig` -/

theorem sigI_cL : sigI.cL = lay6.cp := rfl

open Multiproof.SmallCaps

def SignedChildLink (c : Digest) (ws : List Word) : Prop :=
  (wordsBytes ws).take (hashedLen6 signedPlan) = tagTrace :: traceBytes (physicalTrace ws) ∧
    LinkOk6 planP17 c (semanticTrace ws) ∧ PadOkB (wordsBytes ws) (hashedLen6 signedPlan)

theorem signedChildDigest {M : Mem} {I : SigIn} {ws : List Word} {B : Nat}
    {ks : Nat → K} {Yl Mx X : Nat → Nat → K}
    (h : SignedChildLink (digAt M.k I.cL) ws)
    (hsize : hashedLen6 signedPlan ≤ (wordsBytes ws).length)
    (hB : B ≤ 3072) (hout : Lvm.KG.OutRel 12 25 ks Yl)
    (hlink : Lvm.KG.SpongeLink 12 (rowsBK2 B 3471 3936) ks
      (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X))
    (hBL : B = Lvm.KSponge.nBlk (hashedLen6 signedPlan))
    (hM : ∀ i < 3072, ∀ l < 17, (Mx i l).toBitVec.toNat = lw ws (17 * i + l))
    (hmd : ∀ l < 4, M.k (I.md + l) = FK.ofBF64 (Yl l (B - 1))) :
    digAt M.k I.md = traceDigest (physicalTrace ws) :=
  (digAt_of_cells6 hmd).trans (traceDigest_of_stream6 hB hout hlink h.1 hsize h.2.2 hBL hM)

theorem signedPowOK {ws : List Word} (size : hashedLen6 signedPlan ≤ 8 * ws.length)
    (h : PowLanes6 P6 ws) : PowOK6 P6 (semanticTrace ws) := by
  intro i hi st g hk
  have lanePow := h i hi st g hk
  change i < (planOf P17).length at hi
  change ((planOf P17).getD i default).k = .fs st g at hk
  rw [planOf_P17_eq] at hi hk
  change lw ws (ansLane6 (planOf P17) i + 2) < 2 ^ (64 - g) at lanePow
  rw [planOf_P17_eq] at lanePow
  obtain ⟨fixed, lane⟩ := signedPowAddress hi hk
  have hs := signedSameEntry i hi
  have hp : Lvm6.Q.powOK g (aOf (decode6 signedPlan ws) i) = true := by
    have ha := aOf_lanes6 signedStream size (i := i) (by simpa [fixed] using hs.1)
    have hb := ansLane6_bound signedStream size (e := i) (by simpa [fixed] using hs.1)
    have hl : ((ws.drop (ansLane6 signedPlan i)).take 4).length = 4 := by
      rw [List.length_take, List.length_drop]
      omega
    have answer := Lvm.QLink.u64At_digest hl ha (k := 2) (by norm_num)
    rw [Lvm.QLink.lw_of_slice (ws := ws) (a := ansLane6 signedPlan i) (n := 4) (l := 2)
      (by norm_num) (by omega)] at answer
    change Lvm6.Q.powLane (aOf (decode6 signedPlan ws) i) = _ at answer
    rw [Lvm6.Q.powOK, answer, ← lane]
    exact decide_eq_true lanePow
  rw [signedAnswer ws hi, fixed]
  exact hp

/-- **`hQ` and the `σ_leaf` signature** on the deployed circuit (CA's `childLink6`; the static facts at `P17`
discharged). The hypotheses are `childLink6`'s input facts: the stream, table and position-bit cells (`QIn6`),
the flags, the `KS` aliases and the signature bits at `Q_sig`'s pointer. -/
theorem famQ6_link {c : Ctx} {M : Mem} {lay : Lay} {p : Ptr} {ws : List Word}
    (h : OkAt c M (famQ6 lay) p) (hin : QIn6 Multiproof.SmallCaps.physicalPlan opensP17 lay6 ws M) (hProj : Multiproof.Plan.ProjectedLinks physicalPlan lay6 opensP17 M) (hws : 2 ^ 16 ≤ ws.length)
    {N : ℕ} (hinj : GInj N) (hN : c.cells .K ≤ N) (hNs : sbC + 2 ^ 16 ≤ N)
    (hinj' : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    (hg : M.k sigI.flag = 1) (hks : SigKSin sigI M.k)
    (hbits : SigBits sigI (qsig6 sigI sigIl sbC (pS lay p)).1.1 M.k)
    (hgl : M.k sigIl.flag = 1) (hksL : SigKSinC sigIl M.k)
    (hbitsL : SigBitsC sigIl (qsig6 sigI sigIl sbC (pS lay p)).1.2.pa M.k) :
    SignedChildLink (digAt M.k sigI.cL) ws ∧
      ChildHdr6 (digAt M.k sigI.vk) (digAt M.k sigI.cL) (decode6 Multiproof.SmallCaps.physicalPlan ws) ∧
      SigOk (digAt M.k sigI.vk) (digAt M.k sigI.md) (sigAt' M.k sigI.sg) = true ∧
      SigOk (digAt M.k sigIl.vk) (traceDigest []) (sigAtP M.k sigIl.sg) = true := by
  obtain ⟨-, hL, hS, -, -⟩ := famQ6_parts h
  obtain ⟨hsig, hleaf, hch, hcp, hmg, hnk⟩ := qsig6_sound (by decide) hS hg hks hbits hinj' hgl hksL hbitsL
  refine ⟨?_, ?_, hsig, hleaf⟩
  · unfold SignedChildLink
    rw [physicalPlan_eq] at hin
    have hl := hL.1
    have hA := hL.2
    simp only [layerLink, physicalPlan_eq, opensP17_eq] at hl hA
    rw [opensP17_eq] at hin
    have hqOk : QOk6 signedPlan opensTabP17 lay6 := qOk6_sound
      (qOk6_of_S signedStream (qOkS6_mono signedQOk (by decide) (by decide) (by decide)))
    rw [physicalPlan_eq, opensP17_eq] at hProj
    have hlk := signedStreamSound hqOk hin hProj hws hinj hN hNs hl hA
    exact (sigI_cL ▸ hlk)
  · have h0 : (physicalPlan.getD 0 default).len = 7 := by rw [physicalPlan_eq]; decide +kernel
    have h2 : 2 ≤ physicalPlan.length := by rw [physicalPlan_eq, signedCount]; decide
    have h1 : 152 ≤ (physicalPlan.getD 1 default).len := by rw [physicalPlan_eq]; decide +kernel
    refine childHdr6_of_cells h0 h2 h1 ?_
      (fun j hj => hin.stream j (by change j < 2 ^ 16; omega)) hcp hmg hnk hch
    rw [wordsBytes_length]
    have hl : (physicalPlan.getD 1 default).len = 856 := by rw [physicalPlan_eq]; decide +kernel
    rw [hl]
    clear * - hws
    omega

/-! ## The PoW rows (`PowLanes6`) -/

/-- **The PoW rows hold**: for every answer `(q, g)` of `powAns` the layout has a block `powBlk g bw q` whose rows
hold (the auxiliary rows of the exporter's `specOf`). -/
def PowRowsHold (lay : Lay) (z : ℕ → FK) : Prop :=
  ∀ a ∈ powAns, ∃ bw, ∀ r ∈ (powBlk a.2 bw a.1).rows, ARowHolds lay z 0 r

/-- Every grind of the plan is at most 64 bits (static). -/
def powG64B : Bool := P6.all fun e ↦ match e.k with
  | .fs _ g => decide (g ≤ 64)
  | _ => true

theorem powG64B_P17 : powG64B = true := ((Bool.and_eq_true _ _).mp nodeStaticB_true).2

theorem powG64 {i : ℕ} (hi : i < P6.length) {st g : ℕ} (hk : (P6.getD i default).k = .fs st g) :
    g ≤ 64 := by
  have hm : P6.getD i default ∈ P6 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have h := List.all_eq_true.mp powG64B_P17 _ hm
  rw [hk] at h
  exact of_decide_eq_true h

/-- **`pow` from the PoW rows**: the rows of every answer's block and the stream cells give `PowLanes6`. -/
theorem powLanes6_of_rows {lay : Lay} {z : ℕ → FK} {ws : List Word} (hrows : PowRowsHold lay z)
    (hstream : ∀ j < 2 ^ 16, (memOf lay z).k (sbC + j) = laneK ws j)
    (hw : hashedLen6 P6 ≤ 8 * ws.length) (hwl : ws.length ≤ 2 ^ 16) : PowLanes6 P6 ws := by
  intro i hi st g hk
  by_cases hg0 : g = 0
  · subst hg0
    exact (ws.getD _ 0).isLt
  have hmem : (sbC + Lvm6.Q.ansLane6 P6 i, g) ∈ powAns := by
    rw [powAns_eq]
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [hk]
    simp only [if_pos (Nat.one_le_iff_ne_zero.mpr hg0)]
  obtain ⟨bw, hb⟩ := hrows _ hmem
  have h1 := powRange_sem lay z 0 g (powG64 hi hk) (fun j ↦ .word (bw + j) 0)
    (.cell ⟨.K, sbC + Lvm6.Q.ansLane6 P6 i + 2, []⟩) (fun j ↦ ⟨bw + j, 0, rfl⟩) rfl hb
  have h2 : kToNat ((memOf lay z).k (sbC + (Lvm6.Q.ansLane6 P6 i + 2))) < 2 ^ (64 - g) := h1
  have hb4 : Lvm6.Q.ansLane6 P6 i + 4 ≤ ws.length := Lvm6.Q.ansLane6_bound streamOkP17 hw hi
  rw [hstream _ (by omega)] at h2
  exact h2

end Lvm6.Node.Dep
