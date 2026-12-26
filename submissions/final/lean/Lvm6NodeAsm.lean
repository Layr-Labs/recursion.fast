import Lvm6NodeFacts
import Lvm6NodeSignedSlots
import SmallCapsSignedChild
import Lvm6NodeAsmG

section
-- Lvm6NodeV
-- New for lvm6 (WP NODE3). `node6V` on the deployed circuit: the typed relation of an instance whose program is
-- `progQ6` (the wiring bridge) gives the families' rows; CA's `childLink6` the link, header and signatures; the PoW
-- rows `pow`; CB-4's trace digest `sig`'s message. What is left is named in `NodeFacts6`.

/-!
# `node6V` from the deployed circuit (WP NODE3)

**`node6V_Q`**: `Stmt.node6V (fun _ => layeredVS Φ) rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf` whenever, in node mode, the tree relation
and `rest` give `NodeFacts6`: a typed instance `Ti` whose program is the deployed `progQ6 Ti.lay`, a candidate pair
`p` with `TGoodE` (the typed relation), and on the memory read off its words:
* the guard's static facts (`wf`, `twinsOk`, `NoE3`, `Ti.Ok`) and the mini-bus obligation `ReaddOk`;
* `childLink6`'s input facts (`QIn6`: stream, `QLT` table, position bits; `GInj`; flags; `KS` aliases and
  signature bits), the PoW blocks' rows (`PowRowsHold`), the stream of `2^18` words;
* the node's sponge rows (`OutRel`, `SpongeLink`, `hM`) and the digest cells (`hmd`) for CB-4's trace digest;
* the decision `hdec` (`F6` on V1's transcript; `dec_of_runs` reduces it to the stream-lane split, the commitment
  phase and CC's ring and opening);
* the readers: the child's trace, `σ'`, `σ_leaf`, the key and the child's statement are the cells' values.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.Node.Split
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters

theorem childOk_of_nodeFacts6 {Φ : Phases} {trOf : Stack → Trace} {σOf σlOf : Stack → Sig}
    {x : Hdr} {q : Stack} (h : NodeFacts6 Φ trOf σOf σlOf x q) :
    (∃ ws, trOf q = physicalTrace ws ∧ LayerChildOk Φ x.vk x.c' ws (σOf q)) ∧
      SigOk x.vk (traceDigest []) (σlOf q) = true := by
  obtain ⟨Ti, L, pw, p, ws, N, B, ks, Yl, Mx, X, hQ, hwf, htw, hE3, hok, hrd, hg, hin, hwl, hinj, hN, hNs,
    hinj', hfl, hks, hbits, hfl', hksL, hbitsL, hProj, hrows, hB, hout, hlink, hBL, hM, hmd, hdec, hvk, hcL, htr, hσ,
    hσl⟩ := h
  have hQ' : Ti.Q = Lvm.VF.toProgramF nK 0 (famQ6 Ti.lay) := hQ
  have hOk : OkAt (ctxOf Ti.Q) (memTi Ti L pw p) (famQ6 Ti.lay) ⟨nK, 0⟩ :=
    segs_of_tgoodE (famQ6 Ti.lay) nK 0 Ti L pw p hQ' hwf htw hE3 hok hrd hg
  have hl := famQ6_link hOk hin hProj hwl.ge hinj hN hNs hinj' hfl hks hbits hfl' hksL hbitsL
  have size : hashedLen6 P6 ≤ 8*ws.length := by rw [rawStreamSize, hwl]; decide
  have physSize : hashedLen6 signedPlan ≤ 8*ws.length := by rwa [signedGeometry, ← rawStreamSize]
  have hpow := powLanes6_of_rows hrows (fun j hj ↦ hin.stream j hj) size hwl.le
  have geom : B = Lvm.KSponge.nBlk (hashedLen6 signedPlan) := by
    rwa [signedGeometry, ← rawStreamSize]
  have hd := signedChildDigest (I := sigI) hl.1 (by simpa [wordsBytes_length] using physSize)
    hB hout hlink geom hM hmd
  have hs := hl.2.2.1
  rw [hd, hvk, ← hσ] at hs
  have hh := hl.2.1
  rw [physicalPlan_eq, ← physicalTrace, ← signedChildHeader, hvk, hcL] at hh
  have hhLink := hl.1.2.1
  rw [hcL] at hhLink
  have logical : LinkOk6 P6 x.c' (semanticTrace ws) := by
    simpa only [P6, planOf_P17_eq] using hhLink
  rw [hvk] at hdec
  refine ⟨⟨ws, htr, ⟨physSize, logical, hh, signedPowOK physSize hpow, hdec, hs⟩⟩, ?_⟩
  have hRight := hl.2.2.2
  rw [hσl, ← hvk]
  exact hRight

/-- **`node6V` on the deployed circuit.** -/
theorem node6V_Q (Φ : Phases) (rest : Hdr → Stack → Prop) (trOf : Stack → Trace) (σOf σlOf : Stack → Sig)
    (h : ∀ x q, x.b = 1 → TreeOk q x.h → rest x q → NodeFacts6 Φ trOf σOf σlOf x q) :
    Stmt.node6V (fun _ => layeredVS Φ) rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf :=
  node6V_layered_of_child Φ rest trOf σOf σlOf fun x q hb ht hr ↦ childOk_of_nodeFacts6 (h x q hb ht hr)

/-- **`node6V` on the deployed circuit for `fallbackVS`.** -/
theorem node6V_Q_fallback (Φ : Phases) (rest : Hdr → Stack → Prop) (trOf : Stack → Trace) (σOf σlOf : Stack → Sig)
    (h : ∀ x q, x.b = 1 → TreeOk q x.h → rest x q → NodeFacts6 Φ trOf σOf σlOf x q) :
    Stmt.node6V (fun _ => fallbackVS Φ) rest (fun q => childFromPhysical (trOf q) (σOf q)) σlOf :=
  node6V_fallback_of_child Φ rest trOf σOf σlOf fun x q hb ht hr ↦ childOk_of_nodeFacts6 (h x q hb ht hr)

end Lvm6.Node.Dep

end

-- New for lvm6 (WP NODE5b). The node theorem's facts at the deployed circuit: `NodeFacts6` (everything except the
-- decision `hdec`, NODE5a's) from the static guard (`staticOk6`, its named fields), this WP's run-time facts
-- (`AsmOk6`: the `readd` check, two cell-count comparisons) and the relation `rest6 := SGood6 ∧ TGood6 (inst6 …)`;
-- then `node6V` itself with the stack readers.

/-!
# `NodeFacts6` on the deployed circuit (WP NODE5b, target 4)

For a layout `lay` and a class table `P`, `B = tyBaseOf lay P` (the deployed `tiOf6 P` is `tyBaseOf layQ6 P`):
* **`rest6 B h x q := SGood6 q ∧ TGood6 (inst6 B h x) q`**, what the extractor's `GoodAll` gives beside `TreeOk`.
* **`DecAt Φ B x q`**: NODE5a's `hdec`, verbatim `NodeFacts6`'s decision at the pair `toPair q`, the public words
  `pwOf B.Ti (hdrBytes x)`, the stream words of the memory; `decAt_iff`: the same at the key `x.vk` and the stack's
  stream words `wsS q`.
* **`readdOk6`** (RV4 M2): `ReaddOk` from `readdChk6B` (`AsmOk6.readd`), MBT's `mbRead_seeded6`, the stream cells.
* **`nodeFacts6_deployed`**: `staticOk6 B = true`, `AsmOk6 B.Ti`, `x.b = 1`, `TreeOk` (unused), `rest6`, `DecAt` ⟹
  `NodeFacts6 Φ trOfS σOfS σlOfS x q`.
* **`node6V_deployed`**: `Stmt.node6V (VSasm Φ) (rest6 B h) (childOf6 trOfS σOfS) σlOfS` given `DecAt` in node mode.
-/

set_option autoImplicit false

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink Lvm.Wots Lvm.Bits
open Lvm6.Ty (TInst6 TGoodE NoE3 toPair L6)
open Lvm6.Node.Dep
open Lvm6.Node.Ti (tyBaseOf tiOfL)
open Lvm6.V (TyBase6 staticOk6 staticOk6_ok StaticOk6 inst6)
open LeanVM.Parameters

/-- **The relation `rest`** at the deployed guard: the sponge relation and the typed relation of the instance at the
header (RV4 §0: `Ext6.extract` gets `GoodAll`). -/
def rest6 (B : TyBase6) (h : staticOk6 B = true) (x : Hdr) (q : Stack) : Prop :=
  SP.SGood6 q ∧ Ty.TGood6 (inst6 B h x) q

/-- The sponge input/output and link relations used to check a signed child. -/
def restIO (B : TyBase6) (h : staticOk6 B = true) (x : Hdr) (q : Stack) : Prop :=
  (Lvm.KG.OutRel 12 25 (SP.spOf q) (SP.yOf q) ∧ SP.LinkRel q) ∧ Ty.TGood6 (inst6 B h x) q

theorem restIO_of_rest {B : TyBase6} {h : staticOk6 B = true} {x : Hdr} {q : Stack}
    (hr : rest6 B h x q) : restIO B h x q := ⟨⟨hr.1.2.1, hr.1.2.2⟩, hr.2⟩

/-- The memory of the pair `toPair q` at the header's public words. -/
noncomputable def memAt (B : TyBase6) (x : Hdr) (q : Stack) : Mem :=
  memTi B.Ti L6 (pwOf B.Ti (hdrBytes x)) (toPair q)

/-- **The decision `hdec`** (NODE5a), as `NodeFacts6` states it at `memAt B x q`. -/
def DecAt (Φ : Phases) (B : TyBase6) (x : Hdr) (q : Stack) : Prop :=
  F6 Φ P17 (digAt (memAt B x q).k sigI.vk) (reassemble6 P6 (semanticTrace (wsOf (memAt B x q))))
    (accOf P17 (reassemble6 P6 (semanticTrace (wsOf (memAt B x q)))) (semanticTrace (wsOf (memAt B x q)))) = true

/-- **`DecAt` at the key and the stack's stream words.** -/
theorem decAt_iff {B : TyBase6} (h : staticOk6 B = true) (Φ : Phases) (x : Hdr) (q : Stack) :
    DecAt Φ B x q ↔ F6 Φ P17 x.vk (reassemble6 P6 (semanticTrace (wsS q)))
      (accOf P17 (reassemble6 P6 (semanticTrace (wsS q))) (semanticTrace (wsS q))) = true := by
  unfold DecAt memAt
  rw [wsOf_eq6 h _ q, show sigI.vk = pbC + 11 from rfl,
    key_cells (staticOk6_ok h).node.pub L6 x (toPair q)]

/-- **`GInj` below the cell count** (`AsmOk6.cellsLt`, `FKx_pow_inj`). -/
theorem ginj6 {Ti : TInst6} (hA : AsmOk6 Ti) : GInj (max ((ctxOf Ti.Q).cells .K) (sbC + 2 ^ 16)) := by
  intro a b ha hb hab
  have hm : max ((ctxOf Ti.Q).cells .K) (sbC + 2 ^ 16) ≤ 2 ^ 64 - 1 :=
    max_le hA.cellsLt.le (by simp only [sbC]; norm_num)
  exact Lvm.FK.FKx_pow_inj (lt_of_lt_of_le ha hm) (lt_of_lt_of_le hb hm) hab

theorem pow_inj1024 : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b :=
  fun _ _ ha hb h ↦ Lvm.FK.FKx_pow_inj (by omega) (by omega) h

section Deployed

variable (lay : Lay) (P : Lvm6.V.PT) (h : staticOk6 (tyBaseOf lay P) = true)
include h

/-- **`ReaddOk` on a good pair's memory**: the `readd` check (`readdChk6B`) and the non-`readd` rows. -/
theorem readdOk6 (hA : AsmOk6 (tiOfL lay)) (pw : ℕ → FK) (q : Stack)
    (hg : TGoodE (tiOfL lay) L6 pw (toPair q)) :
    ReaddOk (tiOfL lay).Q (memTi (tiOfL lay) L6 pw (toPair q)) := by
  have hS := staticOk6_ok h
  have hok : (tiOfL lay).Ok := ⟨hS.lay, hS.one⟩
  exact readdOk_of_chk6 (tiOfL lay) L6 pw (toPair q).1 (toPair q).2 hA.readd
    (nonReadd_of_tgoodE (tiOfL lay) L6 pw (toPair q) hS.node.grd.wf hS.node.grd.twinsOk hS.node.grd.noE3 hok hg)

/-- **`NodeFacts6` on the deployed circuit**, except the decision (`hdec`, NODE5a): from the static guard
(`staticOk6`), this WP's run-time facts (`AsmOk6`), node mode and `rest6`. The readers read the stack. -/
theorem nodeFacts6_deployed (hA : AsmOk6 (tiOfL lay)) (Φ : Phases) (x : Hdr) (q : Stack) (hb : x.b = 1)
    (_ht : TreeOk q x.h) (hr : rest6 (tyBaseOf lay P) h x q) (hdec : DecAt Φ (tyBaseOf lay P) x q) :
    NodeFacts6 Φ trOfS σOfS σlOfS x q := by
  have hS := staticOk6_ok h
  have hok : (tiOfL lay).Ok := ⟨hS.lay, hS.one⟩
  have hg : TGoodE (tiOfL lay) L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q) := hr.2.1
  have hrow : ∀ blk ∈ (tiOfL lay).lay.aux, ∀ r ∈ blk.rows,
      ARowHolds (tiOfL lay).lay ((tiOfL lay).zOf L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q).1 (toPair q).2) 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE (tiOfL lay) L6 _ (toPair q) hok hS.node.grd.noE3 hg hblk
  have hrd := readdOk6 lay P h hA _ q hg
  have hfl := flag_cell hS.node.pub L6 x (toPair q) hb
  obtain ⟨htr, hσ, hσl⟩ := readers6 h (pwOf (tiOfL lay) (hdrBytes x)) q
  have hσl' := hσl.trans (sigLeaf_of_tgoodE (tiOfL lay) L6 _ (toPair q) rfl hS.node.grd.wf
    hS.node.grd.twinsOk hS.node.grd.noE3 hok hrd hg hfl).symm
  exact nodeFacts6_of_cells Φ trOfS σOfS σlOfS x q hb (tiOfL lay) L6 (toPair q)
    (max ((ctxOf (tiOfL lay).Q).cells .K) (sbC + 2 ^ 16)) (SP.spOf q) (SP.yOf q) (SP.mOf q) (SP.xOf q)
    rfl hS.node.grd.wf hS.node.grd.twinsOk hS.node.grd.noE3 hok hrd hg (ginj6 hA) (le_max_left _ _)
    (le_max_right _ _) pow_inj1024 hS.node.pow hS.node.cst hS.node.pub (ksAlias6 h _ q)
    (posBits6_of hS.node.bits hrow) (sigBits6P hS.node.bits hrow) (sigBitsC6P hS.node.bits hrow)
    (projectedLinks6P hS.node.bits hrow) (outRel6 hr.1) (spongeLink6 hr.1) (hM6 h _ q) hdec (key_cells hS.node.pub L6 x (toPair q))
    (cp_cells hS.node.pub L6 x (toPair q)) (by rw [physicalTrace, ← physicalPlan_eq]; exact htr) hσ hσl'

/-- **`nodeFacts6_deployed` without the unused `TreeOk` hypothesis** (for shape B's per-copy view). -/
theorem nodeFacts6_io (Φ : Phases) (x : Hdr) (q : Stack) (hb : x.b = 1)
    (hr : restIO (tyBaseOf lay P) h x q) (hdec : DecAt Φ (tyBaseOf lay P) x q) :
    NodeFacts6 Φ trOfS σOfS σlOfS x q := by
  have hS := staticOk6_ok h
  have hok : (tiOfL lay).Ok := ⟨hS.lay, hS.one⟩
  have hA := hS.asm
  have hg : TGoodE (tiOfL lay) L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q) := hr.2.1
  have hrow : ∀ blk ∈ (tiOfL lay).lay.aux, ∀ r ∈ blk.rows,
      ARowHolds (tiOfL lay).lay ((tiOfL lay).zOf L6 (pwOf (tiOfL lay) (hdrBytes x)) (toPair q).1 (toPair q).2) 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE (tiOfL lay) L6 _ (toPair q) hok hS.node.grd.noE3 hg hblk
  have hrd := readdOk6 lay P h hA _ q hg
  have hfl := flag_cell hS.node.pub L6 x (toPair q) hb
  obtain ⟨htr, hσ, hσl⟩ := readers6 h (pwOf (tiOfL lay) (hdrBytes x)) q
  have hσl' := hσl.trans (sigLeaf_of_tgoodE (tiOfL lay) L6 _ (toPair q) rfl hS.node.grd.wf
    hS.node.grd.twinsOk hS.node.grd.noE3 hok hrd hg hfl).symm
  exact nodeFacts6_of_cells Φ trOfS σOfS σlOfS x q hb (tiOfL lay) L6 (toPair q)
    (max ((ctxOf (tiOfL lay).Q).cells .K) (sbC + 2 ^ 16)) (SP.spOf q) (SP.yOf q) (SP.mOf q) (SP.xOf q)
    rfl hS.node.grd.wf hS.node.grd.twinsOk hS.node.grd.noE3 hok hrd hg (ginj6 hA) (le_max_left _ _)
    (le_max_right _ _) pow_inj1024 hS.node.pow hS.node.cst hS.node.pub (ksAlias6 h _ q)
    (posBits6_of hS.node.bits hrow) (sigBits6P hS.node.bits hrow) (sigBitsC6P hS.node.bits hrow)
    (projectedLinks6P hS.node.bits hrow) hr.1.1 hr.1.2 (hM6 h _ q) hdec (key_cells hS.node.pub L6 x (toPair q))
    (cp_cells hS.node.pub L6 x (toPair q)) (by rw [physicalTrace, ← physicalPlan_eq]; exact htr) hσ hσl'

theorem nodeFacts6_noTree (Φ : Phases) (x : Hdr) (q : Stack) (hb : x.b = 1)
    (hr : rest6 (tyBaseOf lay P) h x q) (hdec : DecAt Φ (tyBaseOf lay P) x q) :
    NodeFacts6 Φ trOfS σOfS σlOfS x q :=
  nodeFacts6_io lay P h Φ x q hb (restIO_of_rest hr) hdec

/-- **`nodeFacts6_deployed` with `AsmOk6` from the guard** (V1c3: the guard's field `asm`). -/
theorem nodeFacts6_static (Φ : Phases) (x : Hdr) (q : Stack) (hb : x.b = 1) (ht : TreeOk q x.h)
    (hr : rest6 (tyBaseOf lay P) h x q) (hdec : DecAt Φ (tyBaseOf lay P) x q) :
    NodeFacts6 Φ trOfS σOfS σlOfS x q :=
  nodeFacts6_deployed lay P h (staticOk6_ok h).asm Φ x q hb ht hr hdec

/-- **`node6V` on the deployed circuit** with the stack readers, given the decision in node mode (NODE5a). -/
theorem node6V_deployed (hA : AsmOk6 (tiOfL lay)) (Φ : Phases)
    (hdec : ∀ x q, x.b = 1 → TreeOk q x.h → rest6 (tyBaseOf lay P) h x q → DecAt Φ (tyBaseOf lay P) x q) :
    Stmt.node6V (fun _ => layeredVS Φ) (rest6 (tyBaseOf lay P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  node6V_Q Φ _ trOfS σOfS σlOfS fun x q hb ht hr ↦
    nodeFacts6_deployed lay P h hA Φ x q hb ht hr (hdec x q hb ht hr)

end Deployed

end Lvm6.Node.Asm
