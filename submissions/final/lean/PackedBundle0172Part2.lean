import LvmM3Mid
import LvmKeccakCallerTape
import PackedBundle0090Part2
import LvmAccSpecT
import PackedBundle0135
import LvmQSigLeafSound
import LvmQAsmLay
import PackedBundle0136
import PackedBundle0129Part1
import PackedBundle0090Part1
import LvmQSigPre
import LvmSelfEval

section BroadPackedBundle0171
section ScopeLvmVEqMid
-- New for lvm (WP-14a): the concrete middle phases of `P_S` (LvmCertS `PSWith`; M′: `PSWithM`), V_S's phases 2–7
-- (`LvmDecide.decideProg`) as a program of the verifier language, built from WP-9b's
-- `lbusTableCheckProg` and WP-8's `kgSpec` program, with the claim assembly of `decideProg`'s phase
-- 8 transcribed over `E`.






/-!
# The middle phases `midS` of `P_S`

`midS tabs x` (agreed with WP-14): from the statement bytes `x` (the header from byte 8),

1. the public values `pubX x` (V_S's `pubOf` on the header's key copy, the header's statement and
   the header bytes), the sumcheck tables `T = sumcheckTabs (tabs pub)`;
2. phases 2–3b: WP-9b's `lvmBusTableProg` (bus, table sumcheck), returning the tables' column
   claims, then (A23) phase 3b, AC-S's `accProgV` (V_S's `accFold` read over `E`: `PUB`'s check,
   `κ`, `h`, `t`, the zero scalar, and the folded claim `Φ̃(line(t)) = h(t)`, which V_S checks only
   after the run, `AccOk` in `decideF`): `busTabAccProg = Acc.lbusTableAccProg P20` (so `midS` is
   AC-S's `midSA` by `rfl`);
3. phases 4–7 (lvm2 S2): `kgProgS s n`, the tape caller `tapeProg 20 1 0 s n`, then WP-8's `KS`
   caller and `KS` link at `Pk = 9` (KS13: `hk = 13`, `xl = 9`; lvm2 roll 8, B1), `rows = contRows P20`;
4. the claims (`assembleS`): `decideProg`'s claim list over `E` (`BClaim` is V_S's `BlockClaim`
   with the verifier language's `Placement`), filtered by commitment and put on the stack, `C_rec`'s
   first.

Everything `decideProg` computes from the header (`Pub`) stays executable (`FK` lanes, sent to `E` by
`kE`); everything read or sampled is the program's.
-/

set_option autoImplicit false

namespace Lvm.VEq

open LeanVM.Parameters LeanVM.Protocol.Compile
open Lvm.KG

/-- The verifier language's placements and stack claims. -/
abbrev VPlacement : Type := LeanVM.Protocol.Verifier.Placement
/-- A claim on the stack: weight and value. -/
abbrev VStackClaim : Type := LeanVM.Protocol.Verifier.StackClaim

/-! ## Public values from the statement -/

/-- The statement's bytes where V_S's stream holds them: header byte `j ≥ 8` at `headerAt j`. -/
def sigOfX (x : List UInt8) : ByteArray := ⟨(List.replicate (headerAt 8) 0 ++ x).toArray⟩

/-- The header fields of the statement bytes (WP-14's `hdrOf`). -/
def hdX (x : List UInt8) : Header := Header.ofProof ⟨(List.replicate 8 0 ++ x).toArray⟩

/-- **The public values of the statement**: V_S's `pubOf` on the header's key copy, the header's
statement and the header bytes. -/
def pubX (x : List UInt8) : Pub := pubOf (hdX x).vk (hdX x).stmt (sigOfX x)

/-! ## Block claims over `E` -/

/-- V_S's `BlockClaim` over `E`. -/
structure BClaim where
  /-- The block. -/
  block : VPlacement
  /-- The weight over the block's own variables. -/
  weight : List E → E
  /-- The claimed value. -/
  value : E

open LeanVM.Protocol.Verifier in
/-- A column claim on a block at `z`. -/
def BClaim.point (block : VPlacement) (z : List E) (v : E) : BClaim := ⟨block, LeanVM.Protocol.Verifier.eqEval z, v⟩

open LeanVM.Protocol.Verifier in
/-- The claim on the stack. -/
def BClaim.onStack (c : BClaim) : VStackClaim :=
  (fun x => c.block.eqAbove x * c.weight (x.take c.block.variableCount), c.value)

open LeanVM.Protocol.Verifier in
/-- `selectorPoint` over `E`. -/
abbrev selE (s n : ℕ) : List E := LeanVM.Protocol.Verifier.selectorPoint s n

open LeanVM.Protocol.Verifier in
/-- V_S's `sumClaim` over `E`. -/
def sumClaimE (nu : ℕ) (parts : List (E × VPlacement × List E)) (value : E) : BClaim :=
  ⟨⟨nu, 0⟩, fun x => LeanVM.Protocol.Verifier.sumE (parts.map fun (c, blk, z) =>
    c * blk.eqAbove x * LeanVM.Protocol.Verifier.eqEval z (x.take blk.variableCount)), value⟩

/-! ## The P20 layout (V_S's `M3.ofParts P20`, `layout0 P20`; lvm2 FRZ-0) -/

/-- v1's `CH` block (dead at lvm2 S2; kept for v1's `CH` link lemmas). -/
def chBlk : VPlacement := ⟨20 + slotLog, 0⟩
/-- `D`'s block (lvm2 S2: `dBlock P20`, 4 lanes of `2^20` rows at word 0). -/
def dBlkE : VPlacement := ⟨20 + 2, CMain.dOff20⟩
/-- `KS`'s block. -/
def ksBlk : VPlacement := ⟨13 + slotLog, CMain.ksOff20⟩
/-- `KS`'s `Y` lanes 14–24. -/
def ksY2Off : ℕ := CMain.ksY2Off20
/-- The `X` message columns. -/
def xOff : ℕ := CMain.xOff20
/-- `C_main`'s variables at `P20` (lvm2 roll 8, B1: `2^23` words; roll 7: `2^24`). -/
def nuMainE : ℕ := CMain.nu20

/-! ## The claims of phases 2–7 over `E` -/

open LeanVM.Protocol.Verifier in
/-- The tables' committed column claims (V_S's `tableClaimsR`) from the table phase's column
claims: each claim on a committed column of table `j`, on its commitment's block. -/
def tableClaimsE (T : List M3.Tab) (cl : List ColumnClaim) : List (Com × BClaim) :=
  cl.filterMap fun c => (M3.colLoc T c.column).bind fun ji =>
    match T[ji.1]?.bind fun t => t.cols[ji.2]? with
    | some (.com rec off) => some (if rec then .crec else .main,
        BClaim.point ⟨(T[ji.1]?.map (·.τ)).getD 0, off⟩ c.point c.value)
    | _ => none

/-- The output of WP-8's caller program (`callerProg`). -/
abbrev CallerOut : Type :=
  List E × List E × (List LeanVM.Protocol.Verifier.ColumnClaim × List E × List E) × (E × (List E → E))

/-- A Keccak table's claims (V_S's `keccakClaims`): the committed-output word and the ring switch. -/
def keccakClaimsE (blk : VPlacement) (co : CallerOut) : List BClaim :=
  co.2.2.1.1.map (fun c => BClaim.point blk c.point c.value) ++ [⟨blk, co.2.2.2.2, co.2.2.2.1⟩]

/-- `CH`'s output lanes 0–3 on `Y` and the boundary claims (V_S's `chFixedClaims`). -/
def chFixedClaimsE (r v : List E) (pub : Pub) : List BClaim :=
  ((List.range 4).map fun l => BClaim.point chBlk (r ++ selE (Lvm.chYSlotV1 + l) slotLog) (v.getD l 0)) ++
  ((pad43 pub.s).zipIdx.map fun (w, l) =>
    BClaim.point chBlk (selE 0 20 ++ selE l slotLog) (M3.kE w)) ++
  (pub.h.zipIdx.map fun (w, l) =>
    BClaim.point chBlk (selE (pub.n - 1) 20 ++ selE (Lvm.chYSlotV1 + l) slotLog) (M3.kE w))

/-- The `CH` link's claims (V_S's `chLink0` claims): the two ring switches, the 17 constant lanes. -/
def chLinkClaimsE (lo : ChLinkOut) : List (Com × BClaim) :=
  let rho' := lo.shift.1
  let consts := (List.range 17).map fun j =>
    BClaim.point chBlk (rho' ++ selE (8 + j) slotLog)
      (M3.kE (if 8 + j = 16 then ⟨(0x80 : UInt64) <<< 56⟩ else 0))
  ([(⟨chBlk, lo.ringIn.2, lo.ringIn.1⟩ : BClaim), ⟨chBlk, lo.ringY.2, lo.ringY.1⟩] ++ consts).map
    (.main, ·)

/-- `KS`'s `Y` lane `l` (V_S's `ksYPart`). -/
def ksYPartE (l : ℕ) (pt : List E) : VPlacement × List E :=
  if l < 14 then (ksBlk, pt ++ selE (50 + l) slotLog)
  else (⟨13, ksY2Off + (l - 14) * 2 ^ 13⟩, pt)

/-- The openings of `KS`'s 25 output lanes (V_S's `ksOutputClaims0`). -/
def ksOutputClaimsE (rk v : List E) : List (Com × BClaim) :=
  (List.range 25).map fun l =>
    let bz := ksYPartE l rk
    (.main, BClaim.point bz.1 bz.2 (v.getD l 0))

open LeanVM.Protocol.Verifier in
/-- The `KS` link's claims (V_S's `ksLink0` claims, `ksLink14` at P20's KS13, lvm2 roll 8, B1; roll 7: KS14, `ρ'` of
14, `X` on `2^10` rows): `M`'s on `C_rec`'s rows (M′: relocated onto `S` by `relocS`) below the split 7,680
(`M_l`'s first `2^13` rows at `ρ'` plus `sel(ρ')`
times its rows from 7,680 at `ρ'_{<9}`), `X`'s (`2^9` rows) at `ρ'_{<9}` (lvm2 roll 11, M′ `S2GM`: `X_l` is column `l`'s
rows from the split, stride `2^14`, as V_S's `ksLink14`; B1: its own block, stride `2^9`). -/
def ksLinkClaimsE (kchal : List E) (kshift : List E × E) (vals : List E) : List (Com × BClaim) :=
  let om := LeanVM.Protocol.Verifier.eqKernel (kchal.drop 13)
  let rho' := kshift.1
  let xlo := rho'.take 9
  let sel := Lvm.KG.selX 9 rho'
  let yC := sumClaimE nuMainE ((List.range 25).map fun l =>
    let bz := ksYPartE l rho'
    (om.getD l 0, bz.1, bz.2)) (vals.getD 0 0)
  let inC := sumClaimE nuMainE ((List.range 25).map fun l =>
    (om.getD l 0, ksBlk, rho' ++ selE l slotLog)) (vals.getD 1 0)
  let mC := sumClaimE 19 ((List.range 17).map (fun l =>
    (om.getD l 0, (⟨13, l * 2 ^ 14⟩ : VPlacement), rho')) ++ (List.range 17).map fun l =>
    (om.getD l 0 * sel, (⟨9, l * 2 ^ 14 + ksSplit P20⟩ : VPlacement), xlo)) (vals.getD 2 0)
  let xC := sumClaimE nuMainE ((List.range 17).map fun l =>
    (om.getD l 0, (⟨9, xOff + l * 2 ^ 14⟩ : VPlacement), xlo)) (vals.getD 3 0)
  [(.main, yC), (.main, inC), (.crec, mC), (.main, xC)]

/-- **The tape's claims** (V_S's `tapeClaims P20`, lvm2 S2): `D̃_l(r) = a_l` (`l < 4`), the ring claim on
`C_main`, the boundary claims `D̃_l(bits(n − 1)) = h_l`. -/
def tapeClaimsE (tp : TapeOutE) (pub : Pub) : List BClaim :=
  ((List.range 4).map fun l => BClaim.point dBlkE (tp.1 ++ selE l 2) (tp.2.1.getD l 0)) ++
  [⟨⟨nuMainE, 0⟩, tp.2.2.2.d.ring.2, tp.2.2.2.d.ring.1⟩] ++
  (pub.h.zipIdx.map fun (w, l) =>
    BClaim.point dBlkE (selE (pub.n - 1) 20 ++ selE l 2) (M3.kE w))

/-! ## The program -/

/-- **V_S phases 4–7** (lvm2 S2): the tape caller (`tapeProg 20 1 0 s n`: `D` is block 0 of the two
`2^22`-word blocks of `C_main`, `dSelBits P20 = 1`), then WP-8's `KS` caller and `KS` link at `P20` (`ksLog = 9 + 4`,
`X` on `2^9` rows: KS13, lvm2 roll 8, B1; roll 7: `tapeProg 20 2 0`, `10 + 4`, KS14). -/
def kgProgS (s : RecursionFast.Digest) (n : ℕ) :=
  tapeProg 20 1 0 s n >>= fun tp ↦
    (callerProg (9 + 4) >>= fun co ↦ ksLinkProg (9 + 4) 9 (contRows P20) >>= fun lo ↦
      VerifierProgram.ret (co, lo)) >>= fun kso ↦ VerifierProgram.ret (tp, kso)

/-- What `kgProgS` returns. -/
abbrev KgOut : Type :=
  TapeOutE × (CallerOut × (List E × (List E × E) × List E))

/-- **The claims of phases 2–7** (V_S's claim list of phase 8: tables, the tape's claims, `KS`'s
Keccak claims, `KS`'s output lanes, the `KS` link), put on the stack per commitment:
`(C_rec, C_main)`. -/
def assembleS (T : List M3.Tab) (pub : Pub) (cl : List LeanVM.Protocol.Verifier.ColumnClaim)
    (kg : KgOut) : List VStackClaim × List VStackClaim :=
  let ks := kg.2.1
  let claims : List (Com × BClaim) :=
    tableClaimsE T cl ++
      (tapeClaimsE kg.1 pub ++ keccakClaimsE ksBlk ks).map (.main, ·) ++
      ksOutputClaimsE ks.1 ks.2.1 ++
      ksLinkClaimsE kg.2.2.1 kg.2.2.2.1 kg.2.2.2.2
  let on (com : Com) := (claims.filter (·.1 == com)).map (·.2.onStack)
  (on .crec, on .main)

/-! ## Phase 3b over `E` (A23, BLUEPRINT §12.4) -/

/-- **V_S phases 2–3b**: WP-9b's bus phase and table sumcheck, then phase 3b (AC-S's
`lbusTableAccProg`: `accProgV`, V_S's `accFold` read through `FE.toExt3`); the tables' column
claims. -/
def busTabAccProg (tabs : Pub → List M3.Tab) (pub : Pub) :
    VerifierProgram (List LeanVM.Protocol.Verifier.ColumnClaim) :=
  Lvm.Acc.lbusTableAccProg P20 tabs pub P20.busDepth

/-- **The middle phases of `P_S`** (V_S phases 2–7 with A23's phase 3b, then the claims for the
openings). -/
def midS (tabs : Pub → List M3.Tab) (x : List UInt8) :
    VerifierProgram (List VStackClaim × List VStackClaim) :=
  let pub := pubX x
  let T := M3.sumcheckTabs (tabs pub)
  busTabAccProg tabs pub >>= fun cl ↦
    kgProgS (hdX x).s pub.n >>= fun kg ↦ VerifierProgram.ret (assembleS T pub cl kg)

end Lvm.VEq

end ScopeLvmVEqMid

section ScopeLvm6QSig
-- New for lvm6 (WP CA). `Q_sig` at v6: season 1's two walks (roll #33's `qsigSC`: the child's
-- signature `σ'` on its trace digest, then the node's own `σ_leaf` on `traceDigest []`, both read from
-- `STREAM`), after a header copy that puts the child's v6 `HDR` words where season 1's `header` reads them.



/-!
# `Q_sig` at v6 (CA-3)

Season 1's child walk `qsigNoSl I` checks the child's header at the cells `I.hd + {0, 1…4, 5…8, 13,
14…17}` (`b`, `vk`, `c'`, `n`, `h`: season 1's header layout, `ChildOkS`). At v6 the child's header is
the seed query's `HDR` (FORMAT6 §2), at other stream words. **`hdrCopy6`** asserts, gated by the node
flag, that those cells equal the stream words of the seed's `HDR` (FORMAT6 v2.5: stream word `hdrW k = 11 + k`
for `HDR` word `k`; the same cells `Q_link` reads as the seed entry's words, `seedLane_hdrW`): `b` (word 1), `n`
(word 2), `h` (words 3–6), `c'` (words 7–10), `vk` (words 11–14); and that `HDR` word 0 is the magic and
`n = 2^18`. Then **`qsig6`** runs `qsigSC` (both walks, unchanged).

**`qsig6_sound`**: with the gate on and the walks' `KS` and `BITS` hypotheses (CB's sponge batch,
CD's `BITS` table), the child's signature verifies on the digest cells, `σ_leaf` verifies on
`traceDigest []`, `ChildOkS` holds on the copy, and the copies, the magic and `n = 2^18` hold.
No proof of the walks is redone: `qsigNoSl_sound` and `qSigLeaf_sound` are season 1's.
-/

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig

/-- The magic word as a `K` constant (bytes `53 6C 76 6D 36 00 00 01`, little-endian). -/
def magicK : FK := w64 0x010000366D766C53

/-- `n = 2^17` as a `K` constant (P17-freeze §2.1). -/
def nStarK : FK := w64 0x20000

/-- The copies `(cell of season 1's header, stream cell)`: `b`, `vk`, `c'`, `n`, `h`. -/
def hdrPairs6 (hd sb : ℕ) : List (ℕ × ℕ) :=
  [(hd, sb + hdrW 1)] ++ (List.range 4).map (fun l => (hd + 1 + l, sb + hdrW 11 + l)) ++
    (List.range 4).map (fun l => (hd + 5 + l, sb + hdrW 7 + l)) ++ [(hd + 13, sb + hdrW 2)] ++
    (List.range 4).map (fun l => (hd + 14 + l, sb + hdrW 3 + l))

/-- **The header copy**, gated by the flag `fg`: the copies, the magic, `n = 2^17`. -/
def hdrCopy6 (hd sb fg : ℕ) : BM Unit := do
  let _ ← seqAll ((hdrPairs6 hd sb).map fun pr => assertEq (kc pr.1) (kc pr.2) (kc fg))
  assertEqK (kc (sb + hdrW 0)) magicK (kc fg)
  assertEqK (kc (hd + 13)) nStarK (kc fg)

/-- **`Q_sig` at v6**: the header copy (stream cells from `sb`), then both walks. -/
def qsig6 (I Il : SigIn) (sb : ℕ) : BM (SigOut × WalkC) := do
  hdrCopy6 I.hd sb I.flag
  qsigSC I Il

/-! ## The header copy's rows -/

section
variable {c : Ctx} {M : Mem}

theorem assertEqK_spec' {a g : ℕ} {k : FK} {p : Ptr} (h : Ok c M (assertEqK (kc a) k (kc g)) p)
    (hg : M.k g = 1) : M.k a = k := by
  obtain ⟨h, hA⟩ := h
  rw [assertEqK, hold_bind] at h
  rw [assertEqK, assert_bind] at hA
  have h1 := linK_spec h.1
  have h2 := assert0K_spec (a := p.k) hA.2
  rw [hg, one_mul, h1, zero_mul, add_zero] at h2
  have := congrArg (· + k) h2
  simpa [add_assoc, FK.add_self] using this

theorem hdrCopy6_spec {hd sb fg : ℕ} {p : Ptr} (h : Ok c M (hdrCopy6 hd sb fg) p) (hg : M.k fg = 1) :
    (∀ pr ∈ hdrPairs6 hd sb, M.k pr.1 = M.k pr.2) ∧ M.k (sb + hdrW 0) = magicK ∧ M.k (hd + 13) = nStarK := by
  unfold hdrCopy6 at h
  obtain ⟨q1, h1, h2⟩ := ok_bind h
  obtain ⟨q2, h2, h3⟩ := ok_bind h2
  refine ⟨fun pr hpr => ?_, assertEqK_spec' h2 hg, assertEqK_spec' h3 hg⟩
  obtain ⟨q, hq⟩ := ok_seqAll _ _ h1 _ (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
  exact assertEqKK_spec hq.1 hq.2 hg

end

/-! ## Soundness -/

theorem qsig6_out (I Il : SigIn) (sb : ℕ) (p : Ptr) :
    (qsig6 I Il sb p).1 = (qsigSC I Il (p.adv (hdrCopy6 I.hd sb I.flag p).2)).1 := by
  simp only [qsig6, out_bind_eq]

/-- **`Q_sig` at v6 is sound** (CA-3, cell level). -/
theorem qsig6_sound {c : Ctx} {M : Mem} {p : Ptr} {I Il : SigIn} {sb : ℕ}
    (hln : 1 ≤ I.ln ∧ I.ln ≤ 62) (h : Ok c M (qsig6 I Il sb) p) (hg : M.k I.flag = 1)
    (hks : SigKSin I M.k) (hbits : SigBits I (qsig6 I Il sb p).1.1 M.k)
    (hinj : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    (hgl : M.k Il.flag = 1) (hksL : SigKSinC Il M.k) (hbitsL : SigBitsC Il (qsig6 I Il sb p).1.2.pa M.k) :
    SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true ∧
      SigOk (digAt M.k Il.vk) (traceDigest []) (sigAtP M.k Il.sg) = true ∧ ChildOkS I M.k ∧
      (∀ pr ∈ hdrPairs6 I.hd sb, M.k pr.1 = M.k pr.2) ∧ M.k (sb + hdrW 0) = magicK ∧
      M.k (I.hd + 13) = nStarK := by
  unfold qsig6 at h
  obtain ⟨hc, hS, -⟩ := ok_bind' h
  rw [qsig6_out] at hbits hbitsL
  set p1 := p.adv (hdrCopy6 I.hd sb I.flag p).2 with hp1
  unfold qsigSC at hS hbits hbitsL
  obtain ⟨h1, h2, -⟩ := ok_bind' hS
  obtain ⟨h2, -, -⟩ := ok_bind' h2
  simp only [out_bind_eq, pure_apply_eq] at hbits hbitsL
  obtain ⟨hsig, hchild⟩ := qsigNoSl_sound hln h1 hg hks hbits hinj
  have hZ : M.k (qsigNoSl I p1).1.pre.1.n = 0 := by
    obtain ⟨⟨q, hq, e⟩, -⟩ := qsigNoSl_parts h1
    have := gPre_spec hq.1
    rw [e] at this
    exact this.2.2.1
  have hleaf := qSigLeaf_sound h2 hgl hZ hksL hbitsL
  exact ⟨hsig, hleaf, hchild, hdrCopy6_spec hc hg⟩

end Lvm6.Q

end ScopeLvm6QSig

section ScopeLvmQAsmArith2P47
-- New for lvm (HAR): WP-16a's phases 4–7 of Q_arith with their output cells exposed for the claims of
-- phases 8–9 (`P47Out`). lvm2 S2 (T-Q): phases 4–5 are the tape (`tapeGadget`) and the wire
-- (`wireGadget`, the borrow chain for `m`'s bits); phases 6–7 (`KS`) are v1's.





/-!
# Q_arith, phases 4–7 (`phases47`, lvm2 S2)

* **phase 4, the tape** (T-V's `dTape`): `r` (`logN` challenges) and the 25 output scalars loaded from
  the stream, then `tapeGadget (logN − 5)` from the first lane challenge;
* **phase 5, the wire** (`dRange; dWire`): the bits of `m = n' − 1` by the borrow chain on Q_sig's bits of
  `n'` (`dRange` needs no rows: Q_sig's `ChildOk` bounds `n'`), then `wireGadget (logN − 5)` from the wire's
  first message (`tapeEnd`), its input claim the tape's carried cells, `s'`'s bits the `sSpec` class at
  `bsB`;
* **phases 6–7, `KS`**: as v1 (`gkrGadget (ksLog − 4)`, `ksLinkGadget`).

The reader's positions are `arithPos` (lvm2 B1, the typed schedule: the message pending before the tape's first
sample is the mini-bus table phase's `tableEvals` evaluations, `24 · tableEvals` bytes; the bus path's was A23's
one zero scalar, 24 bytes). The tape starts at the typed phases' end (`LvmQTyped.typedEnd`, assumption 7;
`LvmQTypedFacts.tapeStart_P20`).
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QAsm

/-- The byte offset of phase `ph`'s first trace entry (`phaseFirst`; `0` if the phase has none). -/
def phaseByte (p : Params) (ph : Phase) : Nat :=
  ((phaseFirst p).find? (·.1 == ph)).elim 0 (·.2.2)

/-- The reader's positions (`ent + msg`) at the steps phases 4–7 wire: the tape's `r`, its 25 scalars, its
first lane challenge, the wire's first message; `KS`'s point, lanes, GKR; the `KS` link. A value at
position `P` is at byte `P + 40`, lane `(P + 40)/8`. The tape's first position is after the table phase's
`tableEvals` pending scalars (B1-IX: was `+ 24`, A23's one scalar, stale under the typed schedule). -/
def arithPos (p : Params) : List Nat :=
  let tp := phaseByte p .tape + 24 * p.tableEvals
  let ks := phaseByte p .ks
  [tp, tp + 72 * p.logN, tp + 72 * p.logN + 24 * lanes, phaseByte p .wire,
   ks, ks + 72 * p.ksLog, ks + 72 * p.ksLog + 24 * lanes, phaseByte p .ksLink]

/-- The lane of position `k` of `arithPos`. -/
def aLane (p : Params) (k : Nat) : Nat := ((arithPos p).getD k 0 + 40) / 8

/-- `2^D` `E` cells loaded from the stream lanes `a + st·i` (three lanes each, `feAt`). -/
def loadEs (D a st : Nat) : BM LoopOut :=
  loop [D] [⟨.loadE, .E, [.abs ⟨.K, a, [st]⟩, .abs ⟨.K, a + 1, [st]⟩, .abs ⟨.K, a + 2, [st]⟩]⟩]

/-- The cells of `s'`'s 256 bits (`sSpec`'s outputs, bit `z` of lane `l` at `bsB + 64 l + z`). -/
def sbCells (C : QCfg) : List Cell := (List.range 256).map fun q => kc (bsB C + q)

/-- The cells phases 4–7 hand on. -/
structure P47Out where
  /-- The tape's instance point (`logN` cells) and its 25 output scalars. -/
  r : List Cell
  v : List Cell
  /-- The tape's input claim. -/
  tape : Lvm.Q1.TapeOut
  /-- `m = n' − 1`'s `logN` bits (the borrow chain). -/
  mb : List Cell
  /-- The wire's outputs. -/
  wire : Lvm.Q1.WireOut
  /-- `KS`'s instance point (`ksLog` cells), lanes, GKR output. -/
  rk : List Cell
  vk : List Cell
  kko : Lvm.Q1.GkrOut

/-- **Phases 4–7** (every assertion gated by the node flag). -/
def phases47 (C : QCfg) : BM P47Out := do
  let g := kc (pbB C)
  let p := C.p
  let r ← loadEs (clog2 p.logN) (aLane p 0) 9
  let v ← loadEs 5 (aLane p 1) 3
  let tp ← Lvm.Q1.tapeGadget (p.logN - 5) (aLane p 2) (fun i => r.cell 0 i) (fun l => v.cell 0 l) g
  let z ← const .E 0 (kc 0)
  let one ← const .E 1 (kc 0)
  let mb ← borrow ((sigIn C).bn + 2) one.n p.logN
  let wo ← Lvm.Q1.wireGadget (p.logN - 5) (aLane p 3) tp.cv mb (sbCells C) g z.n
  let rk ← loadEs (clog2 p.ksLog) (aLane p 4) 9
  let vk ← loadEs 5 (aLane p 5) 3
  let kko ← Lvm.Q1.gkrGadget (p.ksLog - 4) (aLane p 6) (fun i => rk.cell 0 i) (fun l => vk.cell 0 l) g
  Lvm.Q1.ksLinkGadget p (clog2 p.ksLog) (aLane p 7) g
  pure ⟨(List.range p.logN).map (r.cell 0), (List.range 25).map (v.cell 0), tp, mb, wo,
    (List.range p.ksLog).map (rk.cell 0), (List.range 25).map (vk.cell 0), kko⟩

end Lvm.Har

end ScopeLvmQAsmArith2P47

section ScopeLvmQAsmTabs
-- New for lvm (WP-16a): the node program's tables (BLUEPRINT A19; WP-9's `lvmTabs`, INT-2's `lvmTabsC`)
-- from a placement record: everything of the assembly that does not depend on Q_arith (split from
-- LvmQAsmProg so that Q_arith's table phase can read the table shapes, HAR).




/-!
# The node program's tables

* `p1C`, `sigOut`, `p2C`: Q_sig's pointer and output cells (after Q_link).
* `QData` (placement record, dumped by the assembler), `plOf`, `bplOf`.
* `arrs C D pub`: the input arrays of `LvmQAsmLay`'s table (aliased, public, written); `aux C D`:
  Q_sig's six `BITS` tables, then the position (lane) classes, the `s'` bits and the PoW fields.
* **`tabs C G D pub = lvmTabsC G (plOf D) D.groups (arrs C D pub) (aux C D)`**, `G = cacheG (Q C)`.
-/

set_option autoImplicit false

namespace Lvm.QAsm

open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm.QSig Lvm.Bits Lvm.BitsTab Lvm.M3 Lvm.SigBits

/-- Q_sig's pointer (after Q_link). -/
def p1C (C : QCfg) : Ptr := (⟨nK C, 0⟩ : Ptr).adv (qlink C.p (lay C) ⟨nK C, 0⟩).2

/-- Q_sig's output cells. -/
def sigOut (C : QCfg) : SigOut := (qsig (sigIn C) (p1C C)).1

/-- `Q_sig` at S2GS (lvm2 σ_LEAF): its two walks' outputs at `p1C`. -/
def sigOutS (C : QCfg) : SigOut × SigOut := (qsigS (sigIn C) (sigInL C) mdLeaf (p1C C)).1

/-- Variant C (DEV): `Q_sig`'s two walks' outputs at `p1C`. -/
def sigOutSC (C : QCfg) : SigOut × WalkC := (qsigSC (sigIn C) (sigInLC C) (p1C C)).1

/-- The cell of the leaf walk's message `md` (`qsigS`'s four constants, after `qsigNoSl`). -/
def mdLC (C : QCfg) : Nat := ((p1C C).adv (qsigNoSl (sigIn C) (p1C C)).2).k

/-- The leaf walk's input cells with its `md`. -/
def sigInLm (C : QCfg) : SigIn := { sigInL C with md := mdLC C }

/-- Q_arith's pointer (after Q_sig). -/
def p2C (C : QCfg) : Ptr := (p1C C).adv (qsig (sigIn C) (p1C C)).2

/-! ## Placement record (dumped by the assembler) -/

/-- Where the committed columns are: the groups and their columns' offsets, every input array's
finalize-count offset (in `arrs` order), the written array's value offset, the `BITS` classes'
committed columns (Q_sig's six, then the position classes). All in `C_main` unless aliased. -/
structure QData where
  groups : List Grp
  gpl : List (List Nat)
  afin : List Nat
  aval : Nat
  bpl : List (List Nat)

/-- Group `i`'s placement. -/
def plOf (D : QData) (i : Nat) (u : Var) : Bool × Nat :=
  (false, (D.gpl.getD i []).getD ((D.groups.getD i default).σ.committed.idxOf u) 0)

/-- `BITS` class `k`'s committed column `c` (`w`, `β_0..63`, the word count, then the output counts
from column `67`). -/
def bplOf (D : QData) (k c : Nat) : Bool × Nat :=
  (false, (D.bpl.getD k []).getD (if c ≤ 65 then c else c - 1) 0)

/-! ## Arrays and aux tables -/

/-- Where `KS`'s `X` columns (the messages of `KS` rows `≥ ksSplit`) start, and `KS`'s output lane `l` (from the
prover's `Layout`: `tables.rs`; the shared `Lvm.CMain` numbers, `LvmLayout`; `KS`'s `Y` lane `l < 14` at `KS` slot
`50 + l`). At `P20` (KS14, lvm2 CR-K) `KS` has `2^14` rows, `X_l` `2^10` (`CMain.ksYW20`, `CMain.ksXW20`); at `P8`
`KS` has `2^(rl + 1)` rows, `X_l` `2^rl`. -/
def xOff (C : QCfg) : Nat := if C.rl = 14 then CMain.xOff20 else CMain.xOff8
def ksY (C : QCfg) (l : Nat) : Nat :=
  if C.rl = 14 then CMain.ksYW20 l 0 else CMain.ksOff8 + (50 + l) * 2 ^ (C.rl + 1)
/-- `X_l`'s first word. -/
def xCol (C : QCfg) (l : Nat) : Nat :=
  if C.rl = 14 then CMain.ksXW20 l 0 else CMain.xOff8 + l * 2 ^ C.rl

/-- The header's lanes from the public values (`Pub.hdrLanes`, A23: 702 = 615 + `acc_in`'s 87;
`LvmNodeSoundIn.hdrLanes`' order). -/
def hdrOfPub (P : Pub) : List FK := P.hdrLanes

/-- The finalize offset of array `i`. -/
def fin (D : QData) (i : Nat) : Bool × Nat := (false, D.afin.getD i 0)

/-- **The input arrays** (`LvmQAsmLay`'s table, in this order; M′, lvm2 roll 11 `S2GM`: the stream and `σ′` are the
stream block's columns of `C_main`, `Lvm.sCol`). -/
def arrs (C : QCfg) (D : QData) (P : Pub) : List InArr :=
  (List.range 17).map (fun l => ⟨.K, C.rl, l, 17, [(false, Lvm.sCol C.p l)], fin D l, none⟩) ++
  [⟨.K, sgLog C, sgB C, 1, [(false, Lvm.sCol C.p 17)], fin D 17, none⟩] ++
  (List.range 17).map (fun l => ⟨.K, 9, xsB C + l, 17, [(false, Lvm.QAsm.xCol C l)], fin D (18 + l), none⟩) ++
  (List.range 4).map (fun l => ⟨.K, ysLog C, ysB C + l, 4, [(false, ksY C l + ysRow0 C)], fin D (35 + l), none⟩) ++
  (List.range 4).map (fun l =>
    ⟨.K, 0, mdB C + l, 4, [(false, ksY C l + (spongeBlocks C.p - 1))], fin D (39 + l), none⟩) ++
  [pubArr 10 (pbB C) 1 (false, 0) (fin D 43) (hdrOfPub P),
   pubArr C.aQT (qtB C) 1 (false, 0) (fin D 44) (qltData C.p (lay C)),
   ⟨.K, C.bo, obB C, 1, [(false, D.aval)], fin D 45, none⟩]

/-- The `BITS` classes: Q_sig's six, the position (lane) classes, the `s'` bit class (`sSpec`), the PoW
class (`powSpec`). -/
def bspecs (C : QCfg) (D : QData) : List BSpec :=
  sigSpecs (sigIn C) (sigOut C) (bplOf D) ++ posSpecs C (fun c => bplOf D (6 + c)) ++
    ([sSpec C (bplOf D (6 + nPosCls C)), powSpec C (bplOf D (7 + nPosCls C))] ++
      (if C.p.leafOut then Lvm.QSig.sigSpecsC (sigInLC C) (sigInLC C).ys (sigOutSC C).2.pa
        (fun k => bplOf D (8 + nPosCls C + k)) else []))

/-- **The aux tables.** -/
def aux (C : QCfg) (D : QData) : List Tab := (bspecs C D).map BSpec.tab

/-- **The node program's tables**, `G` its cache (`cacheG (Q C)`). -/
def tabs (C : QCfg) (G : PG) (D : QData) (P : Pub) : List Tab :=
  lvmTabsC G (plOf D) D.groups (arrs C D P) (aux C D)

end Lvm.QAsm

end ScopeLvmQAsmTabs
end BroadPackedBundle0171

section BroadPackedBundle0172Part2
section ScopeLvm6QSigHdr
-- New for lvm6 (WP CA). From `qsig6_sound`'s cell facts to the trace-level `ChildHdr6` on the stream's
-- decoded trace (season 1's `hdrBridgeS`, re-done on `decode6` instead of the reassembled proof).


/-!
# The child's header, from cells to the trace (CA-3)

**`childHdr6_of_cells`**: if the stream cells from `sb` hold the stream words, the header copy's facts
hold (`hdrCopy6_spec`) and season 1's `ChildOkS` holds on the copy, then the decoded trace's `HDR`
passes `ChildHdr6` for the statement in the cells `I.cL`.
-/

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Loop Lvm.Replay Lvm.QLink Lvm.QSig Lvm.Wots

/-- Entry 0 (`q₀`) takes the stream's bytes 1–47. -/
theorem slen1 {P : List PE6} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length) :
    slenS ((P.map PE6.len).take 1) = 47 := by
  cases P with
  | nil => simp at hP
  | cons e es => simp only [List.getD_cons_zero] at h0; simp [slenS, h0]

theorem lens1 {P : List PE6} (hP : 2 ≤ P.length) : (P.map PE6.len).getD 1 0 = (P.getD 1 default).len := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  simp

theorem seed_entry {P : List PE6} {ws : List Word} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length) :
    (decode6 P ws).getD 1 dflt = entryAt (wordsBytes ws) 48 (P.getD 1 default).len := by
  rw [decode6, readEntries_getD _ _ _ _ (by simp; omega), slen1 h0 hP, lens1 hP]

/-- Byte `j` of the seed's `HDR` is stream byte `88 + j` (the seed's query starts at byte 56; FORMAT6
v2.5: `HDR` follows `a₀`). -/
theorem hdr_getD {P : List PE6} {ws : List Word} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length)
    {j : ℕ} (hj : 32 + j < (P.getD 1 default).len) :
    (hdrOf6 (decode6 P ws)).getD j 0 = (wordsBytes ws).getD (88 + j) 0 := by
  rw [hdrOf6, qOf, seed_entry h0 hP, entryAt, bl_mk, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_take, if_pos hj, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  congr 1
  omega

/-- Eight bytes of a word, read back little-endian. -/
theorem le8_word (x : ℕ) (hx : x < 2 ^ 64) :
    ((List.range 8).map fun t => (x / 256 ^ t % 256).toUInt8.toNat * 2 ^ (8 * t)).sum = x := by
  have e : ∀ y : ℕ, y.toUInt8.toNat = y % 256 := fun y => by simp [Nat.toUInt8]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_append, List.sum_append, e]
  norm_num
  omega

theorem lw_lt64 (ws : List Word) (j : ℕ) : lw ws j < 2 ^ 64 := (ws.getD j 0).isLt

/-- `HDR` word `k` read little-endian is stream word `hdrW k`. -/
theorem le8_hdr {P : List PE6} {ws : List Word} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length)
    {k : ℕ} (hk : 32 + 8 * k + 8 ≤ (P.getD 1 default).len) :
    le8 (hdrOf6 (decode6 P ws)) (8 * k) = lw ws (hdrW k) := by
  unfold le8
  rw [← le8_word (lw ws (hdrW k)) (lw_lt64 _ _)]
  congr 1
  apply List.map_congr_left
  intro t ht
  have ht8 := List.mem_range.mp ht
  rw [hdr_getD h0 hP (by omega), show 88 + (8 * k + t) = 8 * hdrW k + t by simp [hdrW, seedW]; omega,
    byte_of_lane ws _ _ ht8]

/-- `HDR` bytes `8k … 8k + 31` as a digest are the four stream words from `hdrW k`, as `digAt` reads
them from cells holding the words. -/
theorem dig32_hdr {P : List PE6} {ws : List Word} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length)
    {k : ℕ} (hk : 32 + 8 * k + 32 ≤ (P.getD 1 default).len) {v : ℕ → FK} {a : ℕ}
    (hv : ∀ l < 4, v (a + l) = laneK ws (hdrW k + l)) :
    dig32 (hdrOf6 (decode6 P ws)) (8 * k) = digAt v a := by
  apply Vector.ext
  intro x hx
  simp only [dig32, Vector.getElem_ofFn, digAt]
  rw [digOfW_get _ hx, hdr_getD h0 hP (by omega),
    show 88 + (8 * k + x) = 8 * (hdrW k + x / 8) + x % 8 by simp [hdrW, seedW]; omega,
    byte_of_lane ws _ _ (Nat.mod_lt _ (by norm_num)), hv _ (by omega), byteW_toNat _ (Nat.mod_lt _ (by norm_num)),
    laneK_val]
  exact toUInt8_mod _

/-- **The child's header passes `V_S`'s checks** (CA-3, trace level), from `qsig6_sound`'s cell facts. -/
theorem childHdr6_of_cells {P : List PE6} {ws : List Word} {M : Mem} {I : SigIn} {sb : ℕ}
    (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length) (h1 : 152 ≤ (P.getD 1 default).len)
    (hB : 56 + (P.getD 1 default).len ≤ (wordsBytes ws).length)
    (hs : ∀ j < 27, M.k (sb + j) = laneK ws j)
    (hcp : ∀ pr ∈ hdrPairs6 I.hd sb, M.k pr.1 = M.k pr.2) (hmg : M.k (sb + hdrW 0) = magicK)
    (hnk : M.k (I.hd + 13) = nStarK) (hch : ChildOkS I M.k) :
    ChildHdr6 (digAt M.k I.vk) (digAt M.k I.cL) (decode6 P ws) := by
  have cp : ∀ a b, (a, b) ∈ hdrPairs6 I.hd sb → M.k a = M.k b := fun a b h => hcp (a, b) h
  have m0 : (I.hd, sb + hdrW 1) ∈ hdrPairs6 I.hd sb :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_singleton_self _))))
  have m13 : (I.hd + 13, sb + hdrW 2) ∈ hdrPairs6 I.hd sb :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have mc : ∀ l < 4, (I.hd + 5 + l, sb + hdrW 7 + l) ∈ hdrPairs6 I.hd sb := fun l hl =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)))
  have mv : ∀ l < 4, (I.hd + 1 + l, sb + hdrW 11 + l) ∈ hdrPairs6 I.hd sb := fun l hl =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩))))
  have mh : ∀ l < 4, (I.hd + 14 + l, sb + hdrW 3 + l) ∈ hdrPairs6 I.hd sb := fun l hl =>
    List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)
  have hb : (M.k I.hd).val.toNat = le8 (hdrOf6 (decode6 P ws)) 8 := by
    rw [cp _ _ m0, hs _ (by simp [hdrW, seedW]), laneK_val,
      show (8 : ℕ) = 8 * 1 from rfl, le8_hdr h0 hP (by omega)]
  have hn : (M.k (I.hd + 13)).val.toNat = le8 (hdrOf6 (decode6 P ws)) 16 := by
    rw [cp _ _ m13, hs _ (by simp [hdrW, seedW]), laneK_val,
      show (16 : ℕ) = 8 * 2 from rfl, le8_hdr h0 hP (by omega)]
  have hh : digAt M.k (I.hd + 14) = dig32 (hdrOf6 (decode6 P ws)) 24 := by
    rw [show (24 : ℕ) = 8 * 3 from rfl]
    refine (dig32_hdr h0 hP (by omega) fun l hl => ?_).symm
    rw [cp _ _ (mh l hl), Nat.add_assoc, hs _ (by simp [hdrW, seedW]; omega)]
  have hc : digAt M.k (I.hd + 5) = dig32 (hdrOf6 (decode6 P ws)) 56 := by
    rw [show (56 : ℕ) = 8 * 7 from rfl]
    refine (dig32_hdr h0 hP (by omega) fun l hl => ?_).symm
    rw [cp _ _ (mc l hl), Nat.add_assoc, hs _ (by simp [hdrW, seedW]; omega)]
  have hv : digAt M.k (I.hd + 1) = dig32 (hdrOf6 (decode6 P ws)) 88 := by
    rw [show (88 : ℕ) = 8 * 11 from rfl]
    refine (dig32_hdr h0 hP (by omega) fun l hl => ?_).symm
    rw [cp _ _ (mv l hl), Nat.add_assoc, hs _ (by simp [hdrW, seedW]; omega)]
  obtain ⟨hb01, hvk, -, -, hz, hst⟩ := hch
  have hnv : (M.k (I.hd + 13)).val.toNat = 2 ^ 17 := by rw [hnk]; rfl
  have hlen : 8 ≤ (hdrOf6 (decode6 P ws)).length := by
    rw [hdrOf6, qOf, seed_entry h0 hP]
    simp only [entryAt, bl_mk, List.length_drop, List.length_take]
    omega
  have hmag : (hdrOf6 (decode6 P ws)).take 8 = magic6 := by
    have e1 : (hdrOf6 (decode6 P ws)).take 8 = (List.range 8).map fun t => (hdrOf6 (decode6 P ws)).getD t 0 := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < (hdrOf6 (decode6 P ws)).length by simp at hi1; omega),
        Option.getD_some]
    have e2 : lw ws (hdrW 0) = 0x010000366D766C53 := by
      rw [← laneK_val, ← hs _ (by simp [hdrW, seedW]), hmg]; rfl
    rw [e1]
    have e3 : ((List.range 8).map fun t => (hdrOf6 (decode6 P ws)).getD t 0) =
        (List.range 8).map fun t => ((0x010000366D766C53 : ℕ) / 256 ^ t % 256).toUInt8 := by
      apply List.map_congr_left
      intro t ht
      have ht8 := List.mem_range.mp ht
      rw [hdr_getD h0 hP (by omega), show 88 + t = 8 * hdrW 0 + t by simp [hdrW, seedW],
        byte_of_lane ws _ _ ht8, e2]
    rw [e3]; decide
  refine ⟨hmag, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hb]; exact hb01
  · rw [← hn, hnv]
  · intro h0'
    rw [← hc]; exact hz (by rw [hb]; exact h0')
  · rw [← hv, hvk]
  · rw [hst, hb, hn, hh, hc]

end Lvm6.Q

end ScopeLvm6QSigHdr

section ScopeLvmQTypedBits
-- New for lvm2 (roll 8 = B1, B1-Q; B-DES §1.1, B1-P1P2 §5.3): `BITS` as typed rows. A `BITS` class (WP-12's
-- `BSpec`, the bus's auxiliary table) becomes auxiliary constraint blocks of the typed layout (`Lay.aux`,
-- `LvmTypedLayout.ABlk`): the 64 bit words are free committed words, the word and the outputs are program cells.
-- Reuses `BSpec` (`LvmBitsTab`), `bspecs` (`LvmQAsmTabs`), `BOut.coef`, `wt` (`LvmBits`).



/-!
# `BITS` as typed rows

A class `S` with `n` real rows becomes, per **chunk** `[x₀, x₀ + 2^l)` of its real rows on which every cell function
(`wc`, `oc j`) is affine, one auxiliary block of `2^l` iterations (`BSpec.chunks`: the binary pieces of `[0, n)`,
halved until affine; no padding row, so no extrapolated cell is constrained). Its rows, at iteration `j` (row
`x = x₀ + j`), bit `z`'s word being `bw + 64 x + z`:

* **booleanity** `β_z·β_z + β_z = 0` (`A`, `B`, `D` on the bit word), `z < 64`;
* **the word** (when `rd`): `w + Σ_z x^z·β_z = 0` (`D` on the cell `wc x` and the bit words);
* **output `j`**: `oc_j + Σ_z coef_j(z)·β_z = 0` (`D`).

These are WP-12's `Row.Constraints` and `Row.out` (`LvmBits.row_sound` gives the outputs from them); the bus's
reads, counts and address columns are gone. Rows: `64 + [rd] + |outs|` per class row [exact].

* **`BSpec.ablks S bw`**: the blocks of class `S`, its bits from word `bw`.
* **`bitsAux C bw`**: the node program's classes (`bspecs`: Q_sig's six, the lane classes, `s'`, the PoW fields),
  class `k`'s bits from `bw k` (the layout solver's).
-/

set_option autoImplicit false

namespace Lvm.QTyped

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QAsm

/-- `f` is affine on `[x₀, x₀ + 2^l)`: its value at `x₀` and its step. -/
def affOn (f : Nat → Nat) (x₀ l : Nat) : Option (Nat × Nat) :=
  let b := f x₀
  let s := f (x₀ + 1) - b
  if l = 0 then some (b, 0)
  else if b ≤ f (x₀ + 1) ∧ (List.range (2 ^ l)).all (fun j => f (x₀ + j) == b + s * j) then some (b, s) else none

/-- The cell functions of a class: the word's (when `rd`), then the outputs'. -/
def _root_.Lvm.BitsTab.BSpec.cellFns (S : BSpec) : List (Nat → Nat) :=
  (if S.rd then [S.wc] else []) ++ (List.range S.outs.length).map fun j => S.oc j

/-- The cell functions tabulated on the real rows `[0, n)` (B1-IX: once per class, so the chunk search reads arrays;
on a chunk inside `[0, n)` an entry is the function's value, `tab_getD`). -/
def _root_.Lvm.BitsTab.BSpec.cellTabs (S : BSpec) : List (Array Nat) := S.cellFns.map fun f => (Array.range S.n).map f

/-- `affOn` on a tabulated function (`isSome` of `affOn` at the function, inside the table). -/
def affOnA (a : Array Nat) (x₀ l : Nat) : Bool :=
  let b := a.getD x₀ 0
  let s := a.getD (x₀ + 1) 0 - b
  l == 0 || (decide (b ≤ a.getD (x₀ + 1) 0) && (List.range (2 ^ l)).all fun j => a.getD (x₀ + j) 0 == b + s * j)

/-- A table entry inside the real rows is the function's value. -/
theorem tab_getD (f : Nat → Nat) {n i : Nat} (hi : i < n) : ((Array.range n).map f).getD i 0 = f i := by
  simp [Array.getD_eq_getD_getElem?, hi]

/-- Every cell function is affine on the chunk (on the tables `ts`, `S.cellTabs`). -/
def _root_.Lvm.BitsTab.BSpec.affChunk (ts : List (Array Nat)) (x₀ l : Nat) : Bool := ts.all fun a => affOnA a x₀ l

/-- The largest aligned chunk at `x₀` inside `[x₀, n)` on which the cells are affine (from size `2^l` down). -/
def _root_.Lvm.BitsTab.BSpec.chunkAt (S : BSpec) (ts : List (Array Nat)) (x₀ : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => if x₀ % 2 ^ (l + 1) = 0 ∧ x₀ + 2 ^ (l + 1) ≤ S.n ∧ BSpec.affChunk ts x₀ (l + 1) then l + 1
    else S.chunkAt ts x₀ l

/-- **The chunks** `(x₀, l)` of the real rows, in order (`fuel` bounds the count). -/
def _root_.Lvm.BitsTab.BSpec.chunksGo (S : BSpec) (ts : List (Array Nat)) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, x₀ =>
    if S.n ≤ x₀ then [] else
      let l := S.chunkAt ts x₀ (Nat.log2 (S.n - x₀))
      (x₀, l) :: S.chunksGo ts fuel (x₀ + 2 ^ l)

/-- The chunks of a class. -/
def _root_.Lvm.BitsTab.BSpec.chunks (S : BSpec) : List (Nat × Nat) := S.chunksGo S.cellTabs S.n 0

/-- The address of a cell function on a chunk (`K` memory). -/
def cellAddr (f : Nat → Nat) (x₀ l : Nat) : Addr :=
  match affOn f x₀ l with
  | some (b, s) => ⟨.K, b, [s]⟩
  | none => ⟨.K, f x₀, [0]⟩

/-- Bit `z`'s word at iteration `j` of the chunk at `x₀`: `bw + 64 (x₀ + j) + z`. -/
def bitOp (bw x₀ z : Nat) : AOp := .word (bw + 64 * x₀ + z) 64

/-- The rows of a chunk. -/
def _root_.Lvm.BitsTab.BSpec.chunkRows (S : BSpec) (bw x₀ l : Nat) : List ARow :=
  ((List.range 64).map fun z => (⟨[(0, bitOp bw x₀ z, 1), (1, bitOp bw x₀ z, 1), (2, bitOp bw x₀ z, 1)]⟩ : ARow)) ++
  (if S.rd then [⟨(2, .cell (cellAddr S.wc x₀ l), 1) ::
      (List.range 64).map fun z => (2, bitOp bw x₀ z, FE.ofK (wt z))⟩] else []) ++
  (List.range S.outs.length).map fun j =>
    ⟨(2, .cell (cellAddr (S.oc j) x₀ l), 1) ::
      ((List.range 64).filter fun z => (S.out j).coef z != 0).map fun z => (2, bitOp bw x₀ z, FE.ofK ((S.out j).coef z))⟩

/-- **The typed blocks of a `BITS` class**, its bits from word `bw` (64 words per real row). -/
def _root_.Lvm.BitsTab.BSpec.ablks (S : BSpec) (bw : Nat) : List ABlk := S.chunks.map fun c => ⟨c.2, S.chunkRows bw c.1 c.2⟩

/-- A placement record with no placements (`BITS` as typed rows reads none). -/
def noData : QData := ⟨[], [], [], 0, []⟩

/-- **The node program's `BITS` classes as typed rows**, class `k`'s bits from `bw k`. -/
def bitsAux (C : QCfg) (bw : Nat → Nat) : List ABlk :=
  (bspecs C noData).zipIdx.flatMap fun x => x.1.ablks (bw x.2)

/-- The bit words a class needs (`64 n`). -/
def bitsWords (C : QCfg) : List Nat := (bspecs C noData).map fun S => 64 * S.n

end Lvm.QTyped

end ScopeLvmQTypedBits

section ScopeLvm6NodeBitsBlk
-- New for lvm6 (PORT17 L2: split from `Lvm6NodeBits`, WP NODE3 F2). A `BITS` class row as the layout's two aux
-- blocks (`boolBlk6`, `outBlk6`), without `Lvm6NodeBits`' imports (the node theorem's modules), so the exporter's
-- layout solve (`Lvm6NodeLaySolve`) builds before N1.


set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits

/-- **Row `x` of class `S`'s rows** (one iteration; bit `z`'s word `w + z`): `S`'s chunk rows at the single row `x`
(`LvmQTypedBits`): 64 booleanity rows, then the word row (when `rd`) and the output rows. -/
def rowRows6 (S : BSpec) (w x : ℕ) : List ARow :=
  BSpec.chunkRows ⟨S.τ, 1, S.outs, S.rd, fun _ ↦ S.wc x, fun j _ ↦ S.oc j x, S.pl, 0, by intros; omega⟩ w 0 0

/-- Row `x` as one block (the one-block form, kept for reference). -/
def rowBlk6 (S : BSpec) (w x : ℕ) : ABlk := ⟨0, rowRows6 S w x⟩

/-- **The booleanity block of row `x`** (its 64 booleanity rows: exactly `2^6` slots, no padding). -/
def boolBlk6 (S : BSpec) (w x : ℕ) : ABlk := ⟨0, (rowRows6 S w x).take 64⟩

/-- **The word/output block of row `x`** (the word row and the output rows, on the booleanity block's bit words). -/
def outBlk6 (S : BSpec) (w x : ℕ) : ABlk := ⟨0, (rowRows6 S w x).drop 64⟩

end Lvm6.Node.Dep

end ScopeLvm6NodeBitsBlk
end BroadPackedBundle0172Part2
