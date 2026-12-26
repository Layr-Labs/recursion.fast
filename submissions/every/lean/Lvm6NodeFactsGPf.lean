-- New for every H(0) (Δ6 step 4): the proof of the generic node theorem `Asm.Stmt.nodeFactsG` (R-B2) and its
-- reusable steps, generic in the guard's slots: the cells, readers and `readd` of a good pair from
-- `StaticOk6At`, the `KS` rows from `SlotsCoh`, the `BITS` cells from the template `bitsSpecsAt`, the position bits
-- from `PlanFacts`. Copies of the leader's `Lvm6NodeAsmG`/`Lvm6NodeAsm` steps with the leader literals replaced by
-- the slot hypotheses. Imports no leader-instance module (closure gate).
-- Δ6 swap: the leader modules named here as sources (`Lvm6NodeAsmG`, `Lvm6NodeAsm`) were removed in the swap.
import Lvm6NodeFactsAt

/-!
# The generic node theorem (Δ6 step 4)

Over a base `B` with the guard's facts `o : StaticOk6At powL plan specs regT KSOk B`, a stack `q`, the pair
`toPair q` and the memory `M = memTi B.Ti L6 pw (toPair q)`:

* **Cells and readers** (`stream_cellAt`, `sig_cellAt`, `wsOf_eqAt`, `readersAt`, `hMAt`): the stream and
  signature cells are the stack's `STREAM` words (the leader's `stream_cell6` … at `o`).
* **`readd`** (`readdOkAt`), **the flag** (`flag_cellAt`), **`GInj`** (`ginjAt`, `pow_inj1024G`).
* **`KS`** (`sigKSAt`, `mdAt`): `Q_sig`'s `KS` inputs and the digest cells from `SGood6At rows` and `SlotsCoh`.
* **`BITS`** (`sigBitsAt`, `sigBitsCAt`, `projectedLinksAt`, `posBitsAt`): from the guard's `bits` field at the
  template classes `bitsSpecsAt` and the plan facts `PlanFacts`.
* **`QIn6`** (`qIn6At`), **PoW rows** (`powRowsAt`).
* **`nodeFactsG_proof : Stmt.nodeFactsG`**.
-/

set_option autoImplicit false

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink Lvm.Wots Lvm.Bits
open Lvm6.Ty (TInst6 TGoodE NoE3 toPair L6 colOf)
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.Node.Dep
open Lvm6.V (TyBase6 StaticOk6At rest6Of SGood6At inst6Of)
open LeanVM.Parameters

/-! ## Cells, readers, `readd` from the guard's facts -/

/-- `comCell` of the record column is the stack's stream word (`comCell_rec6`). -/
theorem comCell_recG (q : Stack) {n : ℕ} (hn : n < 2 ^ 16) :
    comCell L6 (toPair q).1 (toPair q).2 true n = q (QD.streamIdx n) := by
  simp only [comCell, toPair, colOf, if_true, dif_pos hn, Vector.getElem_ofFn]
  congr 1
  simp only [QD.streamIdx, QD.recSlot, Ty.recOff]
  omega

/-- `wsS`'s entries (`wsS_getD`). -/
theorem wsS_getDG (q : Stack) {k : ℕ} (hk : k < 2 ^ 16) : (wsS q).getD k 0 = (stW q k).val.toBitVec := by
  simp only [wsS, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.getD_some]

/-- `wsOf`'s entries (`wsOf_getD`). -/
theorem wsOf_getDG (M : Mem) {n : ℕ} (hn : n < 2 ^ 16) : (wsOf M).getD n 0 = (M.k (sbC + n)).val.toBitVec := by
  simp only [wsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
    Option.getD_some]

/-- A power of `FK.x` is injective below `1024` (`pow_inj1024`). -/
theorem pow_inj1024G : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b :=
  fun _ _ ha hb h ↦ Lvm.FK.FKx_pow_inj (by omega) (by omega) h

/-- **`GInj` below the cell count** (`ginj6`): from `AsmOk6`. -/
theorem ginjAt {Ti : TInst6} (hA : AsmOk6 Ti) : GInj (max ((ctxOf Ti.Q).cells .K) (sbC + 2 ^ 16)) := by
  intro a b ha hb hab
  have hm : max ((ctxOf Ti.Q).cells .K) (sbC + 2 ^ 16) ≤ 2 ^ 64 - 1 :=
    max_le hA.cellsLt.le (by simp only [sbC]; norm_num)
  exact Lvm.FK.FKx_pow_inj (lt_of_lt_of_le ha hm) (lt_of_lt_of_le hb hm) hab

section Static

variable {powL : List (ℕ × ℕ)} {plan : List PE6} {specs : Lay → List Lvm.BitsTab.BSpec}
  {regT : Lay → YSrc → List (YReg × ℕ)} {KSOk : TInst6 → Prop} {B : TyBase6}
  (o : StaticOk6At powL plan specs regT KSOk B)
include o

/-- The base's instance passes the instance check. -/
theorem okAt : B.Ti.Ok := ⟨o.lay, o.one⟩

variable (pw : ℕ → FK) (q : Stack)

/-- **Stream cell `sbC + j` holds the stack's stream word `j`** (`stream_cell6` at the guard's facts `o`). -/
theorem stream_cellAt {j : ℕ} (hj : j < 2 ^ 16) : (memTi B.Ti L6 pw (toPair q)).k (sbC + j) = stW q j := by
  have hc := (cells6 o.node.grd).1 j hj
  rw [memTi_cell hc.1 hc.2]
  have hd := o.streamRegs.disj
  have hr1 := o.streamRegs.sflat
  have hsrc : B.Ti.src? (B.bs + j) = some .sflat :=
    src?_of_mem hd hr1 ⟨Nat.le_add_right _ _, by simpa [Ty.relayRounds] using hj⟩
  have hw : B.Ti.sflatW (B.bs + j) = j := by
    rw [B.mapsReg.2.1]
    exact (regW6_affine _ hd hr1 rfl hj).trans (Nat.zero_add j)
  simp only [TInst6.zOf, hsrc, hw, comCell_recG q hj, stW]

/-- **Signature cell `sgC + i` holds the stack's stream word `sB + i`** (`sig_cell6` at `o`). -/
theorem sig_cellAt {i : ℕ} (hi : i < 2 * 597) :
    (memTi B.Ti L6 pw (toPair q)).k (sgC + i) = stW q (QD.sB + i) := by
  have hc := (cells6 o.node.grd).2 i hi
  rw [memTi_cell hc.1 hc.2]
  have hd := o.streamRegs.disj
  have hr2 := o.streamRegs.sigma
  have hi' : i < 2 ^ QD.sigLog := by simp only [QD.sigLog]; omega
  have hsrc : B.Ti.src? (B.bg + i) = some .sigma :=
    src?_of_mem hd hr2 (y := B.bg + i) ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi' _⟩
  have hw : B.Ti.sigmaW (B.bg + i) = QD.sB + i := by
    rw [B.mapsReg.2.2]
    exact regW6_affine _ hd hr2 rfl hi'
  have hn : QD.sB + i < 2 ^ 16 := by simp only [QD.sB]; omega
  simp only [TInst6.zOf, hsrc, hw, comCell_recG q hn, stW]

/-- **The stream words of the pair's memory are the stack's** (`wsOf_eq6` at `o`). -/
theorem wsOf_eqAt : wsOf (memTi B.Ti L6 pw (toPair q)) = wsS q :=
  List.map_congr_left fun j hj ↦ by rw [stream_cellAt o pw q (List.mem_range.mp hj)]

/-- **The `σ'` and stored `σ_leaf` readers are the cells'** (`readers6` at `o`). -/
theorem readersAt :
    σOfS q = sigAt' (memTi B.Ti L6 pw (toPair q)).k sigI.sg ∧
      σlOfS q = sigAt' (memTi B.Ti L6 pw (toPair q)).k (sgC + 597) := by
  refine ⟨?_, ?_⟩
  · show sigAt' (sigV q) sgC = sigAt' _ sgC
    refine sigAt'_congr fun i hi ↦ ?_
    rw [sig_cellAt o pw q (by omega), sigV, Nat.add_sub_cancel_left]
  · refine sigAt'_congr fun i hi ↦ ?_
    rw [show sgC + 597 + i = sgC + (597 + i) by omega, sig_cellAt o pw q (by omega), sigV,
      Nat.add_sub_cancel_left]

/-- **CB-4's message rows are the stream** (`hM6` at `o`, `Mx := mOf q`). -/
theorem hMAt : ∀ i < 3072, ∀ l < 17,
    (SP.mOf q i l).toBitVec.toNat = lw (wsOf (memTi B.Ti L6 pw (toPair q))) (17 * i + l) := by
  intro i hi l hl
  rw [wsOf_eqAt o pw q, lw, wsS_getDG q (by omega)]
  rfl

variable {pw q}

/-- **`ReaddOk` on a good pair's memory** (`readdOk6` at `o`): the guard's `readd` check (`AsmOk6.readd`) and the
non-`readd` rows. -/
theorem readdOkAt (hg : TGoodE B.Ti L6 pw (toPair q)) : ReaddOk B.Ti.Q (memTi B.Ti L6 pw (toPair q)) :=
  readdOk_of_chk6 B.Ti L6 pw (toPair q).1 (toPair q).2 o.asm.readd
    (nonReadd_of_tgoodE B.Ti L6 pw (toPair q) o.node.grd.wf o.node.grd.twinsOk o.node.grd.noE3 (okAt o) hg)

/-- **Every auxiliary row holds on a good pair** (`blkRows_of_tgoodE` at `o`). -/
theorem auxRowsAt (hg : TGoodE B.Ti L6 pw (toPair q)) :
    ∀ blk ∈ B.Ti.lay.aux, ∀ r ∈ blk.rows,
      ARowHolds B.Ti.lay (B.Ti.zOf L6 pw (toPair q).1 (toPair q).2) 0 r :=
  fun _ hblk ↦ blkRows_of_tgoodE B.Ti L6 pw (toPair q) (okAt o) o.node.grd.noE3 hg hblk

variable (pw q)

/-- **The node-mode flag** (`flag_cell` at `o`): `PUB` lane 1 is `b = 1`. -/
theorem flag_cellAt (x : Hdr) (hb : x.b = 1) :
    (memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q)).k (pbC + 1) = 1 :=
  flag_cell o.node.pub L6 x (toPair q) hb

/-- **The key's and `c'`'s cells** (`key_cells`, `cp_cells` at `o`). -/
theorem key_cp_cellsAt (x : Hdr) :
    digAt (memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q)).k sigI.vk = x.vk ∧
      digAt (memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q)).k sigI.cL = x.c' :=
  ⟨key_cells o.node.pub L6 x (toPair q), cp_cells o.node.pub L6 x (toPair q)⟩

end Static

/-! ## The `KS` rows (`SlotsCoh.rows`, `SlotsCoh.ks`) -/

section KS

variable {v : ℕ → FK} {ks : ℕ → K} {X Yl Mx : ℕ → ℕ → K}

/-- **`Q_sig`'s `KS` inputs** (both walks) from the node's sponge relations over `rowsBK2 Bk …` (`Bk ≤ 3072`) and
the alias cells, the digest at any row (`sigKS_of_alias` with the block count abstracted). -/
theorem sigKS_of_aliasAt {Bk row : ℕ} (hB : Bk ≤ 3072) (hout : Lvm.KG.OutRel 12 25 ks Yl)
    (hlink : Lvm.KG.SpongeLink 12 (rowsBK2 Bk 3471 3936) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X))
    (hA : KSAliasAt row v X Yl) : SigKSin sigI v ∧ SigKSinC sigIl v := by
  have hn := W.nStepRowsC_eq
  refine ⟨W.sigKSin6 hB hout hlink (fun r hr l hl ↦ hA.xs r (by omega) l hl)
    (fun r hr l hl ↦ hA.ys r (by omega) l hl) (fun t ht l hl ↦ ?_) (fun l hl ↦ hA.ys 447 (by norm_num) l hl)
    (fun l hl ↦ hA.ys 448 (by norm_num) l hl),
    W.sigKSinC6 hB hout hlink (fun r hr l hl ↦ ?_) (fun r hr l hl ↦ hA.ysl r (by omega) l hl)
      (fun t ht l hl ↦ ?_)⟩
  · have := hA.ys (430 + t) (by omega) l hl
    rw [show ysC + 4 * (430 + t) + l = sigI.yc + 4 * t + l by simp only [sigI]; omega,
      show 3072 + (430 + t) = 3072 + 430 + t by omega] at this
    exact this
  · have := hA.xs (512 + r) (by omega) l hl
    rw [show xsC + 17 * (512 + r) + l = sigIl.xs + 17 * r + l by simp only [sigIl, sigI]; omega] at this
    exact this
  · have := hA.ysl (383 + t) (by omega) l hl
    rw [show ysC + 4 * 2 ^ 10 + 4 * (383 + t) + l = sigIl.yc + 4 * t + l by simp only [sigIl, sigI, hn]; omega,
      show 3584 + (383 + t) = 3584 + 383 + t by omega] at this
    exact this

end KS

/-- **The node's sponge rows from `SGood6At`** at the continuation rows of `SlotsCoh.rows` (`outRel6`,
`spongeLink6` over the child plan's block count). -/
theorem sgoodAt {rows : List ℕ} {Bk : ℕ} (hrows : rows = rowsBK2 Bk 3471 3936) {q : Stack}
    (hS : SGood6At rows q) :
    Lvm.KG.OutRel 12 25 (SP.spOf q) (SP.yOf q) ∧
      Lvm.KG.SpongeLink 12 (rowsBK2 Bk 3471 3936) (SP.spOf q) (fun i l ↦ SP.yOf q l i)
        (Lvm.KG.ksMsg 3072 (SP.mOf q) (SP.xOf q)) := by
  have hl := hS.2.2
  rw [SP.ksSplit_eq, hrows] at hl
  exact ⟨hS.2.1, hl⟩

/-- The child plan's hashed length fits the stream (`SlotsCoh.fits`: `nBlk L ≤ 3072`, so `L ≤ 8 · 2^16`). -/
theorem hashedLen_le_of_fits {P : List PE6} (h : Lvm.KSponge.nBlk (hashedLen6 P) ≤ 3072) :
    hashedLen6 P ≤ 8 * 2 ^ 16 := by
  unfold Lvm.KSponge.nBlk at h
  have e : RecursionFast.Keccak.rate = 136 := rfl
  rw [e] at h
  omega

/-! ## `BITS` (F2) from the guard's field at the template classes `bitsSpecsAt` -/

section Bits

open Lvm6.Node.BitsS Lvm.BitsTab Lvm.QTyped Lvm.SigBits

variable {os : List Open6Q} {P phys : List PE6} {p : Ptr} {lay : Typed.Lay} {z : ℕ → FK}
  (hb : ∀ S ∈ bitsSpecsAt os P phys p, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux)
  (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r)
include hb hrow

/-- Every row of every template class (`bitsOuts6P`). -/
theorem bitsOutsAt :
    ∀ S ∈ bitsSpecsAt os P phys p, ∀ x < S.n, ∃ wv : FK, (S.rd = true → (memOf lay z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf lay z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩ := by
  intro S hS x hx
  obtain ⟨w, hbo, hou⟩ := hb S hS x hx
  exact rowBlk6_sound lay z S w x (hrow _ hbo) (hrow _ hou)

/-- **`Q_sig`'s `SigBits`** at the pointer `p` (`sigBits6P`). -/
theorem sigBitsAt : SigBits sigI (qsig6 sigI sigIl sbC p).1.1 (memOf lay z).k :=
  sigBits_of_outs _ _ _ (fun _ ↦ noPl) (bitsSpecsAt os P phys p)
    (fun B hB ↦ by
      simp only [bitsSpecsAt, sigSpecsAt]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hB)))
    ⟨by decide, by decide⟩ (bitsOutsAt hb hrow)

/-- **The leaf walk's `SigBitsC`** at the pointer `p` (`sigBitsC6P`). -/
theorem sigBitsCAt : SigBitsC sigIl (qsig6 sigI sigIl sbC p).1.2.pa (memOf lay z).k :=
  sigBitsC_of_outs _ sigIl _ (fun _ ↦ noPl) (bitsSpecsAt os P phys p)
    (fun B hB ↦ by
      simp only [bitsSpecsAt, sigSpecsAt]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hB)))
    (bitsOutsAt hb hrow)

/-- **`Q_link`'s projected links** over the physical plan `phys` (`projectedLinks6P`). -/
theorem projectedLinksAt : Multiproof.Plan.ProjectedLinks phys lay6 os (memOf lay z) := by
  apply Multiproof.Plan.projectedLinks_of_bits
  intro o ho x hx
  let S := Multiproof.Plan.projectionSpec phys lay6 o
  have hS : S ∈ bitsSpecsAt os P phys p := List.mem_append_right _ (List.mem_map_of_mem ho)
  obtain ⟨wv, read, output⟩ := bitsOutsAt hb hrow S hS x hx
  have first : 0 < S.outs.length := by change 0 < 1; decide
  have valid : (S.out 0).Valid := by change (BOut.fld Multiproof.TruncatedMerkle.trimBits (64 - Multiproof.TruncatedMerkle.trimBits)
    Multiproof.TruncatedMerkle.trimBits).Valid; norm_num [BOut.Valid, Multiproof.TruncatedMerkle.trimBits]
  have row := output 0 first valid
  rw [← read rfl] at row
  exact row

/-- **The position class's cells** (`posOut6P`): bit `zz` of answer lane `l` of draw `q` of opening `k`. -/
theorem posOutAtP {k : ℕ} (hk : k < os.length) {l : ℕ} (hl : l < 2) {q : ℕ} (hq : q < nDrawsAt os k)
    {zz : ℕ} (hzz : zz < 64) :
    (memOf lay z).k (posOutAt os k q (64 * l + zz)) =
      ⟨(BOut.bit zz).word ((memOf lay z).k (sbC + ansLane6 P ((os.getD k default).pd0 + q) + l)).val⟩ := by
  have hS : posSpecAt os P k l ∈ bitsSpecsAt os P phys p := by
    simp only [bitsSpecsAt, posSpecsAt]
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩))
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp
  obtain ⟨wv, h1, h2⟩ := bitsOutsAt hb hrow _ hS q hq
  have hout : (posSpecAt os P k l).out zz = .bit zz := getD_bit hzz
  have := h2 zz (by simp [posSpecAt, hzz]) (by rw [hout]; exact hzz)
  rw [hout] at this
  have e := h1 (by simp only [posSpecAt])
  simp only [posSpecAt] at this e
  rw [e]
  exact this

end Bits

/-! ## The position bits (`QIn6.bits`) from the plan facts -/

/-- An entry of a window of a list (`getD_of_drop_take`). -/
theorem getD_of_drop_takeG {P pl : List PE6} {i0 n m : ℕ} (hplan : (P.drop i0).take n = pl) (hm : m < n) :
    P.getD (i0 + m) default = pl.getD m default := by
  rw [← hplan, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hm,
    List.getElem?_drop]

/-- **The draw of position `j` of opening `o` is an entry of the plan before a node entry**, whose bits fit an
answer (`draw_facts` over `PlanFacts`' `stream`, `opensOk`, `queries`). -/
theorem draw_factsAt {P : List PE6} {os : List Open6Q} (hF : PlanFacts P os) {o : Open6Q} (hmem : o ∈ os)
    {j : ℕ} (hj : j < o.t) : o.pd0 + j / o.per < P.length ∧ j % o.per * o.h + o.h ≤ 128 := by
  have hOK := hF.opensOk
  simp only [opensOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hOK
  obtain ⟨⟨-, hlen⟩, hplan⟩ := hOK.1 o hmem
  have hq := hF.queries
  simp only [qOkS6, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨⟨hpath, -⟩, -⟩, -⟩, -⟩ := hq.2 o hmem
  have hy : 1 < 1 + o.path := by omega
  have hjt : j * (1 + o.path) + 1 < o.t * (1 + o.path) := by
    have : (j + 1) * (1 + o.path) ≤ o.t * (1 + o.path) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hiP : o.i0 + (j * (1 + o.path) + 1) < P.length := lt_of_lt_of_le (Nat.add_lt_add_left hjt _) hlen
  have hent := getD_of_drop_takeG hplan hjt
  rw [Open6Q.plan_getD o hj hy, if_neg (by omega)] at hent
  have he := streamOk6_entry hF.stream hiP
  rw [hent] at he
  simp only [entryOk6, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hsh⟩, hpd⟩, -⟩, -⟩ := he
  exact ⟨lt_trans hpd hiP, hsh⟩

/-- Every opening has positions per draw (`opens_per`, from `PlanFacts.static`). -/
theorem opens_perAt {P : List PE6} {os : List Open6Q} (hF : PlanFacts P os) {o : Open6Q} (ho : o ∈ os) :
    0 < o.per := by
  have h := ((Bool.and_eq_true _ _).mp hF.static).1
  simpa using List.all_eq_true.mp h o ho

/-- An entry `getD k` below the length is a member. -/
theorem getD_memG {os : List Open6Q} {k : ℕ} (hk : k < os.length) : os.getD k default ∈ os := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

/-- **`Q_link`'s position bits over the plan `P`** (`posBits6_of`): from the template classes and the plan facts,
bit `zb` of position `j` of opening `k` is bit `j % per · h + zb` of the answer of draw `pd0 + j / per`. -/
theorem posBitsAt {os : List Open6Q} {P phys : List PE6} {p : Ptr} (hF : PlanFacts P os)
    (hfit : hashedLen6 P ≤ 8 * 2 ^ 16) {lay : Typed.Lay} {z : ℕ → FK}
    (hb : ∀ S ∈ bitsSpecsAt os P phys p, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux)
    (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r) :
    ∀ k < os.length, ∀ j < (os.getD k default).t, ∀ zb < (os.getD k default).h,
      (memOf lay z).k (bitBase6 os lay6 k + (os.getD k default).h * j + zb) =
        if ansBit6 P (wsOf (memOf lay z)) ((os.getD k default).pd0 + j / (os.getD k default).per)
          (j % (os.getD k default).per * (os.getD k default).h + zb) then 1 else 0 := by
  intro k hk j hj zb hzb
  have hmem := getD_memG hk
  obtain ⟨hdraw, hsh⟩ := draw_factsAt hF hmem hj
  have hper := opens_perAt hF hmem
  have hP := fun {l q zz : ℕ} (hl : l < 2) (hq : q < nDrawsAt os k) (hzz : zz < 64) ↦
    posOutAtP hb hrow hk hl hq hzz
  have hnD : nDrawsAt os k = ((os.getD k default).t + (os.getD k default).per - 1) / (os.getD k default).per :=
    rfl
  have hpo : ∀ q n, posOutAt os k q n = (let o := os.getD k default
      if n < o.per * o.h ∧ q * o.per + n / o.h < o.t then
        bitBase6 os lay6 k + o.h * (q * o.per + n / o.h) + n % o.h
      else if n < o.per * o.h then
        lay6.bb + 4096 + 256 * k + (q * o.per + n / o.h - o.t) * o.h + n % o.h
      else
        lay6.bb + 5120 + 256 * k + q * (128 - o.per * o.h) + (n - o.per * o.h)) := fun _ _ ↦ rfl
  generalize hO : os.getD k default = o at hdraw hsh hper hj hzb hnD hpo hP ⊢
  have hh : 0 < o.h := by omega
  have hn128 : j % o.per * o.h + zb < 128 := by omega
  have hq : j / o.per < nDrawsAt os k := by
    have h1 : (j / o.per + 1) * o.per ≤ o.t + o.per - 1 := by
      have := Nat.div_mul_le_self j o.per
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 := (Nat.le_div_iff_mul_le hper).mpr h1
    rw [hnD]; omega
  have hl2 : (j % o.per * o.h + zb) / 64 < 2 := by omega
  have hz64 : (j % o.per * o.h + zb) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hP' := hP hl2 hq hz64
  rw [show 64 * ((j % o.per * o.h + zb) / 64) + (j % o.per * o.h + zb) % 64 = j % o.per * o.h + zb by omega]
    at hP'
  have hpos : posOutAt os k (j / o.per) (j % o.per * o.h + zb) = bitBase6 os lay6 k + o.h * j + zb := by
    have hnu : j % o.per * o.h + zb < o.per * o.h := by
      have h3 : (j % o.per + 1) * o.h ≤ o.per * o.h := Nat.mul_le_mul_right _ (Nat.mod_lt _ hper)
      rw [Nat.add_mul, Nat.one_mul] at h3; omega
    have hdiv : (j % o.per * o.h + zb) / o.h = j % o.per := by
      rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt hzb, Nat.add_zero]
    have hmod : (j % o.per * o.h + zb) % o.h = zb := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hzb]
    have hjq : j / o.per * o.per + j % o.per = j := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod j o.per
    rw [hpo]
    simp only
    rw [if_pos ⟨hnu, by rw [hdiv, hjq]; exact hj⟩, hdiv, hmod, hjq]
  rw [← hpos, hP']
  have hidx : ansLane6 P (o.pd0 + j / o.per) + (j % o.per * o.h + zb) / 64 < 2 ^ 16 := by
    have hw : hashedLen6 P ≤ 8 * (wsOf (memOf lay z)).length := by
      rw [wsOf_length]; exact hfit
    have h4 : ansLane6 P (o.pd0 + j / o.per) + 4 ≤ 2 ^ 16 := by
      have := ansLane6_bound hF.stream hw hdraw
      rw [wsOf_length] at this; exact this
    omega
  unfold ansBit6
  rw [lw, wsOf_getDG _ hidx, ← Nat.add_assoc]
  exact Lvm.QSig.SigH.w64_bit _ hz64

/-! ## The node's inputs at the guard's facts and the slots -/

section Slots

variable {powL : List (ℕ × ℕ)} {plan : List PE6} {specs : Lay → List Lvm.BitsTab.BSpec}
  {regT : Lay → YSrc → List (YReg × ℕ)} {KSOk : TInst6 → Prop} {sh : Shape} {schedOf : Shape → List Item}
  {P : List PE6} {opens : List Open6Q} {pSig : Lay → Ptr → Ptr} {rows : List ℕ} {B : TyBase6}
  (o : StaticOk6At powL plan specs regT KSOk B) (hS : SlotsCoh sh schedOf P opens pSig powL plan specs rows KSOk)
  {pw : ℕ → FK} {q : Stack}
include o hS

/-- The guard's `bits` field at the template classes (`SlotsCoh.specs`). -/
theorem bitsAuxAt : ∀ S ∈ bitsSpecsAt opens P (signedFrom 0 P opens) (pSig B.Ti.lay ⟨nK, 0⟩), ∀ x < S.n,
    ∃ w, boolBlk6 S w x ∈ B.Ti.lay.aux ∧ outBlk6 S w x ∈ B.Ti.lay.aux := by
  have h := o.node.bits
  rw [hS.specs] at h
  exact h

/-- **`Q_sig`'s `KS` inputs** at a good pair (`sigKS_of_alias` at the slots): `SGood6At rows` and the `KS` alias
fact `SlotsCoh.ks`. -/
theorem sigKSAt (hr : SGood6At rows q) :
    SigKSin sigI (memTi B.Ti L6 pw (toPair q)).k ∧ SigKSinC sigIl (memTi B.Ti L6 pw (toPair q)).k := by
  have hsg := sgoodAt hS.rows hr
  exact sigKS_of_aliasAt hS.fits hsg.1 hsg.2 (hS.ks B.Ti pw q o.node.ks)

/-- **CB-4's digest cells** at the child plan's last block (`md_of_alias` at the slots). -/
theorem mdAt : ∀ l < 4, (memTi B.Ti L6 pw (toPair q)).k (sigI.md + l) =
    FK.ofBF64 (SP.yOf q l (Lvm.KSponge.nBlk (hashedLen6 P) - 1)) :=
  fun l hl ↦ (hS.ks B.Ti pw q o.node.ks).md l hl

variable (hg : TGoodE B.Ti L6 pw (toPair q))
include hg

/-- **`Q_sig`'s `BITS` cells** (`SigBits`, `SigBitsC` at `Q_sig`'s pointer `pSig`) on a good pair. -/
theorem sigBitsBothAt :
    SigBits sigI (qsig6 sigI sigIl sbC (pSig B.Ti.lay ⟨nK, 0⟩)).1.1 (memTi B.Ti L6 pw (toPair q)).k ∧
      SigBitsC sigIl (qsig6 sigI sigIl sbC (pSig B.Ti.lay ⟨nK, 0⟩)).1.2.pa (memTi B.Ti L6 pw (toPair q)).k :=
  ⟨sigBitsAt (bitsAuxAt o hS) (auxRowsAt o hg), sigBitsCAt (bitsAuxAt o hS) (auxRowsAt o hg)⟩

/-- **`Q_link`'s projected links** over the signed physical plan on a good pair. -/
theorem projectedLinksSlotsAt :
    Multiproof.Plan.ProjectedLinks (signedFrom 0 P opens) lay6 opens (memTi B.Ti L6 pw (toPair q)) :=
  projectedLinksAt (bitsAuxAt o hS) (auxRowsAt o hg)

/-- **The PoW rows** of the child plan's answers on a good pair (`powRowsHold_of_tgoodE` at the slots). -/
theorem powRowsAt :
    PowRowsHoldAt (powAnsOf P) B.Ti.lay (B.Ti.zOf L6 pw (toPair q).1 (toPair q).2) := by
  intro a ha
  rw [← hS.powL] at ha
  obtain ⟨bw, hbw⟩ := o.node.pow a ha
  exact ⟨bw, auxRowsAt o hg _ hbw⟩

/-- **`Q_link`'s inputs** (`QIn6` at the signed physical plan) on a good pair in node mode (`hfl`), from the plan
facts: the QLT table (`PlanFacts.table`, the guard's `cst` at `SlotsCoh.plan`), the position bits
(`PlanFacts.lanes`, `posBitsAt`). -/
theorem qIn6At (hF : PlanFacts P opens) (hfl : (memTi B.Ti L6 pw (toPair q)).k (pbC + 1) = 1) :
    QIn6 (signedFrom 0 P opens) opens lay6 (wsOf (memTi B.Ti L6 pw (toPair q))) (memTi B.Ti L6 pw (toPair q)) := by
  refine ⟨hfl, fun j hj ↦ (laneK_wsOf _ hj).symm, ?_, ?_⟩
  · rw [hF.table]
    have hcst := o.node.cst
    rw [hS.plan] at hcst
    intro x hx
    exact qlt_of_cst_aux hcst _ hx
  · intro k hk j hj zb hzb
    have hb := posBitsAt hF (hashedLen_le_of_fits hS.fits) (bitsAuxAt o hS) (auxRowsAt o hg) k hk j hj zb hzb
    have hl := hF.lanes _ (getD_memG hk) j hj
    unfold ansBit6 at hb ⊢
    rw [hl]
    exact hb

end Slots

/-! ## The generic node theorem -/

/-- **R-B2, the generic node theorem** (`Stmt.nodeFactsG`): from the guard's facts `StaticOk6At`, `SlotsCoh`,
`ProgTie`, `PlanFacts`, `LeafCopy`, node mode, `rest6Of` and the decision `DecAtWith`, the node facts
`NodeFactsAt` hold with the stack readers. The leader's `nodeFacts6_deployed` with its kernel facts read off the
slot hypotheses. -/
theorem nodeFactsG_proof : Stmt.nodeFactsG := by
  intro powL plan specs regT KSOk sh schedOf P opens pSig rows prog B o hS hP hF hL F acc sem phys x q hb hr hdec
  have hg : TGoodE B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q) := hr.2.1
  have hrd := readdOkAt o hg
  have hfl := flag_cellAt o q x hb
  have hks := sigKSAt o hS (pw := QD.pwOf B.Ti (hdrBytes x)) hr.1
  have hbits := sigBitsBothAt o hS hg
  have hsg := sgoodAt hS.rows hr.1
  have hσ := readersAt o (QD.pwOf B.Ti (hdrBytes x)) q
  have hσl := hσ.2.trans (hL B.Ti L6 _ (toPair q) hP o.node.grd.wf o.node.grd.twinsOk o.node.grd.noE3 (okAt o)
    hrd hg hfl).symm
  have hkc := key_cp_cellsAt o q x
  have hA := o.asm
  exact ⟨B.Ti, L6, QD.pwOf B.Ti (hdrBytes x), toPair q, wsOf (memTi B.Ti L6 (QD.pwOf B.Ti (hdrBytes x)) (toPair q)),
    max ((ctxOf B.Ti.Q).cells .K) (sbC + 2 ^ 16), Lvm.KSponge.nBlk (hashedLen6 P), SP.spOf q, SP.yOf q, SP.mOf q,
    SP.xOf q, hP, o.node.grd.wf, o.node.grd.twinsOk, o.node.grd.noE3, okAt o, hrd, hg, qIn6At o hS hg hF hfl,
    wsOf_length _, ginjAt hA, le_max_left _ _, le_max_right _ _, pow_inj1024G, hfl, hks.1, hbits.1, hfl, hks.2,
    hbits.2, projectedLinksSlotsAt o hS hg, powRowsAt o hS hg, hS.fits, hsg.1, hsg.2, rfl, hMAt o _ q, mdAt o hS,
    hdec, hkc.1, hkc.2, by show phys (wsS q) = _; rw [wsOf_eqAt o _ q], hσ.1, hσl⟩

end Lvm6.Node.Asm
