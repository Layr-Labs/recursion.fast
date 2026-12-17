-- Deployed Pure-Leaf_16 circuit (`famLeaf16`, `progLeaf16`):
-- `treeG6 18` + canonical row-major `linkProgramCanon` (`.tag228` `projectField`, `lv = [2, 2]` inline MUX)
-- + single-walk `qsigLeaf` (`sigI` `K_1` only, `magicLeafK`, `b = 0`, `n = 2^17`)
-- + 1-ring-switch 2-level WHIR `ccGoLeaf` (`M = 21`, `ht = [21, 19]`, `fold = [6, 6]`, `tail = 9`, `finalLen = 518`).
import Lvm6ParamsLeaf16
import Lvm6NodeDeploy
import Lvm6NodeAux

set_option autoImplicit false

namespace Lvm6.Leaf.Dep

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Lvm.QSig Lvm.Bits Lvm.BitsTab
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.Node Lvm6.Node.Dep
open Multiproof.Plan

/-! ## Canonical row-major opening links (`.tag228` projected Merkle, zero SmallCaps reordering) -/

/-- Byte-to-word stride of one position in canonical row-major order: 1 leaf + `o.path` nodes. -/
def canonPosStride (o : Open6Q) : ℕ := (5 + o.row / 8) + 13 * o.path

/-- First lane of `(row, slot)` in canonical row-major order (`slot = 0` leaf, `1..o.path` nodes). -/
def canonEntryStart (base : ℕ) (o : Open6Q) (row slot : ℕ) : ℕ :=
  let rowBase := base + row * canonPosStride o
  if slot = 0 then rowBase else rowBase + (5 + o.row / 8) + 13 * (slot - 1)

/-- Answer lane of `(row, slot)` in canonical row-major order. -/
def canonEntryAnswer (base : ℕ) (o : Open6Q) (row slot : ℕ) : ℕ :=
  canonEntryStart base o row slot + if slot = 0 then 1 + o.row / 8 else 9

/-- Lane 3 input cell for the `BITS` projection of canonical predecessor `(row, layer)`. -/
def canonProjectionInput (P : List PE6) (lay : Layout6) (o : Open6Q) (x : ℕ) : ℕ :=
  canonEntryAnswer (lay.sb + eLane6 P o.i0) o (x % o.t) (x / o.t) + 3

/-- `BITS` specification for canonical row-major Merkle predecessor projections (`trimShift` bits). -/
def canonProjectionSpec (P : List PE6) (lay : Layout6) (o : Open6Q) : BSpec :=
  ⟨Nat.log2 (o.t * o.path) + 1, o.t * o.path,
    [.fld Multiproof.TruncatedMerkle.trimShift (64 - Multiproof.TruncatedMerkle.trimShift)
      Multiproof.TruncatedMerkle.trimShift], true,
    canonProjectionInput P lay o, fun _ x => projectionBase lay o + x,
    fun _ => (false, 0), 0, by intros; omega⟩

/-- Predecessor lane-3 cells carry the `.tag228` projected words of canonical predecessor answers. -/
def ProjectedLinksCanon (P : List PE6) (lay : Layout6) (os : List Open6Q) (M : Mem) : Prop :=
  ∀ o ∈ os, ∀ row < o.t, ∀ level < o.path,
    M.k (projectionCell lay o row level) =
      projectedWord (M.k (canonEntryAnswer (lay.sb + eLane6 P o.i0) o row level + 3))

theorem canonProjectionInput_index (P : List PE6) (lay : Layout6) (o : Open6Q) {row level : ℕ} (hr : row < o.t) :
    canonProjectionInput P lay o (level * o.t + row) =
      canonEntryAnswer (lay.sb + eLane6 P o.i0) o row level + 3 := by
  have h : 0 < o.t := by omega
  simp [canonProjectionInput, Nat.mul_comm level o.t, Nat.mul_add_div h,
    Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]

theorem projectedLinksCanon_of_bits {P : List PE6} {lay : Layout6} {os : List Open6Q} {M : Mem}
    (h : ∀ o ∈ os, ∀ x < o.t * o.path,
      M.k ((canonProjectionSpec P lay o).oc 0 x) =
        projectedWord (M.k ((canonProjectionSpec P lay o).wc x))) :
    ProjectedLinksCanon P lay os M := by
  intro o ho row hr level hl
  have bound : level * o.t + row < o.t * o.path := by
    have e := Nat.mul_le_mul_right o.t (show level + 1 ≤ o.path by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm o.path] at e
    omega
  have w := h o ho (level * o.t + row) bound
  change M.k (projectionBase lay o + (level * o.t + row)) =
    projectedWord (M.k (canonProjectionInput P lay o (level * o.t + row))) at w
  simpa [projectionCell, Nat.add_assoc, canonProjectionInput_index P lay o hr] using w

/-- Canonical row-major opening loops reusing `Multiproof.Plan`'s `capLoopStrided` and `nodeLoopStrided`. -/
def openingLoopsCanon (plan : List PE6) (lay : Layout6) (gate bits : ℕ) (o : Open6Q) : BM Unit := do
  let base := lay.sb + eLane6 plan o.i0
  let pStride := canonPosStride o
  let firstNode := base + (5 + o.row / 8)
  let cap := lay.sb + eLane6 plan o.ce + 1 + o.co / 8
  let _ ← seqAll ((Lvm.QLink.pchunks o.t).map fun chunk => do
    let on := gate + 2 ^ lay.K - Lvm.QLink.realCount o.t chunk.1 chunk.2
    let b := bits + o.h * chunk.1
    let leaf := base + pStride * chunk.1
    let first := firstNode + pStride * chunk.1
    capLoopStrided [chunk.2] leaf o.row
      (first + 13 * (o.path - 1) + 9) cap lay.sb lay.m [pStride] [pStride]
      (b + o.path) [o.h] (o.h - o.path) on [1]
    nodeLoopStrided [chunk.2] first (first + 1) (first + 5)
      (leaf + 1 + o.row / 8) (projectionCell lay o chunk.1 0)
      [pStride] [pStride] [1] b [o.h] on [1]
    let _ ← seqAll ((Lvm.Loop.Build.chunks (o.path - 1)).map fun layers => do
      let previous := first + 13 * layers.1
      let curr := previous + 13
      nodeLoopStrided [layers.2, chunk.2] curr (curr + 1) (curr + 5)
        (previous + 9) (projectionCell lay o chunk.1 (layers.1 + 1))
        [13, pStride] [13, pStride] [o.t, 1] (b + layers.1 + 1) [1, o.h] on [0, 1])
    pure ())
  pure ()

/-- Canonical row-major `Q_link` with `.tag228` Merkle projection (`lv = [2, 2]` zero-readd inline cap MUX). -/
def linkProgramCanon (P : List PE6) (os : List Open6Q) (lay : Layout6) : BM Unit := do
  let zo ← Lvm.QLink.stepArr lay.K (kc lay.fg)
  Lvm.Loop.Build.qltLoop lay.aQ lay.qt lay.sb lay.m (kc lay.fg)
  let _ ← seqAll ((List.range os.length).map fun k =>
    openingLoopsCanon P lay zo (bitBase6 os lay k) (os.getD k default))
  Lvm6.Q.seedChk P lay

/-! ## Single-walk `Q_sig` for Pure-Leaf_16 (`sigI` `K_1` only; `magicLeafK`, `b = 0`, `n = 2^17`) -/

/-- Pure-Leaf_16 magic word (`53 6C 76 6D 36 00 00 04`, little-endian). -/
def magicLeafK : FK := w64 0x040000366D766C53

/-- Header copy for Pure-Leaf_16: copies `b, vk, c', n, h`, and asserts `magic = magicLeafK`, `b = 0`, `n = 2^17`. -/
def hdrCopyLeaf (hd sb fg : ℕ) : BM Unit := do
  let _ ← seqAll ((Lvm6.Q.hdrPairs6 hd sb).map fun pr => assertEq (kc pr.1) (kc pr.2) (kc fg))
  assertEqK (kc (sb + Lvm6.Q.hdrW 0)) magicLeafK (kc fg)
  assertEqK (kc (sb + Lvm6.Q.hdrW 1)) 0 (kc fg)
  assertEqK (kc (hd + 13)) Lvm6.Q.nStarK (kc fg)

/-- Single-walk signature circuit (`K_1` only; no `K_2` / `sigLeafCopy6`). -/
def qsigLeaf (I : SigIn) (sb : ℕ) : BM SigOut := do
  hdrCopyLeaf I.hd sb I.flag
  qsigNoSl I

theorem hdrCopyLeaf_spec {c : Ctx} {M : Mem} {hd sb fg : ℕ} {p : Ptr}
    (h : Ok c M (hdrCopyLeaf hd sb fg) p) (hg : M.k fg = 1) :
    (∀ pr ∈ Lvm6.Q.hdrPairs6 hd sb, M.k pr.1 = M.k pr.2) ∧
      M.k (sb + Lvm6.Q.hdrW 0) = magicLeafK ∧ M.k (sb + Lvm6.Q.hdrW 1) = 0 ∧ M.k (hd + 13) = Lvm6.Q.nStarK := by
  unfold hdrCopyLeaf at h
  obtain ⟨q1, h1, h2⟩ := ok_bind h
  obtain ⟨q2, h2, h3⟩ := ok_bind h2
  obtain ⟨q3, h3, h4⟩ := ok_bind h3
  refine ⟨fun pr hpr => ?_, Lvm6.Q.assertEqK_spec' h2 hg,
    Lvm6.Q.assertEqK_spec' h3 hg, Lvm6.Q.assertEqK_spec' h4 hg⟩
  obtain ⟨q, hq⟩ := ok_seqAll _ _ h1 _ (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
  exact assertEqKK_spec hq.1 hq.2 hg

theorem qsigLeaf_out (I : SigIn) (sb : ℕ) (p : Ptr) :
    (qsigLeaf I sb p).1 = (qsigNoSl I (p.adv (hdrCopyLeaf I.hd sb I.flag p).2)).1 := by
  simp only [qsigLeaf, out_bind_eq]

theorem qsigLeaf_sound {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} {sb : ℕ}
    (hln : 1 ≤ I.ln ∧ I.ln ≤ 62) (h : Ok c M (qsigLeaf I sb) p) (hg : M.k I.flag = 1)
    (hks : SigKSin I M.k) (hbits : SigBits I (qsigLeaf I sb p).1 M.k)
    (hinj : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) :
    SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true ∧ ChildOkS I M.k ∧
      (∀ pr ∈ Lvm6.Q.hdrPairs6 I.hd sb, M.k pr.1 = M.k pr.2) ∧
      M.k (sb + Lvm6.Q.hdrW 0) = magicLeafK ∧ M.k (sb + Lvm6.Q.hdrW 1) = 0 ∧ M.k (I.hd + 13) = Lvm6.Q.nStarK := by
  unfold qsigLeaf at h
  obtain ⟨hc, hS, -⟩ := Lvm.QSig.ok_bind' h
  rw [qsigLeaf_out] at hbits
  obtain ⟨hsig, hchild⟩ := qsigNoSl_sound hln hS hg hks hbits hinj
  exact ⟨hsig, hchild, hdrCopyLeaf_spec hc hg⟩

/-! ## Terminal Horner evaluator for `tail = 9, fold = 6` (`finalLen = 518`) -/

def fpPre10 (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z 10 >>= fun k ↦
    pure (z, one, k)

theorem hs_fpPre10 {c : Ctx} {M : Mem} (gate : Cell) :
    Hs c M (fpPre10 gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧ ConstsOK M e.1 10 e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩

def fpAtHorner10 (z one : C2) (k : List C2 × List C2) (sc : List C2) (pc : Cell) : BM C2 := do
  let ws ← vChain z k.1 9 0 ⟨pc, z.re⟩
  let factors ← mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range 10)
  let lo ← novelFoldG z factors sc 9 0
  let novs ← mapB (novG z one factors) (List.range 6)
  let hi ← g2Dot z ((List.range 6).map fun j ↦ (sc.getD (512 + j) z, novs.getD j z))
  g2Mul (factors.getD 9 z) hi lo

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem hs_fpAtHorner10 {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (hk : ConstsOK M z 10 k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAtHorner10 z one k sc pc) fun o ↦ ev2 M o = fpV 9 6 (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]; rfl
  unfold fpAtHorner10
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ (by decide) hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun factors hfs ↦ ?_
  have hf : ∀ i < 10, ev2 M (factors.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hfs hz, getD_range_map _ _ hi]
  refine hs_bind (hs_novelFoldG hz (kv M pc) factors sc 9 0 (by decide) (fun i h ↦ hf i (by omega))) fun lo hlo ↦
    hs_bind (hs2_mapB _ (fun j ↦ algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc))) _
      fun j hj ↦ hs_novG_bounded hz hone _ factors hf j (by have := List.mem_range.mp hj; norm_num; omega))
      fun novs hn ↦ hs_bind (hs2_dot z _) fun hi hhi ↦ hs_mono (hs2_mul _ _ _) fun out ho ↦ ?_
  have hnv : ∀ j < 6, ev2 M (novs.getD j z) = algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc)) := by
    intro j hj; rw [ev2_getDz hn hz, getD_range_map _ _ hj]
  have hsc : ∀ j, ev2 M (sc.getD j z) = (sc.map (ev2 M)).getD j 0 := ev2_getDz (l := sc) rfl hz
  have parts : (((List.range 6).map fun j ↦ (sc.getD (512 + j) z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range 6).map fun j ↦
        (sc.map (ev2 M)).getD (512 + j) 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]; rw [hsc, hnv j (List.mem_range.mp hj)]
  rw [ho, hlo, hhi, hf 9 (by decide), parts, hz, zero_add, fpV, sum_range_list]
  simp only [zero_add, Nat.reducePow]; ac_rfl

def fpGenHorner10 (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPre10 gate >>= fun e ↦
    mapB (fun k ↦ fpAtHorner10 e.1 e.2.1 e.2.2 sc (ps.getD k gate)) (List.range ps.length)

/-! ## Single-ring-switch generator for Pure-Leaf_16 (`D 16` + `λ₀`) -/

/-- Ring phase cells for 1 ring switch: `ft` (0..7), `gt` (8..15), `lam` (16), batched value `val`. -/
structure RingLeafC where
  ft : List C2
  gt : List C2
  lam : C2
  val : C2

def ringLeafCells (a : ℕ) (val : C2) : RingLeafC :=
  ⟨(List.range 8).map (ansAt a), (List.range 8).map fun j ↦ ansAt a (8 + j), ansAt a 16, val⟩

/-- Place the single tree ring claim right after claim 0 (`z₀`). -/
def placeLeafC {α : Type} (rt : α) (st : List α) : List α :=
  st.take 1 ++ rt :: st.drop 1

/-- 1-ring-switch phase generator (`ringPartLeaf = [.B, .G 12, .D 16]`). -/
def ringPhaseLeafGen (_g : ℕ) (svT vs : List C2) (a : ℕ) (_gate : Cell) : BM RingLeafC :=
  let c := ringLeafCells (a + 9) default
  g2Zero c.lam >>= fun z ↦ g2Const (FE2.ofK FK.x) c.lam >>= fun x ↦ tgtG z x svT c.ft c.gt >>= fun tT ↦
    Lvm6.QC.hornerG z c.lam (placeLeafC tT vs) >>= fun v ↦ pure (ringLeafCells (a + 9) v)

/-! ## Stream lane geometry of `sched6 P17L` -/

/-- Item lane step using `P17L`'s level parameters (specifically `pos` draws `[7, 4]`, `cap` `16`). -/
def layStepL (L : List V.Lev) (it : V.Item) (a : ℕ) : ℕ :=
  match it with
  | .E k => a + 2 * k
  | .K k => a + k
  | .cap i => a + 4 * 2 ^ (L.getD i default).lv
  | .G _ => a + 10
  | .D k => a + 9 * k
  | .B => a + 9
  | .pos i _ => a + 10 + 9 * ((L.getD i default).draws - 1)
  | .open _ => a

/-- Lane walk along `sched6 P17L`, resynchronising after each opening. -/
def walkAL (L : List V.Lev) : List V.Item → List ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | it :: its, lens, a, off =>
    a :: (match it with
      | .E _ | .K _ | .cap _ => walkAL L its lens (layStepL L it a) off
      | .open i =>
        let n := V.queriesI L (.open i)
        let off' := off + Lvm.QLink.slenS (lens.take n)
        walkAL L its (lens.drop n) (off' / 8 + 5) off'
      | _ =>
        let n := V.queriesI L it
        walkAL L its (lens.drop n) (layStepL L it a) (off + Lvm.QLink.slenS (lens.take n)))

def lanesL : Array ℕ :=
  (walkAL P17L.levs (sched6L P17L) ((lens6 PL).drop 2)
    (bOff6 PL 2 / 8 + 5) (bOff6 PL 2)).toArray

def geoL : Geo := ⟨lanesL, (sched6L P17L).toArray⟩

def iTL : ℕ := P17L.commitPart.length
def iRL : ℕ := iTL + P17L.treePart.length
def iOL : ℕ := iRL + (ringPartL P17L).length
def iLevL (j : ℕ) : ℕ := iOL + ((List.range j).map fun i ↦ (P17L.levelPart i).length).sum

def aTreeL : ℕ := laneAt geoL iTL

/-- Level parameters of `P17L`: L0 (`ht = 21, fold = 6, ko = 14, kq = 6, t = 38, c = 6`),
L1 final (`ht = 19, fold = 6, κ = 9, kq = 3, t = 24, c = 6`). -/
def lpL : ℕ → LP
  | 0 => ⟨14, 6, 21, 6, 38, 6⟩
  | _ => ⟨8, 6, 19, 3, 24, 6⟩

def wdOfL : ℕ → ℕ
  | 0 => 64
  | _ => 128

/-- Position-bit blocks inside `ccbC`'s `2^13`: 896 cells at `B + 0`, 512 cells at `B + 1024`. -/
def bOfL (B j : ℕ) : ℕ := B + [0, 1024].getD j 0

theorem bOfL_blocks : ∀ j < 2, bOfL 0 j + 128 * ((lpL j).kq + 1) ≤ (if j + 1 < 2 then bOfL 0 (j + 1) else 2 ^ 13) := by
  decide

/-! ## Pure-Leaf_16 CC inputs & generator (`21` stack variables, 14 claims, 2 WHIR levels) -/

structure InpL where
  aRing : ℕ
  aLev : List ℕ
  z0 : List C2
  y0 : List C2
  svT : List C2
  treeX : List C2
  tRho : List C2
  vs : List C2

def drawsAtL (G : Geo) (i : ℕ) : List C2 :=
  let a := laneAt G i
  match itAt G i with
  | .G _ => [ld2 (a + 1)]
  | .D k => (List.range k).map fun j ↦ ld2 (a + 9 * j)
  | .B => [ld2 a]
  | .pos l _ => ld2 (a + 1) :: (List.range ((P17L.levs.getD l default).draws - 1)).map fun j ↦ ld2 (a + 10 + 9 * j)
  | _ => []

def drawsInL (G : Geo) (lo hi : ℕ) : List C2 := (List.range (hi - lo)).flatMap fun d ↦ drawsAtL G (lo + d)

def mkInpL (G : Geo) : InpL :=
  let y0 := scalarsAt G 4
  { aRing := laneAt G iRL
    aLev := (List.range 2).map fun j ↦ laneAt G (iLevL j)
    z0 := drawsInL G 2 4
    y0 := y0
    svT := scalarsAt G (iRL - 1)
    treeX := ((drawsInL G iTL iRL).reverse.take 22 |>.reverse).take 21
    tRho := ((drawsInL G iTL iRL).reverse.take 22 |>.reverse).take 17
    vs := y0 ++ (scalarsAt G (iTL + 5)).take 12 }

def inpDL : InpL := mkInpL geoL

/-- Tree claims on `M = 21` variables (trailing 0 dropped): 8 wire claims `ρ ‖ 0 ‖ bits(m, 3)` (`21` vars)
and 4 root claims `bits(0, 18) ‖ bits(4 + m, 3)` (`21` vars). -/
def treeClaimGsL (I : InpL) : List (List C2 → Cell → BM C2) :=
  ((List.range 8).map fun m ↦ eqBitsClaimG I.tRho (2 * m) 4) ++
    (List.range 4).map fun m ↦ eqBitsClaimG [] ((4 + m) * 2 ^ 18) 21

/-- Level-0 claim weight gadgets of `P17L` (`14` claims total): `z₀`, tree ring (`21` vars), 12 tree claims. -/
def claimGsL (I : InpL) (rp : RingLeafC) : List (List C2 → Cell → BM C2) :=
  [eqClaimG I.z0, ringClaimG 21 I.treeX rp.ft rp.gt] ++ treeClaimGsL I

/-- Canonical row-major opening row (`oldOpenRow`): stride `openStride lev` instead of SmallCaps layer-major. -/
def canonOpenRow (lev : Level) (wd b k : ℕ) : List (Option ℕ) :=
  List.replicate (wd - lev.leafB / 8) none ++
    (List.range (lev.leafB / 8)).map fun j ↦ some (b + k * openStride lev + j)

def canonOpenRows (lev : Level) (wd b t : ℕ) : List (List (Option ℕ)) :=
  (List.range t).map (canonOpenRow lev wd b)

/-- `levelGenW` reading canonical row-major `canonOpenRows`. -/
def levelGenWCanon {kq : ℕ} (nh ko t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (valsGW : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell →
      BM (List C2 × List (List C2)))
    (g ℓ : ℕ) (lev : Level) (wdI lvN a : ℕ) (gate : Cell) :
    BM (List RndC × TailOutC × List (List C2)) :=
  roundsGen g ℓ a gate >>= fun rc ↦
  posG (fun j ↦ ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 * 1) j) gate >>= fun ps ↦
  valsGW rc ((List.range nh).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)) ps
    (canonOpenRows lev wdI (tailOpenAt nh ko kq lvN (a + 27 * ℓ) - 4) t) gate >>= fun r ↦
  pure (rc, ⟨(List.range nh).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j),
    List.ofFn (fun j : Fin (ko + 1) ↦ ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9) j),
    ld2 (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko), ps,
    ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 * 1) (kq + 1), r.1⟩, r.2)

/-- `finGen` reading canonical row-major `canonOpenRows`. -/
def finGenCanon {kq : ℕ} (nf t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (fvG : List RndC → List Cell → List (List (Option ℕ)) → Cell → BM (List C2))
    (fpG : List C2 → List Cell → Cell → BM (List C2)) (wG : List RndC → List C2 → Cell → BM C2)
    (_g _gT κ ℓ : ℕ) (lev : Level) (wdI a : ℕ) (σc : C2) (gate : Cell) : BM FinOutC :=
  let rc := roundsCells ℓ a
  let sc := (List.range nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)
  let ao := finOpenAt nf kq ℓ a
  posG (fun j ↦ ansAt (a + 27 * ℓ + 2 * nf + 9) j) gate >>= fun ps ↦
  fvG rc ps (canonOpenRows lev wdI (ao - 4) t) gate >>= fun fs ↦
  fpG sc ps gate >>= fun es ↦
  chkEqsG fs es gate >>= fun _ ↦
  foldsCG σc rc >>= fun σf ↦
  sc2 κ (ao + t * openStride lev) σf >>= fun sr ↦
  g2Zero σc >>= fun z ↦
  mleG z κ sc sr.1 >>= fun mv ↦
  wG rc sr.1 gate >>= fun wv ↦
  g2Mul wv mv sr.2 >>= fun e ↦
  g2Assert e gate >>= fun _ ↦
  pure ⟨rc, sc, ps, sr.1⟩

/-- 64-lane level-0 / `E2`-lane level-`≥1` lane reader (`63 - s` on level 0, `Whir.domE` domain). -/
noncomputable def laneVal64 (z : Bool) (row : List K) (s : ℕ) : E2 :=
  if z then algebraMap K E2 (row.getD (63 - s) 0) else ⟨row.getD (2 * s) 0, row.getD (2 * s + 1) 0⟩

/-- Word of commitment `i` with `63 - s` level-0 lane order (`Whir.domE` domain). -/
noncomputable def wordE64 (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    Whir.Wd E2 (2 ^ h) m :=
  fun u p ↦ match cs[i]? with
    | some c => laneVal64 z (c.2.2 ((p : ℕ) % 2 ^ c.1)) (LeanVM.Protocol.Whir.bitsToNat u)
    | none => 0

theorem wordE64_append (z : Bool) (i m h : ℕ) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word) (hl : cs.length = i + 1) :
    wordE64 z i m h (cs ++ [c]) = wordE64 z i m h cs := by
  funext u p
  simp only [wordE64, List.getElem?_append_left (by omega : i < cs.length)]

/-- Mid-level opened row values using `laneVal64` (`63 - s`) and `Whir.domE` (`K.ofBits`). -/
noncomputable def valsE64 (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) : E2 :=
  Whir.foldRowE (Whir.domE h hh (ps k)) ℓ rs (fun v : Fin (0 + ℓ) → Bool ↦
      laneVal64 z (Whir.rowAt rows k) (LeanVM.Protocol.Whir.bitsToNat v)) Whir.lane0 -
    (Whir.highF κ ℓ hi).eval (Whir.domE h hh (ps k))

theorem hread_valsE64 (z : Bool) (i h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2))
    (h₀ : List Ev) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K))
    (hans : answer h₀ i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows) (hi : List E2) :
    valsE64 z h ℓ κ hh rs hi ps rows = fun k ↦
      Whir.foldsQ (Whir.domE h hh) ℓ rs
        (wordE64 z i (0 + ℓ) h (commits h₀)) Whir.lane0 (ps k) -
        (Whir.highF κ ℓ hi).eval (Whir.domE h hh (ps k)) := by
  funext k
  obtain ⟨c, hc, hrow⟩ := Whir.rowAt_of_answer hans k
  rw [valsE64, Whir.foldsQ_eq_foldRowE, hrow]
  congr 2
  funext v
  simp only [wordE64, hc]

/-- 64-lane level-0 / `E2`-lane level-`≥1` cell reader matching `laneVal64` (`63 - s`). -/
def laneC64 (zz : Bool) (zk : Cell) (r : List (Option ℕ)) (s : ℕ) : C2 :=
  if zz then ⟨entC zk (r.getD (63 - s) none), zk⟩
  else ⟨entC zk (r.getD (2 * s) none), entC zk (r.getD (2 * s + 1) none)⟩

def lanesC64 (zz : Bool) (zk : Cell) (ℓ : ℕ) (r : List (Option ℕ)) : List C2 :=
  (List.range (2 ^ ℓ)).map (laneC64 zz zk r)

theorem ev2_laneC64 {M : Mem} {zk : Cell} (hzk : kv M zk = 0) (zz : Bool) (r : List (Option ℕ)) (s : ℕ) :
    ev2 M (laneC64 zz zk r s) = laneVal64 zz (r.map (lw M)) s := by
  cases zz
  · simp only [laneC64, laneVal64, Bool.false_eq_true, ite_false, ev2_mk, kv_entC hzk, getD_rowsOf]
  · simp only [laneC64, laneVal64, ite_true, ev2_mk, kv_entC hzk, getD_rowsOf, hzk, algebraMap_E2]

noncomputable def valOf64 (rs : List (Whir.Rnd E2)) (zz : Bool) (ℓ κ : ℕ) (hi : List E2) (a : K) (row : List K) : E2 :=
  foldN (algebraMap K E2 a) ℓ rs (laneVal64 zz row) 0 +
    algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt κ a) *
      ((List.range ℓ).map fun s ↦ hi.getD s 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s a)).sum

theorem valsE64_eq (zz : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) :
    valsE64 zz h ℓ κ hh rs hi ps rows k =
      valOf64 rs zz ℓ κ hi (K.ofBits (ps k)) (rows.getD k []) := by
  rw [valsE64, valOf64, CharTwo.sub_eq_add,
    show Whir.domE h hh (ps k) = algebraMap K E2 (K.ofBits (ps k)) from rfl,
    foldRowE_nat _ ℓ rs (laneVal64 zz _), bitsToNat_lane0, eval_highF]
  rfl

def valAtW64 (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : BM (C2 × List C2) :=
  vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapB (novG z one nws) (List.range ℓ) >>= fun novs ↦
  g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldG z ⟨pc, z.re⟩ ℓ rc (lanesC64 zz z.re ℓ r) >>= fun fv ↦
  g2Add fv hv >>= fun o ↦ pure (o, nws)

theorem hs_valAtW64 {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (hk : ConstsOK M z (max (κ + 1) ℓ) k)
    {rc : List RndC} {rs : List (Whir.Rnd E2)} (hrep : RndsRep M rc rs) (hi : List C2) (pc : Cell)
    (r : List (Option ℕ)) :
    Hs c M (valAtW64 z one k zz ℓ κ rc hi pc r) fun o ↦
      (ev2 M o.1, o.2.map (ev2 M)) = (valOf64 rs zz ℓ κ (hi.map (ev2 M)) (kv M pc) (r.map (lw M)),
        (List.range (max (κ + 1) ℓ)).map fun i ↦ algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) ℓ - 1) ≤ max (κ + 1) ℓ := by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < max (κ + 1) ℓ, ev2 M (nws.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hnws hz, getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs) (le_max_right _ _)))
    fun novs hnovs ↦ hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_bind (hs_foldG hz _ ℓ rc rs hrep _ (laneVal64 zz (r.map (lw M))) fun s hs ↦ ?_)
    fun fv hfv ↦ hs_bind (hs2_add fv hv) fun o ho ↦ hs_pure ?_
  · rw [lanesC64, getD_range_map _ _ hs, ev2_laneC64 hzk]
  · have hL : ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)).map
        (fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range ℓ).map fun s ↦
          (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc)) := by
      rw [List.map_map]
      refine List.map_congr_left fun s hs ↦ ?_
      simp only [Function.comp_apply]
      rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, getD_range_map _ _ (List.mem_range.mp hs)]
    refine Prod.ext ?_ hnws
    show ev2 M o = _
    rw [ho, hfv, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL]
    rfl

def valsGenW64 (zz : Bool) (_h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2 × List (List C2)) :=
  valsPre κ ℓ gate >>= fun e ↦
    mapB (fun k ↦ valAtW64 e.1 e.2.1 e.2.2 zz ℓ κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)

theorem valsGenW64_ok (zz : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) (t : ℕ) (c : Ctx) (M : Mem)
    (rc : List RndC) (rs : List (Whir.Rnd E2)) (hrep : RndsRep M rc rs) :
    ValsWAt (t := t) c M (valsE64 zz h ℓ κ hh rs) (max (κ + 1) ℓ)
      (valsGenW64 zz h ℓ κ rc) := by
  intro hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre κ ℓ gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_bind (hs_mapB2 _ (fun k ↦ (valOf64 rs zz ℓ κ (hi.map (ev2 M)) (kv M (ps.getD k gate))
      ((rows.getD k []).map (lw M)), (List.range (max (κ + 1) ℓ)).map fun i ↦
        algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M (ps.getD k gate)))))
    (fun o ↦ (ev2 M o.1, o.2.map (ev2 M)))
    (fun k ↦ hs_valAtW64 hz hone e.2.2 zz ℓ κ hk hrep hi _ _) _) fun prs hprs ↦ hs_pure ⟨?_, ?_⟩
  · intro p hp
    have hcs : (prs.map Prod.fst).map (ev2 M) = (List.range ps.length).map fun k ↦
        valOf64 rs zz ℓ κ (hi.map (ev2 M)) (kv M (ps.getD k gate)) ((rows.getD k []).map (lw M)) := by
      have := congrArg (List.map Prod.fst) hprs
      rw [List.map_map, List.map_map] at this
      rw [List.map_map]
      exact this
    have hlen : ps.length = t := by simpa [QC.posOf] using congrArg List.length hp
    rw [hcs]
    apply List.ext_getElem
    · simp [hlen]
    intro k h1 _
    have hk' : k < t := by simpa [hlen] using h1
    have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
      have e := congrArg (fun l ↦ l[k]?) hp
      simp only [QC.posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
        List.getElem?_ofFn, Option.map_some] at e
      simp only [hk', ↓reduceDIte] at e
      exact Option.some.inj e
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [valsE64_eq, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
    congr 1
    show _ = (rows.map (·.map (lw M))).getD k []
    rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]
  · show (prs.map Prod.snd).map (·.map (ev2 M)) = _
    have := congrArg (List.map Prod.snd) hprs
    simp only [List.map_map] at this
    rw [List.map_map, ← map_range_getD _ ps gate]
    exact this

def levCallL (I : InpL) (B j : ℕ) (gate : Cell) : BM (List RndC × TailOutC × List (List C2)) :=
  let q := lpL j
  levelGenWCanon q.ℓ q.ko q.t (posGen (bOfL B j) q.h q.c q.kq q.t) (valsGenW64 (j == 0) q.h q.ℓ (q.ko + 1))
    (P17L.lvl j).gFold q.ℓ (P17L.lvl j) (wdOfL j) (P17L.lvl (j + 1)).lv (I.aLev.getD j 0) gate

/-- 2-level WHIR check for `P17L`: 1 ring switch, level 0 (`ht = 21`), final level 1 (`ht = 19, tail = 9`). -/
def ccGIL (I : InpL) (B : ℕ) (gate : Cell) : BM Unit := do
  let rp ← ringPhaseLeafGen P17L.gRing I.svT I.vs I.aRing gate
  let (r0, c0, p0) ← levCallL I B 0 gate
  let s1 ← claimGlueG rp.val r0 c0
  let w0 := wBatchG (claimGsL I rp) rp.lam
  let w1 := glueGW w0 r0 c0 p0
  let lev := P17L.lvl 1
  let _ ← finGenCanon P17L.finalLen lev.nOpen (posGen (bOfL B 1) lev.ht 6 3 lev.nOpen)
    (fvGen lev.ht lev.fold P17L.tail) fpGenHorner10 w1
    lev.gFold 2 P17L.tail lev.fold lev 128 (I.aLev.getD 1 0) s1 gate
  pure ()

/-- Compute `z`, `one`, and tree claim values `D⁰_m + eq(ρ, 0)·δ_m` from `treeG6`'s output. -/
def ccPreL (t : TreeOutC) : BM (C2 × C2 × List C2) :=
  g2Zero t.u >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqAtG z one t.ρ 0 >>= fun e ↦
    mapB (fun m ↦ g2Mul e ⟨t.δ.getD m z.re, z.re⟩ (t.dd.getD m z)) (List.range 4) >>= fun tv ↦
      pure (z, one, tv)

def inpRealL (t : TreeOutC) (z : C2) (tv : List C2) : InpL :=
  let kC : Cell → C2 := fun k ↦ ⟨k, z.re⟩
  { inpDL with
    svT := t.s
    treeX := t.pt.take 21
    tRho := t.ρ
    vs := inpDL.y0 ++ tv ++ ((List.range 4).map fun m ↦ t.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ kC (hdrLaneC (3 + m))) }

def ccGoLeaf (t : TreeOutC) (B : ℕ) (gate : Cell) : BM Unit :=
  ccPreL t >>= fun pr ↦ ccGIL (inpRealL t pr.1 pr.2.2) B gate

/-! ## Deployed `Q_leaf` cells, `KS` parameters, `BITS`/`aux`/`cst`, and `famLeaf16` -/

/-- `Q_link` layout for `P17L`: `m = 16` (`2^16` stream window), `K = 6`, `aQ = 10` (`qlt = 786 ≤ 1024`). -/
def lay6L : Layout6 := ⟨sbC, pbC + 1, qtC, bbC, 16, 6, 10, pbC + 7⟩

/-- `Q_leaf` `KS` targets in `P17`-shaped view coordinates (`B_leaf = 2066`, `md` at row `2065`, `ys` at `2560 < 3072`). -/
def ksTL : Lvm6.KSP.KSTgt :=
  ⟨2 ^ 21 + 224 * 2 ^ 12, 2 ^ 21 + 200 * 2 ^ 12, 2 ^ 12, 2 ^ 10, 2560, 3072, 2065⟩

/-- `Q_leaf` `KS` alias cells: `xs` `17 × 449` (`2^9` a lane), `ys` `4 × 449` (`2^9` a lane), `ysl` `0`, `md` `4`. -/
def ksCDL : Lvm6.KSP.KSCells := ⟨xsC, ysC, ysC + 4 * 2 ^ 9, mdC, 17, 449, 9, 4, 449, 9, 0, 9⟩

def ksPL : Lvm6.KSP.KSParams := ksTL.params ksCDL

theorem ksPL_ok : ksPL.Ok := by decide

def ksWOfL (lay : Lay) : ℕ → ℕ := Lvm6.KSP.ksWOf ksPL lay
def ksTgtL (lay : Lay) (r : YReg) : ℕ := Lvm6.KSP.ksTgt ksPL lay r

/-- Region targets for `Q_leaf`: `σ` at `35 * 2^10` inside `STREAM_B`, `com` at `3 * 2^20 + r.base`, `ks` via `ksTgtL`. -/
def regTgtL (lay : Lay) (r : YReg) : ℕ :=
  match r.src with
  | .com => 3 * 2 ^ 20 + r.base
  | .sigma => 35 * 2 ^ 10
  | .ks => ksTgtL lay r
  | _ => 0

/-- **The deployed Pure-Leaf_16 circuit**: `treeG6 18`, canonical `linkProgramCanon`, single-walk `qsigLeaf`, `ccGoLeaf`. -/
def famLeaf16 : BM Unit :=
  treeG6 18 aTreeL gateC >>= fun t ↦
    linkProgramCanon PL opensP17L lay6L >>= fun _ ↦
      (qsigLeaf sigI sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
        ccGoLeaf t ccbC gateC

/-- **The deployed Pure-Leaf_16 program** (`Q_leaf`). -/
def progLeaf16 : Program := Lvm.VF.toProgramF nK 0 famLeaf16

/-! ## PoW, `BITS` classes, `aux`, and constants of `Q_leaf` -/

def powAnsL : List (ℕ × ℕ) := powAnsOf PL

def nDrawsL (k : ℕ) : ℕ := ((opensP17L.getD k default).t + (opensP17L.getD k default).per - 1) /
  (opensP17L.getD k default).per

def usedBitsL (k : ℕ) : ℕ := (opensP17L.getD k default).per * (opensP17L.getD k default).h

def posOutL (k q n : ℕ) : ℕ :=
  let o := opensP17L.getD k default
  if n < usedBitsL k ∧ q * o.per + n / o.h < o.t then
    bitBase6 opensP17L lay6L k + o.h * (q * o.per + n / o.h) + n % o.h
  else if n < usedBitsL k then
    lay6L.bb + 4096 + 256 * k + (q * o.per + n / o.h - o.t) * o.h + n % o.h
  else
    lay6L.bb + 5120 + 256 * k + q * (128 - usedBitsL k) + (n - usedBitsL k)

def posSpecL (k l : ℕ) : BSpec :=
  ⟨Nat.log2 (nDrawsL k) + 1, nDrawsL k, (List.range 64).map BOut.bit, true,
    fun q ↦ sbC + ansLane6 PL ((opensP17L.getD k default).pd0 + q) + l,
    fun z q ↦ posOutL k q (64 * l + z), noPl, 0, by intros; omega⟩

def posSpecsL : List BSpec := (List.range opensP17L.length).flatMap fun k ↦ [posSpecL k 0, posSpecL k 1]

def projectionSpecsL : List BSpec := opensP17L.map (canonProjectionSpec PL lay6L)

/-- Pointer at which `qsigLeaf` starts inside `famLeaf16`. -/
def pSL : Ptr :=
  let p0 : Ptr := ⟨nK, 0⟩
  let p1 := p0.adv (treeG6 18 aTreeL gateC p0).2
  p1.adv (linkProgramCanon PL opensP17L lay6L p1).2

/-- Outputs of `qsigLeaf` inside `famLeaf16`. -/
def soRL : SigOut := (qsigLeaf sigI sbC pSL).1

/-- All `BITS` classes of `Q_leaf`: `sigI` (`6` classes), `posSpecsL` (`4` classes), `projectionSpecsL` (`2` classes). -/
def bitsSpecsSL (so : SigOut) : List BSpec :=
  (SigBits.sigSpecs sigI so (fun _ ↦ noPl) ++ posSpecsL) ++ projectionSpecsL

def bitsRowsSL (so : SigOut) : List (BSpec × ℕ) :=
  (bitsSpecsSL so).flatMap fun S ↦ (List.range S.n).map fun x ↦ (S, x)

def auxOfLeaf (so : SigOut) (base : ℕ → ℕ) : List ABlk :=
  ((List.range powAnsL.length).map fun k ↦ powBlk (powAnsL.getD k (0, 0)).2 (base k) (powAnsL.getD k (0, 0)).1) ++
    ((bitsRowsSL so).zipIdx).flatMap fun (r, i) ↦
      [boolBlk6 r.1 (base (powAnsL.length + 2 * i)) r.2, outBlk6 r.1 (base (powAnsL.length + 2 * i)) r.2]

def cstOfLeaf : List (ℕ × List FK) := [(zC, [0]), (qtC, Lvm6.Q.qltData6F PL lay6L)]

theorem cstOfLeaf_eq : cstOfLeaf = [(zC, [0]), (qtC, Lvm6.Q.qltData6 PL lay6L)] := by
  rw [cstOfLeaf, Lvm6.Q.qltData6F_eq]

end Lvm6.Leaf.Dep
