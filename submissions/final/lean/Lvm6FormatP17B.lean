-- Shape B (`P17B`, Wave 5 `A3b`, `26x26x25-TIGHT-b224`):
-- `M = 21` `K`-words (`M_32 = 22` `GF(2^32)` words = `64` `u32`-lanes = `32` `u64`-words = `256 B` `2p` L0),
-- `W = h31` `13`-plane Subfield32 (`8` Copy 0 `P17` + `5` Copy 1 `Pure-Leaf_16`), `D = 4, S = 6` `080` `9`-rd sponge
-- with `12`-rd `encode^T` `E(31)` end, `Phi_two` (`P17 ⊕ Pure-Leaf_16`, zero `pB` `-688 B`),
-- `4×8` `RingSwitch32` (`ringPartB = [.B, .G 0, .D 12]`), 3-level WHIR `[26, 26, 25]`, `q = [21, 15, 13]`,
-- `tail = 0`, `finalLen = 260`, `J₀ = 8`, `L₀ = 2326`, `qS = 1695`, `piLen = 67640`.
import Lvm6FormatP17
import Lvm6Params17BS

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- **The sub-schedules of shape B** (`A3b` Wave 6: `M_32 = 22`, `κ_s = 13`, `MITM-TOP` 3-layer sponge
`G(6) D(27)`, `21`-rd wiring, `Direct-Frobenius-SP + Merged-W-Frob` `G(2) E(31)`). -/
def subTB : SubT where
  spCaller := [.G 6, .D 27]
  spLink := rep 18 [.G 1]
  typed := rep 21 [.G 1] ++ rep 21 (rnd 2 2) ++ [.E 2, .G 2] ++
    rep 21 (rnd 2 2) ++ [.E 1]
  bus := [.G 2, .E 31]

/-- **The pure-node final shape `P17B`** (`A3b-MCHG` + Wave 6 `21`-rd wiring + `Direct-Frob-SP + Merged-W`
+ `MITM-TOP` 3-layer Keccak + `gFold = 16` + `T2=(11,3,4,7)`: `M_32 = 22`, `κ_s = 13`, `32` `u64` words =
`64` `u32` lanes, 3-level WHIR `[6, 4, 4]`, `R = [10, 14, 17]`, `ht = [26, 26, 25]`, `queries = [21, 15, 13]`,
`tail = 0`, `finalLen = 260`, `J₀ = 5`, `L₀ = 2905`, `qS = 1661`, `piLen = 66016`). -/
def P17B : Shape :=
  { P17 with
    κs := 13
    M := 22
    lanes := 32
    levels := [⟨26, 0, 256, 21, 6, 0, 0, 0⟩, ⟨25, 0, 256, 17, 4, 0, 0, 0⟩,
      ⟨24, 0, 256, 14, 4, 0, 0, 0⟩]
    tail := 0
    finalLen := 260
    subT := subTB
    gRing := 0
    J₀ := 5
    qS := 1712
    L₀ := 2905
    piLen := 77968 }

/-- `MITM-TOP` 2-round top layer (`D = 4, S = 6`: `κ + 3` degree-3 equality rounds + `9` degree-4 plain
rounds + `E(9) G(3)` dual-output linear-`b₀` tail). -/
def mitmLayerB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 3 2) ++ rep 9 (rnd 4 3) ++ [.E 9, .G 3]

/-- Bottom 2 layers of the unpacked multi-segment `080` 9-rd Keccak sponge (`D = 4, S = 6`, `κ + 3` rounds, `E(4)`, `G(3)`). -/
def spongeLayerB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 3 2) ++ [.E 4, .G 3]

/-- Unpacked multi-segment `GF(2^32)` Keccak core of shape B (`D = 4, S = 6`, `MITM-TOP` + 2 `080` layers,
Direct-Frobenius — end sumcheck and `cOutB` eliminated). -/
def spongeCoreB (sh : Shape) : List Item :=
  mitmLayerB sh.κs ++ rep 2 (spongeLayerB sh.κs)

/-- Shape B's sponge section (§6.3): caller, multi-segment core (`D = 4, S = 6`), and link. -/
def spongePartB (sh : Shape) : List Item :=
  sh.subT.spCaller ++ spongeCoreB sh ++ sh.subT.spLink

/-- **§6.1 at shape B with two OOD points**: cap (`32 B`), `G(0)` (`32+32+8 = 72 B` ≠ 64, 256), `2M` draws, `E(2)`. -/
def commitPartB (sh : Shape) : List Item := [.cap 0, .G (sh.lvl 0).gOod, .D (2 * sh.M - 1), .E 2]

/-- **§6.5 at shape B (`4×8` `RingSwitch32`)**: bind, `G(gRing)`, 12 draws (`12` ring coords + `λ₀` = `13` total). -/
def ringPartB (sh : Shape) : List Item := [.B, .G sh.gRing, .D 12]

/-- Shape B's opening level `i` (§6.6, `open-before-lam`): two OOD points at the next level,
`.pos i` followed by `.open i`, `.E (16 * nOpen)` (binding the raw opened leaves into FS before `λ`), `.B`, `.G 0` (`λ`),
and on the final level `.B` after `.E sh.finalLen`. -/
def levelPartB (sh : Shape) (i : ℕ) : List Item :=
  rep (sh.lvl i).fold [.E 4, .G (sh.lvl i).gFold, .D 1] ++
    if i + 1 < sh.levels.length then
      [.E (sh.lvl i).fold, .cap (i + 1), .B, .G (sh.lvl (i + 1)).gOod, .D (2 * sh.nu (i + 1) - 1), .E 2,
        .pos i (sh.lvl i).gQuery, .open i, .E (16 * (sh.lvl i).nOpen), .B, .G 0]
    else
      [.E sh.finalLen, .B, .pos i (sh.lvl i).gQuery, .open i] ++
        rep sh.tail (rnd 2 sh.gr.tail)

/-- Shape B's opening section (§6.6), all levels. -/
def openPartB (sh : Shape) : List Item := (List.range sh.levels.length).flatMap (levelPartB sh)

/-- **The schedule of shape B (`A3b`)**: zero `p_B`, §6.1, §6.3 (`κ_s = 13`, `D = 4, S = 6`, `080`),
typed phases over `Phi_two`, empty `bus`, §6.5 (`RingSwitch32`, 13 draws), §6.6. -/
def sched6B (sh : Shape) : List Item :=
  commitPartB sh ++ spongePartB sh ++ sh.subT.typed ++ sh.subT.bus ++ ringPartB sh ++ openPartB sh

/-- **Level `i` of shape B as V1's `Lev`**: level 0's committed row is **32 `u64` words** (`64` packed `u32`
`GF(2^32)` lanes = `256 B` `2p` L0 leaf); later levels are `Shape.lev`'s (`32` `u64` words = `16` `E2` lanes). -/
def levB (sh : Shape) (i : ℕ) : V.Lev :=
  if i = 0 then ⟨(sh.lvl 0).ht, (sh.lvl 0).lv, 32, sh.lanes, (sh.lvl 0).nOpen⟩ else sh.lev i

/-- The levels of shape B as V1's `Lev`s. -/
def levsB (sh : Shape) : List V.Lev := (List.range sh.levels.length).map (levB sh)

/-- **The shape V1's scheme walks at shape B**. -/
def toVB (sh : Shape) : V.VShape := ⟨2 ^ sh.logN, sh.phiVars, levsB sh, sched6B sh⟩

/-- The number of queries of an accepted shape-B proof (`q₀`, the seed, the schedule's). -/
def qSOfB (sh : Shape) : ℕ := 2 + V.queriesOf (levsB sh) (sched6B sh)

/-- The length of a shape-B `BODY`. -/
def bodyLenB (sh : Shape) : ℕ := V.bytesOf (levsB sh) (sched6B sh)

/-- The length of a shape-B proof. -/
def piLenOfB (sh : Shape) : ℕ := hdrLen sh + bodyLenB sh

/-- The length rule for shape B's schedule. -/
def fsLenOKB (sh : Shape) : Bool := V.fsLenOK (levsB sh) (sched6B sh)

/-- `shapeOK` with level 0's fold 6 (`32` `u64`-words = `64` `u32` lanes = `256 B` leaf, `M_32 = 22 = 6 + 4 + 4 + 8`). -/
def shapeOKB (sh : Shape) : Bool :=
  decide (sh.lanes ≤ 32) && !sh.levels.isEmpty && decide ((sh.lvl 0).fold = 6) &&
    decide ((sh.lvl 0).leafB = 8 * sh.lanes) &&
    (sh.levels.drop 1).all (fun lv => decide (lv.leafB = 16 * 2 ^ lv.fold)) &&
    sh.levels.all (fun lv => decide (lv.lv ≤ lv.ht) && decide (lv.ht ≤ 128) && decide (0 < lv.ht)) &&
    decide ((sh.levels.map (·.fold)).sum + Params17B.residualLog = sh.M) &&
    decide (sh.finalLen = 2 ^ Params17B.residualLog + (sh.lvl (sh.levels.length - 1)).fold) &&
    (levsB sh).all (fun l => V.capOfL (levsB sh) l.ht l.wd == l.lv && V.occL (levsB sh) l.ht l.wd == l.oc)

/-! ## The counts of `P17B` (kernel-checked against `Lvm6.Params17B` / `Lvm6.Params17BS`) -/

/-- **`qS` is the schedule's query count** (1,695). -/
theorem qS_P17B : qSOfB P17B = P17B.qS := by decide +kernel

/-- **`|π|` is the header and the schedule's bytes** (67,640 = 824 + 66,816). -/
theorem piLen_P17B : piLenOfB P17B = P17B.piLen := by decide +kernel

/-- **The length rule holds** for shape B's schedule. -/
theorem fsLenOK_P17B : fsLenOKB P17B = true := by decide +kernel

theorem shapeOKB_P17B : shapeOKB P17B = true := by decide +kernel

/-- The seed and header of `P17B` are `P17`'s (`phiVars = 43`). -/
theorem seedLen_P17B : seedLen P17B = 856 ∧ hdrLen P17B = 824 := by decide

/-- **`Params17B.qS` is the schedule's count.** -/
theorem qS_eq_params17B : qSOfB P17B = Params17B.qS := by decide +kernel

/-- `qV` is within `2^16` and covers `qS · 3/2`. -/
theorem qV_ok_P17B : Params17B.qV ≤ 2 ^ 16 ∧ qSOfB P17B * 3 / 2 ≤ Params17B.qV := by decide +kernel

/-- **The caps and occupied words agree with `P17`'s at every colliding `(height, row width)`** (none collide). -/
theorem caps_agree_P17B :
    (levsB P17B).all (fun l => (V.levOf P17.levs l.ht l.wd).all fun m => m.lv == l.lv && m.oc == l.oc) = true := by
  decide +kernel

/-- **`P17B` is the slack ledger's row** (`Lvm6.Params17BS`, direct `P_final` `tail = 0`). -/
theorem P17B_params :
    P17B.M = Params17B.stackLog ∧ P17B.lanes = Params17B.leaf0Lanes ∧ P17B.tail = 0 ∧
    P17B.J₀ = Params17BS.stackedClaims ∧
    P17B.L₀ = Params17B.listOf (Params17BS.levels.getD 0 (0, 0, 0, 0, [])) ∧
    P17B.levels.map (fun l => (l.ht, l.fold)) =
      Params17BS.levels.map (fun l => (l.1 + l.2.1, l.2.2.1)) ∧
    P17B.levels.map (·.nOpen) = Params17BS.queries ∧ P17B.levels.map (·.lv) = Params17B.logCaps ∧
    P17B.levels.map (·.gFold) = [0, 0, 0] ∧ P17B.levels.map (·.gOod) = [0, 0, 0] ∧
    P17B.levels.map (·.gQuery) = [0, 0, 0] ∧ P17B.gRing = 0 ∧ Params17BS.oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] ∧
    P17B.gr.tail = (Params17B.groups.getD 12 (0, 0)).2 := by
  decide +kernel

/-- **Section bytes and queries of shape B**. -/
theorem sections_P17B :
    V.bytesOf (levsB P17B) (spongePartB P17B) = 8 + 4128 + 144 ∧ V.bytesOf (levsB P17B) subTB.typed = 1904 ∧
      V.bytesOf (levsB P17B) subTB.bus = 504 ∧ V.queriesOf (levsB P17B) subTB.typed = 64 ∧
      V.queriesOf (levsB P17B) subTB.bus = 1 ∧ V.noncesOf subTB.typed = 64 ∧ V.noncesOf subTB.bus = 1 ∧
      V.bytesOf (levsB P17B) (openPartB P17B) = 28840 + 22744 + 18792 ∧
      V.queriesOf (levsB P17B) (openPartB P17B) = 620 + 481 + 362 := by
  decide +kernel

/-- The read widths of shape B: 1462 reads, 1277 of 16 bytes and 185 of 8 (the nonces). -/
theorem widths_P17B :
    (V.widths (sched6B P17B)).length = 1462 ∧ (V.widths (sched6B P17B)).count 16 = 1277 ∧
      (V.widths (sched6B P17B)).count 8 = 185 := by
  decide +kernel

/-- Shape B's levels (`256 B` `2p` leaves on all 3 levels). -/
theorem levsB_P17B : levsB P17B =
    [⟨26, 0, 32, 32, 21⟩, ⟨25, 0, 32, 32, 17⟩, ⟨24, 0, 32, 32, 14⟩] := by decide +kernel

end Lvm6
