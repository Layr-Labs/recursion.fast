-- New for lvm6 (WP NODE3, item 7). The deployed node circuit's definition in Lean: the cell bases, `Q_link`'s
-- and `Q_sig`'s layouts, CC's generator at `P18` (`ccG`, with LAY5's aligned position-bit blocks `bOf`) and the
-- five families in program order (`famQ6`). Until now these lived only in LAY's exporter (`exportN.tpl`).
import Lvm6NodeQ
import Lvm6QRideTop
import Lvm6QRideHTop
import Lvm6QDSig
import Lvm6QSig
import Lvm6QCFinM
import Lvm6KSParams
import Lvm6QCRing6
import Lvm6NodeLanes
import LvmVFastQ
import Lvm6QltF
import Lvm6QLinkP17
import TerminalHorner10
import MultiproofCircuitLink
import SmallCapsLayerStatic
import Lvm6PQ2Params17
import Lvm6QCFrob6
import Lvm6QCL1PQ2
import Lvm6QCPQ2
import Lvm6QRideEVDef

/-!
# The deployed node circuit (`famQ6`, WP NODE3)

The text is the exporter's (`/home/devops/scratch-lvm6/LAY5/probe/exportN.tpl`, LAY5, the blob `q6-lay5.blob`),
with the tracing (`CT`, instance marks, classes) left out: the exporter should import this module instead of
carrying its own copy, so the program it exports is `toProgramF nK 0 (famQ6 lay)`.

* **`bOf B j = B + [0, 4096, 5120, 6144, 6656][j]`** (LAY5, W3 lever 1): level `j`'s position-bit block inside
  `ccbC`'s `2^13` cells. It was an exporter-side constant only; here it is the argument `posGen (bOf B j)` of the
  circuit's definition (`levCall`, `ccGI`), so the circuit and the blob fix the same values. `bOf_blocks`: the
  five blocks (`128·(kq+1)` cells each) are disjoint and inside the region.
* **CC's inputs** (NODE3 phase 2): `famQ6` runs CC on `node6E`'s output cells (`ccGo`, `inpReal`, `ccPre`;
  ORD's order); the stream lanes (`z₀`, `y₀`, ring and level lanes) are derived from `sched6 P17` (`lanesD`).
  `ccG` (representative `mkInp`) is kept for comparison only.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

section Consts

open Lvm.Typed

def sbC : ℕ := 0
def pbC : ℕ := 2 ^ 19
def sgC : ℕ := 2 ^ 19 + 2 ^ 11
def ksC : ℕ := 2 ^ 20
def xsC : ℕ := ksC
def ysC : ℕ := ksC + 2 ^ 15
def mdC : ℕ := ksC + 2 ^ 15 + 2 ^ 13
def zC : ℕ := 2 ^ 20 + 2 ^ 18
def X0 : ℕ := 2 ^ 20 + 2 ^ 18 + 2 ^ 16
def qtC : ℕ := X0
def bbC : ℕ := X0 + 2 ^ 13
def obC : ℕ := X0 + 2 * 2 ^ 13
def olC : ℕ := X0 + 3 * 2 ^ 13
def dstC : ℕ := X0 + 4 * 2 ^ 13
def hdC : ℕ := X0 + 4 * 2 ^ 13 + 2 ^ 11
/-- CC's `posGen` bit cells (`128` per draw, levels 0–4: `128·38` cells), its own committed region. -/
def ccbC : ℕ := X0 + 5 * 2 ^ 13
def nK : ℕ := X0 + 6 * 2 ^ 13

/-! ### The `KS` alias parameters (WP KSA, RV4 B2; `Lvm6KSParams`, guarded by `Lvm6NodeKS.ksAliasB`) -/

/-- **The deployed `C_main` targets** (`place17`, `M = 22`): `Y` at `2^21 + 128·2^12` (`2^12` words a lane), `X` at
`2^21 + 104·2^12` (`2^10` a lane); `ys` from row 3072, `ysl` from row 3584, `md` at row 2883 (`B - 1`, stage 2's `B = 2,884`). -/
def ksT : Lvm6.KSP.KSTgt :=
  ⟨2 ^ 21 + 128 * 2 ^ 12, 2 ^ 21 + 104 * 2 ^ 12, 2 ^ 12, 2 ^ 10, 3072, 3584, 2964⟩
/-- **The deployed alias cells**: `xs` 17 lanes × 912 rows (`2^10` a lane), `ys` 4 × 449 (`2^10`), `ysl` 4 × 400
(`2^9`, from `ysC + 4·2^10`), `md` 4 single words. -/
def ksCD : Lvm6.KSP.KSCells := ⟨xsC, ysC, ysC + 4 * 2 ^ 10, mdC, 17, 912, 10, 4, 449, 10, 400, 9⟩
def ksXs : Lvm6.KSP.KSFam := ksT.xFam ksCD
def ksYs : Lvm6.KSP.KSFam := ksT.yFam ksCD
def ksYsl : Lvm6.KSP.KSFam := ksT.ylFam ksCD
def ksMd : Lvm6.KSP.KSFam := ksT.mdFam ksCD
/-- **The deployed `KS` alias parameters.** -/
def ksP : Lvm6.KSP.KSParams := ksT.params ksCD

/-- **The instance meets the interface** (lanes, rows, aligned targets, disjoint windows). -/
theorem ksP_ok : ksP.Ok := by decide

/-- **The deployed `KS` word map.** -/
def ksWOf (lay : Lay) : ℕ → ℕ := Lvm6.KSP.ksWOf ksP lay

/-- **A `KS` region's target base** (claim 49's `regTgt`, the blob's `TYPED` offset). -/
def ksTgt (lay : Lay) (r : YReg) : ℕ := Lvm6.KSP.ksTgt ksP lay r

/-- **A region's `C_main`/`C_rec` target base** (the blob's `TYPED` offset; CC's claims 48, 49): `com` words at
`3·2^20 + y` (half-slots 24–31), `σ′` at `QD.sB = 31·2^11`, `KS` per KSA's `ksTgt` (one target base per lane region). -/
def regTgt (lay : Lay) (r : YReg) : ℕ :=
  match r.src with
  | .com => 3 * 2 ^ 20 + r.base
  | .sigma => 31 * 2 ^ 11
  | .ks => ksTgt lay r
  | _ => 0

/-- **The region-affine word map**: a word in a region `r` of source `s` maps to `tgt r + (y - r.base)`. -/
def regW6 (tgt : YReg → ℕ) (lay : Lay) (s : YSrc) (y : ℕ) : ℕ :=
  match lay.yregs.find? fun r ↦ r.src == s && decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log) with
  | some r => tgt r + (y - r.base)
  | none => 0

end Consts

section CC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6 Lvm6.QK Lvm6.QC

/-! ## Stream lanes of `sched6 P18` (NODE's `laneWalk`, recording the lane at every item) -/

/-- The lane `a` at every item (as `Lvm6.Node.laneWalk`: resynchronised after each opening). -/
def walkA (L : List V.Lev) : List V.Item → List ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | it :: its, lens, a, off =>
    a :: (match it with
      | .E _ => walkA L its lens (layEnd [it] a) off
      | .K _ => walkA L its lens (layEnd [it] a) off
      | .cap _ => walkA L its lens (layEnd [it] a) off
      | .open i =>
        let n := V.queriesI L (.open i)
        let off' := off + Lvm.QLink.slenS (lens.take n)
        walkA L its (lens.drop n) (off' / 8 + 5) off'
      | _ =>
        let n := V.queriesI L it
        walkA L its (lens.drop n) (layEnd [it] a) (off + Lvm.QLink.slenS (lens.take n)))

/-- The stream lanes of `sched6 P17` (the node's shape; the name is kept until C1's rename). -/
def lanesD : Array ℕ :=
  (walkA P17.levs (sched6 P17) ((Lvm6.Q.lens6 Lvm6.Node.P6).drop 2)
    (Lvm6.Q.bOff6 Lvm6.Node.P6 2 / 8 + 5) (Lvm6.Q.bOff6 Lvm6.Node.P6 2)).toArray


/-- The schedule's items and their lanes, computed once and passed around. -/
structure Geo where
  ln : Array ℕ
  it : Array V.Item

def laneAt (G : Geo) (i : ℕ) : ℕ := G.ln.getD i 0
def itAt (G : Geo) (i : ℕ) : V.Item := G.it.getD i default

/-- The answer cells of the draws of item `i` (`layItems`' geometry). -/
def drawsAt (G : Geo) (i : ℕ) : List C2 :=
  let a := laneAt G i
  match itAt G i with
  | .G _ => [ld2 (a + 1)]
  | .D k => (List.range k).map fun j ↦ ld2 (a + 9 * j)
  | .B => [ld2 a]
  | .pos l _ => ld2 (a + 1) :: (List.range ((P17.levs.getD l default).draws - 1)).map fun j ↦ ld2 (a + 10 + 9 * j)
  | _ => []

/-- The scalar cells of item `i` (`E n`). -/
def scalarsAt (G : Geo) (i : ℕ) : List C2 :=
  match itAt G i with
  | .E n => (List.range n).map fun j ↦ ld2 (laneAt G i + 2 * j)
  | _ => []

def drawsIn (G : Geo) (lo hi : ℕ) : List C2 := (List.range (hi - lo)).flatMap fun d ↦ drawsAt G (lo + d)
def scalarsIn (G : Geo) (lo hi : ℕ) : List C2 :=
  (List.range (hi - lo)).flatMap fun d ↦ scalarsAt G (lo + d)

/-! ### Item indices of the parts of `sched6 P17` -/

def iT : ℕ := P17.commitPart.length
def iS : ℕ := iT + P17.treePart.length
def iSc : ℕ := iS + P17.subT.spCaller.length
def iSl : ℕ := iSc + P17.spongeCore.length
def iTy : ℕ := iS + P17.spongePart.length
def iBus : ℕ := iTy + P17.subT.typed.length
def iR : ℕ := iBus + P17.subT.bus.length
def iO : ℕ := iR + P17.ringPart.length
def iLev (j : ℕ) : ℕ := iO + ((List.range j).map fun i ↦ (P17.levelPart i).length).sum

/-! ### The level parameters of `P17` (W1's `lad`; P17-freeze §3.3) -/

structure LP where
  ko : ℕ
  ℓ : ℕ
  h : ℕ
  kq : ℕ
  t : ℕ
  c : ℕ

/-- Levels 0–1 (`midE i ko ℓ h … kq t c`), level 2 = the final level (`h = 17, ℓ = 4, kq = 4, t = 29, c = 7`). -/
def lp : ℕ → LP
  | 0 => ⟨16, 5, 20, 12, 75, 6⟩
  | 1 => ⟨12, 4, 18, 6, 46, 7⟩
  | _ => ⟨9, 4, 17, 2, 17, 7⟩

/-- Level `j`'s position-bit region: aligned blocks of `128·(kq + 1)` cells (1664, 896, 512) inside `ccbC`'s `2^13`. -/
def bOf (B j : ℕ) : ℕ := B + [0, 4096, 5120].getD j 0

/-! ### Inputs: derived stream lanes and representative ones (computed once, `Inp`) -/

def sigBg : ℕ := 2 ^ 19 + 2 ^ 11

structure Inp where
  aRing : ℕ
  aLev : List ℕ
  z0 : List C2
  y0 : List C2
  svT : List C2
  svS : List C2
  treeX : List C2
  /-- The tree's `ρ` (claims 2–9's point `ρ ‖ 0 ‖ bits(m, 4)`). -/
  tRho : List C2
  spX : List C2
  rS : List C2
  rhoM : List C2
  rhoP : List C2
  lamL : List C2
  rY : List C2
  vs : List C2
  /-- Claim 46's `S_flat` region base (`sflatBgOf`). -/
  sflatB : ℕ
  /-- Claim 47's `σ` region base (`sigBgOf`). -/
  sigB : ℕ
  /-- Claims 48 and 49's regions `(log, base, target)` (B1: the layout's `com` and `ks` regions, `regsOf`). -/
  comQs : List (ℕ × ℕ × ℕ)
  ksQs : List (ℕ × ℕ × ℕ)

/-- Representative inputs from the stream lanes of `sched6 P17` (`inpD`; `inpReal` overwrites all real cells). -/
def mkInp (G : Geo) : Inp :=
  let tyD := drawsIn G iTy iBus
  let spc := drawsIn G iSc iSl
  let lk := drawsIn G iSl iTy
  let y0 := scalarsAt G 4
  { aRing := laneAt G iR
    aLev := (List.range 3).map fun j ↦ laneAt G (iLev j)
    z0 := drawsIn G 2 4
    y0 := y0
    svT := scalarsAt G (iS - 1)
    svS := scalarsAt G (iSl - 1)
    treeX := (drawsIn G iT iS).reverse.take 22 |>.reverse
    tRho := ((drawsIn G iT iS).reverse.take 22 |>.reverse).take 17
    spX := spc.reverse.take 22 |>.reverse
    rS := drawsIn G iS (iS + 12)
    rhoM := (spc.drop (spc.length - 20)).take 8
    rhoP := lk.take 12
    lamL := (lk.drop 12).take 5
    rY := (tyD.drop 41).take 21
    sflatB := 0
    sigB := sigBg
    comQs := [(19, 0, 3 * 2 ^ 20)]
    ksQs := [(18, 2 ^ 20, 2 ^ 21 + 128 * 2 ^ 12)]
    vs := y0 ++ (scalarsAt G (iT + 5)).take 12 ++ scalarsAt G (iS + 12) ++ scalarsAt G (iTy - 1) ++
      scalarsAt G (iTy + 104) ++ scalarsAt G (iTy + 105) }

def geoD : Geo := ⟨lanesD, (sched6 P17).toArray⟩

/-! ### Stage 2's ring and level lanes (M-c7f: `inpD` carries them in place; `Node2.inpD2 = inpD`) -/

/-- EV-HPQ2 lane walk (`layStepEV` so `.pos 2` uses 3 draws). -/
def walkAEV (L : List V.Lev) : List V.Item → List ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | it :: its, lens, a, off =>
    a :: (match it with
      | .E _ => walkAEV L its lens (Lvm6.Node.layStepEV L it a) off
      | .K _ => walkAEV L its lens (Lvm6.Node.layStepEV L it a) off
      | .cap _ => walkAEV L its lens (Lvm6.Node.layStepEV L it a) off
      | .open i =>
        let n := V.queriesI L (.open i)
        let off2 := off + Lvm.QLink.slenS (lens.take n)
        walkAEV L its (lens.drop n) (off2 / 8 + 5) off2
      | _ =>
        let n := V.queriesI L it
        walkAEV L its (lens.drop n) (Lvm6.Node.layStepEV L it a) (off + Lvm.QLink.slenS (lens.take n)))

/-- **Stage 2's stream lanes** at every item of `its2S` (`Node2.lanes2`, EV-HPQ2 `levsPQ2`). -/
def lanesS : Array ℕ :=
  (#[
    123, 155, 164, 174, 363, 365, 369, 379, 523, 539, 549, 591, 601, 637, 647, 657,
    667, 677, 687, 697, 707, 717, 727, 737, 747, 757, 767, 777, 787, 797, 807, 817,
    827, 837, 847, 857, 867, 877, 887, 897, 907, 917, 927, 937, 947, 957, 1007, 1017,
    1071, 1073, 1083, 1093, 1103, 1113, 1123, 1133, 1143, 1153, 1163, 1173, 1183, 1193, 1203, 1213,
    1223, 1233, 1243, 1337, 1347, 1351, 1361, 1365, 1375, 1379, 1389, 1393, 1403, 1407, 1417, 1421,
    1431, 1435, 1445, 1449, 1459, 1463, 1473, 1477, 1487, 1491, 1501, 1505, 1515, 1519, 1529, 1533,
    1543, 1553, 1559, 1569, 1575, 1585, 1591, 1601, 1607, 1617, 1623, 1633, 1639, 1649, 1655, 1665,
    1671, 1681, 1683, 1689, 1699, 1705, 1715, 1721, 1731, 1737, 1747, 1841, 1851, 1855, 1865, 1869,
    1879, 1883, 1893, 1897, 1907, 1911, 1921, 1925, 1935, 1939, 1949, 1953, 1963, 1967, 1977, 1981,
    1991, 1995, 2005, 2009, 2019, 2023, 2033, 2037, 2047, 2057, 2067, 2073, 2083, 2089, 2099, 2105,
    2115, 2121, 2131, 2137, 2147, 2153, 2163, 2167, 2177, 2181, 2191, 2195, 2205, 2213, 2223, 2317,
    2327, 2331, 2341, 2345, 2355, 2359, 2369, 2373, 2383, 2387, 2397, 2401, 2411, 2415, 2425, 2429,
    2439, 2443, 2453, 2457, 2467, 2471, 2481, 2485, 2495, 2499, 2509, 2513, 2523, 2533, 2543, 2549,
    2559, 2565, 2575, 2581, 2591, 2599, 2605, 2615, 2621, 2631, 2637, 2647, 2651, 2661, 2665, 2675,
    2679, 2689, 2695, 2705, 2799, 2809, 2813, 2823, 2827, 2837, 2841, 2851, 2855, 2865, 2869, 2879,
    2883, 2893, 2897, 2907, 2911, 2921, 2925, 2935, 2939, 2949, 2953, 2963, 2967, 2977, 2981, 2991,
    2995, 3005, 3015, 3021, 3031, 3037, 3047, 3053, 3063, 3069, 3079, 3085, 3095, 3101, 3111, 3115,
    3125, 3129, 3139, 3143, 3153, 3159, 3169, 3263, 3273, 3277, 3287, 3291, 3301, 3305, 3315, 3319,
    3329, 3333, 3343, 3347, 3357, 3361, 3371, 3375, 3385, 3389, 3399, 3403, 3413, 3417, 3427, 3431,
    3441, 3445, 3455, 3459, 3469, 3479, 3485, 3495, 3501, 3511, 3517, 3527, 3533, 3543, 3549, 3559,
    3565, 3575, 3579, 3589, 3593, 3603, 3607, 3617, 3623, 3633, 3727, 3737, 3741, 3751, 3755, 3765,
    3769, 3779, 3783, 3793, 3797, 3807, 3811, 3821, 3825, 3835, 3839, 3849, 3853, 3863, 3867, 3877,
    3881, 3891, 3895, 3905, 3909, 3919, 3923, 3933, 3943, 3949, 3959, 3965, 3975, 3985, 3991, 4001,
    4007, 4017, 4023, 4033, 4039, 4049, 4055, 4065, 4069, 4079, 4083, 4093, 4097, 4107, 4113, 4123,
    4217, 4227, 4231, 4241, 4245, 4255, 4259, 4269, 4273, 4283, 4287, 4297, 4301, 4311, 4315, 4325,
    4329, 4339, 4343, 4353, 4357, 4367, 4371, 4381, 4385, 4395, 4399, 4409, 4413, 4423, 4433, 4439,
    4449, 4455, 4465, 4471, 4481, 4487, 4497, 4503, 4513, 4519, 4529, 4533, 4543, 4547, 4557, 4561,
    4571, 4577, 4587, 4681, 4691, 4695, 4705, 4709, 4719, 4723, 4733, 4737, 4747, 4751, 4761, 4765,
    4775, 4779, 4789, 4793, 4803, 4807, 4817, 4821, 4831, 4835, 4845, 4849, 4859, 4863, 4873, 4877,
    4887, 4897, 4903, 4913, 4919, 4929, 4935, 4945, 4951, 4961, 4967, 4977, 4983, 4993, 4997, 5007,
    5011, 5021, 5025, 5035, 5041, 5051, 5145, 5155, 5159, 5169, 5173, 5183, 5187, 5197, 5201, 5211,
    5215, 5225, 5229, 5239, 5243, 5253, 5257, 5267, 5271, 5281, 5285, 5295, 5299, 5309, 5313, 5323,
    5327, 5337, 5341, 5351, 5361, 5367, 5377, 5383, 5393, 5399, 5409, 5415, 5425, 5431, 5441, 5447,
    5457, 5461, 5471, 5475, 5485, 5489, 5499, 5505, 5515, 5609, 5619, 5623, 5633, 5637, 5647, 5651,
    5661, 5665, 5675, 5679, 5689, 5693, 5703, 5707, 5717, 5721, 5731, 5735, 5745, 5749, 5759, 5763,
    5773, 5777, 5787, 5791, 5801, 5805, 5815, 5825, 5831, 5841, 5847, 5857, 5863, 5873, 5883, 5889,
    5899, 5905, 5915, 5921, 5931, 5937, 5947, 5951, 5961, 5965, 5975, 5979, 5989, 5995, 6005, 6099,
    6109, 6113, 6123, 6127, 6137, 6141, 6151, 6155, 6165, 6169, 6179, 6183, 6193, 6197, 6207, 6211,
    6221, 6225, 6235, 6239, 6249, 6253, 6263, 6267, 6277, 6281, 6291, 6295, 6305, 6315, 6321, 6331,
    6337, 6347, 6353, 6363, 6369, 6379, 6385, 6395, 6401, 6411, 6415, 6425, 6429, 6439, 6443, 6453,
    6459, 6469, 6563, 6573, 6577, 6587, 6591, 6601, 6605, 6615, 6619, 6629, 6633, 6643, 6647, 6657,
    6661, 6671, 6675, 6685, 6689, 6699, 6703, 6713, 6717, 6727, 6731, 6741, 6745, 6755, 6759, 6769,
    6779, 6785, 6795, 6801, 6811, 6817, 6827, 6833, 6843, 6849, 6859, 6865, 6875, 6879, 6889, 6893,
    6903, 6907, 6917, 6923, 6933, 7027, 7037, 7041, 7051, 7055, 7065, 7069, 7079, 7083, 7093, 7097,
    7107, 7111, 7121, 7125, 7135, 7139, 7149, 7153, 7163, 7167, 7177, 7181, 7191, 7195, 7205, 7209,
    7219, 7223, 7233, 7243, 7249, 7259, 7265, 7275, 7281, 7291, 7297, 7307, 7313, 7323, 7329, 7339,
    7343, 7353, 7357, 7367, 7371, 7381, 7387, 7397, 7491, 7501, 7505, 7515, 7519, 7529, 7533, 7543,
    7547, 7557, 7561, 7571, 7575, 7585, 7589, 7599, 7603, 7613, 7617, 7627, 7631, 7641, 7645, 7655,
    7659, 7669, 7673, 7683, 7687, 7697, 7707, 7713, 7723, 7729, 7739, 7745, 7755, 7761, 7771, 7781,
    7787, 7797, 7803, 7813, 7819, 7829, 7833, 7843, 7847, 7857, 7861, 7871, 7877, 7887, 7981, 7991,
    7995, 8005, 8009, 8019, 8023, 8033, 8037, 8047, 8051, 8061, 8065, 8075, 8079, 8089, 8093, 8103,
    8107, 8117, 8121, 8131, 8135, 8145, 8149, 8159, 8163, 8173, 8177, 8187, 8197, 8203, 8213, 8219,
    8229, 8235, 8245, 8251, 8261, 8267, 8277, 8283, 8293, 8297, 8307, 8311, 8321, 8325, 8335, 8341,
    8351, 8445, 8455, 8459, 8469, 8473, 8483, 8487, 8497, 8501, 8511, 8515, 8525, 8529, 8539, 8543,
    8553, 8557, 8567, 8571, 8581, 8585, 8595, 8599, 8609, 8613, 8623, 8627, 8637, 8641, 8651, 8661,
    8667, 8677, 8683, 8693, 8699, 8709, 8715, 8725, 8731, 8741, 8747, 8757, 8761, 8771, 8775, 8785,
    8789, 8799, 8805, 8815, 8909, 8919, 8923, 8933, 8937, 8947, 8951, 8961, 8965, 8975, 8979, 8989,
    8993, 9003, 9007, 9017, 9021, 9031, 9035, 9045, 9049, 9059, 9063, 9073, 9077, 9087, 9091, 9101,
    9105, 9115, 9125, 9131, 9141, 9147, 9157, 9163, 9173, 9179, 9189, 9195, 9205, 9211, 9221, 9225,
    9235, 9239, 9249, 9253, 9263, 9269, 9279, 9373, 9383, 9387, 9397, 9401, 9411, 9415, 9425, 9429,
    9439, 9443, 9453, 9457, 9467, 9471, 9481, 9485, 9495, 9499, 9509, 9513, 9523, 9527, 9537, 9541,
    9551, 9555, 9565, 9569, 9579, 9589, 9595, 9605, 9611, 9621, 9627, 9637, 9643, 9653, 9659, 9669,
    9679, 9685, 9695, 9701, 9711, 9717, 9727, 9733, 9743, 9749, 9759, 9765, 9775, 9869, 9879, 9883,
    9893, 9897, 9907, 9911, 9921, 9925, 9935, 9939, 9949, 9953, 9963, 9967, 9977, 9981, 9991, 9995,
    10005, 10009, 10019, 10023, 10033, 10037, 10047, 10051, 10061, 10065, 10075, 10085, 10091, 10101, 10107, 10117,
    10123, 10133, 10139, 10149, 10155, 10165, 10171, 10181, 10187, 10197, 10203, 10213, 10219, 10229, 10235, 10245,
    10339, 10349, 10353, 10363, 10367, 10377, 10381, 10391, 10395, 10405, 10409, 10419, 10423, 10433, 10437, 10447,
    10451, 10461, 10465, 10475, 10479, 10489, 10493, 10503, 10507, 10517, 10521, 10531, 10535, 10545, 10555, 10565,
    10571, 10581, 10587, 10597, 10603, 10613, 10619, 10629, 10635, 10645, 10651, 10661, 10667, 10677, 10683, 10693,
    10699, 10709, 10717, 10727, 10821, 10831, 10835, 10845, 10849, 10859, 10863, 10873, 10877, 10887, 10891, 10901,
    10905, 10915, 10919, 10929, 10933, 10943, 10947, 10957, 10961, 10971, 10975, 10985, 10989, 10999, 11003, 11013,
    11017, 11027, 11037, 11047, 11053, 11063, 11069, 11079, 11085, 11095, 11105, 11111, 11121, 11127, 11137, 11143,
    11153, 11159, 11169, 11175, 11185, 11191, 11201, 11207, 11217, 11225, 11235, 11329, 11339, 11343, 11353, 11357,
    11367, 11371, 11381, 11385, 11395, 11399, 11409, 11413, 11423, 11427, 11437, 11441, 11451, 11455, 11465, 11469,
    11479, 11483, 11493, 11497, 11507, 11511, 11521, 11525, 11535, 11545, 11555, 11561, 11571, 11577, 11587, 11593,
    11603, 11613, 11619, 11629, 11635, 11645, 11651, 11661, 11667, 11677, 11683, 11693, 11699, 11709, 11715, 11725,
    11733, 11743, 11837, 11847, 11851, 11861, 11865, 11875, 11879, 11889, 11893, 11903, 11907, 11917, 11921, 11931,
    11935, 11945, 11949, 11959, 11963, 11973, 11977, 11987, 11991, 12001, 12005, 12015, 12019, 12029, 12033, 12043,
    12053, 12063, 12069, 12079, 12085, 12095, 12101, 12111, 12117, 12127, 12133, 12143, 12149, 12159, 12165, 12175,
    12181, 12191, 12197, 12207, 12213, 12223, 12229, 12239, 12333, 12343, 12347, 12357, 12361, 12371, 12375, 12385,
    12389, 12399, 12403, 12413, 12417, 12427, 12431, 12441, 12445, 12455, 12459, 12469, 12473, 12483, 12487, 12497,
    12501, 12511, 12515, 12525, 12529, 12539, 12549, 12559, 12565, 12575, 12581, 12591, 12597, 12607, 12613, 12623,
    12629, 12639, 12647, 12655, 12665, 12675, 12763, 12773, 12779, 12789, 12793, 12803, 12807, 12817, 12819, 12823,
    12833, 12837, 12847, 12851, 12861, 12865, 12875, 12879, 12889, 12893, 12903, 12907, 12917, 12921, 12931, 12935,
    12945, 12949, 12959, 12969, 12971, 12981, 12983, 12993, 12995, 13005, 13007, 13017, 13019, 13029, 13031, 13041,
    13050, 13060, 13068, 13078, 13087, 13095, 13105, 13114, 13122, 13132, 13141, 13149, 13159, 13168, 13176, 13186,
    13195, 13205, 13214, 13246, 13255, 13265, 13409, 13411, 13529, 13538, 32288, 32296, 32306, 32315, 32323, 32333,
    32342, 32350, 32360, 32369, 32377, 32387, 32396, 32404, 32413, 32421, 32430, 32440, 33871, 34031, 34040, 34104,
    34113, 44785, 44789, 44799, 44803, 44813, 44817, 44827, 44831, 44841, 44845, 44855, 44859, 44869, 44873, 44883,
    44887, 44897, 44901, 44911, 44915, 44925, 44929, 44939, 44943, 44953, 44957, 44967, 45031, 45041, 45071, 45081,
    45936, 46192, 46201, 46229
  ] : Array ℕ)

def geoS : Geo := ⟨lanesS, Lvm6.Plan2.its2S.toArray⟩

/-- Level 0 and Level 1 entry lists inside `s66PQ2`. -/
def s66L0PQ2 : List Lvm6.Ride.Ent :=
  Lvm6.Ride.repE 5 Lvm6.Ride.foldE ++
    [.e (Lvm6.Ride.zs 5), .i .B, .i (.cap 1), .i .B, .i (.G 16), .i (.D 16), .e (Lvm6.Ride.zs 1),
      .i (.pos 0 17), .i (.D 1), .i (.open 0)]
def s66L1PQ2 : List Lvm6.Ride.Ent :=
  Lvm6.Ride.repE 4 Lvm6.Ride.foldE ++
    [.e (Lvm6.Ride.zs 4), .i .B, .i (.cap 2), .i .B, .i (.G Lvm6.PQ2Params17.gSmpPQ2),
      .i (.D (2 * Lvm6.PQ2Params17.samplesPQ2 - 1)), .e (Lvm6.Ride.zs Lvm6.PQ2Params17.samplesPQ2),
      .i .B, .i (.pos 1 16), .i (.D 1), .i (.open 1)]

/-- The FROB6 ring part's first item in `its2S` (`Node2.i2R`, index 1346, lane 12959). -/
def iRS : ℕ := 1346
/-- The opening's first item in `its2S` (`Node2.i2O`, index 1361, lane 13060). -/
def iOS : ℕ := iRS + (Lvm6.Ride.itemsOf Lvm6.PQ2Params17.s65Frob6).length
/-- Level `j`'s first item in `its2S` (`Node2.i2Lev`, indices 1361/1386/1409, lanes 13060/32288/44785). -/
def iLevS : ℕ → ℕ
  | 0 => iOS
  | 1 => iOS + (Lvm6.Ride.itemsOf s66L0PQ2).length
  | _ => iOS + (Lvm6.Ride.itemsOf s66L0PQ2).length + (Lvm6.Ride.itemsOf s66L1PQ2).length

/-- **CC's representative inputs**: `mkInp geoD` with stage 2's ring and level lanes (M-c7f). -/
def inpD : Inp :=
  { mkInp geoD with aRing := laneAt geoS iRS, aLev := (List.range 3).map fun j ↦ laneAt geoS (iLevS j) }

def Inp.aL (I : Inp) (j : ℕ) : ℕ := I.aLev.getD j 0

/-- `levelGenW` at level `j`, the generator. -/
def levCall (I : Inp) (B j : ℕ) (gate : Cell) : BM (List RndC × TailOutC × List (List C2)) :=
  let q := lp j
  levelGenW q.ℓ q.ko q.t (posGen (bOf B j) q.h q.c q.kq q.t) (valsGenW (j == 0) q.h q.ℓ (q.ko + 1)) (P17.lvl j).gFold q.ℓ
    (P17.lvl j) (wdOf j) (P17.lvl (j + 1)).lv (I.aL j) gate

/-- **Tree claims 2–13** (`K.treeColsS`, zero-midstate `D = 24, S = 1`, slots `0..7`): `ρ ‖ 0 ‖ bits(m, 4)`
for `m < 8` (tail `bits(2 * m, 5)`); `bits(0, 18) ‖ bits(4 + m, 4) = bits((4 + m)·2^18, 22)` for `m < 4`. -/
def treeClaimGs (I : Inp) : List (List C2 → Cell → BM C2) :=
  ((List.range 8).map fun m ↦ eqBitsClaimG I.tRho (2 * m) 5) ++
    (List.range 4).map fun m ↦ eqBitsClaimG [] ((4 + m) * 2 ^ 18) 22

/-- **The level-0 claims' weight gadgets** in ORD's order (`placeRing`): 0, ring 1, 2–13, ring 14, 15–48 (49
gadgets; claim `cM` is CLG's `cMG λ ρ'`; the last four are the four region claims). -/
def claimGs (I : Inp) (rp : RingPhC) : List (List C2 → Cell → BM C2) :=
  [eqClaimG I.z0, ringClaimG 22 I.treeX rp.ft rp.gt] ++
  treeClaimGs I ++
  [ringClaimG 22 I.spX rp.fs rp.gs, eqBitsClaimG (I.rS ++ I.rhoM) 2 2] ++
  (List.range 25).map (fun l ↦ eqBitsClaimG I.rS (640 + l) 10) ++
  [laneSumG I.lamL I.rhoP 25 640 5 10,
   laneSumG I.lamL I.rhoP 25 512 5 10,
   cMG I.lamL I.rhoP,
   laneSumG I.lamL (I.rhoP.take 10) 17 2464 5 12,
   sflatClaimG I.rY I.sflatB,
   sigClaimG I.rY I.sigB,
   regClaimG I.rY I.comQs,
   regClaimG I.rY I.ksQs]


/-- The recursive check runs the ring phase and the three opening levels. -/
def ccGI (I : Inp) (B : ℕ) (gate : Cell) : BM Unit := do
  let rp ← ringPhaseGen P17.gRing I.svT I.svS I.vs I.aRing gate
  let (r0, c0, p0) ← levCall I B 0 gate
  let (r1, c1, p1) ← levCall I B 1 gate
  let s1 ← claimGlueG rp.val r0 c0
  let s2 ← claimGlueG s1 r1 c1
  let w0 := wBatchG (claimGs I rp) rp.lam
  let w1 := glueGW w0 r0 c0 p0
  let w2 := glueGW w1 r1 c1 p1
  let lev := P17.lvl 2
  let _ ← finGen P17.finalLen lev.nOpen (posGen (bOf B 2) lev.ht 7 4 lev.nOpen)
    (fvGen lev.ht lev.fold P17.tail) fpGenHorner10 w2
    lev.gFold 2 P17.tail lev.fold lev 32 (I.aL 2) s2 gate
  pure ()

/-- **`ccG`** at the stream lanes of `P17` (`inpD`: representative claim data; superseded by `ccGo`). -/
def ccG (B : ℕ) (gate : Cell) : BM Unit := ccGI inpD B gate

/-- The child header's lane `l` in the stream (`HDR` from word `hdrW 0` of `S_flat`, at `sbC = 0`). -/
def hdrLaneC (l : ℕ) : Cell := kc (11 + l)

/-- **CC's computed inputs** from the node's outputs: a zero and a one, and tree claims 3–6's values
`D⁰_m + eq(ρ, 0)·δ_m` (`K.treeColsS`). -/
def ccPre (o : Lvm6.Node.NodeOutE) : BM (C2 × C2 × List C2) :=
  g2Zero o.tree.u >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqAtG z one o.tree.ρ 0 >>= fun e ↦
    mapB (fun m ↦ g2Mul e ⟨o.tree.δ.getD m z.re, z.re⟩ (o.tree.dd.getD m z)) (List.range 4) >>= fun tv ↦
      pure (z, one, tv)

/-- **The layout's regions of a source** with their targets (CC's claims 48, 49: `RegAff`'s list). -/
def regsOf (lay : Lvm.Typed.Lay) (s : Lvm.Typed.YSrc) : List (Lvm.Typed.YReg × ℕ) :=
  (lay.yregs.filter fun r ↦ r.src == s).map fun r ↦ (r, regTgt lay r)

/-- **The layout's `S_flat` region base** (CC's claim 46). -/
def sflatBgOf (lay : Lvm.Typed.Lay) : ℕ := (((lay.yregs.filter fun r ↦ r.src == .sflat).head?).map (·.base)).getD 0

/-- **The layout's `σ′` region base** (CC's claim 47). -/
def sigBgOf (lay : Lvm.Typed.Lay) : ℕ := (((lay.yregs.filter fun r ↦ r.src == .sigma).head?).map (·.base)).getD 0

/-- **CC's real inputs** (NODE3 phase 2), in ORD's order, from the cells of `node6E`'s outputs:
* slices: the tree's `en` (`pt`, `s`), the sponge core's (`pt ‖ bits(0, 4)`, `s`) (`K.toS`, `SP.spS`);
* tree claims 2–14 (`treeClaimGs`) with values `c_out`, `D⁰_m + eq(ρ, 0)·δ_m` (`ccPre`), `D¹_m`, and the child
  header's root lanes `h_m` (`HDR` bytes 24–55, lanes 3–6) as `K` cells;
* sponge claims: `r`, `ϱm`, `v` (caller), `ρ'` = the link's `shift`, `λ` = `kchal` past 12, the link's values;
* typed: `r_y` (wiring), the four region values `rv[1]` (`S_flat`), `rv[2]` (`σ`), `rv[0]` (`com`), `rv[3]` (`KS`).
`z₀`, `y₀`, the ring and level lanes are the stream's (`mkInp`, derived). -/
def inpReal (o : Lvm6.Node.NodeOutE) (lay : Lvm.Typed.Lay) (z one : C2) (tv : List C2) : Inp :=
  let kC : Cell → C2 := fun k ↦ ⟨k, z.re⟩
  { inpD with
    sflatB := sflatBgOf lay
    sigB := sigBgOf lay
    comQs := regQs (regsOf lay .com)
    ksQs := regQs (regsOf lay .ks)
    svT := o.tree.s
    svS := o.sp.s
    treeX := o.tree.pt
    tRho := o.tree.ρ
    spX := o.sp.pt ++ bitC z one 2 2
    rS := o.sp.r
    rhoM := o.sp.ϱm
    rhoP := o.link.shift
    lamL := o.link.kchal.drop 12
    rY := o.ty.wire.ry
    vs := inpD.y0 ++ tv ++ ((List.range 4).map fun m ↦ o.tree.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ kC (hdrLaneC (3 + m))) ++ [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
      [o.ty.wire.rv.getD 1 z, o.ty.wire.rv.getD 2 z, o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z] }

/-- **EV10 Level-1 H-PQ2 generator** (`roundsGen` + `posGen` + `valsGenW false 18 4 13`). -/
def levCall1PQ2 (B aL1 : ℕ) (gate : Cell) : BM (List RndC × Lvm6.QC.L1PQ2.PQ2TailOutC × List (List C2)) :=
  let aTail := aL1 + 27 * 4
  let aSmp := Lvm6.QC.L1PQ2.pq2SmpAt 4 1 aTail
  let aq := Lvm6.QC.L1PQ2.pq2QAt 4 1 80 aTail
  let hi := (List.range 4).map fun j ↦ ld2 (aTail + 2 * j)
  let xi := (List.range 80).map fun j ↦ ansAt aSmp (2 * j)
  let alpha := (List.range 80).map fun j ↦ ansAt aSmp (2 * j + 1)
  let vs := (List.range 80).map fun j ↦ ld2 (aSmp + 10 + 9 * 159 + 2 * j)
  roundsGen 9 4 aL1 gate >>= fun rc ↦
  posGen (bOf B 1) 18 7 6 46 (fun j ↦ ansAt aq j) gate >>= fun ps ↦
  valsGenW false 18 4 13 rc hi ps (openRows (P17.lvl 1) 32 (Lvm6.QC.L1PQ2.pq2TailOpenAt 4 1 80 6 aTail - 4) 46) gate >>= fun vw ↦
  pure (rc, ⟨hi, xi, alpha, vs, ps, ansAt aq 7, vw.1⟩, vw.2)

/-- **EV10 Level-0 claim weight gadgets** (`frobClaimG` replacing the two `ringClaimG`s). -/
def claimGsEV (I : Inp) (fp : Lvm6.QC.Frob6.FrobPhC) : List (List C2 → Cell → BM C2) :=
  [eqClaimG I.z0, Lvm6.QC.Frob6.frobClaimG I.treeX I.svT I.spX I.svS fp.mu (fp.rls.map Prod.snd)] ++
  treeClaimGs I ++
  [eqBitsClaimG (I.rS ++ I.rhoM) 2 2] ++
  (List.range 25).map (fun l ↦ eqBitsClaimG I.rS (640 + l) 10) ++
  [laneSumG I.lamL I.rhoP 25 640 5 10,
   laneSumG I.lamL I.rhoP 25 512 5 10,
   cMG I.lamL I.rhoP,
   laneSumG I.lamL (I.rhoP.take 10) 17 2464 5 12,
   sflatClaimG I.rY I.sflatB,
   sigClaimG I.rY I.sigB,
   regClaimG I.rY I.comQs,
   regClaimG I.rY I.ksQs]

def lev2PQ2 : Lvm6.Level := ⟨17, 1, 256, 17, 4, 9, 1, 17⟩

/-- **EV10 CC generator** (`frobPhaseGen` + L0 `levCall` + L1 `levCall1PQ2` + L2 `pq2FinGen`, matching `ProbeEVExport`). -/
def ccGIEV (I : Inp) (vT vS : C2) (B : ℕ) (gate : Cell) : BM Unit :=
  Lvm6.QC.Frob6.frobPhaseGen P17.gRing vT vS I.vs I.aRing gate >>= fun fp ↦
  levCall I B 0 gate >>= fun l0 ↦
  levCall1PQ2 B (I.aL 1) gate >>= fun l1 ↦
  (Lvm6.QC.PQ2.kLin 0 0 fp.lam.re fp.lam.re >>= fun _ ↦ pure ()) >>= fun _ ↦
  claimGlueG fp.batchVal l0.1 l0.2.1 >>= fun s1 ↦
  Lvm6.QC.PQ2.claimGlueNoOodG s1 l1.1 l1.2.1.lam l1.2.1.c >>= fun s2 ↦
  let w0 := wBatchG (claimGsEV I fp) fp.lam
  let w1 := glueGW w0 l0.1 l0.2.1 l0.2.2
  let w2 := Lvm6.QC.PQ2.glueGWNoOod w1 l1.1 l1.2.1.lam 13 l1.2.2
  let smpC : Lvm6.QC.PQ2.PQ2SmpC := ⟨l1.2.1.xi, l1.2.1.alpha, l1.2.1.v⟩
  let posG (ds : Fin 3 → C2) (g : Cell) : BM (List Cell) :=
    Lvm6.QC.PQ2.posGenB32 (bOf B 2) 17 7 2 17 ds g >>= fun ps ↦
    Lvm6.QC.PQ2.kLin 0 0 fp.lam.re fp.lam.re >>= fun _ ↦ pure ps
  Lvm6.QC.PQ2.pq2FinGen posG w2 lev2PQ2 32 (I.aL 2) smpC s2 gate >>= fun _ ↦
  pure ()

/-- Read the `NodeOutE` projection off `RideOutEV` (`sp.s` is the 64 slice weights `enS.take 64`). -/
def outOfRideEV (r : Lvm6.QR.EV.RideOutEV) : Lvm6.Node.NodeOutE :=
  ⟨r.tree, ⟨r.d.r, r.d.v, r.d.ϱm, r.d.cout, r.d.enPt, r.d.enS.take 64⟩,
    ⟨r.d.kchal, r.d.lpt, r.d.lfin, r.d.vals⟩,
    ⟨⟨r.d.rx, r.d.abc⟩, ⟨r.d.ry, r.d.vs, r.d.rv⟩⟩⟩

/-- **The deployed EV10 CC part**: `ccPre`, then `ccGIEV` on the real inputs and `(r.vT, r.d.enS[64])`. -/
def ccGo (r : Lvm6.QR.EV.RideOutEV) (lay : Lvm.Typed.Lay) (B : ℕ) (gate : Cell) : BM Unit :=
  ccPre (outOfRideEV r) >>= fun pr ↦
  ccGIEV (inpReal (outOfRideEV r) lay pr.1 pr.2.1 pr.2.2) r.vT (r.d.enS.getD 64 pr.1) B gate
end CC

section Cells

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (Layout6 qlink6 opensP17 qsig6)

/-- `Q_link`'s layout (`m = 16`: the stream's `2^16` cells at `P17` Strike 2B; CD's `K = 6`, `aQ = 11`; `cp` = the child's statement cells, `Q_sig`'s `I.cL`). -/
def lay6 : Layout6 := ⟨sbC, pbC + 1, qtC, bbC, 16, 6, 11, pbC + 7⟩

/-- `Q_sig`'s walk over `σ'` (season 1's `sigIn` offsets; `KS` rows lane-split). NODE3 F1 (N4-cells): the key
`vk = pbC + 11` and `cL = pbC + 7` are FORMAT6 §2's `PUB` lanes (season 1's order put them at `+2`, `+6`). -/
def sigI : SigIn :=
  ⟨pbC + 1, pbC + 11, pbC + 7, pbC + 18, hdC, sgC, mdC, ysC, ysC + 4 * 430, ysC + 4 * 447, ysC + 4 * 448,
    obC, obC + 18, obC + 274, obC + 284, obC + 3476, obC + 4540, obC + 4820, obC + 4796, obC + 4804, obC + 4812,
    xsC, 18⟩

/-- The leaf walk over `σ_leaf` (variant C's offsets, `sigInLC`; its own `KS` rows and `BITS` region). -/
def sigIl : SigIn :=
  { sigI with
    sg := dstC
    ys := ysC + 4 * 2 ^ 10
    yc := ysC + 4 * 2 ^ 10 + 4 * (nStepRowsC + 31)
    yls := ysC + 4 * 2 ^ 10 + 4 * 447
    yns := ysC + 4 * 2 ^ 10 + 4 * 448
    bi := olC
    bd := olC + 18
    bc := olC + 274
    bx := olC + 18
    be := olC + 18 + gBxC 3
    bp := olC + 18 + gBxC 3 + 1064
    xs := xsC + 17 * 2 ^ 9 }

/-- The PoW answers of a plan, the lanes by lookups (SU2; `powAnsOf_eq`). -/
def powAnsOf (P : List Lvm6.Q.PE6) : List (ℕ × ℕ) :=
  let A := (Lvm6.Q.offsL P 1).toArray
  let PA := P.toArray
  (List.range P.length).filterMap fun i ↦ match (PA.getD i default).k with
    | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLaneF A PA P.length i, g) else none
    | _ => none

theorem powAnsOf_eq (P : List Lvm6.Q.PE6) : powAnsOf P =
    (List.range P.length).filterMap fun i ↦ match (P.getD i default).k with
      | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLane6 P i, g) else none
      | _ => none := by
  simp only [powAnsOf, Lvm6.Q.ansLaneF_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]

/-- The PoW answers `(stream cell of the answer, g)`: every chain entry `fs st g` with `g ≥ 1` (`PowOK6`;
`powAns_eq`). -/
def powAns : List (ℕ × ℕ) := powAnsOf P6

theorem powAns_eq : powAns = (List.range P6.length).filterMap fun i ↦ match (P6.getD i default).k with
    | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLane6 P6 i, g) else none
    | _ => none := powAnsOf_eq P6

def hdrW (k : ℕ) : ℕ := 11 + k

theorem hdrLaneC_eq (l : ℕ) : hdrLaneC l = kc (sbC + hdrW l) := by
  simp [hdrLaneC, sbC, hdrW]
def ainC : List C2 := (List.range 43).map fun i ↦ ld2 (sbC + hdrW (15 + 2 * i))
def yInC : C2 := ld2 (sbC + hdrW (15 + 86))
def ownC : List C2 := (List.range 43).map fun i ↦ ld2 (pbC + 15 + 2 * i)
def ownYC : C2 := ld2 (pbC + 15 + 86)
def gateC : Cell := kc (pbC + 1)

/-- The deployed typed instance (WP KSA: `ksW := ksWOf lay`, the `KS` aliases' targets). -/
def tiOf (lay : Lay) : Lvm6.Ty.TInst6 := ⟨toProgram 0 0 (pure ()), lay, id, ksWOf lay, id, id, fun _ ↦ 0⟩

def pubCOf (lay : Lay) (y : ℕ) : Cell :=
  let l := y - pubBase (tiOf lay)
  if l < 103 then kc (sbC + hdrW l) else kc zC
/-- The child stream groups its Merkle queries by depth. -/
def layerLink : BM Unit :=
  Multiproof.Plan.linkProgram Multiproof.SmallCaps.physicalPlan opensP17 lay6

/-- **`Q_link`, `Q_sig` and the `σ_leaf` copy** (the exporter's `famM lay 3` after `node6E`). -/
def famR : BM Unit :=
  layerLink >>= fun _ ↦ (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
    sigLeafCopy6 dstC (sgC + 597) (pbC + 1)

end Cells
end Lvm6.Node.Dep

namespace Lvm6.Node2

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.Node Lvm6.Node.Dep
open Lvm6.QK Lvm6.QR Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)

/-- Stage 2 EV10 items (`itsPQ2`). -/
abbrev its2 : List V.Item := Lvm6.Plan2.its2S

/-- **Stage 2's plan** (`planPQ2`). -/
abbrev plan2 : List Lvm6.Q.PE6 := Lvm6.Node.P6

/-- The former definition of `plan2` (`planPQ2`) is `P6`. -/
theorem plan2_def : plan2 = ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen P17⟩ ::
    (Lvm6.Q.walk Lvm6.PQ2Params17.lvPQ2 Lvm6.Q.w06 (its2.flatMap (Lvm6.Q.itOfs Lvm6.PQ2Params17.lvPQ2))).1 := rfl

/-- **Stage 2's stream lanes** at every item (EV-HPQ2 `levsPQ2`). -/
abbrev lanes2 : Array ℕ := lanesS

abbrev geo2 : Geo := geoS

/-- The tree part's first item (after `s61E`). -/
def i2T : ℕ := (Lvm6.Ride.itemsOf Lvm6.Ride.s61E).length
/-- The ring part's first item (after the tree hosting the riders). -/
abbrev i2R : ℕ := iRS
/-- The opening's first item. -/
abbrev i2O : ℕ := iOS
/-- Level `j`'s first item. -/
abbrev i2Lev : ℕ → ℕ := iLevS

/-- **The tree's first lane** in stage 2. -/
def aTree2 : ℕ := 365

/-- **The stage-1 output record read off `RideOutEV`**. -/
abbrev outOfRide (r : Lvm6.QR.EV.RideOutEV) : NodeOutE := outOfRideEV r

/-- **The stage-2 EV10 node's stream families**: `rideGFEV` at `aTree2`. -/
def node6E2 (Ti : Lvm6.Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) : BM Lvm6.QR.EV.RideOutEV :=
  Lvm6.QR.EV.rideGFEV Ti pubC ain yIn own ownY aTree2 gate

end Lvm6.Node2

namespace Lvm6.Node.Dep
section Cells

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (Layout6 qlink6 opensP17 qsig6)

/-- **The deployed node circuit**: `node6E` (tree, sponge caller and link, typed), then `famR`, then CC on
`node6E`'s output cells (`ccGo`). -/
def famQ6 (lay : Lay) : BM Unit :=
  Lvm6.Node2.node6E2 (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun r ↦ famR >>= fun _ ↦
    ccGo r lay ccbC gateC

/-- **The deployed program** on the layout `lay`. -/
def progQ6 (lay : Lay) : Program := Lvm.VF.toProgramF nK 0 (famQ6 lay)

/-- **The node's static Booleans over `opensP17` and the plan**: every opening's `0 < per` (`Asm.opens_per`) and
every plan grind `≤ 64` (`Dep.powG64B_P17`). -/
def nodeStaticB : Bool :=
  opensP17.all (fun o ↦ decide (0 < o.per)) &&
    Lvm6.Node.P6.all fun e ↦ match e.k with
      | .fs _ g => decide (g ≤ 64)
      | _ => true

def nodeStaticG (P : List Lvm6.Q.PE6) (O : List Lvm6.Q.Open6Q) : Bool :=
  O.all (fun o ↦ decide (0 < o.per)) &&
    P.all fun e ↦ match e.k with
      | .fs _ g => decide (g ≤ 64)
      | _ => true

theorem nodeStaticG_lit : nodeStaticG Lvm6.Plan2.planP2 Lvm6.Plan2.opensTab2 = true := by decide +kernel

theorem nodeStaticB_true : nodeStaticB = true := by
  have hp : Lvm6.Node.P6 = Lvm6.Plan2.planP2 := Lvm6.Plan2.plan2S_eq
  have ho : opensP17 = Lvm6.Plan2.opensTab2 := Lvm6.Q.opensP17_eq
  have h := nodeStaticG_lit
  unfold nodeStaticG at h
  simpa only [nodeStaticB, hp, ho] using h

end Cells

/-- **LAY5's position-bit blocks** lie in `ccbC`'s `2^13` cells, in order and disjoint: level `j`'s block has
`128·(kq_j + 1)` cells (`kq` = 12, 6, 3 at `P17`). -/
theorem bOf_blocks : ∀ j < 3, bOf 0 j + 128 * ((lp j).kq + 1) ≤ (if j + 1 < 3 then bOf 0 (j + 1) else 2 ^ 13) := by
  decide

theorem bOf_add (B j : ℕ) : bOf B j = B + bOf 0 j := by
  simp [bOf]

end Lvm6.Node.Dep
