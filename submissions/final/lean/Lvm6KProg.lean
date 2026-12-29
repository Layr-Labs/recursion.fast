import Lvm6KPackLayer
import LvmE2VZero
/-!
# The v6 Keccak programs (tree batch and sponge core)
Category B (transcribed from `FORMAT6.md` §6.2, §6.3 and leanVM `fdb317982`'s `verify_keccak`, with
the changes BLUEPRINT §2.3 v3 states). Every item of the schedule is one DSL step:
| `FORMAT6.md` | here |
|---|---|
| `E(k)` | `e2Reads k` (16-byte scalars) |
| `K(k)` | `kReads k` (8-byte words, lane 0 of a read) |
| `G(g)` | `e2Sample g`: the nonce (a read), the draw, `powOK g` (lane 2 `< 2^(64−g)`), lanes 0–1 |
| `D(k)` | `dDraws k`: `k` draws with no read and no proof of work |
| `R(n, g)` | one round of `sumcheckE2 g` / `packRoundsN g` |
There is no separator (`e2Sep`) anywhere: `layer6` is K0's `verifyKeccakLayerE2N` without it.
* `kHead6 P base inst output`: rows 6–9 for a batch of `2^(P+4)` rows: `G(3) D(5)` → `r_seg`,
  `r_lane`; `c_st`; leanVM's first claim (`firstClaimSF Shape.v1`: one weight vector for both
  segments); 12 normalized layers; the middle-state opening on slots `base + ℓ` (6 rounds, `c_out`).
* `treeEnd6 P claim`: row 10 of §6.2, the split input end: the constants off the claim, 4 low row
  bits, the top row bit, 6 slot bits, 64 slices, the check with `W(z)` (byte shift `pw^P`, `pw^L`).
* `spongeEnd6 P claim`: row 10 for the sponge (§6.3): 4 low bits, 6 slot bits, slots `25m + ℓ`.
* `treeProg κ`: §6.2 rows 1–10 (`δ`, `ρ`, `D^b`, `u`, `o₄ … o₂₄`, the reduction).
* `spongeCore6 P inst output`, `spCaller6 h`: the sponge core and season 1's caller around it
  (`h` instance coordinates `G(1)` each, 25 output scalars), the row switch replaced by ring
  switching (the slices are returned).
-/
set_option autoImplicit false
namespace Lvm6.K
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm.E2V Lvm6.KPack
open Finset
abbrev gRho:ℕ:=5
abbrev gU:ℕ:=1
abbrev gSeg:ℕ:=3
def kRead:VerifierProgram K:=VerifierProgram.readScalar >>= fun x ↦ pure (x.limb 0)
def kReads:ℕ→VerifierProgram (List K)
  | 0 => pure []
  | n + 1 => kRead >>= fun x ↦ kReads n >>= fun xs ↦ pure (x :: xs)
def dDraw:VerifierProgram E2:=VerifierProgram.sampleChallenge >>= fun c ↦ pure (e2OfE c)
def dDraws:ℕ→VerifierProgram (List E2)
  | 0 => pure []
  | n + 1 => dDraw >>= fun x ↦ dDraws n >>= fun xs ↦ pure (x :: xs)
def gPoint (g n:ℕ):VerifierProgram (List E2) :=
  e2Sample g >>= fun c ↦ dDraws n >>= fun cs ↦ pure (c :: cs)
def iotaGT {F:Type} [Field F] (step:ℕ) (rc:UInt64→F):F :=
  rc (Lvm.keccakRC.getD (23 - step) 0)
def iotaST {F:Type} [Field F] (step:ℕ) (claim:KClaim F):F :=
  iotaGT step fun c ↦
    sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none)
def firstClaimT {F:Type} [Field F] [Algebra K F] (inst lanesPt output:List F):KClaim F :=
  ⟨dotF ((eqKernelF lanesPt).take 25) output,eqKernelF (inst.take 4),inst.drop 4,firstWeightsF lanesPt⟩
def layer6 (κ step:ℕ) (claim:KClaim E2):VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF Shape.tape κ step claim *
    sumF claim.mu=claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  layerTailE2N claim s vp.2 lv
def layer6K (κ step:ℕ) (claim:KClaim E2):VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF Shape.tape κ step claim *
    sumF claim.mu=claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  sumcheckVacE2 gC3 vp.1 4 8 3 >>= fun lv ↦
  layerTailE2N claim s vp.2 lv
def layers6 (κ:ℕ):List ℕ→KClaim E2→VerifierProgram (KClaim E2)
  | [],claim => pure claim
  | step :: steps,claim => layer6 κ step claim >>= fun c ↦ layers6 κ steps c
def shW (w:List E2) (o z:ℕ):E2 :=
  if z < 56 then w.getD (64 * o + z + 8) 0 else w.getD (64 * (o + 1) + z - 56) 0
def pwL (w:List E2) (o z:ℕ):E2:=if o < 4 then shW w o z else 0
def pwP (w:List E2) (o z:ℕ):E2:=if o < 8 then shW w o z else 0
def cPbits:List ℕ:=[2,6,520,1087]
def cLbits:List ℕ:=[3,6,264,1087]
def cW (w:List E2) (bits:List ℕ):E2:=(bits.map fun j ↦ w.getD j 0).sum
def treeWt (rtop ϱtop:E2) (w ϱs:List E2) (z:ℕ):E2 :=
  ∑ o∈range 8,eqAtF ϱs o *
    ((1 + rtop) * (1 + ϱtop) * pwP w o z + rtop * ϱtop * pwL w o z)
structure HeadOut where
  sl:List E2
  cst:E2
  claim:KClaim E2
  ϱm:List E2
  cout:E2
structure TreeHeadOut where
  lanes:List E2
  claim:KClaim E2
def digestPt {F:Type} [Zero F] (p:List F):List F:=p.take 2 ++ [0,0,0]
def kHead6 (κ:ℕ) (inst output:List E2):VerifierProgram TreeHeadOut :=
  gPoint gSeg 4 >>= fun lanes ↦
  layer6K κ 0 (firstClaimT inst (digestPt lanes) output) >>= fun c0 ↦
  layers6 κ (List.range' 1 23) c0 >>= fun claim ↦
  pure ⟨lanes,claim⟩
structure EndOut where
  ϱ:List E2
  pt:List E2
  s:List E2
def treeV' (κ:ℕ) (claim:KClaim E2):E2 :=
  claim.value + sumF claim.mu *
    ((1 + claim.point.getD (κ - 5) 0) * cW claim.weights cPbits +
      claim.point.getD (κ - 5) 0 * cW claim.weights cLbits)
def treeEnd6 (κ:ℕ) (claim:KClaim E2):VerifierProgram EndOut :=
  sumcheckE2 gC2 (treeV' κ claim) 3 (List.replicate 8 none) >>= fun lv ↦
  e2Reads 64 >>= fun s ↦
  VerifierProgram.require (multilinearEvalF claim.mu (lv.1.take 4) *
    ∑ z∈range 64,treeWt (claim.point.getD (κ - 5) 0)
      (lv.1.getD 4 0) claim.weights (lv.1.drop 5) z * s.getD z 0=lv.2) >>= fun _ ↦
  pure ⟨lv.1,lv.1.take 4 ++ claim.point.take (κ - 5) ++ lv.1.drop 4 ++ [0],s⟩
structure TreeOut where
  δ:List K
  ρ:List E2
  dd:List E2
  u:E2
  o:List E2
  hd:TreeHeadOut
  en:EndOut
def oLow (u:E2) (dd:List E2):List E2 :=
  (List.range 4).map fun m ↦ (1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0
def treeProg (κ:ℕ):VerifierProgram TreeOut :=
  kReads 4 >>= fun δ ↦
  gPoint gRho (κ - 2) >>= fun ρ ↦
  e2Reads 8 >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦
  kHead6 κ (u :: ρ) (oLow u dd ++ o') >>= fun hd ↦
  treeEnd6 κ hd.claim >>= fun en ↦
  pure ⟨δ,ρ,dd,u,oLow u dd ++ o',hd,en⟩
abbrev SpOut:Type:=List E2 × List E2 × (HeadOut × EndOut)
end Lvm6.K
