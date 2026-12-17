-- H19 specialization of Mickey Johnnysson / CryptoOps #140. Original upstream credits in the package.
import R15Guard
import R16Open
import Lvm6PlaceSp
import Lvm6VQueries
import Lvm6QKFollow
import Lvm6QCFinC
import Lvm6Cert
set_option autoImplicit false

namespace Lvm6.V.T24

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)

/-- The Keccak-GKR shape (`Shape` alone resolves to `Lvm6.Shape` inside `Lvm6.V`). -/
abbrev KShape : Type := LeanVM.Protocol.KeccakGkr.Shape
open Finset


abbrev treePartT24 := Node.R14.treePartT24
abbrev P17T24 := Node.R14.P17T24
abbrev sched6T24 := Node.R14.sched6T24
/-- `toV P17T24` with the T24 schedule (`toV` takes `sched6`). -/
def shV24 : VShape := ⟨2 ^ P17T24.logN, P17T24.phiVars, P17T24.levs, sched6T24 P17T24⟩

/-! ## 2. The tree phase -/

/-- `fLayer` at a GKR shape (`layer6Sh sh`; the parent's `fLayer` is `Shape.v1`'s). -/
def fLayerSh (sh : KShape) (logSteps step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaG sh logSteps step c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTail c s vp.2 lv

def fLayersSh (sh : KShape) (logSteps : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerSh sh logSteps step c) fun c' => fLayersSh sh logSteps steps c'

/-- `firstClaimSF sh` in the word field (the parent's `fFirst` is `Shape.v1`'s). -/
def fFirstSh (sh : KShape) (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD (sh.segments - 1) 0 * dotF ((eqKernelF lanesPt).take 25) output,
    eqKernelF (inst.take 4), inst.drop 4 ++ segment, .mat (firstWArr lanesPt)⟩

/-- Fast `vacRoundsE2 g claim count n` (K1b). -/
def fVacRounds (g : ℕ) (claim : FE2) (count : ℕ) : ℕ → VF (List FE2 × FE2)
  | 0 => VF.pure ([], claim)
  | n + 1 => VF.bind (fRoundPoly count claim none) fun _ => VF.bind (fE2Sample g) fun _ =>
      VF.bind (fVacRounds g claim count n) fun res => VF.pure (0 :: res.1, res.2)

/-- Fast `sumcheckVacE2 g claim count k m` (K1b). -/
def fSumcheckVac (g : ℕ) (claim : FE2) (count k m : ℕ) : VF (List FE2 × FE2) :=
  VF.bind (fSumcheck g claim count (List.replicate k none)) fun a =>
  VF.bind (fVacRounds g a.2 count m) fun b => VF.pure (a.1 ++ b.1, b.2)

/-- Fast `layer6ShK` (K1b: the position rounds 9–11 vacuous). -/
def fLayerShK (sh : KShape) (logSteps step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fE2Reads LeanVM.Protocol.Verifier.productBits) fun product =>
  VF.guard (decide (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
      iotaG sh logSteps step c.point c.W.rc * sumF c.mu = c.value)) <|
  VF.bind (fE2Sample gC46) fun s =>
  VF.bind (fPackRoundsN gC3 c.point (polyEvalF product s)) fun vp =>
  VF.bind (fSumcheckVac gC3 vp.1 4 8 3) fun lv =>
  fLayerTail c s vp.2 lv

/-- Fast `treeEnd6K` (K1b: the rounds 9–11 vacuous). -/
def fTreeEnd6K (P : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheckVac gC2 (treeV'F P c) 3 8 3) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (multilinearEvalF c.mu (lv.1.take 4) * treeSumF P c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, lv.1.take 4 ++ c.point.take (P - 1) ++ [lv.1.getD 4 0] ++ lv.1.drop 5, s⟩)

structure TreeOut24F where
  δ : List K
  ρ : List FE2
  dd : List FE2
  u : FE2
  o : List FE2
  claim : LClaim
  en : EndOutF

/-- **Fast `treeProg24 κ`** (R9 `T24Core`): head, 24 tape layers, the input end (K1z: lane point `(r₀, r₁, 0, 0, 0)`;
K1b: layer 0 and the end with their last three rounds vacuous). -/
def fTreeProg24 (κ : ℕ) : VF TreeOut24F :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint Lvm6.K.gRho (κ - 2)) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample Lvm6.K.gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fGPoint Lvm6.K.gSeg 4) fun lp =>
  VF.bind (fLayerShK LeanVM.Protocol.KeccakGkr.Shape.tape κ 0 (fFirstSh LeanVM.Protocol.KeccakGkr.Shape.tape (u :: ρ) [] (lp.take 2 ++ [0, 0, 0]) (oLowF u dd ++ o') 0))
    fun c0 =>
  VF.bind (fLayersSh LeanVM.Protocol.KeccakGkr.Shape.tape κ (List.range' 1 23) c0) fun c =>
  VF.bind (fTreeEnd6K (κ - 4) (toKF c)) fun en =>
  VF.pure ⟨δ, ρ, dd, u, oLowF u dd ++ o', c, en⟩

/-- The tree's column claims without the middle state: the parent's `treeColsF` without `c_out`. -/
def treeColsF24 (κ : ℕ) (h : Digest) (out : TreeOut24F) : List (List FE2 × FE2) :=
  (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF m 6,
      out.dd.getD m 0 + eqAtF out.ρ 0 * algebraMap K FE2 (out.δ.getD m 0))) ++
    (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF (4 + m) 6, out.dd.getD (4 + m) 0)) ++
    (List.range 4).map (fun m ↦ (bitsF 0 κ ++ bitsF (4 + m) 6, algebraMap K FE2 (K.ofLane (dLane h m))))

def toSF24 (κ : ℕ) (h : Digest) (out : TreeOut24F) : TreeSF := ⟨out.en.pt, out.en.s, treeColsF24 κ h out⟩

/-- `TreeShapeOK` without the parent's 12-layer count (T24 fixes 24 layers in `coreT24`). -/
def treeShapeOK24 (sh : Lvm6.Shape) : Bool :=
  decide (sh.κ = sh.logN + 1) && decide (sh.prodLen = 47) && decide (sh.posRounds = 11)

def fTreeProgS24 (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF TreeSF :=
  if treeShapeOK24 sh && decide (sh.M = sh.logN + 7) && decide (4 ≤ sh.logN) && decide (sh.logN ≤ 28) then
    VF.bind (fTreeProg24 (sh.logN + 1)) fun out => VF.pure (toSF24 (sh.logN + 1) x.h out)
  else fun _ _ => none

def fTreePh24 (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VF PhF := VF.bind (fTreeProgS24 sh x) fun t => VF.pure (treePhF t)

/-! ## 3. The sponge and typed phases' stack claims at the 18-lane placement -/

/-- The stream slot (`C_rec`): 14 (the parent's 33). -/
def recSlot24 : ℕ := 14
def recOff24 : ℕ := recSlot24 * 2 ^ 18

/-- `cMF` with the stream at slot 14. -/
def cMF24 (ρ' lam : List FE2) (v : FE2) : FClaim :=
  ⟨fun x => eqAtF ((x.take 24).drop 18) recSlot24 * (cmTabF ρ' lam ((x.take 24).take 18) 7168 17).getD 0 0, v⟩

/-- `spSF` at the 18-lane placement: `SP` selector 6 (`2^19`-word blocks), `Y` at slot 15 (`15·32` in `2^13`
blocks), the `SP` lanes at `6·64`, `X` at slot 17 (`17·2^8` in `2^10` blocks). -/
def spSF24 (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : LkF) : PhF :=
  (⟨o.2.2.2.pt ++ bitsF 6 5, o.2.2.2.s⟩,
    pcF (o.1 ++ o.2.2.1.ϱm ++ bitsF 6 5, o.2.2.1.cout) ::
      ((List.range 25).map (fun l => pcF (o.1 ++ bitsF (15 * 32 + l) 11, o.2.1.getD l 0)) ++
        [laneSF (lk.1.drop 13) lk.2.1.1 (15 * 32) 25 11 (lk.2.2.getD 0 0),
          laneSF (lk.1.drop 13) lk.2.1.1 (6 * 64) 25 11 (lk.2.2.getD 1 0),
          cMF24 lk.2.1.1 (lk.1.drop 13) (lk.2.2.getD 2 0),
          laneSF (lk.1.drop 13) (lk.2.1.1.take 10) (17 * 2 ^ 8) 17 14 (lk.2.2.getD 3 0)]))
def recClaimF24 (c : FClaim) : FClaim := ⟨fun X => eqAboveF ⟨18, recOff24⟩ X * c.f (X.take 18), c.v⟩

/-- `fTypedPhase6X` on a plain instance `(Ti, pw, acc)`, the `C_rec` claims lifted at slot 14. -/
def fTypedPhase24 (sh : Lvm6.Shape) (Ti : Ty.TInst6) (pw : ℕ → FK) (acc : List E2 × E2) (tab : List FE2 → FE2) :
    VF (List FClaim) :=
  if sh.M = Lvm6.Ty.L6.nuMain then
    VF.bind (fTypedProgEX Ti Lvm6.Ty.L6 pw tab (acc.1.map FE2.ofE2) (FE2.ofE2 acc.2)) fun out =>
      VF.pure (out.1.map recClaimF24 ++ out.2)
  else fun _ _ => none

/-! ## 4. The decision and the verifier -/

/-- `placeRingF` with the T24 tree's 12 column claims (the parent's 13): `c₀`, the tree's ring claim, the tree's
columns, the sponge's ring claim, the rest (R4 refv `full.rs`: 52 claims, the parent's 53). -/
def placeRingF24 (rt rs : FClaim) (st : List FClaim) : List FClaim :=
  st.take 1 ++ rt :: (st.drop 1).take 12 ++ rs :: st.drop 13

def claimOf24F (sl : List SliceF) (st : List FClaim)
    (o : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2) : FClaim :=
  batchF o.2 (placeRingF24 (ringOfF (sl.getD 0 ⟨[], []⟩) o.1.1.1 o.1.1.2)
    (ringOfF (sl.getD 1 ⟨[], []⟩) o.1.2.1 o.1.2.2) st)

/-- `fRingPhase6` with `placeRingF24`. -/
def fRingPhase24 (sh : Lvm6.Shape) (sl : List SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Lvm6.Params.admits ((sh.J₀ + 3) * sh.L₀) sh.gRing = true ∧ sh.gRing ≤ 64 ∧
      (∀ c ∈ sl, c.pt.length = sh.M) ∧ sl.length = 2)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun as =>
  VF.guard (powHead sh.gRing as) (VF.pure (claimOf24F sl st (ringOut6F as)))

abbrev Inst24 : Type := Lvm6.Hdr → Ty.TInst6 × (ℕ → FK) × (List E2 × E2)

end Lvm6.V.T24
namespace Lvm6.V.T24N
open Lvm6.V Lvm6.V.T24
def contRowsOf (B : ℕ) : List ℕ :=
  ((List.range (B - 1)).map (· + 1) ++ (List.range 31).map (7567 + 1 + ·)) ++ (List.range 31).map (8032 + 1 + ·)


abbrev bT24 := Node.R14.lkB
/-- `fSpongePhase24` with the T24 child's continuation rows. -/
def fSpongePhase24N (sh : Lvm6.Shape) : VF PhF :=
  if decide (SP.SpShapeOK sh) then
    VF.bind (fSpCaller6 13) fun o => VF.bind (fKsLink 13 10 (contRowsOf bT24)) fun lk => VF.pure (spSF24 o lk)
  else fun _ _ => none

end Lvm6.V.T24N
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

namespace Lvm6.Node.R14

open Lvm Lvm.Typed Lvm6.V Lvm6.Node.Dep Lvm6.Node.Mb
open LeanVM.Parameters
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm6.QK Lvm6.QC

/-- Placement used to interpret the R10 child claims and link rows. -/
def placement24 : Place :=
  { place17 with
    lanes := 18
    used := 18
    recSlot := 14
    spOff := 6 * 2 ^ 19
    comOff := 2 * 2 ^ 20
    yBase := 15 * 2 ^ 18
    cnt0 := 16 * 2 ^ 18
    xBase := 17 * 2 ^ 18
    xGrp := 8
    B := lkB
    K₁ := lkK1
    K₂ := lkK2
    seeds := seedBlocks24.length
    reads := capTaus24.length
    readLeaves := (capTaus24.map (fun τ ↦ 2 ^ τ)).sum }

theorem contRowsP24_eq : SP.contRowsP placement24 = V.T24N.contRowsOf V.T24N.bT24 := rfl
def placeRingOf {α : Type} (treeCols : ℕ) (rt rs : α) (st : List α) : List α :=
  st.take 1 ++ rt :: (st.drop 1).take treeCols ++ rs :: st.drop (treeCols + 1)

end Lvm6.Node.R14

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace Lvm6.V.T24

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V R9T24
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.KeccakGkr (Shape)

/-- The parent word-field normalization works at every GKR shape. -/
theorem tw_layerSh (sh : KShape) (logSteps step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (Lvm6.K.layer6Sh sh logSteps step c.dec) (fLayerSh sh logSteps step c) := by
  unfold Lvm6.K.layer6Sh fLayerSh
  refine tw_bind (tw_e2Reads _) fun product ↦ ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC46) fun s ↦ ?_)
  · have h : projectedF c.dec (product.map FE2.toE2) + iotaSF sh logSteps step c.dec * sumF c.dec.mu =
        FE2.toE2 (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
          iotaG sh logSteps step c.point c.W.rc * sumF c.mu) := by
      rw [iotaSF_eq, toE2_add', toE2_mul', toE2_sumF, ← coe_tE, map_projectedF tE _ c.dec rfl, map_iotaG]
      congr 3
      funext x
      exact (toE2_rc c.W x).symm
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · rw [← toE2_polyEvalF]
    refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp ↦ ?_
    refine twP_bind (tw_sumcheckPlainL gC3 4 _ vp.1) fun lv hlv ↦ ?_
    exact tw_layerTail c s vp.2 lv hlv

theorem tw_layersSh (sh : KShape) (logSteps : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    TwinF LClaim.dec (Lvm6.K.layers6Sh sh logSteps steps c.dec) (fLayersSh sh logSteps steps c)
  | [], _ => tw_pure rfl
  | step :: steps, c => tw_bind (tw_layerSh sh logSteps step c) fun c' ↦ tw_layersSh sh logSteps steps c'

theorem tw_vacRounds (g count : ℕ) : ∀ (n : ℕ) (claim : FE2),
    TwinP (fun r => r.1.length = n) scD (vacRoundsE2 g (FE2.toE2 claim) count n) (fVacRounds g claim count n)
  | 0, _ => twP_pure rfl rfl
  | n + 1, claim =>
    tw_bindG (f := fun _ => e2Sample g >>= fun _ => vacRoundsE2 g (FE2.toE2 claim) count n >>= fun res =>
        pure ((0 : E2) :: res.1, res.2))
      (tw_roundPoly count claim none) fun _ =>
      tw_bindG (f := fun _ => vacRoundsE2 g (FE2.toE2 claim) count n >>= fun res =>
          pure ((0 : E2) :: res.1, res.2))
        (tw_e2Sample g) fun _ =>
        twP_bind (tw_vacRounds g count n claim) fun res hres =>
          twP_pure (by simp only [scD, List.map_cons, FE2.toE2_zero]) (by simp only [List.length_cons, hres])

theorem tw_sumcheckVac (g count k m : ℕ) (claim : FE2) :
    TwinP (fun r => r.1.length = k + m) scD (sumcheckVacE2 g (FE2.toE2 claim) count k m)
      (fSumcheckVac g claim count k m) := by
  unfold sumcheckVacE2 fSumcheckVac
  refine twP_bind (tw_sumcheckPlainL g count k claim) fun a ha => ?_
  exact twP_bind (tw_vacRounds g count m a.2) fun b hb =>
    twP_pure (by simp only [scD, List.map_append]) (by simp only [List.length_append, ha, hb])

/-- K1b: `fLayerShK` is `layer6ShK`'s twin. -/
theorem tw_layerShK (sh : KShape) (logSteps step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (layer6ShK sh logSteps step c.dec) (fLayerShK sh logSteps step c) := by
  unfold layer6ShK fLayerShK
  refine tw_bind (tw_e2Reads _) fun product ↦ ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC46) fun s ↦ ?_)
  · have h : projectedF c.dec (product.map FE2.toE2) + iotaSF sh logSteps step c.dec * sumF c.dec.mu =
        FE2.toE2 (projectedF (⟨0, c.mu, [], []⟩ : KClaim FE2) product +
          iotaG sh logSteps step c.point c.W.rc * sumF c.mu) := by
      rw [iotaSF_eq, toE2_add', toE2_mul', toE2_sumF, ← coe_tE, map_projectedF tE _ c.dec rfl, map_iotaG]
      congr 3
      funext x
      exact (toE2_rc c.W x).symm
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · rw [← toE2_polyEvalF]
    refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp ↦ ?_
    refine twP_bind (tw_sumcheckVac gC3 4 8 3 vp.1) fun lv hlv ↦ ?_
    exact tw_layerTail c s vp.2 lv hlv

/-- K1b: `fTreeEnd6K` is `treeEnd6K`'s twin. -/
theorem tw_treeEnd6K (P : ℕ) (c : KClaimF) : TwinF EndOutF.dec (treeEnd6K P c.dec) (fTreeEnd6K P c) := by
  rw [treeEnd6K, ← toE2_treeV'F]
  refine twP_bind (tw_sumcheckVac gC2 3 8 3 _) fun lv _ => ?_
  refine tw_bind (tw_e2Reads 64) fun s => ?_
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · have h : multilinearEvalF c.dec.mu ((scD lv).1.take 4) * ∑ z ∈ Finset.range 64, Lvm6.K.treeWt (c.dec.point.getD P 0)
        (c.dec.point.getD (P - 1) 0) ((scD lv).1.getD 4 0) c.dec.weights ((scD lv).1.drop 5) z *
          (s.map FE2.toE2).getD z 0 = FE2.toE2 (multilinearEvalF c.mu (lv.1.take 4) * treeSumF P c lv.1 s) := by
      rw [toE2_mul', toE2_treeSumF, toE2_multilinearEvalF, List.map_take]
      all_goals rfl
    exact (Eq.congr_left h).trans (toE2_eq_iff _ _)
  · simp only [EndOutF.dec, scD, KClaimF.dec, List.map_append, List.map_take, List.map_drop, List.map_cons,
      List.map_nil, toE2_getD]

theorem fFirstSh_dec (sh : KShape) (inst seg lanes output : List FE2) (committed : FE2) :
    (fFirstSh sh inst seg lanes output committed).dec =
      firstClaimSF sh (inst.map FE2.toE2) (seg.map FE2.toE2) (lanes.map FE2.toE2) (output.map FE2.toE2)
        (FE2.toE2 committed) := by
  simp only [fFirstSh, LClaim.dec, WRep.dec, firstClaimSF, firstWArr_dec]
  simp only [← coe_tE, map_add, map_mul, map_getD, map_eqKernelF, map_dotF, List.map_take,
    List.map_drop, List.map_append]

theorem vf_bind_assoc {α β γ : Type} (p : VF α) (f : α → VF β) (g : β → VF γ) :
    VF.bind (VF.bind p f) g = VF.bind p (fun a ↦ VF.bind (f a) g) := by
  funext π tr
  simp only [VF.bind, Option.bind_assoc]

theorem vf_pure_bind {α β : Type} (a : α) (f : α → VF β) : VF.bind (VF.pure a) f = f a := rfl

/-- The tree step returns just the verifier-visible column and slice claims. -/
def treeCols24 (κ : ℕ) (h : Digest) (v : HeadV24) : List (List E2 × E2) :=
  (List.range 4).map (fun m ↦ (v.2.1 ++ [0] ++ bitsF m 6,
      v.2.2.1.getD m 0 + eqAtF v.2.1 0 * algebraMap K E2 (v.1.getD m 0))) ++
    (List.range 4).map (fun m ↦ (v.2.1 ++ [0] ++ bitsF (4 + m) 6, v.2.2.1.getD (4 + m) 0)) ++
    (List.range 4).map (fun m ↦ (bitsF 0 κ ++ bitsF (4 + m) 6, algebraMap K E2 (K.ofLane (dLane h m))))

def treeColsOut24 (κ : ℕ) (h : Digest) (t : TreeOut24) : Lvm6.TreeOut :=
  ⟨⟨t.en.pt, fun z ↦ t.en.s.getD z 0⟩, (treeCols24 κ h t.v).map fun (p, v) ↦ (fun q ↦ eqPt p q, v)⟩

def treeProgS24 (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VerifierProgram Lvm6.TreeOut :=
  if treeShapeOK24 sh && decide (sh.M = sh.logN + 7) && decide (4 ≤ sh.logN) && decide (sh.logN ≤ 28) then
    treeProg24 (sh.logN + 1) >>= fun out ↦ pure (treeColsOut24 (sh.logN + 1) x.h out)
  else VerifierProgram.fail

theorem tw_treeCols24 (κ : ℕ) (h : Digest) :
    TwinF TreeSF.dec (treeProg24 κ >>= fun t ↦ pure (treeColsOut24 κ h t))
      (VF.bind (fTreeProg24 κ) fun out ↦ VF.pure (toSF24 κ h out)) := by
  simp only [treeProg24, treeHeadProg24, bind_assoc, pure_bind, fTreeProg24, vf_bind_assoc, vf_pure_bind]
  refine tw_bind (tw_kReads 4) fun δ ↦ tw_bind (tw_gPoint _ _) fun ρ ↦ tw_bind (tw_e2Reads 8) fun dd ↦
    tw_bind (tw_e2Sample _) fun u ↦ tw_bind (tw_e2Reads 21) fun o' ↦ tw_bind (tw_gPoint _ _) fun lp ↦ ?_
  simp only [id]
  -- K1z: the first claim at `lp.take 2 ++ [0, 0, 0]` on both sides.
  have hstart := fFirstSh_dec Shape.tape (u :: ρ) [] (lp.take 2 ++ [0, 0, 0]) (oLowF u dd ++ o') 0
  simp only [List.map_cons, List.map_nil, List.map_append, List.map_take, map_oLowF, FE2.toE2_zero] at hstart
  rw [show firstClaim24 (δ, ρ.map FE2.toE2, dd.map FE2.toE2, FE2.toE2 u, o'.map FE2.toE2, lp.map FE2.toE2) =
    (fFirstSh Shape.tape (u :: ρ) [] (lp.take 2 ++ [0, 0, 0]) (oLowF u dd ++ o') 0).dec from hstart.symm]
  refine tw_bind (tw_layerShK Shape.tape κ 0 _) fun c0 ↦ ?_
  refine tw_bind (tw_layersSh Shape.tape κ (List.range' 1 23) c0) fun claim ↦ ?_
  rw [← toKF_dec claim]
  refine tw_bind (tw_treeEnd6K (κ - 4) (toKF claim)) fun en ↦ tw_pure ?_
  have hA : ∀ k : K, tE (algebraMap K FE2 k) = algebraMap K E2 k := toE2_algebraMap
  simp only [toSF24, TreeSF.dec, treeColsF24, treeColsOut24, treeCols24, EndOutF.dec, pcDec,
    List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil, ← coe_tE, map_add,
    map_mul, map_zero, map_eqAtF, map_getD, map_bitsF tE, hA]

theorem tw_treeProgS24 (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    TwinF TreeSF.dec (treeProgS24 sh x) (fTreeProgS24 sh x) := by
  unfold treeProgS24 fTreeProgS24
  split
  · exact tw_treeCols24 _ _
  · intro π tr
    rw [replayP_fail]
    exact Option.Rel.none

end Lvm6.V.T24

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace R9T24

open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm.E2V Lvm6.KPack Lvm6.QK
open Lvm6.K (gRho gU gSeg layer6Sh layers6Sh)
open Lvm6 (P18 Item rep rnd Follows opsOf opsOf_append)

variable (L : List Lvm6.V.Lev)

theorem fq_layer24 (κ step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = κ - 1 - 3) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = κ - 1 - 3)
      (layer6Sh Shape.tape κ step cl) (opsOf L (P18.layer (κ - 1))) := by
  rw [layer_items]
  simp only [opsOf_append]
  unfold layer6Sh layerTailE2N
  refine FollowsQ.bind (fq_e2Reads L 47) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    FollowsQ.bind (fq_e2Sample L _ 6) fun _ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 11 _) fun _ _ ↦ ?_
  exact FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ by simp only [hvp, hpt]

theorem fq_layers24 (κ : ℕ) : ∀ (steps : List ℕ) (cl : KClaim E2), cl.point.length = κ - 1 - 3 →
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = κ - 1 - 3) (layers6Sh Shape.tape κ steps cl)
      (opsOf L (rep steps.length (P18.layer (κ - 1))))
  | [], _, hpt => ⟨rfl, hpt⟩
  | s :: steps, cl, hpt => by
    rw [List.length_cons, rep_succ, opsOf_append]
    exact FollowsQ.bind (fq_layer24 L κ s cl hpt) fun c hc ↦ fq_layers24 κ steps c hc

theorem fq_vacRounds (g g' count : ℕ) (hc : 2 ≤ count) : ∀ (R : ℕ) (claim : E2),
    FollowsQ (fun res : List E2 × E2 ↦ res.1.length = R) (vacRoundsE2 g claim count R)
      (opsOf L (rep R (rnd (count - 1) g')))
  | 0, _ => ⟨rfl, rfl⟩
  | R + 1, claim => by
    rw [show rep (R + 1) (rnd (count - 1) g') = [.E (count - 1)] ++ ([.G g'] ++ rep R (rnd (count - 1) g'))
      from rfl, opsOf_append, opsOf_append]
    exact FollowsQ.bind (fq_roundNone L count hc claim) fun _ _ ↦ FollowsQ.bind (fq_e2Sample L g g') fun _ _ ↦
      (fq_vacRounds g g' count hc R _).bind_ret fun _ h ↦ by simp [h]

theorem fq_sumcheckVac (g g' count : ℕ) (hc : 2 ≤ count) (k m : ℕ) (claim : E2) :
    FollowsQ (fun res : List E2 × E2 ↦ res.1.length = k + m) (sumcheckVacE2 g claim count k m)
      (opsOf L (rep (k + m) (rnd (count - 1) g'))) := by
  unfold sumcheckVacE2
  rw [rep_addK, opsOf_append]
  exact FollowsQ.bind (fq_sumcheck L g g' count hc k claim) fun a ha ↦
    (fq_vacRounds L g g' count hc m _).bind_ret fun b hb ↦ by simp [ha, hb]

theorem fq_layer24K (κ step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = κ - 1 - 3) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = κ - 1 - 3)
      (layer6ShK Shape.tape κ step cl) (opsOf L (P18.layer (κ - 1))) := by
  rw [layer_items]
  simp only [opsOf_append]
  unfold layer6ShK layerTailE2N
  refine FollowsQ.bind (fq_e2Reads L 47) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    FollowsQ.bind (fq_e2Sample L _ 6) fun _ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheckVac L _ 2 4 (by norm_num) 8 3 _) fun _ _ ↦ ?_
  exact FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ by simp only [hvp, hpt]

theorem fq_treeEnd6K (P : ℕ) (claim : KClaim E2) :
    FollowsQ (fun _ ↦ True) (treeEnd6K P claim) (opsOf L (rep 11 (rnd 2 2)) ++ opsOf L [.E 64]) := by
  unfold treeEnd6K
  exact FollowsQ.bind (fq_sumcheckVac L _ 2 3 (by norm_num) 8 3 _) fun _ _ ↦
    (fq_e2Reads L 64).bind_nil fun _ _ ↦ fq_req_ret _ trivial

/-- The logical tree follows the exact R10 tree transcript. -/
theorem treeProg24_follows (κ : ℕ) (hκ : 2 ≤ κ) : Follows (treeProg24 κ) (opsOf L (treeItems24 κ)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  rw [show treeItems24 κ = [.K 4] ++ ([.G 5, .D (κ - 2)] ++ ([.E 8] ++ ([.G 1] ++
    ([.E 21] ++ ([.G 3, .D 4] ++ (P18.layer (κ - 1) ++ (rep 23 (P18.layer (κ - 1)) ++
      (rep 11 (rnd 2 2) ++ [.E 64])))))))) by
      simp only [treeItems24, headItems24, treeEndItems, List.append_assoc, List.cons_append, List.nil_append,
        show rep 24 (P18.layer (κ - 1)) = P18.layer (κ - 1) ++ rep 23 (P18.layer (κ - 1)) from rfl]]
  simp only [opsOf_append, treeProg24, treeHeadProg24, bind_assoc, pure_bind]
  refine FollowsQ.bind (fq_kReads L 4) fun δ _ ↦ FollowsQ.bind (fq_gPoint L _ 5 (κ - 2)) fun ρ hρ ↦
    FollowsQ.bind (fq_e2Reads L 8) fun dd _ ↦ FollowsQ.bind (fq_e2Sample L _ 1) fun u _ ↦
    FollowsQ.bind (fq_e2Reads L 21) fun o _ ↦ FollowsQ.bind (fq_gPoint L _ 3 4) fun lp _ ↦ ?_
  have hp : (firstClaim24 (δ, ρ, dd, u, o, lp)).point.length = κ - 1 - 3 := by
    simp only [firstClaim24, firstClaimSF, List.append_nil, List.length_drop, List.length_cons, hρ]
    omega
  refine FollowsQ.bind (fq_layer24K L κ 0 _ hp) fun c0 hc0 ↦ ?_
  refine FollowsQ.bind ((fq_layers24 L κ (List.range' 1 23) c0 hc0).congr (by rw [List.length_range'])) fun claim _ ↦ ?_
  exact (fq_treeEnd6K L _ claim).bind_ret fun _ _ ↦ trivial

theorem treeProg24_follows_native : Follows (treeProg24 18)
    (opsOf Lvm6.Node.R14.P17T24.levs (Lvm6.Node.R14.treePartT24 Lvm6.Node.R14.P17T24)) :=
  treeProg24_follows _ 18 (by decide)

end R9T24
