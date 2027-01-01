/-
  Wave 1A 1-rider-per-round Stage 2H Ride + FROB6 verifier program (`Lvm6.RideH1`).

  Defines the unified middle phase `rideBodyH1` (unpacked H(0) tree hosting `D = 3, S = 8` sponge +
  link + typed zerocheck/wiring/acc via 1-rider-per-round `runSegs`, followed by 4-round no-RMFE
  `treeEndFrob6` and `frobEnd6`), proves `Follows` against `midItemsH1`, `NoCommit`, and
  multiaffinity (`rideBodyH1_ma`).
-/
import Lvm6RideH1Alg
import Lvm6RideH1Sched
import Lvm6KLayerH
import Lvm6KS6
import Lvm6KMultiHead
import Lvm6SpProg
import Lvm6TyStmt
import Lvm6QKEndFrob6H
import Lvm6MultiaffPhases
import Lvm6MultiaffSponge

set_option autoImplicit false

namespace Lvm6.RideH1

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KPack Lvm6.KB Lvm6.FrobK Lvm6.QC.Frob6 Lvm6.AsmFrob6 Lvm6.QK.En.Frob6

/-! ## Rider state carried across segments -/

/-- State of all 8 riding sub-chains across the 24 tree layers. -/
structure RSt1 where
  τ : List E2 := []
  spR : List E2 := []
  spV : List E2 := []
  spSl : List E2 := []
  spCst : E2 := 0
  kchal : List E2 := []
  heldVal : Rider1 → E2 := fun _ ↦ 0
  heldPt : Rider1 → List E2 := fun _ ↦ []
  spCl : KClaim E2 := ⟨0, [], [], []⟩
  spOmPt : List E2 := []
  spCout : E2 := 0
  spFrob : BitClaim := ⟨[], [], 0⟩
  lkPt : List E2 := []
  lkVals : List E2 := []
  rx : List E2 := []
  abc : List E2 := []
  γ : E2 := 0
  ry : List E2 := []
  vs : List E2 := []
  rv : List E2 := []

def RSt1.setHeld (st : RSt1) (r : Rider1) (v : E2) (pt : List E2) : RSt1 :=
  { st with
    heldVal := fun r' ↦ if r' = r then v else st.heldVal r'
    heldPt := fun r' ↦ if r' = r then pt else st.heldPt r' }

/-- Initial claim value of rider `r` when starting at `k₀ = 0` (`heldVal r` when resuming at `k₀ > 0`). -/
def startVal (st : RSt1) (r : Rider1) (k₀ : ℕ) : E2 :=
  if k₀ > 0 then st.heldVal r
  else match r with
    | .spOut => st.spCst
    | .spL0 => st.spCl.value + iotaSB 12 0 st.spCl
    | .spL1 => st.spCl.value + iotaSB 12 1 st.spCl
    | .spL2 => st.spCl.value + iotaSB 12 2 st.spCl
    | .spEnd => st.spCl.value
    | .link => 0
    | .zc => 0
    | .wire => Ty.wBatchE st.γ st.abc

/-- Prefix of earlier challenges of rider `r` (`[]` when `k₀ = 0`). -/
def startPt (st : RSt1) (r : Rider1) (k₀ : ℕ) : List E2 :=
  if k₀ > 0 then st.heldPt r else []

/-- End program of rider `r` after its final round (`pt` = all `r.len` bound challenges):
reads end values/draws, returns `(endF, updatedState)` to split `v_host := v_comb + μ * endF`. -/
noncomputable def endProg1 (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
    (r : Rider1) (pt : List E2) (st : RSt1) : VerifierProgram (E2 × RSt1) :=
  match r with
  | .spOut =>
    e2Read >>= fun cout ↦
    pure (midWtB (st.spSl.take 3) (st.spSl.drop 3) pt * cout,
      { st with spOmPt := pt, spCout := cout })
  | .spL0 | .spL1 | .spL2 =>
    e2Reads 3 >>= fun t ↦
    e2Sample gC2 >>= fun beta ↦
    let pRow := pt.take 15
    let pPos := pt.drop 15
    let endF := eqPre st.spCl.point pRow *
      dotF ((eqKernelF pPos).take keccakBits) st.spCl.weights *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0)
    let nxt : KClaim E2 :=
      ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], pRow,
        linearTransposeF (batchWF pPos beta)⟩
    pure (endF, { st with spCl := nxt })
  | .spEnd =>
    e2Read >>= fun vSp ↦
    let bc : BitClaim :=
      ⟨st.spCl.point.take 12 ++ pt ++ bitsF 2 2,
        (List.range 64).map fun z ↦ spWtB (st.spCl.point.drop 12) st.spCl.weights pt z, vSp⟩
    pure (vSp, { st with spFrob := bc })
  | .link =>
    e2Reads 4 >>= fun vals ↦
    let endF := contShiftF contRows (st.kchal.take 12) pt * vals.getD 0 0 +
      eqEvalF (st.kchal.take 12) pt * (vals.getD 1 0 + vals.getD 2 0 + selXF 10 pt * vals.getD 3 0)
    pure (endF, { st with lkPt := pt, lkVals := vals })
  | .zc =>
    e2Reads 3 >>= fun v ↦
    e2Sample Ty.gGamma >>= fun γ ↦
    let endF := eqPre st.τ pt * (v.getD 0 0 * v.getD 1 0 + v.getD 2 0)
    pure (endF, { st with rx := pt, abc := v, γ := γ })
  | .wire =>
    e2Reads 4 >>= fun vs ↦
    e2Reads 4 >>= fun rv ↦
    Ty.accProgE Ti.Q Ti.lay acc.2 acc.1 (st.rx ++ pt) vs >>= fun _ ↦
    let endF := Ty.wGE st.γ vs * (sumF rv + Ty.virtE Ti pw pt)
    pure (endF, { st with ry := pt, vs := vs, rv := rv })

/-- Run a sequence of contiguous segments on a host stage (`count = c + 2`, degree `d = c + 1`, grind `2`).
Returns `(boundHostCoords, finalHostClaim, updatedRSt1)`. -/
noncomputable def runSegs (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
    (count g : ℕ) : List Seg → E2 → RSt1 → VerifierProgram (List E2 × E2 × RSt1)
  | [], cv, st => pure ([], cv, st)
  | .plain m :: rest, cv, st =>
    sumcheckE2 g cv count (List.replicate m none) >>= fun lv ↦
    runSegs Ti pw acc contRows count g rest lv.2 st >>= fun r ↦
    pure (lv.1 ++ r.1, r.2.1, r.2.2)
  | .ride r k₀ m false :: rest, cv, st =>
    e2Sample gC1 >>= fun μ ↦
    let v0 := cv + μ * startVal st r k₀
    sumcheckE2 g v0 count (List.replicate m none) >>= fun lv ↦
    e2Read >>= fun b ↦
    let st' := st.setHeld r b (startPt st r k₀ ++ lv.1)
    runSegs Ti pw acc contRows count g rest (lv.2 + μ * b) st' >>= fun res ↦
    pure (lv.1 ++ res.1, res.2.1, res.2.2)
  | .ride r k₀ m true :: rest, cv, st =>
    e2Sample gC1 >>= fun μ ↦
    let v0 := cv + μ * startVal st r k₀
    sumcheckE2 g v0 count (List.replicate m none) >>= fun lv ↦
    endProg1 Ti pw acc contRows r (startPt st r k₀ ++ lv.1) st >>= fun er ↦
    runSegs Ti pw acc contRows count g rest (lv.2 + μ * er.1) er.2 >>= fun res ↦
    pure (lv.1 ++ res.1, res.2.1, res.2.2)

/-- Layer 0 with `l0Plan` (`spOut` on the 8 usable cubic rounds, then 3 vacuous rounds and `layerTailT`). -/
noncomputable def layer0RH1 (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
    (claim : KClaim E2) (st : RSt1) : VerifierProgram (KClaim E2 × RSt1) :=
  packRoundsN gC3 claim.point (claim.value + iotaST 0 claim) >>= fun vp ↦
  runSegs Ti pw acc contRows 4 gC3 l0Plan vp.1 st >>= fun r1 ↦
  vacRoundsE2 gC3 r1.2.1 4 3 >>= fun r2 ↦
  layerTailT claim vp.2 (r1.1 ++ r2.1, r2.2) >>= fun c' ↦
  pure (c', r1.2.2)

/-- Ordinary H(0) layer `L ∈ 1..23` with `zPlan L` (6 cubic rounds) and `sPlan L` (3 quad rounds). -/
noncomputable def layerHRH1 (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
    (L : ℕ) (claim : KClaim E2) (st : RSt1) : VerifierProgram (KClaim E2 × RSt1) :=
  packRoundsN gC3 claim.point (claim.value + iotaST L claim) >>= fun vp ↦
  runSegs Ti pw acc contRows 4 gC3 (zPlan L) vp.1 st >>= fun rz ↦
  runSegs Ti pw acc contRows 3 gC2 (sPlan L) rz.2.1 rz.2.2 >>= fun rs ↦
  layerTailH claim vp.2 rz.1 (rs.1, rs.2.1) >>= fun c' ↦
  pure (c', rs.2.2)

/-- Ordinary H(0) layers `steps`, threading the host claim and `RSt1`. -/
noncomputable def layersHRH1 (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ) :
    List ℕ → KClaim E2 → RSt1 → VerifierProgram (KClaim E2 × RSt1)
  | [], claim, st => pure (claim, st)
  | L :: Ls, claim, st =>
    layerHRH1 Ti pw acc contRows L claim st >>= fun r ↦
    layersHRH1 Ti pw acc contRows Ls r.1 r.2

/-- Preamble reads & draws of all riders (`preRidersItems`). -/
def preRidersProg : VerifierProgram RSt1 :=
  e2Samples Ty.gTau Lvm.Typed.xVars >>= fun τ ↦
  e2Samples gC1 12 >>= fun spR ↦
  e2Reads 25 >>= fun spV ↦
  gPoint gSegB 7 >>= fun spSl ↦
  e2Read >>= fun spCst ↦
  e2Samples gC1 17 >>= fun kchal ↦
  let st0 : RSt1 :=
    { τ := τ
      spR := spR
      spV := spV
      spSl := spSl
      spCst := spCst
      kchal := kchal
      spCl := firstClaimB spR (spSl.take 3) (spSl.drop 3) spV spCst }
  pure st0

/-- Assemble the 46 stacked claims of tree (12), sponge (30), and typed (4) phases in FORMAT6 order. -/
def stackedClaimsH1 (h : RecursionFast.Digest) (Ti : Ty.TInst6)
    (δ : List K) (ρ dd : List E2) (u : E2) (o : List E2) (st : RSt1) : List StackClaim6 :=
  let trOut : K.TreeOut := ⟨δ, ρ, dd, u, o, ⟨[], ⟨0, [], [], []⟩⟩, ⟨[], [], []⟩⟩
  let treeSt : List StackClaim6 :=
    (K.treeCols 18 h trOut).map fun c ↦ (fun pt ↦ eqPt c.1 pt, c.2)
  let spHd : K.HeadOut := ⟨st.spSl, st.spCst, st.spCl, st.spOmPt, st.spCout⟩
  let spO : K.SpOut := (st.spR, st.spV, (spHd, ⟨[], [], []⟩))
  let lkO : Lvm6.SP.LinkOut := (st.kchal, (st.lkPt, 0), st.lkVals)
  let spSt : List StackClaim6 := (Lvm6.SP.spS spO lkO).claims
  let tySt : List StackClaim6 := Ty.claimsOnStack (Ty.typedClaimsE Ti st.ry st.rv)
  treeSt ++ spSt ++ tySt

theorem length_stackedClaimsH1 (h : RecursionFast.Digest) (Ti : Ty.TInst6)
    (δ : List K) (ρ dd : List E2) (u : E2) (o : List E2) (st : RSt1) :
    (stackedClaimsH1 h Ti δ ρ dd u o st).length = 46 := by
  simp [stackedClaimsH1, K.treeCols, Lvm6.SP.spS, Ty.claimsOnStack, Ty.typedClaimsE]

/-- Output of the pre-FROB6 ridden middle phase (everything before `frobEnd6`). -/
structure RidePreOut where
  δ : List K
  ρ : List E2
  dd : List E2
  u : E2
  o : List E2
  st : RSt1
  trBc : BitClaim
  spBc : BitClaim

/-- Pre-FROB6 ridden middle phase: tree head, rider preambles, 24 ridden H(0) tree layers,
and 4-round no-RMFE `treeEndFrob6`. -/
noncomputable def ridePrefixH1 (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (contRows : List ℕ) : VerifierProgram RidePreOut :=
  kReads 4 >>= fun δ ↦
  gPoint gRho 16 >>= fun ρ ↦
  e2Reads 8 >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦
  gPoint gSeg 4 >>= fun lanes ↦
  preRidersProg >>= fun st0 ↦
  let cl0 := firstClaimT (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLow u dd ++ o')
  layer0RH1 Ti pw acc contRows cl0 st0 >>= fun r0 ↦
  layersHRH1 Ti pw acc contRows (List.range' 1 23) r0.1 r0.2 >>= fun r23 ↦
  treeEndFrob6 18 r23.1 >>= fun trEn ↦
  pure ⟨δ, ρ, dd, u, oLow u dd ++ o', r23.2, ⟨trEn.pt, trEn.om, trEn.v⟩, r23.2.spFrob⟩

/-- **The unified Wave 1A middle body**: `ridePrefixH1` followed by `frobEnd6` (merging tree & sponge
into ONE Frobenius stack claim). Returns `(frobStackClaim, stackedClaims)`. -/
noncomputable def rideBodyH1 (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
    (h : RecursionFast.Digest) : VerifierProgram (StackClaim6 × List StackClaim6) :=
  ridePrefixH1 Ti pw acc contRows >>= fun p ↦
  frobEnd6 p.trBc.pt p.trBc.om p.trBc.v p.spBc.pt p.spBc.om p.spBc.v >>= fun fr ↦
  pure (fr.2.2, stackedClaimsH1 h Ti p.δ p.ρ p.dd p.u p.o p.st)

/-! ## Multiaffinity of `rideBodyH1` -/

theorem stackedClaimsH1_ma (M : ℕ) (h : RecursionFast.Digest) (Ti : Ty.TInst6)
    (δ : List K) (ρ dd : List E2) (u : E2) (o : List E2) (st : RSt1) :
    ∀ c ∈ stackedClaimsH1 h Ti δ ρ dd u o st, c.Multiaffine M := by
  intro c hc
  simp only [stackedClaimsH1, List.mem_append] at hc
  rcases hc with (ht | hs) | hty
  · exact eqClaims_multiaffine M _ c ht
  · simp only [Lvm6.SP.spS, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hs
    rcases hs with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
    · exact eqClaim_multiaffine _ _ _
    · exact eqClaim_multiaffine _ _ _
    all_goals
      refine IsMA.multiaffine ?_
      dsimp only [Lvm6.SP.cY, Lvm6.SP.cIn, Lvm6.SP.cM, Lvm6.SP.cX]
      exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  · simp only [Ty.claimsOnStack, Ty.typedClaimsE, List.mem_append, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with ⟨c', rfl | rfl, rfl⟩ | (rfl | rfl)
    · exact (isMA_above ⟨16, Ty.recOff⟩ (isMA_regClaimE _ _ _ _ _) M).multiaffine
    · exact (isMA_above ⟨16, Ty.recOff⟩ (isMA_regClaimE _ _ _ _ _) M).multiaffine
    · exact (isMA_regClaimE _ _ _ _ _ M).multiaffine
    · exact (isMA_regClaimE _ _ _ _ _ M).multiaffine

theorem rideBodyH1_ma (M : ℕ) (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2)
    (contRows : List ℕ) (h : RecursionFast.Digest) :
    RetAll (fun r : StackClaim6 × List StackClaim6 ↦
      r.1.Multiaffine M ∧ ∀ c ∈ r.2, c.Multiaffine M) (rideBodyH1 Ti pw acc contRows h) := by
  unfold rideBodyH1
  refine RetAll.bind (RetAll.of_forall (fun p ↦ ?_) _)
  exact RetAll.bind (RetAll.mono
    (fun fr hfr ↦ ⟨hfr, stackedClaimsH1_ma M h Ti p.δ p.ρ p.dd p.u p.o p.st⟩)
    (frobEnd6_ma M p.trBc p.spBc))

/-! ## `Follows` and `NoCommit` against `midItemsH1` -/

section Follows

variable (L : List V.Lev)

private theorem fq_of_follows {α : Type} :
    ∀ {p : VerifierProgram α} {os : List Op}, Follows p os → FollowsQ (fun _ ↦ True) p os
  | .ret _, _, h => ⟨h, trivial⟩
  | .fail, _, _ => trivial
  | .grind _ _, _, h => h.elim
  | .read _, _, h => ⟨h.1, fun x ↦ fq_of_follows (h.2 x)⟩
  | .sample _, _, h => ⟨h.1, fun c ↦ fq_of_follows (h.2 c)⟩
  | .commit _ _ _, _, h => ⟨h.1, fq_of_follows h.2⟩
  | .query _ _ _, _, h => ⟨h.1, fun r ↦ fq_of_follows (h.2 r)⟩

private theorem fq_e2Read : FollowsQ (fun _ ↦ True) e2Read [.rd] :=
  ⟨rfl, fun _ ↦ ⟨rfl, trivial⟩⟩

private theorem opsOf_rnd (d g : ℕ) :
    opsOf L (rnd d g) = List.replicate d .rd ++ [.rd, .smp] := by
  simp only [rnd, opsOf_cons', opsOf_nil, item_E, item_G, List.append_nil]

private theorem opsOf_sc (c g m : ℕ) :
    opsOf L (rep m (rnd (c + 1) g)) = scOps c m := by
  rw [opsOf_rep, opsOf_rnd]; rfl

private theorem fq_e2Samples (g : ℕ) : ∀ n,
    FollowsQ (fun _ ↦ True) (e2Samples g n) (opsOf L (rep n [.G g]))
  | 0 => ⟨rfl, trivial⟩
  | n + 1 => by
    show FollowsQ _ (e2Sample g >>= fun c ↦ e2Samples g n >>= fun cs ↦ pure (c :: cs))
      (opsOf L ([.G g] ++ rep n [.G g]))
    rw [opsOf_append, opsOf_cons', opsOf_nil, item_G, List.append_nil]
    exact (fq_e2Sample g).bind fun _ _ ↦ (fq_e2Samples g n).bind_pure fun _ _ ↦ trivial

private theorem fq_gPoint' (g n : ℕ) :
    FollowsQ (fun ps : List E2 ↦ ps.length = n + 1) (gPoint g n) (opsOf L [.G g, .D n]) := by
  have heq : opsOf L [.G g, .D n] = .rd :: .smp :: List.replicate n .smp := by
    simp only [opsOf_cons', opsOf_nil, item_G, item_D, List.append_nil, List.cons_append, List.nil_append]
  rw [heq]; exact fq_gPoint g n

private theorem fq_packRoundsN' (g : ℕ) (pt : List E2) (v : E2) :
    FollowsQ (fun r : E2 × List E2 ↦ r.2.length = pt.length)
      (packRoundsN g pt v) (opsOf L (rep pt.length (rnd 2 g))) := by
  have heq : opsOf L (rep pt.length (rnd 2 g)) = prOps pt.length := by
    rw [opsOf_rep, opsOf_rnd]; rfl
  rw [heq]; exact fq_packRoundsN g pt v

private theorem fq_sumcheck_plain (c g m : ℕ) (v : E2) :
    FollowsQ (fun _ ↦ True) (sumcheckE2 g v (c + 2) (List.replicate m none))
      (opsOf L (rep m (rnd (c + 1) g))) := by
  rw [opsOf_sc]
  exact fq_sumcheckE2 g c m v

private theorem fq_accProgE (Ti : Ty.TInst6) (yIn : E2) (a rxy vs : List E2) :
    FollowsQ (fun _ ↦ True) (Ty.accProgE Ti.Q Ti.lay yIn a rxy vs)
      (opsOf L [.G 1, .G 1, .E 44, .G 6]) := by
  unfold Ty.accProgE
  have h1 : opsOf L [.G 1, .G 1, .E 44, .G 6] =
      opsOf L (rep 2 [.G 1]) ++ (List.replicate 44 .rd ++ ([.rd, .smp] ++ [])) := by
    have hrep : rep 2 [.G 1] = [.G 1, .G 1] := rfl
    rw [hrep]
    simp only [opsOf_cons', opsOf_nil, item_G, item_E, List.append_nil, List.cons_append,
      List.nil_append]
  rw [h1]
  exact (fq_e2Samples L 1 2).bind fun _ _ ↦
    (fq_e2Reads 44).bind fun _ _ ↦
      (fq_e2Sample 6).bind fun _ _ ↦
        fq_require _

private theorem fq_endProg1 (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
    (r : Rider1) (pt : List E2) (st : RSt1) :
    FollowsQ (fun _ ↦ True) (endProg1 Ti pw acc contRows r pt st) (opsOf L r.endItems) := by
  cases r <;> unfold endProg1 Rider1.endItems
  · rw [opsOf_cons', opsOf_nil, item_E, List.append_nil]
    exact fq_e2Read.bind_pure fun _ _ ↦ trivial
  · rw [opsOf_cons', opsOf_cons', opsOf_nil, item_E, item_G, List.append_nil]
    exact (fq_e2Reads 3).bind fun _ _ ↦ (fq_e2Sample gC2).bind_pure fun _ _ ↦ trivial
  · rw [opsOf_cons', opsOf_cons', opsOf_nil, item_E, item_G, List.append_nil]
    exact (fq_e2Reads 3).bind fun _ _ ↦ (fq_e2Sample gC2).bind_pure fun _ _ ↦ trivial
  · rw [opsOf_cons', opsOf_cons', opsOf_nil, item_E, item_G, List.append_nil]
    exact (fq_e2Reads 3).bind fun _ _ ↦ (fq_e2Sample gC2).bind_pure fun _ _ ↦ trivial
  · rw [opsOf_cons', opsOf_nil, item_E, List.append_nil]
    exact fq_e2Read.bind_pure fun _ _ ↦ trivial
  · rw [opsOf_cons', opsOf_nil, item_E, List.append_nil]
    exact (fq_e2Reads 4).bind_pure fun _ _ ↦ trivial
  · rw [opsOf_cons', opsOf_cons', opsOf_nil, item_E, item_G, List.append_nil]
    exact (fq_e2Reads 3).bind fun _ _ ↦ (fq_e2Sample Ty.gGamma).bind_pure fun _ _ ↦ trivial
  · have hW : opsOf L [.E 4, .E 4, .G 1, .G 1, .E 44, .G 6] =
        List.replicate 4 .rd ++ (List.replicate 4 .rd ++ opsOf L [.G 1, .G 1, .E 44, .G 6]) := by
      simp only [opsOf_cons', item_E]
    rw [hW]
    exact (fq_e2Reads 4).bind fun _ _ ↦
      (fq_e2Reads 4).bind fun _ _ ↦
        (fq_accProgE L Ti acc.2 acc.1 (st.rx ++ pt) _).bind_pure fun _ _ ↦ trivial

private theorem fq_runSegs (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
    (c : ℕ) : ∀ (ss : List Seg) (cv : E2) (st : RSt1),
    FollowsQ (fun _ ↦ True) (runSegs Ti pw acc contRows (c + 2) 2 ss cv st)
      (opsOf L (segsItems (c + 1) ss))
  | [], _, _ => ⟨rfl, trivial⟩
  | .plain m :: rest, cv, st => by
    simp only [segsItems, List.flatMap_cons, segItems, opsOf_append, runSegs]
    exact (fq_sumcheck_plain L c 2 m cv).bind fun lv _ ↦
      (fq_runSegs Ti pw acc contRows c rest lv.2 st).bind_pure fun _ _ ↦ trivial
  | .ride r k₀ m false :: rest, cv, st => by
    simp only [segsItems, List.flatMap_cons, segItems, opsOf_append, opsOf_cons', opsOf_nil,
      item_G, item_E, List.append_nil, runSegs]
    exact ((fq_e2Sample gC1).bind fun μ _ ↦
      (fq_sumcheck_plain L c 2 m (cv + μ * startVal st r k₀)).bind fun lv _ ↦
        fq_e2Read.bind fun b _ ↦
          (fq_runSegs Ti pw acc contRows c rest _ _).bind_pure fun _ _ ↦ trivial).cast
      (by simp only [segsItems, List.replicate_one, List.append_assoc])
  | .ride r k₀ m true :: rest, cv, st => by
    simp only [segsItems, List.flatMap_cons, segItems, opsOf_append, opsOf_cons', opsOf_nil,
      item_G, List.append_nil, runSegs]
    exact ((fq_e2Sample gC1).bind fun μ _ ↦
      (fq_sumcheck_plain L c 2 m (cv + μ * startVal st r k₀)).bind fun lv _ ↦
        (fq_endProg1 L Ti pw acc contRows r _ st).bind fun er _ ↦
          (fq_runSegs Ti pw acc contRows c rest _ _).bind_pure fun _ _ ↦ trivial).cast
      (by simp only [segsItems, List.append_assoc])

private theorem fq_preRiders :
    FollowsQ (fun _ ↦ True) preRidersProg (opsOf L preRidersItems) := by
  unfold preRidersProg preRidersItems
  have hOps : opsOf L (rep 20 [.G 1] ++ (rep 12 [.G 1] ++ [.E 25]) ++ [.G 4, .D 7, .E 1] ++ rep 17 [.G 1]) =
      opsOf L (rep 20 [.G 1]) ++ (opsOf L (rep 12 [.G 1]) ++ (List.replicate 25 .rd ++
        (opsOf L [.G 4, .D 7] ++ ([.rd] ++ opsOf L (rep 17 [.G 1]))))) := by
    have hE25 : opsOf L [.E 25] = List.replicate 25 .rd := by
      simp only [opsOf_cons', opsOf_nil, item_E, List.append_nil]
    have hG4 : opsOf L [.G 4, .D 7, .E 1] = opsOf L [.G 4, .D 7] ++ [.rd] := by
      simp only [opsOf_cons', opsOf_nil, item_G, item_D, item_E, List.replicate_one,
        List.append_nil, List.append_assoc]
    simp only [opsOf_append, hE25, hG4, List.append_assoc]
  rw [hOps]
  exact (fq_e2Samples L Ty.gTau 20).bind fun _ _ ↦
    (fq_e2Samples L gC1 12).bind fun _ _ ↦
      (fq_e2Reads 25).bind fun _ _ ↦
        (fq_gPoint' L gSegB 7).bind fun _ _ ↦
          fq_e2Read.bind fun _ _ ↦
            (fq_e2Samples L gC1 17).bind_pure fun _ _ ↦ trivial

private theorem fq_layerTailH (claim : KClaim E2) (point pHi : List E2) (lv : List E2 × E2) (n : ℕ)
    (hp : point.length = n) :
    FollowsQ (fun c' : KClaim E2 ↦ c'.point.length = n)
      (layerTailH claim point pHi lv) (List.replicate 2 .rd ++ [.rd, .smp]) := by
  unfold layerTailH
  exact (fq_e2Reads 2).bind fun _ _ ↦ (fq_e2Sample gC2).bind_pure fun _ _ ↦ hp

private theorem fq_layer0RH1 (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
    (cl : KClaim E2) (hcl : cl.point.length = 18) (st : RSt1) :
    FollowsQ (fun r : KClaim E2 × RSt1 ↦ r.1.point.length = 18)
      (layer0RH1 Ti pw acc contRows cl st) (opsOf L (layerItemsH1 0)) := by
  unfold layer0RH1 layerItemsH1
  simp only [↓reduceIte, opsOf_append]
  have ht : opsOf L [.E 3, .G 2] = List.replicate 3 .rd ++ [.rd, .smp] := by
    simp only [opsOf_cons', opsOf_nil, item_E, item_G, List.append_nil]
  rw [ht, opsOf_sc L 2 2 3]
  have hlen : rep 18 (rnd 2 2) = rep cl.point.length (rnd 2 gC3) := by rw [hcl]
  rw [hlen]
  exact ((fq_packRoundsN' L gC3 cl.point _).bind fun vp hvp ↦
    (fq_runSegs L Ti pw acc contRows 2 l0Plan vp.1 st).bind fun r1 _ ↦
      (fq_vacRoundsE2 gC3 2 r1.2.1 3).bind fun r2 _ ↦
        (fq_layerTail cl vp.2 (r1.1 ++ r2.1, r2.2) 18 (hvp.trans hcl)).bind_pure fun c' hc' ↦ hc').cast
    (by simp only [List.append_assoc])

private theorem fq_layerHRH1 (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
    (k : ℕ) (hk : k ≠ 0) (cl : KClaim E2) (hcl : cl.point.length = 18) (st : RSt1) :
    FollowsQ (fun r : KClaim E2 × RSt1 ↦ r.1.point.length = 18)
      (layerHRH1 Ti pw acc contRows k cl st) (opsOf L (layerItemsH1 k)) := by
  unfold layerHRH1 layerItemsH1
  simp only [hk, ↓reduceIte, opsOf_append]
  have ht : opsOf L [.E 2, .G 2] = List.replicate 2 .rd ++ [.rd, .smp] := by
    simp only [opsOf_cons', opsOf_nil, item_E, item_G, List.append_nil]
  rw [ht]
  have hlen : rep 18 (rnd 2 2) = rep cl.point.length (rnd 2 gC3) := by rw [hcl]
  rw [hlen]
  exact ((fq_packRoundsN' L gC3 cl.point _).bind fun vp hvp ↦
    (fq_runSegs L Ti pw acc contRows 2 (zPlan k) vp.1 st).bind fun rz _ ↦
      (fq_runSegs L Ti pw acc contRows 1 (sPlan k) rz.2.1 rz.2.2).bind fun rs _ ↦
        (fq_layerTailH cl vp.2 rz.1 (rs.1, rs.2.1) 18 (hvp.trans hcl)).bind_pure fun c' hc' ↦ hc').cast
    (by simp only [List.append_assoc])

private theorem fq_layersHRH1 (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ) :
    ∀ (ks : List ℕ), (∀ k ∈ ks, k ≠ 0) → ∀ (cl : KClaim E2), cl.point.length = 18 → ∀ (st : RSt1),
    FollowsQ (fun r : KClaim E2 × RSt1 ↦ r.1.point.length = 18)
      (layersHRH1 Ti pw acc contRows ks cl st) (opsOf L (ks.flatMap layerItemsH1))
  | [], _, _, hcl, _ => ⟨rfl, hcl⟩
  | k :: ks, hks, cl, hcl, st => by
    rw [List.flatMap_cons, opsOf_append, layersHRH1]
    exact (fq_layerHRH1 L Ti pw acc contRows k (hks k (by simp)) cl hcl st).bind fun r hr ↦
      fq_layersHRH1 Ti pw acc contRows ks (fun j hj ↦ hks j (by simp [hj])) r.1 hr r.2

private theorem fq_treeEndFrob6 (cl : KClaim E2) :
    FollowsQ (fun _ ↦ True) (treeEndFrob6 18 cl) (opsOf L (rep 4 (rnd 2 2))) := by
  unfold treeEndFrob6
  exact (fq_sumcheck_plain L 1 gC2 4 _).bind_pure fun _ _ ↦ trivial

/-- **`rideBodyH1` follows `midItemsH1`.** -/
theorem rideBodyH1_follows (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
    (h : RecursionFast.Digest) :
    Follows (rideBodyH1 Ti pw acc contRows h) (opsOf L midItemsH1) := by
  have hL : (List.range 24).flatMap layerItemsH1 =
      layerItemsH1 0 ++ (List.range' 1 23).flatMap layerItemsH1 := by
    rw [show List.range 24 = 0 :: List.range' 1 23 from by decide, List.flatMap_cons]
  have hHead : opsOf L treeHeadItems =
      List.replicate 4 .rd ++ (opsOf L [.G 5, .D 16] ++ (List.replicate 8 .rd ++
        ([.rd, .smp] ++ (List.replicate 21 .rd ++ opsOf L [.G 3, .D 4])))) := by
    simp only [treeHeadItems, opsOf_cons', opsOf_nil, item_K, item_G, item_D, item_E,
      List.append_nil, List.append_assoc]
  have hne : ∀ k ∈ List.range' 1 23, k ≠ 0 := by decide
  have hf_frob : ∀ (tr sp : BitClaim), FollowsQ (fun _ ↦ True)
      (frobEnd6 tr.pt tr.om tr.v sp.pt sp.om sp.v) (opsOf L frobEndItems) :=
    fun tr sp ↦ fq_of_follows (frobEnd6_follows L tr sp)
  have hfqPre : FollowsQ (fun _ ↦ True) (ridePrefixH1 Ti pw acc contRows)
      (opsOf L (treeHeadItems ++ preRidersItems ++ ((List.range 24).flatMap layerItemsH1) ++
        rep 4 (rnd 2 2))) := by
    unfold ridePrefixH1
    rw [hL]
    simp only [opsOf_append, hHead]
    exact ((fq_kReads 4).bind fun _ _ ↦
      (fq_gPoint' L 5 16).bind fun ρ hρ ↦
        (fq_e2Reads 8).bind fun _ _ ↦
          (fq_e2Sample gU).bind fun u _ ↦
            (fq_e2Reads 21).bind fun _ _ ↦
              (fq_gPoint' L 3 4).bind fun _ _ ↦
                (fq_preRiders L).bind fun st0 _ ↦
                  (fq_layer0RH1 L Ti pw acc contRows _ (by simp [firstClaimT, hρ]) st0).bind fun r0 hr0 ↦
                    (fq_layersHRH1 L Ti pw acc contRows (List.range' 1 23) hne r0.1 hr0 r0.2).bind fun r23 _ ↦
                      (fq_treeEndFrob6 L r23.1).bind_pure fun _ _ ↦ trivial).cast
      (by simp only [List.append_assoc])
  have hfq : FollowsQ (fun _ ↦ True) (rideBodyH1 Ti pw acc contRows h) (opsOf L midItemsH1) := by
    unfold rideBodyH1 midItemsH1
    rw [opsOf_append]
    exact hfqPre.bind fun p _ ↦ (hf_frob p.trBc p.spBc).bind_pure fun _ _ ↦ trivial
  exact hfq.follows

/-- No operation in `midItemsH1` is a commitment. -/
theorem midItemsH1_noCap : ∀ ht w, Op.cap ht w ∉ opsOf [] midItemsH1 := by
  have h : (opsOf [] midItemsH1).all (fun o ↦ match o with | .cap _ _ => false | _ => true) = true := by
    decide +kernel
  intro ht w hm
  have := (List.all_eq_true.mp h) (.cap ht w) hm
  simp at this

/-- **`rideBodyH1` commits nothing.** -/
theorem rideBodyH1_noCommit (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (contRows : List ℕ)
    (h : RecursionFast.Digest) :
    Lvm6.Stmt.noCommit (rideBodyH1 Ti pw acc contRows h) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits
    ((rideBodyH1_follows [] Ti pw acc contRows h).noCommit midItemsH1_noCap) hr

end Follows

end Lvm6.RideH1
