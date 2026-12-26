import FourCheckpointSwitch
import SixCheckpointFastTerminal

set_option autoImplicit false

namespace Lvm6.KBB.Four.Fast
open LeanVM.Parameters Lvm Lvm.E2V Lvm6.V Lvm6.Subfield32.Fast Finset

def columnWeight (r : List FE2) (s : ℕ) (w : ℕ → FE2) (X : List FE2) : FE2 :=
  ∑ l ∈ range 25, w l * physicalLane r s l X

def stateDot (rows : StateRows) (high : Array FE2) (part : StatePart) (slot : ℕ) : FE2 :=
  m2B (high.getD (slot/8) 0) ((rows.read part).getD (slot%8) 0)

def segmentDot (s : ℕ) (r lo hi : List FE2) (poly high : Array FE2) (rows : StateRows)
    (w : ℕ → FE2) : FE2 :=
  if s=4 then
    (rowSum 25 fun l => m2U (w l)
      (stateDot rows high .output (200+l) + stateDot rows high .shifted l)) +
    m2B (halfSelHi r hi) (messageDot (r.take 12) lo poly w)
  else rowSum 25 fun l => m2U (w l) (stateDot rows high .checkpoint (25*s+l))

private theorem stateDot_eq (r lo hi s : List FE2) (part : StatePart) (slot : ℕ) (hs : slot<225)
    (hr : r.length=13) (hlo : lo.length=8) (hhi : hi.length=6) :
    stateDot (pointRows r lo (pushSA s.toArray)) (eqKernelAFB hi) part slot =
      dot8 (stateWeight part slot r) lo hi s := by
  rw [← stateTerminal _ _ hs _ _ _ _ hr hlo]
  unfold stateDot
  rw [eqAtFB_eq,eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (by rw [hhi]; omega)]

private theorem messages_eq (r : List FE2) (w : ℕ → FE2) (X : List FE2) :
    (∑ l ∈ range 25, w l * (if l<17 then messageLane r l X else 0)) = streamWeight r w X := by
  rw [show 25=17+8 from rfl,sum_range_add]
  rw [sum_eq_zero (s := range 8) (fun l _ => by rw [if_neg (by omega),mul_zero]),add_zero]
  have peel : (∑ l ∈ range 17, w l * (if l<17 then messageLane r l X else 0)) =
      ∑ l ∈ range 17, w l * messageLane r l X := by
    exact sum_congr rfl fun l hl => by rw [if_pos (mem_range.mp hl)]
  rw [peel]
  unfold messageLane streamWeight
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun l _ => ?_
  ring

theorem segmentDot_eq (idx : ℕ) (hidx : idx<5) (r lo hi s : List FE2) (w : ℕ → FE2)
    (hr : r.length=13) (hlo : lo.length=8) (hhi : hi.length=6) :
    segmentDot idx r lo hi s.toArray (eqKernelAFB hi) (pointRows r lo (pushSA s.toArray)) w =
      dot8 (columnWeight r idx w) lo hi s := by
  unfold segmentDot columnWeight
  simp only [rowSum_eq, fin_m2U]
  by_cases hv : idx=4
  swap
  · simp only [hv,ite_false,sumRangeFE2_eq,m2B_mul,physicalLane,dot8_finsum,dot8_mul_left]
    exact sum_congr rfl fun l hl => congrArg (w l * ·)
      (stateDot_eq _ _ _ _ _ _ (by have := mem_range.mp hl; omega) hr hlo hhi)
  have he (X : List FE2) : ∑ l ∈ range 25, w l * physicalLane r idx l X =
      (∑ l ∈ range 25, w l * (stateWeight .output (200+l) r X + stateWeight .shifted l r X)) +
        streamWeight r w X := by
    simp only [physicalLane,hv,ite_true,mul_add,sum_add_distrib,messages_eq]
  rw [funext he,dot8_add,if_pos hv,messageTerminal r lo hi s w hr hlo]
  simp only [sumRangeFE2_eq,m2B_mul,dot8_finsum,dot8_mul_left,dot8_add]
  apply congrArg (· + _)
  refine sum_congr rfl fun l hl => congrArg (w l * ·) ?_
  have hl' := mem_range.mp hl
  rw [stateDot_eq _ _ _ _ _ _ (by omega) hr hlo hhi,stateDot_eq _ _ _ _ _ _ (by omega) hr hlo hhi]

open Lvm6.FrobK

/-- Both transported vectors live on the same row and segment point. -/
structure EndF where
  point : List FE2
  forward : Array FE2
  backward : Array FE2
  direct : Array FE2
  value : FE2

def EndF.dec (p : EndF) : Boundary :=
  ⟨p.point.map FE2.toE2,⟨p.forward.toList.map FE2.toE2,p.backward.toList.map FE2.toE2,
    p.direct.toList.map FE2.toE2⟩,p.value.toE2⟩

private theorem decSum {ι : Type} (I : Finset ι) (f : ι → FE2) :
    (∑ i ∈ I, f i).toE2 = ∑ i ∈ I, (f i).toE2 := map_sum tE f I

theorem physicalLane_dec (r X : List FE2) (s l : ℕ) :
    (physicalLane r s l X).toE2 = physicalLane (r.map FE2.toE2) s l (X.map FE2.toE2) := by
  have st (part : StatePart) (b : ℕ) : (stateWeight part b r X).toE2 =
      stateWeight part b (r.map FE2.toE2) (X.map FE2.toE2) := by
    unfold stateWeight
    rw [decSum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp only [toE2_eqAtF,toE2_mul',toE2_zero']
  have msg : (messageLane r l X).toE2 = messageLane (r.map FE2.toE2) l (X.map FE2.toE2) := by
    simp only [messageLane,decSum,toE2_mul',toE2_eqAtF,List.map_take,List.map_cons,List.map_nil,toE2_getD]
  unfold physicalLane
  split_ifs <;> simp only [toE2_add',st,msg,toE2_zero']

def coeff (U : Array (Array FE2)) (k l : ℕ) : FE2 := (U.getD l #[]).getD k 0

theorem coeff_dec (weights : Array FE2) {k l : ℕ} (hk : k<64) (hl : l<25) :
    (coeff (pairedTable weights) k l).toE2 =
      ups (fun z => (weights.toList.map FE2.toE2).getD (64*l+z) 0) k := by
  rw [coeff,pairedCoefficient _ hl hk,toE2_upsF_getD _ k hk]
  unfold ups upsT
  refine sum_congr rfl fun z hz => ?_
  have hz' := mem_range.mp hz
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hz',Option.map_some,Option.getD_some]
  congr 2
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_map] using toE2_arr_getD weights (64*l+z)

/-- All 64 conjugates, sharing squarings across the row and segment coordinates. -/
def pointPowers : ℕ → List FE2 → List (List FE2)
  | 0, _ => []
  | n+1, p => p :: pointPowers n (p.map squareF)

private theorem powersLength (n : ℕ) (p : List FE2) : (pointPowers n p).length = n := by
  induction n generalizing p <;> simp [pointPowers, *]

theorem powersAt : ∀ (n : ℕ) (p : List FE2) {k : ℕ}, k<n →
    (pointPowers n p).getD k [] = p.map (frobFE2 k)
  | 0,_,_,h => (by omega)
  | n+1,p,0,_ => by simp [pointPowers,frobFE2]
  | n+1,p,k+1,h => by
    rw [pointPowers,List.getD_cons_succ, powersAt n _ (by omega)]
    simp only [List.map_map]; exact List.map_congr_left fun x _ => by simp [Function.comp_def,squareF_eq,frobFE2]

def singleSide (off : ℕ) (row seg : List FE2) (U : Array (Array FE2)) (k : ℕ) (X : List FE2) : FE2 :=
  ∑ m ∈ range 4, seg.getD m 0 * columnWeight row (m+off) (coeff U k) X

def sideDot (off : ℕ) (row seg lo hi : List FE2) (poly high : Array FE2) (rows : StateRows)
    (U : Array (Array FE2)) (k : ℕ) : FE2 :=
  sumRangeFE2 4 fun m => m2B (seg.getD m 0)
    (segmentDot (m+off) row lo hi poly high rows (coeff U k))

theorem sideDot_eq (off : ℕ) (ho : off≤1) (r seg lo hi s : List FE2) (U : Array (Array FE2)) (k : ℕ)
    (hr : r.length=13) (hlo : lo.length=8) (hhi : hi.length=6) :
    sideDot off r seg lo hi s.toArray (eqKernelAFB hi) (pointRows r lo (pushSA s.toArray)) U k =
      dot8 (singleSide off r seg U k) lo hi s := by
  unfold sideDot singleSide
  simp only [sumRangeFE2_eq,m2B_mul,dot8_finsum,dot8_mul_left]
  exact sum_congr rfl fun m hm => congrArg (seg.getD m 0 * ·)
    (segmentDot_eq _ (by have := mem_range.mp hm; omega) _ _ _ _ _ hr hlo hhi)

def segValues (p : List FE2) := (List.range 4).map (eqAtFB ((p.drop 13).take 2))

private theorem segDec (p : List FE2) (k m : ℕ) (hm : m<4) :
    (((segValues p).map (frobFE2 k)).getD m 0).toE2 =
      frobE2 k (eqAtF (((p.map FE2.toE2).drop 13).take 2) m) := by
  simp only [segValues,List.map_map,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range hm,Option.map_some,Option.getD_some,Function.comp_apply,
    eqAtFB_eq,toE2_frobFE2,toE2_eqAtF,List.map_take,List.map_drop]

private theorem rowDec (p : List FE2) (k : ℕ) :
    (((p.take 13).map (frobFE2 k)).map FE2.toE2) = (((p.map FE2.toE2).take 13).map (frobE2 k)) := by
  rw [← List.map_take,List.map_map,List.map_map]
  exact List.map_congr_left fun x _ => toE2_frobFE2 k x

theorem singleSide_dec (off : ℕ) (p : List FE2) (weights : Array FE2) {k : ℕ} (hk : k<64) (X : List FE2) :
    (singleSide off ((p.take 13).map (frobFE2 k)) ((segValues p).map (frobFE2 k))
      (pairedTable weights) k X).toE2 =
        physicalSide off (p.map FE2.toE2) (weights.toList.map FE2.toE2) k (X.map FE2.toE2) := by
  unfold singleSide physicalSide columnWeight
  simp only [decSum,toE2_mul',mul_sum]
  refine sum_congr rfl fun m hm => sum_congr rfl fun l hl => ?_
  rw [segDec p k m (mem_range.mp hm),coeff_dec _ hk (mem_range.mp hl),physicalLane_dec,rowDec]
  simp only [laneFactor,mul_assoc]

def endpointFn (p : EndF) (cf : List FE2) (X : List FE2) : FE2 :=
  let r := pointPowers 64 (p.point.take 13)
  let seg := pointPowers 64 (segValues p.point)
  let A := pairedTable p.forward
  let B := pairedTable p.backward
  ∑ k ∈ range 64, cf.getD k 0 *
    (singleSide 0 (r.getD k []) (seg.getD k []) A k X +
      singleSide 1 (r.getD k []) (seg.getD k []) B k X)

theorem endpointFn_dec (p : EndF) (cf : List FE2) (X : List E2) :
    (endpointFn p cf (X.map FE2.ofE2)).toE2 =
      ∑ k ∈ range 64, (cf.getD k 0).toE2 * (physicalBundle p.dec).C k X := by
  unfold endpointFn
  rw [decSum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [powersAt _ _ hk',powersAt _ _ hk',toE2_mul',toE2_add',singleSide_dec 0 _ _ hk',
    singleSide_dec 1 _ _ hk',map_toE2_ofE2]
  rfl

/-- All segment and lane weights share the row contraction at each conjugate. -/
def endpointDot (p : EndF) (cf lo hi : List FE2) (s : Array FE2) : FE2 :=
  let r := (pointPowers 64 (p.point.take 13)).toArray
  let seg := (pointPowers 64 (segValues p.point)).toArray
  let A := pairedTable p.forward
  let B := pairedTable p.backward
  let high := eqKernelAFB hi
  let poly := pushSA s
  sumRangeFE2 64 fun k =>
    let row := r.getD k []
    let e := seg.getD k []
    let rows := pointRows row lo poly
    m2B (cf.getD k 0) (sideDot 0 row e lo hi s high rows A k +
      sideDot 1 row e lo hi s high rows B k)

theorem endpointDot_eq (p : EndF) (cf lo hi s : List FE2) (hp : p.point.length=16)
    (hlo : lo.length=8) (hhi : hi.length=6) :
    endpointDot p cf lo hi s.toArray = dot8 (endpointFn p cf) lo hi s := by
  unfold endpointDot endpointFn
  simp only [sumRangeFE2_eq,m2B_mul,dot8_finsum,dot8_mul_left,dot8_add,
    Array.getD_eq_getD_getElem?,List.getElem?_toArray,← List.getD_eq_getElem?_getD]
  refine sum_congr rfl fun k hk => congrArg (cf.getD k 0 * ·) ?_
  have hk' := mem_range.mp hk
  have hr : ((pointPowers 64 (p.point.take 13)).getD k []).length = 13 := by
    rw [powersAt _ _ hk']; simp [hp]
  rw [sideDot_eq 0 (by decide) _ _ _ _ _ _ _ hr hlo hhi,
    sideDot_eq 1 (by decide) _ _ _ _ _ _ _ hr hlo hhi]


open Lvm6.PhB Lvm6.Ring Lvm6.ProgB

/-- The two sources of the merged claim use the same six halving rounds. -/
def mergedClaim (p : EndF) (w : BitClaimF) (mu : FE2) (rl : List (FE2 × FE2)) : FClaim :=
  let cf := cfListF (rl.map Prod.snd)
  ⟨fun X => endpointFn p cf X + ringWFn w.pt (planeCoefsF w.om mu cf) X,
    valFoldF 64 rl (p.value + mu * w.v)⟩

theorem mergedClaim_dec (p : EndF) (w : BitClaimF) (mu : FE2) (rl : List (FE2 × FE2))
    (hrl : rl.length = 6) :
    (mergedClaim p w mu rl).dec = frobClaimFour p.dec w.dec mu.toE2
      (rl.map fun pair => (pair.1.toE2, pair.2.toE2)) := by
  let R := rl.map fun pair => (pair.1.toE2, pair.2.toE2)
  have hr : R.map Prod.snd = (rl.map Prod.snd).map FE2.toE2 := by simp [R,List.map_map,Function.comp_def]
  have hl : (rl.map Prod.snd).length = 6 := by simp [hrl]
  have hc : (cfListF (rl.map Prod.snd)).length = 64 := by rw [cfListF_length,hl]; rfl
  have hn : (FrobB.merge mu.toE2 (physicalBundle p.dec) (bundleOf w.dec)).n = 2 ^ R.length := by
    simp only [R,List.length_map,hrl]; rfl
  unfold frobClaimFour
  rw [FrobB.halves_claim R _ hn,hr]
  refine Prod.ext (funext fun X => ?_) ?_
  · simp only [FClaim.dec,mergedClaim,toE2_add',endpointFn_dec,toE2_ringWFn,planeCoefsF,
      List.length_zipWith,hc,frobPowsF_length,upsF,upsGoF_length,Nat.min_self]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < 64 := mem_range.mp hk
    have hu : (upsF w.om).length = 64 := upsGoF_length tau64L 64 w.om
    have hw := frobPowsF_length 64 mu
    change _ + FE2.toE2 ((List.zipWith (· * ·) (List.zipWith (· * ·) (cfListF (rl.map Prod.snd)) (frobPowsF 64 mu)) (upsF w.om)).getD k 0) * _ = _
    rw [getD_zipWith_mul _ _ k (by rw [List.length_zipWith,hc,hw]; exact hk') (by rw [hu]; exact hk'),
      getD_zipWith_mul _ _ k (by rw [hc]; exact hk') (by rw [hw]; exact hk'), toE2_mul', toE2_mul',
      toE2_cfListF_getD _ k (by rw [hl]; exact hk'), toE2_upsF_getD _ k hk', toE2_frobPowsF_getD _ _ k hk']
    simp only [FrobB.merge,bundleOf,sliceB,BitClaimF.dec,toE2_getD]
    ring
  · simp only [FClaim.dec,mergedClaim,toE2_valFoldF,toE2_add',toE2_mul']
    rfl

def mergedDot (p : EndF) (w : BitClaimF) (mu : FE2) (rl : List (FE2 × FE2))
    (lo hi s : List FE2) (sA : Array FE2) : FE2 :=
  let cf := cfListB (rl.map Prod.snd)
  let planes := List.zipWith m2B (List.zipWith m2B cf (frobPowsF 64 mu)) (upsFB w.om)
  endpointDot p cf lo hi sA + ringDot8 w.pt planes lo hi s sA

theorem mergedDot_eq (p : EndF) (w : BitClaimF) (mu : FE2) (rl : List (FE2 × FE2))
    (lo hi s : List FE2) (hp : p.point.length=16) (hlo : lo.length=8) (hhi : hi.length=6) :
    mergedDot p w mu rl lo hi s s.toArray = dot8 (mergedClaim p w mu rl).f lo hi s := by
  unfold mergedDot mergedClaim
  dsimp only
  rw [dot8_add,endpointDot_eq p _ _ _ _ hp hlo hhi,ringDot8_eqG _ _ _ _ _ hlo hhi,ringWF_eq,
    cfListB_eq,planeCoefsF,upsFB_eq,zipWith_m2B]

end Lvm6.KBB.Four.Fast

namespace Lvm6.KBB.Four.Fast
open LeanVM.Parameters LeanVM.Protocol.Compile Lvm Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.V Lvm6.VBMulti
open Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open LeanVM.Protocol.Verifier

def BoundaryWord.input (b : BoundaryWord) (offset : ℕ) :=
  b.value + iotaF b.point b.weights.forward offset

theorem inputDec (b : BoundaryWord) (offset : ℕ) :
    (b.input offset).toE2 = b.dec.value + segmentIota b.dec.point b.dec.weights.forward offset := by
  rw [BoundaryWord.input,toE2_add',iotaDec]; rfl

abbrev CoreWord := BoundaryWord × RideOutF × Six.Fast.AccOutF

def coreDec (o : CoreWord) : CoreOut := (o.1.dec,o.2.1.dec,o.2.2.dec)

def layersF (phi : List FE2 → FE2) (s : StartF) (ya yb : FE2) : VF CoreWord :=
  VF.bind (firstF s ya yb) fun a =>
  let one := firstExitF s a
  VF.bind (secondF phi a.point (one.input 2) a.tail.carry a.scale a.lam (a.point ++ a.positions)) fun b =>
  let two := cycleExitF false one.weights b.1
  VF.bind (thirdF b.1.point (two.input 1) b.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1) fun c =>
  let three := crossExitF two.weights.forward two.weights.backward (fun _ => 1) c.1
  VF.bind (lastF c.1.point (three.input 0) c.2.2.1 (c.2.2.2.1 * b.2.2.2.1)
    c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2) fun d =>
  VF.pure (cycleExitF true three.weights d.claim,
    ⟨b.2.1.1,b.2.1.2.1,(b.2.1.2.2 ++ c.2.1) ++ d.wirePoint,d.wireValue⟩,
    ⟨a.lam,(s.point ++ s.mask) ++ a.point,b.2.2.2.2.2.2,d.leafPoint,d.leafValue⟩)

private theorem crossUnit (w : BoundaryWord) (p : PositionF) :
    (crossExitF w.weights.forward w.weights.backward (fun _ => 1) p).dec =
      crossBoundary w.dec.weights.forward w.dec.weights.backward (fun _ => 1) p.dec := by
  rw [crossExitDec]
  simp only [toE2_one']
  rfl

theorem layersTwin (phi : List E2 → E2) (phiF : List FE2 → FE2)
    (ht : ∀ p, (phiF p).toE2 = phi (p.map FE2.toE2)) (s : StartF) (ya yb : FE2) :
    TwinP (fun o => o.2.1.ry.length=21) coreDec (layers phi s.dec ya.toE2 yb.toE2) (layersF phiF s ya yb) := by
  unfold layers layersF
  refine tw_bindG (firstTwin s ya yb) fun a => ?_
  let one := firstExitF s a
  have oneDec : one.dec = firstBoundary s.dec a.dec := firstExitDec s a
  rw [← oneDec]
  have h2 := secondTwin phi phiF ht a.point (one.input 2) a.tail.carry a.scale a.lam (a.point ++ a.positions)
  rw [inputDec,List.map_append] at h2
  refine twP_bind h2 fun b hb => ?_
  let two := cycleExitF false one.weights b.1
  have twoDec : two.dec = cycleBoundary false one.dec.weights b.1.dec := cycleExitDec false one.weights b.1
  dsimp only [secondD]
  rw [← twoDec]
  have h3 := thirdTwin b.1.point (two.input 1) b.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1
  rw [inputDec] at h3
  refine twP_bind h3 fun c hc => ?_
  let three := crossExitF two.weights.forward two.weights.backward (fun _ => 1) c.1
  have threeDec : three.dec = crossBoundary two.dec.weights.forward two.dec.weights.backward (fun _ => 1) c.1.dec := crossUnit two c.1
  dsimp only [thirdD]
  rw [← threeDec]
  have h4 := lastTwin c.1.point (three.input 0) c.2.2.1 (c.2.2.2.1 * b.2.2.2.1)
    c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2
  rw [inputDec,toE2_mul'] at h4
  refine twP_bind h4 fun d hd => twP_pure ?_ ?_
  · simp only [coreDec,LastF.dec,FirstF.dec,RideOutF.dec,Six.Fast.AccOutF.dec,
      cycleExitDec,List.map_append,startPoint,startMask]
    rfl
  · show ((b.2.1.2.2 ++ c.2.1) ++ d.wirePoint).length = 21
    simp [hb,hc,hd]

def spongeF (ev : List FE2 → FE2) (ya yb : FE2) : VF (CoreWord × List FE2) :=
  VF.bind (VF.bind startF fun s => layersF (Six.Fast.phiPermF ev) s ya yb) fun o =>
    VF.bind (fE2Samples gC1 18) fun k => VF.pure (o,k)

def spongeDec (o : CoreWord × List FE2) := (coreDec o.1,o.2.map FE2.toE2)

theorem spongeTwin (Ti : TInst6) (ev : List FE2 → FE2) (ht : PhiOk ev Ti.Q Ti.lay) (ya yb : FE2) :
    TwinP (fun o => o.1.2.1.ry.length=21) spongeDec (sponge Ti ya.toE2 yb.toE2) (spongeF ev ya yb) := by
  unfold sponge spongeF caller
  refine twP_bind (tw_bindG startTwin fun s => layersTwin _ _ (Six.Fast.phiPermF_dec ev ht) s ya yb) fun o ho => ?_
  exact tw_bindG (tw_e2Samples gC1 18) fun k => twP_pure rfl ho

abbrev FrontWord := (CoreWord × List FE2) × OutBF

def frontF (x : Hdr) (y : FE2) : VF FrontWord :=
  VF.bind (spongeF phiFast6 (FE2.ofE2 x.accIn.2) y) fun s =>
    VF.bind (Six.Fast.fastTyped base6.Ti phiFast6G x y s.1.2.1) fun t => VF.pure (s,t)

def frontDec (p : FrontWord) : FrontOut := (spongeDec p.1,outBD p.2)

theorem frontTwin (hg : guard6 = true) (x : Hdr) (y : FE2) :
    TwinF frontDec (front base6.Ti x y.toE2) (frontF x y) := by
  let hi := instOkB_dep_fast hg x
  unfold front frontF
  have h := spongeTwin base6.Ti phiFast6 hi.phi (FE2.ofE2 x.accIn.2) y
  rw [FE2.toE2_ofE2] at h
  exact twP_bind h fun s hs =>
    tw_bind (Six.Fast.typedTwin base6.Ti hi.ok hi.lay phiFast6 hi.phi phiFast6G phiFast6G_eq x y _ hs) fun t => tw_pure rfl

end Lvm6.KBB.Four.Fast
