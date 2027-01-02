import Sponge76Stack
import Sponge76Route
import Sponge76
section
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
theorem point_map (c : KClaimF) (k : Fin 32) :
    (c.point.map (invFrobFE2 k.val)).map FE2.toE2 =
      c.dec.point.map (invFrobE2 k.val) := by
  simp only [KClaimF.dec,List.map_map]
  exact List.map_congr_left fun x _ => toE2_invFrobFE2 k.val x
def laneAt (c : KClaimF) (k : Fin 32) (l m i n : Nat) :=
  let w := c.dec.weights.map (invFrobE2 k.val)
  eqAtF (c.dec.point.map (invFrobE2 k.val)) (4096*m+i) *
    (SPB.encK w l 0 * ofK2 (Bridge.unpack z (2*n)) +
     SPB.encK w l 1 * ofK2 (Bridge.unpack z (2*n+1)))
theorem laneAt_eq (r : Result) (top : Bool) (k : Fin 32) (l : Nat)
    (len : (choose r top).point.length = 15) (hl : l < 25)
    (m i n : Nat) (hm : m < 6) (hi : i < 4096) :
    let a := side ((endpoints r).read k.val) top
    (src a i).toE2 * laneWord z a m l n = laneAt z (choose r top) k l m i n := by
  let pt := (choose r top).dec.point.map (invFrobE2 k.val)
  have ht : (pt.take 12).length = 12 := by simp [pt,KClaimF.dec,len]
  have h := eqAtF_append (pt.take 12) (pt.drop 12) (4096*m+i)
  rw [List.take_append_drop,ht,eqAtF_mod (pt.take 12),ht,show 2^12=4096 by decide,
      show (4096*m+i)%4096=i by omega,show (4096*m+i)/4096=m by omega] at h
  dsimp only [laneAt]
  rw [point_eq r top k len,coeffRow,eqAtFB_eq,toE2_eqAtF,List.map_take,point_map,
    laneWord_dec z r top k m l n hm hl,h,mul_assoc]
def laneDecoded (top : Bool) (l : Nat) (f : Nat → Nat → Nat → E2) :=
  let start := if top then 0 else 1
  let states := ∑ m ∈ range (6-start), ∑ i ∈ range 3712,
    f (m+start) i (2560*(25*m+l)+min i 2559)
  let carry :=
    (∑ i ∈ range 2037, f 0 (1+i) (2560*(125+l)+i)) +
    (∑ i ∈ range 31, f 0 (2438+i) (2560*(125+l)+2437+i))
  let input :=
    (∑ i ∈ range (if l < 14 then 2038 else 2037), f 0 i (950272+17*i+l)) +
    (∑ i ∈ range 449, f 0 (2038+i) (1015868+512*l+i))
  states + if top then 0 else carry + if l < 17 then input else 0
theorem laneDecoded_eq (r : Result) (top : Bool) (k : Fin 32) (l : Nat)
    (len : (choose r top).point.length = 15) (hl : l < 25) :
    laneValue z (side ((endpoints r).read k.val) top) top l =
      laneDecoded top l (laneAt z (choose r top) k l) := by
  have h := laneAt_eq z r top k l len hl
  dsimp only [laneValue,laneDecoded]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun m hm => sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hm hi
    exact h _ _ _ (by omega) (by omega)
  split
  · rfl
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i hi => h 0 _ _ (by decide) ?_ <;>
      simp only [mem_range] at hi <;> omega
  split
  · have hh : (if l < 14 then 2038 else 2037 : Nat) < 4096 := by split <;> decide
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i hi => h 0 _ _ (by decide) ?_ <;>
      simp only [mem_range] at hi <;> omega
  · rfl
def parentDecoded (c : KClaimF) (k : Fin 32) :=
  eqAtF (c.dec.point.map (invFrobE2 k.val)) 2487 *
    ∑ j ∈ range 8, ∑ b ∈ range 2, Packed674.Shared.PrivateGrid.limbCoeff c.dec j b k *
      ofK2 (Bridge.unpack z (2*(2560*(125+j%4)+(2485+j/4))+b))
theorem parentDecoded_eq (r : Result) (k : Fin 32) (len : r.core.sp.1.point.length = 15) :
    parentValue z ((endpoints r).read k.val) = parentDecoded z r.core.sp.1 k := by
  rw [parentValue,parentDecoded,← FE2.fe2_mul_eq,parent_factor r k len,eqAtFB_eq,
    toE2_eqAtF,point_map]
  exact congrArg (_ * ·) (sum_congr rfl fun j hj => parentWord_dec z r k j _ (mem_range.mp hj))
def layerDecoded (c : KClaimF) (top : Bool) (k : Fin 32) :=
  ∑ l ∈ range 25, laneDecoded top l (laneAt z c k l)
def partDecoded (r : Result) (k : Fin 32) :=
  (r.core.state.weights k).toE2 *
    (layerDecoded z r.core.sp.1 false k + parentDecoded z r.core.sp.1 k +
      invFrobE2 k.val r.core.μ.toE2 * layerDecoded z r.core.sp.2 true k)
theorem partDecoded_eq (r : Result) (k : Fin 32)
    (hb : r.core.sp.1.point.length = 15) (ht : r.core.sp.2.point.length = 15) :
    partValue z ((endpoints r).read k.val) = partDecoded z r k := by
  have sides (top : Bool) (len : (choose r top).point.length = 15) :
      (∑ l ∈ range 25, laneValue z (side ((endpoints r).read k.val) top) top l) =
        layerDecoded z (choose r top) top k :=
    sum_congr rfl fun l hl => laneDecoded_eq z r top k l len (mem_range.mp hl)
  have a := sides false hb
  have b := sides true ht
  simp only [side,choose,Bool.false_eq_true,↓reduceIte] at a b
  rw [partValue,partDecoded,a,b,parentDecoded_eq z r k hb,(scalars r k).1,
    (scalars r k).2,toE2_invFrobFE2]
end
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Public
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
open Capture
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
def decoded (z : Idx → E2) (r : Result) :=
  (∑ k : Fin 32, Sponge.partDecoded z r k) +
  (invOnePlusG * (spans.map (unscaled z r.core.wire.ry)).sum +
    (∑ i ∈ range 16384, (∑ k : Fin 32, (planeFactor r k i).toE2) *
        ofK2 (Bridge.unpack z (planeStart+i))) + linkValue z r)
theorem stack_decoded (z : Idx → E2) (r : Result) (sizes : shape r) :
    stackValue z (Bridge.placed (allTerms r)) = decoded z r := by
  rw [decoded,stack_all,Sponge.stack_sponge,physicalValue,← stack_typed,scalar_eq]
  rw [← Fin.sum_univ_eq_sum_range (fun k => Sponge.partValue z ((Sponge.endpoints r).read k)) 32]
  exact congrArg (· + _) (sum_congr rfl fun k _ => Sponge.partDecoded_eq z r k sizes.1 sizes.2.1)
theorem settle (T : Tup E2 4) (r : Result) (target : E2) (v : ByteArray) (lambda : E2)
    (sizes : shape r)
    (safe : (fun _ => lambda) ∉ mixLoss T (Bridge.placed (allTerms r)) target v)
    (h : firstBatch target v lambda = frontWeight (Bridge.placed (allTerms r)) lambda T) :
    target = decoded (Packed674.Machine.stackPacked T) r := by
  rw [← stack_decoded _ _ sizes,Bridge.stack_eq]
  exact Bridge.batch_sound T (allTerms r) target v lambda safe h
end
end Trial.Entry.Public
end
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
def evaluate (x : Fin 32 → E2) := ∑ k : Fin 32, frobE2 k.val (x k)
theorem evaluate_sum (s : Finset Nat) (f : Fin 32 → Nat → E2) :
    evaluate (fun k => ∑ i ∈ s, f k i) = ∑ i ∈ s, evaluate (fun k => f k i) := by
  simp only [evaluate,frobE2_sum]
  exact sum_comm
theorem evaluate_add (a b : Fin 32 → E2) :
    evaluate (fun k => a k + b k) = evaluate a + evaluate b := by
  simp only [evaluate,frobE2_add,sum_add_distrib]
theorem evaluate_mul (x : E2) (a : Fin 32 → E2) :
    evaluate (fun k => invFrobE2 k.val x * a k) = x * evaluate a := by
  simp only [evaluate,frobE2_mul,frobE2_invFrobE2,mul_sum]
def bits64 (wt : Nat → E2) (n : Nat) :=
  ∑ j ∈ range 64, wt j * bitF ((unpackStack32 (Bridge.unpack z) n).toBitVec.getLsbD j)
def towerCoeff (wt : Nat → E2) (a : Nat) (k : Fin 32) :=
  ∑ b : Fin 32, tau32E2 b * invFrobE2 k.val (encodeTW wt a b.val)
theorem bits64_eq (wt : Nat → E2) (n : Nat) :
    evaluate (fun k => ∑ a ∈ range 2, towerCoeff wt a k * ofK2 (Bridge.unpack z (2*n+a))) =
      bits64 z wt n := by
  unfold bits64 unpackStack32
  rw [sum_bitF_unpack_eq_encodeTW _ (Bridge.unpack_low z (2*n)) (Bridge.unpack_low z (2*n+1))]
  rw [evaluate_sum]
  refine sum_congr rfl fun a ha => ?_
  have e : (if a = 0 then Bridge.unpack z (2*n) else Bridge.unpack z (2*n+1)) =
      Bridge.unpack z (2*n+a) := by
    have := mem_range.mp ha
    interval_cases a <;> rfl
  rw [e]
  simp only [evaluate,towerCoeff,sum_mul,frobE2_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [bitOf32_eq_tr32 (Bridge.unpack_low z _) b,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [frobE2_mul,frobE2_mul,frobE2_invFrobE2,frobE2_mul]
  ring
theorem enc_eq (w : List E2) (k : Fin 32) (l a : Nat) :
    SPB.encK (w.map (invFrobE2 k.val)) l a = towerCoeff (fun j => w.getD (64*l+j) 0) a k := by
  unfold SPB.encK towerCoeff
  refine sum_congr rfl fun b _ => ?_
  rw [invFrobE2_encodeTW]
  apply congrArg (tau32E2 b * ·)
  apply congrArg (fun f => encodeTW f a b.val)
  funext j
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[64*l+j]? <;> simp [invFrobE2_zero]
def laneBit (c : KClaim E2) (l m i n : Nat) :=
  eqAtF c.point (4096*m+i) * bits64 z (fun j => c.weights.getD (64*l+j) 0) n
theorem laneBit_eq (c : KClaimF) (l m i n : Nat) :
    evaluate (fun k => laneAt z c k l m i n) = laneBit z c.dec l m i n := by
  simp only [laneAt,laneBit,← invFrobE2_eqAtF,evaluate_mul,enc_eq]
  rw [← bits64_eq]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
def parentBit (c : KClaim E2) :=
  eqAtF c.point 2487 *
    ∑ j ∈ range 8, bits64 z (Packed674.Shared.PrivateGrid.laneWeight c j)
      (2560*(125+j%4)+(2485+j/4))
theorem parentBit_eq (c : KClaimF) :
    evaluate (fun k => parentDecoded z c k) = parentBit z c.dec := by
  simp only [parentDecoded,parentBit,← invFrobE2_eqAtF,evaluate_mul]
  rw [evaluate_sum]
  simp only [bits64_eq,show Packed674.Shared.PrivateGrid.limbCoeff c.dec = (fun j => towerCoeff (Packed674.Shared.PrivateGrid.laneWeight c.dec j)) from rfl]
end
end Trial.Entry.Capture.Sponge
end
section
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
open LeanVM.Protocol.KeccakGkr (inState lane_inState sbit roundsFrom_zero)
def stateWord (m l i : Nat) :=
  unpackStack32 (Bridge.unpack z) (2560*(25*m+l)+min i 2559)
def inputCol (inp : Nat → Nat → K) (n : Nat) :=
  let i := n%4096
  let l := n/4096
  if l < 25 then inp i l else unpackStack32 (Bridge.unpack z) (2560*(l-25)+min i 2559)
theorem inputCol_at (inp : Nat → Nat → K) (i s : Nat) (hi : i < 4096) :
    inputCol z inp (i+4096*s) =
      if s < 25 then inp i s else unpackStack32 (Bridge.unpack z) (2560*(s-25)+min i 2559) := by
  simp only [inputCol,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (by decide : 0 < 4096),Nat.div_eq_of_lt hi,zero_add]
def outWord (l i : Nat) := stateWord z 5 l i
theorem top_at (inp : Nat → Nat → K) (m i l j : Nat)
    (hm : m < 6) (hi : i < 4096) (hl : l < 25) (hj : j < 64) :
    topStateOf 12 (inputCol z inp) (outWord z) m i (64*l+j) =
      (stateWord z m l i).toBitVec.getLsbD j := by
  unfold topStateOf
  rw [show (64*l+j)/64=l by omega,show (64*l+j)%64=j by omega]
  split
  · rw [sbit,lane_inState 12 _ (m+1) i (by omega),show 2^12=(4096:Nat) by decide,
      inputCol_at z inp i _ hi,show (64*l+j)/64=l by omega,show (64*l+j)%64=j by omega,
      ite_eq_right (by omega),show 25*(m+1)+l-25=25*m+l by omega]
    rfl
  · rw [show m=5 by omega]
    rfl
theorem bottom_at (inp : Nat → Nat → K) (m i l j : Nat)
    (hi : i < 4096) (hl : l < 25) (hj : j < 64) :
    statesOfB (inState 12 (inputCol z inp)) 4 m i (64*l+j) =
      (if m = 0 then inp i l else stateWord z (m-1) l i).toBitVec.getLsbD j := by
  unfold statesOfB segStateB
  rw [show 4-4 = (0:Nat) by decide,roundsFrom_zero,sbit,lane_inState 12 _ m i (by omega),
    show 2^12=(4096:Nat) by decide,inputCol_at z inp i _ hi,
    show (64*l+j)/64=l by omega,show (64*l+j)%64=j by omega]
  cases m with
  | zero => simp [hl]; rfl
  | succ m =>
    rw [ite_eq_right (by omega : ¬ 25*(m+1)+l < 25),
      show 25*(m+1)+l-25=25*m+l by omega,ite_eq_right (by omega : m+1 ≠ 0)]
    rfl
def weighted (c : KClaim E2) (l : Nat) (x : K) :=
  ∑ j ∈ range 64, c.weights.getD (64*l+j) 0 * bitF (x.toBitVec.getLsbD j)
theorem active_sum (f : Nat → Nat → E2) :
    (∑ t ∈ range (2^(12+3)), if activeZB 12 t then f (t/2^12) (t%2^12) else 0) =
      ∑ m ∈ range 6, ∑ i ∈ range 3712, f m i := by
  rw [show 2^(12+3) = (8:Nat)*4096 by decide,sum_range_mulK]
  have h (m i : Nat) (hi : i < 4096) :
      activeZB 12 (4096*m+i) ↔ m < 6 ∧ i < 3712 := by
    unfold activeZB
    rw [show 2^12=(4096:Nat) by decide,show 29*2^(12-5)=(3712:Nat) by decide]
    omega
  rw [show 8=(6:Nat)+2 by decide,sum_range_add]
  have zero : ∀ m : Nat, 6 ≤ m →
      (∑ i ∈ range 4096, if activeZB 12 (4096*m+i) then
        f ((4096*m+i)/2^12) ((4096*m+i)%2^12) else 0) = 0 := by
    intro m hm
    exact sum_eq_zero fun i hi => ite_eq_right (mt ((h m i (mem_range.mp hi)).mp)
      (fun a => (not_lt.mpr hm) a.1))
  rw [sum_eq_zero (s := range 2) (fun j _ => zero (6+j) (by omega)),add_zero]
  refine sum_congr rfl fun m hm => ?_
  rw [show 4096=(3712:Nat)+384 by decide,sum_range_add]
  rw [sum_eq_zero (s := range 384) (fun j hj => ?_),add_zero]
  · refine sum_congr rfl fun i hi => ?_
    have a := mem_range.mp hi
    rw [ite_eq_left ((h m i (by omega)).mpr ⟨mem_range.mp hm,a⟩),
      show 2^12=(4096:Nat) by decide,show (4096*m+i)/4096=m by omega,
      show (4096*m+i)%4096=i by omega]
  · have := mem_range.mp hj
    exact ite_eq_right (mt ((h m (3712+j) (by omega)).mp) (by omega))
end
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
open LeanVM.Protocol.KeccakGkr (inState States)
theorem claim_eq (st : States) (c : KClaim E2) (f : Nat → Nat → Nat → K)
    (read : ∀ m i l j, m < 6 → i < 3712 → l < 25 → j < 64 →
      st m i (64*l+j) = (f m i l).toBitVec.getLsbD j) :
    claimSumB st 12 c.point c.weights =
      ∑ l ∈ range 25, ∑ m ∈ range 6, ∑ i ∈ range 3712,
        eqAtF c.point (4096*m+i) * weighted c l (f m i l) := by
  let g (m i : Nat) := eqAtF c.point (4096*m+i) *
    ∑ j ∈ range 1600, c.weights.getD j 0 * bitF (st m i j)
  have gs : claimSumB st 12 c.point c.weights = ∑ m ∈ range 6, ∑ i ∈ range 3712, g m i := by
    rw [← active_sum,claimSumB]
    refine sum_congr rfl fun t _ => ?_
    dsimp only [g]
    rw [show 4096*(t/2^12)+t%2^12=t from Nat.div_add_mod t 4096]
  rw [gs,sum_comm (s := range 25) (t := range 6)]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm (s := range 25) (t := range 3712)]
  refine sum_congr rfl fun i hi => ?_
  dsimp only [g]
  rw [show 1600=(25:Nat)*64 by decide,sum_range_mulK,← mul_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun l hl => sum_congr rfl fun j hj => ?_)
  rw [read m i l j (mem_range.mp hm) (mem_range.mp hi) (mem_range.mp hl) (mem_range.mp hj)]
def statesValue (c : KClaim E2) (start l : Nat) :=
  ∑ m ∈ range (6-start), ∑ i ∈ range 3712, eqAtF c.point (4096*(m+start)+i) *
    weighted c l (stateWord z m l i)
def inputsValue (inp : Nat → Nat → K) (c : KClaim E2) (l : Nat) :=
  ∑ i ∈ range 3712, eqAtF c.point i * weighted c l (inp i l)
theorem top_eq (c : KClaim E2) (inp : Nat → Nat → K) :
    claimSumB (topStateOf 12 (inputCol z inp) (outWord z)) 12 c.point c.weights =
      ∑ l ∈ range 25, statesValue z c 0 l := by
  exact claim_eq _ c (fun m i l => stateWord z m l i)
    fun m i l j hm hi hl hj => top_at z inp m i l j hm (by omega) hl hj
theorem bottom_eq (c : KClaim E2) (inp : Nat → Nat → K) :
    claimSumB (statesOfB (inState 12 (inputCol z inp)) 4) 12 c.point c.weights =
      ∑ l ∈ range 25, (statesValue z c 1 l + inputsValue inp c l) := by
  rw [claim_eq _ c (fun m i l => if m = 0 then inp i l else stateWord z (m-1) l i)
    (fun m i l j _ hi hl hj => bottom_at z inp m i l j (by omega) hl hj)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_range_succ',add_comm (statesValue z c 1 l)]
  simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.mul_zero,zero_add]
  rw [add_comm]
  rfl
end
end Trial.Entry.Capture.Sponge
end
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
def region (a n : Nat) (f : Nat → K) (i : Nat) :=
  if a ≤ i ∧ i < a+n then f (i-a) else 0
def readInputs (c : KClaim E2) (l : Nat) (f : Nat → K) :=
  ∑ i ∈ range 3712, eqAtF c.point i * weighted c l (f i)
theorem weighted_add (c : KClaim E2) (l : Nat) (x y : K) :
    weighted c l (x+y) = weighted c l x + weighted c l y := by
  simp only [weighted,LeanVM.Protocol.KeccakGkr.toBitVec_add,BitVec.getLsbD_xor,
    bitF_xor,mul_add,sum_add_distrib]
theorem weighted_zero (c : KClaim E2) (l : Nat) : weighted c l 0 = 0 := by
  simp [weighted,show (0:K).toBitVec = (0:BitVec 64) from rfl,bitF]
theorem read_add (c : KClaim E2) (l : Nat) (f g : Nat → K) :
    readInputs c l (fun i => f i + g i) = readInputs c l f + readInputs c l g := by
  simp only [readInputs,weighted_add,mul_add,sum_add_distrib]
theorem read_region (c : KClaim E2) (l a n : Nat) (f : Nat → K) (h : a+n ≤ 3712) :
    readInputs c l (region a n f) = ∑ i ∈ range n, eqAtF c.point (a+i) * weighted c l (f i) := by
  rw [readInputs,show 3712=a+n+(3712-(a+n)) by omega,sum_range_add,sum_range_add]
  have low : (∑ i ∈ range a, eqAtF c.point i * weighted c l (region a n f i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    rw [region,ite_eq_right (by omega),weighted_zero,mul_zero]
  have high : (∑ i ∈ range (3712-(a+n)), eqAtF c.point (a+n+i) *
      weighted c l (region a n f (a+n+i))) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [region,ite_eq_right (by omega),weighted_zero,mul_zero]
  rw [low,high,zero_add,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [region,ite_eq_left (by omega),Nat.add_sub_cancel_left]
def continuation (i : Nat) : Bool := (1 ≤ i && i < 2038) || (2438 ≤ i && i < 2469)
def previousWord (l i : Nat) := if continuation i then outWord z l (i-1) else 0
theorem previous_reg (l : Nat) :
    previousWord z l = fun i =>
      region 1 2037 (fun x => outWord z l x) i +
      region 2438 31 (fun x => outWord z l (2437+x)) i := by
  funext i
  simp only [previousWord,continuation,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,region]
  split_ifs <;> try omega
  all_goals simp only [add_zero,zero_add]
  rw [show 2437+(i-2438)=i-1 by omega]
def messageData (l i : Nat) :=
  region 0 (if l < 14 then 2038 else 2037) (fun x =>
    unpackStack32 (Bridge.unpack z) (950272+17*x+l)) i +
  region 2038 449 (fun x => unpackStack32 (Bridge.unpack z) (1015868+512*l+x)) i
def auxiliary (c : KClaim E2) (l : Nat) :=
  readInputs c l (previousWord z l) + if l < 17 then readInputs c l (messageData z l) else 0
end
end Trial.Entry.Capture.Sponge
end
section
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
theorem previous_value (c : KClaim E2) (l : Nat) :
    readInputs c l (previousWord z l) =
      (∑ i ∈ range 2037, laneBit z c l 0 (1+i) (2560*(125+l)+i)) +
      (∑ i ∈ range 31, laneBit z c l 0 (2438+i) (2560*(125+l)+2437+i)) := by
  rw [previous_reg,read_add,read_region _ _ _ _ _ (by decide),read_region _ _ _ _ _ (by decide)]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i hi => ?_
  · have := mem_range.mp hi
    rw [laneBit,Nat.mul_zero,Nat.zero_add,outWord,stateWord,min_eq_left (by omega : i ≤ 2559)]
    rfl
  · have := mem_range.mp hi
    rw [laneBit,Nat.mul_zero,Nat.zero_add,outWord,stateWord,min_eq_left (by omega : 2437+i ≤ 2559),← Nat.add_assoc]
    rfl
theorem data_value (c : KClaim E2) (l : Nat) :
    readInputs c l (messageData z l) =
      (∑ i ∈ range (if l < 14 then 2038 else 2037), laneBit z c l 0 i (950272+17*i+l)) +
      (∑ i ∈ range 449, laneBit z c l 0 (2038+i) (1015868+512*l+i)) := by
  unfold messageData
  rw [read_add,read_region _ _ _ _ _ (by split <;> decide),read_region _ _ _ _ _ (by decide)]
  simp only [laneBit,Nat.mul_zero,zero_add]
  rfl
theorem statesBits (c : KClaim E2) (l start : Nat) :
    statesValue z c start l =
      ∑ m ∈ range (6-start), ∑ i ∈ range 3712,
        laneBit z c l (m+start) i (2560*(25*m+l)+min i 2559) := by
  refine sum_congr rfl fun m _ => sum_congr rfl fun i _ => ?_
  rfl
theorem laneBit_value (top : Bool) (c : KClaimF) (l : Nat) :
    evaluate (fun k => laneDecoded top l (laneAt z c k l)) =
      statesValue z c.dec (if top then 0 else 1) l +
        if top then 0 else auxiliary z c.dec l := by
  cases top <;> by_cases hl : l < 17 <;>
    simp only [laneDecoded,statesBits,auxiliary,previous_value,data_value,hl,Bool.false_eq_true,
      ↓reduceIte,add_zero,evaluate_add,evaluate_sum,laneBit_eq]
theorem layerBit_value (top : Bool) (c : KClaimF) :
    evaluate (fun k => layerDecoded z c top k) =
      ∑ l ∈ range 25, (statesValue z c.dec (if top then 0 else 1) l +
        if top then 0 else auxiliary z c.dec l) := by
  unfold layerDecoded
  rw [evaluate_sum]
  exact sum_congr rfl fun l _ => laneBit_value z top c l
end
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
def traceLane (l : Nat) : K :=
  if l = 14 then K.ofLane 1 else if l = 16 then K.ofLane 0x8000000000000000 else 0
def tracePad (c : KClaim E2) :=
  eqAtF c.point 2037 * (c.weights.getD (14*64) 0 + c.weights.getD (16*64+63) 0)
theorem weighted_one (c : KClaim E2) (l : Nat) (x : K) (j : Fin 64)
    (one : ∀ i : Fin 64, x.toBitVec.getLsbD i.val = decide (i = j)) :
    weighted c l x = c.weights.getD (64*l+j.val) 0 := by
  rw [weighted,sum_eq_single_of_mem j.val (mem_range.mpr j.isLt)]
  · simp [one j,bitF]
  · intro i hi ne
    have h := one ⟨i,mem_range.mp hi⟩
    simp only [decide_eq_false (show (⟨i,mem_range.mp hi⟩ : Fin 64) ≠ j from
      fun e => ne (congrArg Fin.val e))] at h
    simp [h,bitF]
theorem trace_value (c : KClaim E2) :
    (∑ l ∈ range 25, if l < 17 then eqAtF c.point 2037 * weighted c l (traceLane l) else 0) =
      tracePad c := by
  have eq : (∑ l ∈ range 25, if l < 17 then eqAtF c.point 2037 * weighted c l (traceLane l) else 0) =
      ∑ l ∈ ({14,16}:Finset Nat), if l < 17 then eqAtF c.point 2037 * weighted c l (traceLane l) else 0 := by
    symm
    refine sum_subset (by decide) fun l _ ne => ?_
    simp only [mem_insert,mem_singleton,not_or] at ne
    simp [traceLane,ne,weighted_zero]
  have low := weighted_one c 14 (K.ofLane 1) 0 (by decide)
  have high := weighted_one c 16 (K.ofLane 0x8000000000000000) 63 (by decide)
  rw [eq,sum_insert (by decide),sum_singleton,tracePad,mul_add]
  simp only [traceLane,ite_eq_left (by decide : 14 < 17),ite_eq_left (by decide : 16 < 17),
    ite_eq_right (by decide : (16:Nat) ≠ 14),↓reduceIte,low,high]
  rfl
end
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
open Packed674.Shared.PrivateGrid
def parentStack (i : Nat) := Bridge.unpack z (i-28)
def parentInput (l : Nat) := Packed674.Shared.PrivateGrid.message (parentStack z) 2501 l
theorem child_shift (i : Nat) :
    unpackStack32 (parentStack z) (Packed674.Shared.PrivateGrid.source i) =
      unpackStack32 (Bridge.unpack z) (2560*(125+i%4)+(2485+i/4)) := by
  unfold unpackStack32 parentStack Packed674.Shared.PrivateGrid.source yAddr states Placement.rows
  rw [show 2*((25*(6-1)+i%4)*2560+(2499+i/4))-28 =
    2*(2560*(125+i%4)+(2485+i/4)) by omega,
    show 2*((25*(6-1)+i%4)*2560+(2499+i/4))+1-28 =
    2*(2560*(125+i%4)+(2485+i/4))+1 by omega]
theorem child_word (i : Nat) (hi : i < 8) :
    children (parentStack z) i = K.lane (outWord z (i%4) (2485+i/4)) := by
  rw [children,Placement.Y,ite_eq_left (by omega : 2499+i/4 < 2560),outWord,stateWord,
    min_eq_left (by omega : 2485+i/4 ≤ 2559)]
  exact congrArg K.lane (child_shift z i)
def parentPad (c : KClaim E2) :=
  eqAtF c.point 2487 * ([1,2,3,6,520,1087].foldl (fun v j => v + c.weights.getD j 0) 0)
theorem parent_contribution (c : KClaim E2) :
    (∑ l ∈ range 25, weighted c l (if l < 17 then parentInput z l else 0)) =
      ∑ j ∈ range 1600, contribution (parentStack z) (fun j => c.weights.getD j 0) j := by
  rw [show 1600=(25:Nat)*64 by decide,sum_range_mulK]
  refine sum_congr rfl fun l hl => sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hl
  have g := mem_range.mp hj
  rw [contribution,bit_at _ (by omega),show (64*l+j)/64=l by omega,
    show (64*l+j)%64=j by omega,parent_at _ (by decide),ite_eq_left h,
    ite_eq_right (by decide : ¬ cont 2501 = true),zero_add]
  rfl
theorem parent_value (c : KClaim E2) :
    (∑ l ∈ range 25, if l < 17 then eqAtF c.point 2487 * weighted c l (parentInput z l) else 0) =
      parentBit z c + parentPad c := by
  have eq (l : Nat) : (if l < 17 then eqAtF c.point 2487 * weighted c l (parentInput z l) else 0) =
      eqAtF c.point 2487 * weighted c l (if l < 17 then parentInput z l else 0) := by
    split <;> simp [weighted_zero]
  simp_rw [eq]
  rw [← mul_sum,parent_contribution,show 1600=(520:Nat)+1080 by decide,sum_range_add,
    pad_sum,show 520=(8:Nat)+512 by decide,sum_range_add,tag_sum,body_sum]
  simp only [parentBit,parentPad,Packed674.Shared.PrivateGrid.laneSum,child_shift,bits64,List.foldl_cons,List.foldl_nil,zero_add]
  rw [← mul_add]
  have reorder (a b c d : E2) : a+b+(c+d) = b+(a+c+d) := by ac_rfl
  exact congrArg (eqAtF c.point 2487 * ·) (reorder _ _ _ _)
end
end Trial.Entry.Capture.Sponge
end
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
open LeanVM.Protocol.KeccakGkr (inState)
def msgWord (i l : Nat) :=
  messageData z l i + region 2037 1 (fun _ => traceLane l) i +
    region 2487 1 (fun _ => parentInput z l) i
def inputWord (i l : Nat) := previousWord z l i + if l < 17 then msgWord z i l else 0
def spongeColumn := inputCol z (inputWord z)
theorem read_one (c : KClaim E2) (l a : Nat) (x : K) (h : a < 3712) :
    readInputs c l (region a 1 (fun _ => x)) = eqAtF c.point a * weighted c l x := by
  rw [read_region _ _ _ _ _ h,sum_range_one,Nat.add_zero]
theorem inputs_value (c : KClaim E2) (l : Nat) :
    inputsValue (inputWord z) c l =
      auxiliary z c l +
      (if l < 17 then eqAtF c.point 2037 * weighted c l (traceLane l) else 0) +
      (if l < 17 then eqAtF c.point 2487 * weighted c l (parentInput z l) else 0) := by
  change readInputs c l (fun i => inputWord z i l) = _
  by_cases hl : l < 17
  · simp only [inputWord,hl,↓reduceIte,msgWord,read_add,read_one _ _ 2037 _ (by decide),
      read_one _ _ 2487 _ (by decide),auxiliary,add_assoc]
  · simp only [inputWord,hl,↓reduceIte,add_zero,auxiliary]
theorem padding_eq (c : KClaimF) :
    (Capture.padding c).toE2 = parentPad c.dec + tracePad c.dec := by
  simp only [Capture.padding,parentPad,tracePad,KClaimF.dec,List.foldl_cons,List.foldl_nil,
    toE2_add',toE2_mul',toE2_arr_getD,eqAtFB_eq,toE2_eqAtF,toE2_zero']
def bottomActual (c : KClaim E2) :=
  claimSumB (statesOfB (inState 12 (spongeColumn z)) 4) 12 c.point c.weights
def topActual (c : KClaim E2) :=
  claimSumB (topStateOf 12 (spongeColumn z) (outWord z)) 12 c.point c.weights
theorem bottom_actual (c : KClaimF) :
    bottomActual z c.dec = evaluate (fun k => layerDecoded z c false k + parentDecoded z c k) +
      (Capture.padding c).toE2 := by
  rw [bottomActual,spongeColumn,bottom_eq,evaluate_add,layerBit_value,parentBit_eq,padding_eq]
  simp only [inputs_value,Bool.false_eq_true,↓reduceIte,← add_assoc]
  rw [sum_add_distrib,sum_add_distrib,trace_value,parent_value]
  have reorder (a b c d : E2) : a+b+(c+d) = a+c+d+b := by ac_rfl
  exact reorder _ _ _ _
theorem top_actual (c : KClaimF) :
    topActual z c.dec = evaluate (fun k => layerDecoded z c true k) := by
  rw [topActual,spongeColumn,top_eq,layerBit_value]
  simp only [↓reduceIte,add_zero]
def slices (b t : KClaimF) (mu : E2) (k : Fin 32) :=
  layerDecoded z b false k + parentDecoded z b k + invFrobE2 k.val mu * layerDecoded z t true k
theorem slices_value (b t : KClaimF) (mu : E2) :
    evaluate (slices z b t mu) + (Capture.padding b).toE2 =
      bottomActual z b.dec + mu * topActual z t.dec := by
  unfold slices
  rw [bottom_actual,top_actual,evaluate_add,evaluate_mul,add_right_comm]
theorem bottom_correct (c : KClaimF)
    (h : evaluate (fun k => layerDecoded z c false k + parentDecoded z c k) =
        c.value.toE2 + (Capture.padding c).toE2) :
    ClaimTrueB (statesOfB (inState 12 (spongeColumn z)) 4) 12 c.dec := by
  change c.value.toE2 = bottomActual z c.dec
  rw [bottom_actual,h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem top_correct (c : KClaimF)
    (h : evaluate (fun k => layerDecoded z c true k) = c.value.toE2) :
    ClaimTrueB (topStateOf 12 (spongeColumn z) (outWord z)) 12 c.dec := by
  change c.value.toE2 = topActual z c.dec
  rw [top_actual,h]
end
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
open Packed674.Halving Packed674.Compact.Batch
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Lvm.ASM
open scoped ENNReal Classical
def incoming (b t : KClaimF) (bits mu : E2) :=
  b.value.toE2 + (Capture.padding b).toE2 + mu * t.value.toE2 + (mu*mu)*bits
def observed (b t : KClaimF) (bits mu : E2) :=
  evaluate (fun k => layerDecoded z b false k + parentDecoded z b k) +
    mu * evaluate (fun k => layerDecoded z t true k) + (mu*mu)*bits
theorem initial_value (b t : KClaimF) (mu target : E2) :
    Halving.value σ (slices z b t mu) 32 (initial target) =
      evaluate (fun k => layerDecoded z b false k + parentDecoded z b k) +
        mu * evaluate (fun k => layerDecoded z t true k) := by
  rw [Halving.start]
  change evaluate (slices z b t mu) = _
  unfold slices
  rw [evaluate_add,evaluate_mul]
theorem final_value (r : Result) :
    (∑ k : Fin 32, partDecoded z r k) =
      ∑ k : Fin 32, ((Packed674.Compact.Batch.decode r.core.state).weights k *
        slices z r.core.sp.1 r.core.sp.2 r.core.μ.toE2 k) := rfl
def muSpec (b t : KClaimF) (actualBits claimedBits : E2) (R : Prop) :
    Spec (e2Sample 2)
      (fun _ => ¬ (SpongeClaimsB 12 25 (spongeColumn z) (outWord z) (b.dec,t.dec) ∧
        actualBits = claimedBits ∧ R))
      (fun mu _ => ¬ (observed z b t actualBits mu = incoming b t claimedBits mu ∧ R))
      Params17BS.εIB_enn 0 0 := by
  let D := fun _ : List Ev => (Set.univ : Set Unit)
  have st : Stable D := fun _ _ _ => rfl
  have card : ∀ h, (D h).ncard ≤ 1 := fun _ => by simp [D]
  refine (doomE2SampleSpec (εmax := εS) (T := 0) st card (g := 2)
    (fun _ => (evaluate (fun k => layerDecoded z b false k + parentDecoded z b k) =
      b.value.toE2 + (Capture.padding b).toE2 ∧
      evaluate (fun k => layerDecoded z t true k) = t.value.toE2 ∧ actualBits = claimedBits) ∧ R)
    (fun mu _ => observed z b t actualBits mu = incoming b t claimedBits mu ∧ R)
    (errG 2 2) (fun _ h => Packed674.Shared.PrivateGrid.quadratic _ _ _ _ _ _ _ h)
    (errG_le_εS (by unfold grpEps epsS; norm_num))).mono ?_ ?_ Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ hd _ _ h
    obtain ⟨⟨a,d,e⟩,r⟩ := h
    exact hd ⟨⟨bottom_correct z b a,top_correct z t d⟩,e,r⟩
  · intro _ _ hd h
    exact hd () (Set.mem_univ _) h
end
end Trial.Entry.Capture.Sponge
end
