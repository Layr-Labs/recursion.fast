import Lvm6PhBSp
import FourCheckpointInstances

-- FourCheckpointPlacement.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters Lvm6.SPB Lvm6.KsH
def freshRow (child i:ℕ):ℕ:=4096 * child + 3072 + i
def messageAddr (child i lane:ℕ):ℕ:=2048 * (928 + lane) + 1024 * child + i
def inputAddr (child i lane:ℕ):ℕ:=8192 * lane + freshRow child i
theorem fresh_not_cont {child i:ℕ} (hc:child < 2) (hi:i < 256) :
    freshRow child i∉contRowsB:=by
  rw [mem_contRowsB]
  unfold freshRow
  omega
theorem linked_message {q:Stack} (link:LinkRelB q) {child i lane:ℕ}
    (hc:child < 2) (hi:i < 256) (hl:lane < 17) :
    q (messageAddr child i lane)=q (inputAddr child i lane):=by
  have bounds:freshRow child i < 2^13:=by unfold freshRow; omega
  have half:freshRow child i / 4096=child:=by unfold freshRow; omega
  have row:freshRow child i % 4096=3072+i:=by unfold freshRow; omega
  have e:=link (freshRow child i) bounds lane (by omega)
  rw [ite_eq_right (fresh_not_cont hc hi),ite_eq_left hl,zero_add] at e
  simp only [spOfB,msgH,Lvm.KG.ksSplitN,Nat.reducePow,Nat.reduceSub,row,
    half,show ¬3072+i < 3072 by omega,ite_false,xOfB] at e
  unfold messageAddr inputAddr
  rw [show 8192*lane + freshRow child i=freshRow child i + 8192*lane by omega,e]
  apply congrArg q
  omega
def messageSource (a:ℕ):ℕ :=
  if 2048*928≤a∧a < 2048*945∧a % 1024 < 256 then
    inputAddr (a / 1024 % 2) (a % 1024) (a / 2048 - 928)
  else a
theorem source_message {child i lane:ℕ} (hc:child < 2) (hi:i < 256) (hl:lane < 17) :
    messageSource (messageAddr child i lane)=inputAddr child i lane:=by
  unfold messageSource messageAddr
  split_ifs with h
  · unfold inputAddr freshRow
    omega
  · omega
theorem source_input {child i lane:ℕ} (hc:child < 2) (hi:i < 256) (hl:lane < 17) :
    messageSource (inputAddr child i lane)=inputAddr child i lane:=by
  unfold messageSource inputAddr freshRow
  split_ifs <;> omega
theorem restored_message (physical:Stack) {child i lane:ℕ}
    (hc:child < 2) (hi:i < 256) (hl:lane < 17) :
    (physical ∘ messageSource) (messageAddr child i lane) =
      (physical ∘ messageSource) (inputAddr child i lane):=by
  simp only [Function.comp_apply,source_message hc hi hl,source_input hc hi hl]
theorem source_preserves {q:Stack} (link:LinkRelB q) (a:ℕ) :
    q (messageSource a)=q a:=by
  unfold messageSource
  split_ifs with h
  · have hc:a/1024%2 < 2:=Nat.mod_lt _ (by decide)
    have hl:a/2048 - 928 < 17:=by omega
    rw [← linked_message link hc h.2.2 hl]
    congr 1
    unfold messageAddr
    omega
  · rfl
def childAddr (a:ℕ):ℕ :=
  if 37*65536≤a∧a < 37*65536+17*2048∧a%1024 < 256 then a-8*65536
  else messageSource a
def childStack (q:Stack):Stack:=q ∘ childAddr
end Lvm6.KBB.Four
end

-- FourCheckpointTail.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.SPB Finset
open Lvm.ASM (εS)
open scoped ENNReal
structure PivotOut where
  sent:List E2
  beta:E2
  value:E2
  carry:E2
def values {n:ℕ} (a:List E2) (i:Fin n):E2:=a.getD i.val 0
def pivotValue (n:ℕ) (base:E2) (m:List E2) (beta:E2):E2 :=
  base + ∑ i:Fin n,values m i * beta^(i.val+1)
def pivotWithBase (n:ℕ) (total base:E2):VerifierProgram PivotOut:=do
  let m ← e2Reads n
  let x ← e2Sample 3
  pure ⟨m,x,pivotValue n base m x,total-base⟩
def pivot (split:Bool) (n:ℕ) (total:E2):VerifierProgram PivotOut :=
  if split then e2Read >>= fun base ↦ pivotWithBase n total base else pivotWithBase n total total
def PivotHolds {n:ℕ} (out:PivotOut) (a b:Fin n→E2) (rider:E2):Prop :=
  out.carry=rider∧out.value=(∑ i,values out.sent i * b i) +
    ∑ i,a i * out.beta^(i.val+1)
section Sound
variable {β:Type} [Finite β] {C:List Ev→Set β} {T:ℝ≥0∞}
theorem pivot_budget {n:ℕ} (hn:n≤6):((1:ℕ):ℝ≥0∞) * errG 3 n + 0≤εS:=by
  apply errG_le_εS
  have hc:(n:ℚ)≤6:=by exact_mod_cast hn
  unfold grpEps epsS
  norm_num
  linarith
open Classical in
noncomputable def pivotWithBaseSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (n:ℕ) (a b:β→Fin (n+1)→E2) (rider:β→E2) (total base:E2)
    (bound:((1:ℕ):ℝ≥0∞)*errG 3 (n+1) + T≤εS) :
    Spec (pivotWithBase (n+1) total base)
      (Doomed C (fun q ↦ total=(∑ i,a q i*b q i) + rider q∧R q))
      (fun o hist ↦ o.sent.length=n+1∧o.carry=total - base ∧
        Doomed C (fun q ↦ PivotHolds o (a q) (b q) (rider q)∧R q) hist)
      εS 0 T:=by
  unfold pivotWithBase
  refine (e2ReadsSpec (T:=0) hst _ zero_le n).bind' fun m ↦ ?_
  by_cases hm:m.length=n+1
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hm hd.1) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  let out:=fun x ↦ (⟨m,x,pivotValue (n+1) base m x,total-base⟩:PivotOut)
  refine ((doomE2SampleSpec hst hcard
    (fun q ↦ total=(∑ i,a q i*b q i) + rider q∧R q)
    (fun x q ↦ PivotHolds (out x) (a q) (b q) (rider q)∧R q)
    (errG 3 (n+1)) (fun q bad ↦ ?_) bound).mono
    (fun _ hd ↦ hd.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun x ↦ ?_
  · by_cases hr:R q
    · have hbad:total≠(∑ i,a q i*b q i) + rider q:=fun e ↦ bad ⟨e,hr⟩
      exact (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1,h.2.1⟩).trans
        (pivot_transfer (by decide:3≤64) (a q) (b q) (values m) base total (rider q) hbad)
    · exact (avgE_mono fun c ↦ indE_mono (q:=False) fun h ↦ hr h.2.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · exact (Spec.ret _).mono (fun _ hd ↦ ⟨hm,rfl,hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
open Classical in
noncomputable def pivotSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (split:Bool) (n:ℕ) (a b:β→Fin (n+1)→E2) (rider:β→E2) (total:E2)
    (bound:((1:ℕ):ℝ≥0∞)*errG 3 (n+1) + T≤εS) :
    Spec (pivot split (n+1) total)
      (Doomed C (fun q ↦ total=(∑ i,a q i*b q i) + rider q∧R q))
      (fun o hist ↦ o.sent.length=n+1∧Doomed C (fun q ↦ PivotHolds o (a q) (b q) (rider q)∧R q) hist)
      εS 0 T:=by
  cases split with
  | false =>
    exact (pivotWithBaseSpec hst hcard R n a b rider total total bound).mono
      (fun _ h ↦ h) (fun _ _ h ↦ ⟨h.1,h.2.2⟩) le_rfl le_rfl le_rfl
  | true =>
    exact (e2ReadSpec (T:=0) hst _ zero_le).bind' fun base ↦
      (pivotWithBaseSpec hst hcard R n a b rider total base bound).mono
        (fun _ h ↦ h) (fun _ _ h ↦ ⟨h.1,h.2.2⟩) le_rfl le_rfl le_rfl
end Sound
end Lvm6.KBB.Four
end

-- FourCheckpointStarter.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.SPB Lvm6.KsH
open Lvm.ASM (εS)
open scoped ENNReal
structure Start where
  row:List E2
  seg:List E2
  lane:List E2
def Start.point (s:Start):=s.row ++ s.seg
def Start.mask (s:Start):List E2:=Six.rhoPowF ++ s.lane.drop 2
def Start.weights (s:Start):=firstWeightsF s.lane
def Start.Shape (s:Start):Prop :=
  s.row.length=13∧s.seg.length=3∧s.lane.length=5 ∧
  s.point.length=16∧s.mask.length=9∧ne01 s.point∧ne01 s.mask
def starter:VerifierProgram Start:=do
  let (r,sl) ← head
  let s:Start:=⟨r,sl.take 3,sl.drop 3⟩
  VerifierProgram.require (ne01 s.point∧ne01 s.mask)
  pure s
def logicalStack (physical:Stack):Stack:=(Dup.dupS physical) ∘ childAddr
noncomputable def Start.holds (s:Start) (physical:Stack):Prop :=
  let q:=logicalStack physical
  let states:=fun back m x ↦ sbit (middle back 13 q (yOfB q) m x)
  Six.claimSumB (states false) 13 s.point s.weights +
    Six.claimSumB (states true) 13 s.point s.weights=0
open Classical in
noncomputable def starterSpec {β:Type} [Finite β] {C:List Ev→Set β}
    (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop) (stk:β→Stack) :
    Spec starter (Doomed C (fun q ↦ Lvm.KG.OutRel 13 25 (logicalStack (stk q))
      (yOfB (logicalStack (stk q)))∧R q))
      (fun s hist ↦ s.Shape∧Doomed C (fun q ↦ s.holds (stk q)∧R q) hist) εS 0 0:=by
  let c:=fun q ↦ logicalStack (stk q)
  unfold starter
  refine (headSpec hst hcard R c (fun q ↦ yOfB (c q))).bind' fun (r,sl) ↦ ?_
  let s:Start:=⟨r,sl.take 3,sl.drop 3⟩
  by_cases lens:r.length=13∧sl.length=8
  swap
  · exact Spec.dead.mono (fun _ hd ↦ lens ⟨hd.1,hd.2.1⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  have hs:s.seg.length=3:=by simp [s,lens.2]
  have hl:s.lane.length=5:=by simp [s,lens.2]
  refine (Spec.require (fun _ hd hg ↦ ⟨?_,Doomed.mono hd.2.2 fun q ⟨hv,hr⟩ ↦ ⟨?_,hr⟩⟩)).bind' fun _ ↦ Spec.ret s
  · exact ⟨lens.1,hs,hl,by simp [Start.point,s,lens.1,lens.2],
      by simp [Start.mask,Six.rhoPowF_length,hl],hg.1,hg.2⟩
  · have eq:=starter_eq 13 (middle false 13 (c q) (yOfB (c q)))
        (middle true 13 (c q) (yOfB (c q))) r s.seg s.lane lens.1 hs hl
    have cat:s.seg ++ s.lane=sl:=List.take_append_drop _ _
    rw [cat] at eq
    change s.holds (stk q) at hv
    change foldTF (foldTF _ r) sl 0=0
    rw [eq]
    dsimp only [Start.holds,Start.weights,Start.point,c,s] at hv ⊢
    exact hv
end Lvm6.KBB.Four
end

-- FourCheckpointFirst.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.K Lvm6.Ride Lvm6.SPB Lvm6.KsH Finset
def segmentIota (point w:List E2) (offset:ℕ):E2 :=
  sumF ((List.range 8).map fun m ↦
    eqAtF (point.drop 13) m * sumF ((List.range 64).filterMap fun j ↦
      if (Lvm.keccakRC.getD (6*(m%4)+offset) 0).toNat.testBit j then some (w.getD j 0) else none))
theorem segmentIota_eq (p w:List E2) (offset:ℕ) :
    segmentIota p w offset =
    ∑ m∈range 8,eqAtF (p.drop 13) m * iotaWF (keccakRC.getD (6*(m%4)+offset) 0) w:=by
  unfold segmentIota
  rw [sumF_map_range]
  refine sum_congr rfl fun m _ ↦ congrArg (_ * ·) ?_
  rw [sumF_filterMap_range,iotaWF,keccakRC_eqV]
noncomputable def forwardBits (col:Stack) (u j:ℕ):E2 :=
  let m:=(u/8192)%4
  let st:=roundsFrom (6*m) 3 (checkpoint 13 col (yOfB col) m (u%8192))
  bitF (Lb (sbit st) j)
noncomputable def backwardRow (col:Stack) (u:ℕ):ℕ→Bool :=
  chiB (Lb (sbit (tableState 13 (middle true 13 col (yOfB col)) u)))
noncomputable def firstCube (s:Start) (physical:Stack) (acc:List E2):E2 :=
  let col:=logicalStack physical
  let w:=fun j ↦ s.weights.getD j 0
  let v:=inverseRoundWeights w
  eqCubeSumF s.point 16 (instanceValue 16 w (fun j ↦ v.getD j 0) (fun _ ↦ 0)
    (forwardBits col) (fun u j ↦ bitF (backwardRow col u j))
    (fun u j ↦ bitF (chiB (backwardRow col u) j))) acc
theorem firstCube_family {β:Type} (s:Start) (hs:s.point.length=16) (stk:β→Stack) :
    EqFamilyF (fun q acc ↦ firstCube s (stk q) acc) s.point 2 :=
  instance_family _ _ hs _ _ _ _ _ _
theorem firstCube_start (s:Start) (physical:Stack) (hp:s.point.length=16) :
    firstCube s physical []=segmentIota s.point s.weights 3↔s.holds physical:=by
  let col:=logicalStack physical
  let w:=fun j ↦ s.weights.getD j 0
  let f:=middle false 13 col (yOfB col)
  let b:=middle true 13 col (yOfB col)
  have frow (u:ℕ) :
      weightedProduct w (forwardBits col u) (forwardBits col u) +
        iotaWF (keccakRC.getD (6*((u/8192)%4)+3) 0) s.weights =
      weightedDirect w (fun j ↦ bitF (sbit (tableState 13 f u) j)):=by
    let m:=(u/8192)%4
    let st:=checkpoint 13 col (yOfB col) m (u%8192)
    have hm:m < 4:=Nat.mod_lt _ (by decide)
    have e := @roundsFrom_succ (6*m) 3 (by omega) st
    change _=weightedDirect w (fun j ↦ bitF (sbit (roundsFrom (6*m) 4 st) j))
    rw [e,strip_iota]
    apply congrArg (_ + ·)
    exact (sum_iotaBF _ _).symm
  have brow (u:ℕ):=back_cross_value w (tableState 13 b u)
  have total:firstCube s physical [] + segmentIota s.point s.weights 3 =
      Six.claimSumB (fun m x ↦ sbit (f m x)) 13 s.point s.weights +
      Six.claimSumB (fun m x ↦ sbit (b m x)) 13 s.point s.weights:=by
    rw [firstCube,instance_start,segmentIota_eq,← Six.sum_segmentB (h:=13) hp]
    unfold Six.claimSumB
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← mul_add,← mul_add]
    refine congrArg (eqAtF s.point u * ·) ?_
    have h:=frow u
    have k:=brow u
    have z:weightedDirect (fun _ ↦ (0:E2)) (fun j ↦ bitF (backwardRow col u j))=0:=by
      simp only [weightedDirect,zero_mul,sum_const_zero]
    rw [z,add_zero]
    have row:=congrArg₂ (· + ·) h k
    rw [add_right_comm] at row
    simp only [backwardRow,w,col,f,b,tableState,weightedDirect,Nat.reducePow] at row ⊢
    with_reducible_and_instances exact row
  dsimp only [Start.holds]
  dsimp only [f,b,col] at total
  rw [← total,addF_eq_zero_iff]
end Lvm6.KBB.Four
end

-- FourCheckpointFirstTables.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.K Lvm6.SPB Finset
section Halves
variable {F:Type} [Field F]
def half {n:ℕ} (a:ℕ→F) (i:Fin n) (j:ℕ):=a (512*i.val+j)
theorem half_dot (n:ℕ) (a b:ℕ→F) :
    ∑ i:Fin n,∑ j∈range 512,half a i j * half b i j =
      ∑ j∈range (n*512),a j * b j:=by
  rw [sum_range_mulB]
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ ∑ j∈range 512,a (512*i+j) * b (512*i+j)) n
def crossAs (t y:ℕ→F):Fin 6→ℕ→F :=
  Fin.addCases (m:=2) (n:=4) (half (aTabA t)) (half (crossA y))
def crossBs (w:List F) (v t y z:ℕ→F):Fin 6→ℕ→F :=
  Fin.addCases (m:=2) (n:=4) (half (cycleB w (fun _ ↦ 0) t)) (half (crossB v y z))
theorem halves_cross_start (w:List F) (v t y z:ℕ→F) :
    (∑ i,∑ j∈range 512,crossAs t y i j * crossBs w v t y z i j) =
    weightedProduct (fun j ↦ w.getD j 0) t t + weightedProduct v y z:=by
  rw [Fin.sum_univ_add (a:=2) (b:=4)
    (fun i ↦ ∑ j∈range 512,crossAs t y i j * crossBs w v t y z i j)]
  simp only [crossAs,crossBs,Fin.addCases_left,Fin.addCases_right]
  exact (congrArg₂ (· + ·) (half_dot 2 _ _) (half_dot 4 _ _)).trans (cross_exit w v t y z).symm
end Halves
noncomputable def firstAs (q:Stack) (p:List E2):Fin 6→ℕ→E2 :=
  let c:=logicalStack q
  crossAs (column 16 (forwardBits c) p) (column 16 (fun u j ↦ bitF (backwardRow c u j)) p)
noncomputable def firstBs (s:Start) (q:Stack) (p:List E2):Fin 6→ℕ→E2 :=
  let c:=logicalStack q
  let v:=inverseRoundWeights (fun j ↦ s.weights.getD j 0)
  crossBs s.weights (fun j ↦ v.getD j 0) (column 16 (forwardBits c) p)
    (column 16 (fun u j ↦ bitF (backwardRow c u j)) p)
    (column 16 (fun u j ↦ bitF (chiB (backwardRow c u) j)) p)
noncomputable def firstPositions (s:Start) (q:Stack) (p acc:List E2):E2 :=
  eqCubeSumF s.mask 9 (positionTerms (maskedPositions (firstAs q p) s.mask) (firstBs s q p)) acc
theorem firstPositions_family {β:Type} (s:Start) (hs:s.mask.length=9)
    (stk:β→Stack) (p:List E2) :
    EqFamilyF (fun q acc ↦ firstPositions s (stk q) p acc) s.mask 2 :=
  position_eq_family _ hs _ _
theorem firstPositions_input (s:Start) (hs:s.Shape) (q:Stack) (p:List E2) (hp:p.length=16) :
    firstPositions s q p []=firstCube s q p:=by
  rw [firstPositions,position_eq_nil _ _ _ hs.2.2.2.2.2.2,firstCube,
    eqCubeSumF_full _ 16 _ hp hs.2.2.2.1]
  dsimp only [instanceValue,firstAs,firstBs]
  rw [halves_cross_start]
  simp only [weightedDirect,zero_mul,sum_const_zero,add_zero]
theorem firstPositions_output (s:Start) (hs:s.mask.length=9) (q:Stack)
    (p z:List E2) (hz:z.length=9) :
    firstPositions s q p z = ∑ i,
      aMle (maskedPositions (firstAs q p) s.mask i) 0 z * aMle (firstBs s q p i) 0 z :=
  eqCubeSumF_full _ 9 _ hz hs
end Lvm6.KBB.Four
end
