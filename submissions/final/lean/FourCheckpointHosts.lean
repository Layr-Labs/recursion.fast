import FourCheckpointThirdRider
import SixCheckpointFastCaller

-- FourCheckpointLastRider.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm6.KBB.Six Finset
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal
variable {β:Type} [Finite β] {C:List Ev→Set β} {T:ℝ≥0∞}
structure LastExit where
  claim:PositionExit
  wirePoint:List E2
  wireValue:E2
  leafPoint:List E2
  leafValue:E2
def lastLayer (pt:List E2) (initial:E2) (carry wireMul treeMul:E2)
    (rootPoint treePrefix:List E2):VerifierProgram LastExit :=
  e2Sample gC1 >>= fun join ↦
  packRoundsN gC3 pt (initial + join * carry) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 3 (List.replicate 2 none) >>= fun first ↦
  WeightedFamily.treeLastW (join * treeMul) rootPoint (treePrefix ++ first.1) first.2 >>= fun leaf ↦
  sumcheckE2 gC2 leaf.1 3 (List.replicate 6 none) >>= fun middle ↦
  e2Read >>= fun wfin ↦
  sumcheckE2 gC2 (middle.2 + join * wireMul * wfin) 3 (List.replicate 1 none) >>= fun last ↦
  let point:=first.1 ++ middle.1 ++ last.1
  pivot false 4 last.2 >>= fun tail ↦
  pure ⟨⟨vp.2,point,tail⟩,first.1 ++ middle.1,wfin,leaf.2.1,leaf.2.2⟩
private theorem last_exit {n:ℕ} (e:PositionExit) (a b:List E2→Fin n→ℕ→E2)
    (h:e.tail.carry=0 ∧ e.Holds a b) :
    PivotHolds e.tail (fun i ↦ aMle (a e.point i) 0 e.positions)
      (fun i ↦ aMle (b e.point i) 0 e.positions) 0 := h
open Classical in
noncomputable def lastLayerSpec (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (R:β→Prop)
    (pt:List E2) (hpt:pt.length=16) (initial:E2) (hostA:β→List E2→E2)
    (as bs:β→List E2→Fin 4→ℕ→E2)
    (eqFamily:EqFamilyF hostA pt 2)
    (bridge : ∀ q p,p.length=16→hostA q p=positionFamily (as q p) (bs q p) [])
    (rd:Rider β) (γ:E2) (xs wirePre:List E2) (hw:wirePre.length=13)
    (leaf:β→ℕ→E2) (z treePre:List E2) (hz:z.length=6) (ht:treePre.length=4)
    (carry wireMul treeMul:E2) (hb:((1:ℕ):ℝ≥0∞) * errG 3 4 + T≤εS) :
    Spec (lastLayer pt initial carry wireMul treeMul z treePre)
      (Doomed C (fun q ↦ initial=hostA q [] ∧
        carry=wireMul * rd.wPl γ xs q wirePre + treeMul * WeightedFamily.treeRound leaf 6 z q treePre∧R q))
      (fun out hist ↦ out.claim.point.length=16∧out.claim.positions.length=9∧out.claim.tail.sent.length=4∧out.wirePoint.length=8∧out.leafPoint.length=7 ∧
        out.claim.tail.carry=0∧Doomed C (fun q ↦ (out.claim.tail.carry=0∧out.claim.Holds (as q) (bs q)) ∧
          out.wireValue=rd.W q γ xs (wirePre ++ out.wirePoint) ∧
          out.leafValue=Tree.mle (leaf q) 7 out.leafPoint∧R q) hist) εS 0 T:=by
  let pending:=fun q ↦ wireMul * rd.wPl γ xs q wirePre + treeMul * WeightedFamily.treeRound leaf 6 z q treePre
  unfold lastLayer
  refine ((joinSpecK (T:=0) hst hcard (g:=gC1) (by norm_num) (initial)
      carry (fun q ↦ hostA q []) pending R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc,hk,hr⟩ ↦
      ⟨hc,hk,hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun join ↦ ?_
  refine ((packGNSpec (T:=0) hst hcard R
      ((EqFamilyF.mono eqFamily (by norm_num:2≤3)).add_const
        (fun q ↦ join * pending q))
      (by norm_num) (g:=gC3) (by norm_num) errG_c3 pt []
      (initial + join * carry) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hr⟩ ↦ ⟨hv,hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hp:vp.2.length=16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hp (hd.1.trans hpt)) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have two:=((((position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2))).le (by norm_num:2≤9)).addMul
    (rd.wPl_shift γ xs wirePre) (by norm_num) (by omega) (join * wireMul)).addMul
    ((treeRound_family leaf 6 z).shift treePre) (by norm_num) (by omega) (join * treeMul)
  refine ((sumcheckGSpec (T:=0) hst hcard R two (count:=3) (by norm_num) (by norm_num)
      (g:=gC3) (by norm_num) errG_q3 2 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      rw [hv,List.nil_append,bridge q vp.2 hp]
      simp only [pending,List.append_nil,mul_add,mul_assoc,add_assoc],hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun first ↦ ?_
  by_cases hf:first.1.length=2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hf hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have h6:(treePre ++ first.1).length=6:=by simp [ht,hf]
  let rest:=fun q ↦ positionFamily (as q vp.2) (bs q vp.2) first.1 +
    join * wireMul * rd.wPl γ xs q (wirePre ++ first.1)
  refine ((WeightedFamily.treeLastWSpec (T:=0) hst hcard (join * treeMul) z (treePre ++ first.1) first.2
    leaf 6 h6 rest R errG_c1).mono
    (fun _ hd ↦ by simpa only [List.nil_append] using hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun lf ↦ ?_
  by_cases hl:lf.2.1.length=7
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have shared:=((position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)).le (by norm_num:8≤9)).addMul
    (rd.wPl_shift γ xs wirePre) (by norm_num) (by omega) (join * wireMul)
  let Side:=fun q ↦ lf.2.2=Tree.mle (leaf q) 7 lf.2.1∧R q
  refine ((sumcheckGSpec (T:=0) hst hcard Side shared (count:=3) (by norm_num) (by norm_num)
      (g:=gC2) (by norm_num) errG_c2 6 first.1 lf.1 (by omega)).mono
    (fun _ hd ↦ hd.2) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun mid ↦ ?_
  by_cases hm:mid.1.length=6
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hm hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let wp:=first.1 ++ mid.1
  have h8:wp.length=8:=by simp [wp,hf,hm]
  have h21:(wirePre ++ wp).length=21:=by simp [hw,h8]
  refine ((e2ReadSpec (T:=0) hst _ zero_le).mono (fun _ hd ↦ hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun wfin ↦ ?_
  let W:=fun q ↦ rd.W q γ xs (wirePre ++ wp)
  let SideW:=fun q ↦ wfin=W q∧Side q
  refine ((sumcheckGSpec (T:=0) hst hcard SideW
    (position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)) (count:=3) (by decide) (by decide)
    (g:=gC2) (by decide) errG_c2 1 wp (mid.2 + join * wireMul * wfin) (by omega)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hwfin,hr⟩ ↦ ⟨by
      change wfin=rd.W q γ xs (wirePre ++ wp) at hwfin
      rw [rd.wPl_full γ xs _ h21,← hwfin,← hv,add_assoc,CharTwo.add_self_eq_zero,add_zero],hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun last ↦ ?_
  by_cases hn:last.1.length=1
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hn hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let all:=wp ++ last.1
  have h9:all.length=9:=by simp [all,h8,hn]
  let aa:=fun q (i:Fin 4) ↦ aMle (as q vp.2 i) 0 all
  let bb:=fun q (i:Fin 4) ↦ aMle (bs q vp.2 i) 0 all
  refine ((pivotWithBaseSpec (T:=T) hst hcard SideW 3 aa bb (fun _ ↦ 0) last.2 last.2 hb).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      rw [position_full _ _ h9]
      simpa only [positionTerms,aa,bb,add_zero] using hv,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hp,h9,hd.1,h8,hl,
    hd.2.1.trans (sub_self _),Doomed.mono hd.2.2 fun q h ↦
      ⟨last_exit ⟨vp.2,all,t⟩ (as q) (bs q) h.1,h.2⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Lvm6.KBB.Four
namespace Lvm6.KBB.Four.Fast
open LeanVM.Parameters LeanVM.Protocol.Compile Lvm Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.V Lvm6.VBMulti
open Lvm6.KBB.Six.Fast Finset
structure PivotF where
  sent:List FE2
  beta:FE2
  value:FE2
  carry:FE2
def PivotF.dec (p:PivotF):PivotOut :=
  ⟨p.sent.map FE2.toE2,p.beta.toE2,p.value.toE2,p.carry.toE2⟩
def pivotBaseF (n:ℕ) (total base:FE2):VF PivotF :=
  VF.bind (fE2Reads n) fun sent => VF.bind (fE2Sample 3) fun beta =>
    VF.pure ⟨sent,beta,base + ∑ i:Fin n,sent.getD i.val 0 * beta^(i.val+1),total-base⟩
def pivotF (split:Bool) (n:ℕ) (total:FE2):VF PivotF :=
  if split then VF.bind fReadF (pivotBaseF n total) else pivotBaseF n total total
theorem pivotTwin (split:Bool) (n:ℕ) (total:FE2) :
    TwinF PivotF.dec (pivot split n total.toE2) (pivotF split n total):=by
  have baseTwin (base:FE2):TwinF PivotF.dec (pivotWithBase n total.toE2 base.toE2)
      (pivotBaseF n total base):=by
    unfold pivotWithBase pivotBaseF
    refine tw_bind (tw_e2Reads n) fun m => tw_bind (tw_e2Sample 3) fun x => tw_pure ?_
    simp only [PivotF.dec,pivotValue,values,← coe_tE,map_add,map_sum,map_mul,map_pow,map_getD,map_sub]
  cases split
  · exact baseTwin total
  · exact tw_bind tw_e2Read baseTwin
structure PositionF where
  point:List FE2
  positions:List FE2
  tail:PivotF
def PositionF.dec (p:PositionF):PositionExit :=
  ⟨p.point.map FE2.toE2,p.positions.map FE2.toE2,p.tail.dec⟩
def secondD (r:PositionF × (List FE2 × FE2 × List FE2) × FE2 × FE2 × FE2 × List FE2 × List FE2) :
    PositionExit × (List E2 × E2 × List E2) × E2 × E2 × E2 × List E2 × List E2 :=
  (r.1.dec,(r.2.1.1.map FE2.toE2,FE2.toE2 r.2.1.2.1,r.2.1.2.2.map FE2.toE2),FE2.toE2 r.2.2.1,
    FE2.toE2 r.2.2.2.1,FE2.toE2 r.2.2.2.2.1,r.2.2.2.2.2.1.map FE2.toE2,r.2.2.2.2.2.2.map FE2.toE2)
def secondF (phiF:List FE2→FE2) (pt:List FE2) (initial:FE2) (K0 m0 lam:FE2) (pt25:List FE2) :
    VF (PositionF × (List FE2 × FE2 × List FE2) × FE2 × FE2 × FE2 × List FE2 × List FE2) :=
  VF.guard (ne01F pt) <|
  VF.bind (fE2Samples gC1 5) fun τ' => VF.bind (fE2Sample gC1) fun μ => VF.bind (fE2Sample gC1) fun ρ1 =>
  VF.bind (fPackRoundsN gC3 pt (initial + ρ1 * K0)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 3 (List.replicate 2 none)) fun l2 =>
  VF.bind (fAccEnd phiF lam (ρ1 * m0) (pt25 ++ vp.2 ++ l2.1) l2.2) fun ae =>
  VF.bind (fSumcheckB gC3 ae.1 3 (List.replicate 3 none)) fun l3 =>
  match fWarp τ' (l2.1 ++ l3.1) with
  | none => fun _ _ => none
  | some (zs,x5) =>
  VF.bind (fE2Reads 3) fun abc =>
  VF.bind (fE2Sample gC2) fun γ => VF.bind (fE2Sample gC1) fun ρw =>
  VF.bind (fTreeEndW ae.2.2 ae.2.1 l3.1 (l3.2 +
      μ * (zs * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) +
      ρw * (abc.getD 0 0 + γ * abc.getD 1 0 + γ * γ * abc.getD 2 0))) fun te =>
  VF.bind (fSumcheckB gC3 te.1 3 (List.replicate 4 none)) fun l4 =>
  VF.bind (pivotF true 4 l4.2) fun t =>
  VF.bind (fTreeEndW te.2.2 te.2.1 l4.1 t.carry) fun tb =>
  VF.pure (⟨vp.2,l2.1 ++ l3.1 ++ l4.1,t⟩,(vp.2 ++ x5,γ,l4.1),tb.1,ρw,tb.2.2,tb.2.1,pt25 ++ vp.2 ++ l2.1)
theorem secondTwin (phi:List E2→E2) (phiF:List FE2→FE2)
    (hphi : ∀ p,FE2.toE2 (phiF p)=phi (p.map FE2.toE2)) (pt:List FE2) (initial:FE2) (K0 m0 lam:FE2)
    (pt25:List FE2) :
    TwinP (fun r => r.2.1.2.2.length=4) secondD
      (secondLayer phi (pt.map FE2.toE2) initial.toE2 (FE2.toE2 K0) (FE2.toE2 m0) (FE2.toE2 lam) (pt25.map FE2.toE2))
      (secondF phiF pt initial K0 m0 lam pt25):=by
  unfold secondLayer secondF
  simp only [fSumcheckB_eq]
  refine tw_guardT _ _ (ne01F_iff pt) ?_
  refine tw_bindG (tw_e2Samples gC1 5) fun τ' => tw_bindG (tw_e2Sample gC1) fun μ =>
    tw_bindG (tw_e2Sample gC1) fun ρ1 =>
    tw_bindG (tw_packRoundsNE gC3 pt _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 3 2 vp.1) fun l2 hl2 => ?_
  · rw [toE2_add',toE2_mul']
  refine twP_bind (tw_accEnd phi phiF hphi lam (ρ1 * m0) (pt25 ++ vp.2 ++ l2.1) l2.2 _ _ _ _ rfl ?_ ?_ rfl)
    fun ae _ => ?_
  · rw [toE2_mul']
  · simp only [pkD,scD,List.map_append]
  refine twP_bind (tw_sumcheckPlainL gC3 3 3 ae.1) fun l3 hl3 => ?_
  have e5:(scD l2).1 ++ (scD l3).1=(l2.1 ++ l3.1).map FE2.toE2:=by simp only [scD,List.map_append]
  rw [e5,fWarp_dec]
  cases fWarp τ' (l2.1 ++ l3.1) with
  | none => exact twW_failR
  | some r =>
  obtain ⟨zs,x5⟩:=r
  simp only [Option.map_some,warpD]
  refine tw_bindG (tw_e2Reads 3) fun abc =>
    tw_bindG (tw_e2Sample gC2) fun γ => tw_bindG (tw_e2Sample gC1) fun ρw => ?_
  refine tw_bindG (tw_treeEndWE ae.2.2 ae.2.1 l3.1 _ _ _ _ _ rfl rfl rfl ?_) fun te => ?_
  · simp only [scD,toE2_add',toE2_mul',toE2_getD,pow_two]
  refine twP_bind (tw_sumcheckPlainL gC3 3 4 te.1) fun l4 hl4 => ?_
  refine tw_bindG (pivotTwin true 4 l4.2) fun t => ?_
  refine tw_bindG (tw_treeEndWE te.2.2 te.2.1 l4.1 t.carry _ _ _ _ rfl rfl rfl rfl) fun tb => twP_pure ?_ hl4
  simp only [secondD,PositionF.dec,PivotF.dec,pkD,scD,aeD,List.map_append]
def thirdD (r:PositionF × List FE2 × FE2 × FE2 × FE2 × List FE2 × List FE2) :
    PositionExit × List E2 × E2 × E2 × E2 × List E2 × List E2 :=
  (r.1.dec,r.2.1.map FE2.toE2,FE2.toE2 r.2.2.1,FE2.toE2 r.2.2.2.1,FE2.toE2 r.2.2.2.2.1,
    r.2.2.2.2.2.1.map FE2.toE2,r.2.2.2.2.2.2.map FE2.toE2)
def thirdF (pt:List FE2) (initial:FE2) (K1 σC:FE2) (z5:List FE2) :
    VF (PositionF × List FE2 × FE2 × FE2 × FE2 × List FE2 × List FE2) :=
  VF.bind (fE2Sample gC1) fun ρ2 =>
  VF.bind (fPackRoundsN gC3 pt (initial + ρ2 * K1)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 3 (List.replicate 5 none)) fun l5 =>
  VF.bind (fTreeEndW (ρ2 * σC) z5 l5.1 l5.2) fun te =>
  VF.bind (fSumcheckB gC3 te.1 3 (List.replicate 4 none)) fun l4 =>
  VF.bind (pivotF true 6 l4.2) fun t =>
  VF.pure (⟨vp.2,l5.1 ++ l4.1,t⟩,l5.1 ++ l4.1,t.carry,ρ2,te.2.2,te.2.1,l4.1)
theorem thirdTwin (pt:List FE2) (initial:FE2) (K1 σC:FE2) (z5:List FE2) :
    TwinP (fun r => r.2.1.length=9) thirdD
      (thirdLayer (pt.map FE2.toE2) initial.toE2 (FE2.toE2 K1) (FE2.toE2 σC) (z5.map FE2.toE2)) (thirdF pt initial K1 σC z5):=by
  unfold thirdLayer thirdF
  simp only [fSumcheckB_eq]
  refine tw_bindG (tw_e2Sample gC1) fun ρ2 =>
    tw_bindG (tw_packRoundsNE gC3 pt _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 3 5 vp.1) fun l5 hl5 =>
    tw_bindG (tw_treeEndWE (ρ2 * σC) z5 l5.1 l5.2 _ _ _ _ ?_ rfl rfl rfl) fun te =>
    twP_bind (tw_sumcheckPlainL gC3 3 4 te.1) fun l4 hl4 => ?_
  · rw [toE2_add',toE2_mul']
  · rw [toE2_mul']
  refine tw_bindG (pivotTwin true 6 l4.2) fun t => twP_pure ?_ (by simp [hl5,hl4])
  simp only [thirdD,PositionF.dec,PivotF.dec,pkD,scD,aeD,List.map_append]
structure LastF where
  claim:PositionF
  wirePoint:List FE2
  wireValue:FE2
  leafPoint:List FE2
  leafValue:FE2
def LastF.dec (s:LastF):LastExit :=
  ⟨s.claim.dec,s.wirePoint.map FE2.toE2,s.wireValue.toE2,s.leafPoint.map FE2.toE2,s.leafValue.toE2⟩
def lastF (pt:List FE2) (initial:FE2) (carry wireMul treeMul:FE2) (root pre:List FE2):VF LastF :=
  VF.bind (fE2Sample gC1) fun j =>
  VF.bind (fPackRoundsN gC3 pt (initial + j * carry)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 3 (List.replicate 2 none)) fun fst =>
  VF.bind (fTreeLastW (j * treeMul) root (pre ++ fst.1) fst.2) fun leaf =>
  VF.bind (fSumcheckB gC2 leaf.1 3 (List.replicate 6 none)) fun mid =>
  VF.bind fReadF fun w =>
  VF.bind (fSumcheckB gC2 (mid.2 + j * wireMul * w) 3 (List.replicate 1 none)) fun last =>
  let p:=fst.1 ++ mid.1 ++ last.1
  VF.bind (pivotF false 4 last.2) fun tail =>
    VF.pure ⟨⟨vp.2,p,tail⟩,fst.1 ++ mid.1,w,leaf.2.1,leaf.2.2⟩
theorem lastTwin (pt:List FE2) (initial:FE2) (carry wireMul treeMul:FE2) (root pre:List FE2) :
    TwinP (fun out => out.wirePoint.length=8) LastF.dec
      (lastLayer (pt.map FE2.toE2) initial.toE2 carry.toE2 wireMul.toE2 treeMul.toE2 (root.map FE2.toE2) (pre.map FE2.toE2))
      (lastF pt initial carry wireMul treeMul root pre):=by
  unfold lastLayer lastF
  simp only [fSumcheckB_eq]
  refine tw_bindG (tw_e2Sample gC1) fun j => tw_bindG (tw_packRoundsNE gC3 pt _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 3 2 vp.1) fun fst hf => ?_
  · rw [toE2_add',toE2_mul']
  refine tw_bindG (tw_treeLastWE (j * treeMul) root (pre ++ fst.1) fst.2 _ _ _ _ ?_ rfl ?_ rfl) fun leaf =>
    twP_bind (tw_sumcheckPlainL gC2 3 6 leaf.1) fun mid hm =>
    tw_bindG tw_e2Read fun w =>
    twP_bind (tw_sumcheckPlainLE gC2 3 1 (mid.2 + j * wireMul * w) _ ?_) fun last hl => ?_
  · rw [toE2_mul']
  · simp only [scD,List.map_append]
  · simp only [scD,toE2_add',toE2_mul']
  refine tw_bindG (pivotTwin false 4 last.2) fun t => twP_pure ?_ ?_
  · simp only [LastF.dec,PositionF.dec,pkD,scD,aeD,List.map_append]
  · show (fst.1 ++ mid.1).length=8
    rw [List.length_append,hf,hm]
end Lvm6.KBB.Four.Fast
end

-- FourCheckpointCycle.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset
def cycleAs (t y:ℕ→E2):Fin 4→ℕ→E2 :=
  Fin.addCases (m:=2) (n:=2) (half (aTabA t)) (half (aTabA y))
def cycleBs (w:Weights) (t y:ℕ→E2):Fin 4→ℕ→E2 :=
  Fin.addCases (m:=2) (n:=2) (half (cycleB w.forward (fun _ ↦ 0) t))
    (half (cycleB w.backward (fun j ↦ w.direct.getD j 0) y))
theorem halves_cycle_start (w:Weights) (t y:ℕ→E2) :
    positionFamily (cycleAs t y) (cycleBs w t y) [] =
      weightedProduct (fun j ↦ w.forward.getD j 0) t t +
      weightedProduct (fun j ↦ w.backward.getD j 0) y y +
      weightedDirect (fun j ↦ w.direct.getD j 0) y:=by
  rw [position_nil,Fin.sum_univ_add (a:=2) (b:=2)
    (fun i ↦ ∑ j∈range 512,cycleAs t y i j * cycleBs w t y i j)]
  simp only [cycleAs,cycleBs,Fin.addCases_left,Fin.addCases_right]
  rw [half_dot,half_dot]
  with_reducible_and_instances exact (cycle_exit w.forward w.backward
    (fun j ↦ w.direct.getD j 0) t y).symm
def cycleWeights (w:Weights) (a b c d:ℕ→E2):Weights :=
  ⟨linearTransposeF (cycleVector a b w.forward (fun _ ↦ 0)),
    cycleVector c d w.backward (fun j ↦ w.direct.getD j 0),[]⟩
theorem cycle_transport (w:Weights) (point:List E2)
    (f:ℕ→ℕ→Bool) (y:ℕ→ℕ→E2) (out:PositionExit)
    (holds:out.Holds (fun p ↦ cycleAs (column 16 (fun u j ↦ bitF (Lb (f u) j)) p)
      (column 16 y p)) (fun p ↦ cycleBs w (column 16 (fun u j ↦ bitF (Lb (f u) j)) p)
      (column 16 y p))) (hp:out.point=point) :
    let m:=fun j ↦ out.tail.sent.getD j 0
    let a:=pivotA 0 out.positions (fun _ ↦ 1) out.tail.beta
    let b:=pivotB 0 out.positions m
    let c:=pivotA 2 out.positions (fun _ ↦ 1) out.tail.beta
    let d:=pivotB 2 out.positions m
    let nw:=cycleWeights w a b c d
    out.tail.value + (a 960 + c 960) =
      weightedDirect (fun j ↦ nw.forward.getD j 0) (column 16 (fun u j ↦ bitF (f u j)) point) +
      weightedDirect (fun j ↦ nw.backward.getD j 0) (column 16 y point):=by
  subst point
  dsimp only
  unfold PositionExit.Holds at holds
  rw [← sum_add_distrib] at holds
  conv at holds => rhs; arg 2; ext i; rw [add_comm]
  let t:=column 16 (fun u j ↦ (bitF (Lb (f u) j):E2)) out.point
  let s:=column 16 y out.point
  let m:=fun j ↦ out.tail.sent.getD j 0
  have blocks:=pivot_blocks 2 out.positions (fun _ ↦ (1:E2)) m
    (aTabA t) (cycleB w.forward (fun _ ↦ 0) t)
    (aTabA s) (cycleB w.backward (fun j ↦ w.direct.getD j 0) s) out.tail.beta
  simp only [mul_one] at blocks
  rw [holds]
  unfold cycleAs cycleBs values
  rw [blocks,cycle_flat,cycle_flat,column_transpose]
  dsimp only [cycleWeights]
  have cancel (a b x z:E2):(a+x+(b+z))+(a+b)=x+z:=by
    calc
      _=(a+a)+(b+b)+(x+z):=by ac_rfl
      _=_:=by simp only [CharTwo.add_self_eq_zero,zero_add]
  with_reducible_and_instances exact cancel _ _ _ _
noncomputable def backRowAt (last:Bool) (col:Stack) (u:ℕ):ℕ→Bool :=
  let m:=(u/8192)%4
  let e:=checkpoint 13 col (yOfB col) (m+1) (u%8192)
  chiB (Lb (sbit (backStart (6*m) e last)))
noncomputable def backEndpoint (last:Bool) (col:Stack) (u:ℕ):KeccakState :=
  let m:=(u/8192)%4
  backEnd (6*m) (checkpoint 13 col (yOfB col) (m+1) (u%8192)) last
theorem column_iota (last:Bool) (col:Stack) (p w:List E2) (hp:p.length=16) :
    weightedDirect (fun j ↦ w.getD j 0) (column 16 (fun u j ↦ bitF (backRowAt last col u j)) p) =
      weightedDirect (fun j ↦ w.getD j 0) (column 16 (fun u j ↦ bitF (sbit (backEndpoint last col u) j)) p) +
      segmentIota p w (if last then 5 else 4):=by
  rw [weighted_column,weighted_column,segmentIota_eq,← Six.sum_segmentB (h:=13) hp,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [← mul_add]
  apply congrArg (_ * ·)
  let m:=(u/8192)%4
  let ep:=checkpoint 13 col (yOfB col) (m+1) (u%8192)
  have hc:backRC (6*m) last=keccakRC.getD (6*m+(if last then 5 else 4)) 0:=by
    cases last <;> rfl
  rw [← sum_iotaBF,weightedDirect,weightedDirect,← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← mul_add]
  have e:=back_pre_iota (F:=E2) (6*m) ep last j (mem_range.mp hj)
  rw [hc] at e
  exact congrArg (w.getD j 0 * ·) e.symm
end Lvm6.KBB.Four
end

-- FourCheckpointHosts.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset
noncomputable def forwardAt (col:Stack) (off u:ℕ):KeccakState :=
  let m:=(u/8192)%4
  roundsFrom (6*m) off (checkpoint 13 col (yOfB col) m (u%8192))
def bitsOf (s:ℕ→ℕ→Bool) (u j:ℕ):E2:=bitF (s u j)
noncomputable def stateBits (col:Stack) (off u:ℕ):=sbit (forwardAt col off u)
noncomputable def beforeChi (col:Stack) (off u:ℕ):=Lb (stateBits col off u)
noncomputable def cycleHost (last:Bool) (col:Stack) (w:Weights) (pt:List E2)
    (off:ℕ):List E2→E2 :=
  eqCubeSumF pt 16 (instanceValue 16 (fun j ↦ w.forward.getD j 0)
    (fun j ↦ w.backward.getD j 0) (fun j ↦ w.direct.getD j 0)
    (bitsOf (beforeChi col off)) (bitsOf (backRowAt last col)) (bitsOf (backRowAt last col)))
theorem cycleFamily {β:Type} (last:Bool) (stk:β→Stack) (w:Weights) (pt:List E2)
    (hp:pt.length=16) (off:ℕ) :
    EqFamilyF (fun q ↦ cycleHost last (stk q) w pt off) pt 2 :=
  instance_family _ _ hp _ _ _ _ _ _
noncomputable def cycleTablesA (last:Bool) (col:Stack) (off:ℕ) (p:List E2) :=
  cycleAs (column 16 (bitsOf (beforeChi col off)) p) (column 16 (bitsOf (backRowAt last col)) p)
noncomputable def cycleTablesB (last:Bool) (col:Stack) (w:Weights) (off:ℕ) (p:List E2) :=
  cycleBs w (column 16 (bitsOf (beforeChi col off)) p) (column 16 (bitsOf (backRowAt last col)) p)
theorem cycleBridge (last:Bool) (col:Stack) (w:Weights) (pt p:List E2) (off:ℕ)
    (hpt:pt.length=16) (hp:p.length=16) :
    cycleHost last col w pt off p =
    positionFamily (cycleTablesA last col off p) (cycleTablesB last col w off p) []:=by
  rw [cycleHost,eqCubeSumF_full _ 16 _ hp hpt,cycleTablesA,cycleTablesB,halves_cycle_start]
  rfl
theorem boolProduct (w:ℕ→E2) (a:ℕ→Bool) :
    weightedProduct w (fun j ↦ bitF (a j)) (fun j ↦ bitF (a j)) =
      weightedDirect w (fun j ↦ bitF (chiB a j)):=by
  unfold weightedProduct weightedDirect
  refine sum_congr rfl fun j _ ↦ congrArg (w j * ·) ?_
  exact (Six.bitF_chiB a j).symm
theorem forwardIota (col:Stack) (off u:ℕ) (hoff:off < 6) (w:List E2) :
    weightedProduct (fun j ↦ w.getD j 0) (bitsOf (beforeChi col off) u)
      (bitsOf (beforeChi col off) u) +
        iotaWF (keccakRC.getD (6*((u/8192)%4)+off) 0) w =
      weightedDirect (fun j ↦ w.getD j 0) (bitsOf (stateBits col (off+1)) u):=by
  let m:=(u/8192)%4
  let s:=checkpoint 13 col (yOfB col) m (u%8192)
  have hm:m < 4:=Nat.mod_lt _ (by decide)
  have e := @roundsFrom_succ (6*m) off (by omega) s
  change _=weightedDirect _ (fun j ↦ bitF (sbit (roundsFrom (6*m) (off+1) s) j))
  rw [e,strip_iota]
  apply congrArg (_ + ·)
  exact (sum_iotaBF _ _).symm
theorem cycleStart (last:Bool) (col:Stack) (w:Weights) (p:List E2) (hp:p.length=16)
    (off:ℕ) (ho:off < 6) :
    cycleHost last col w p off [] + segmentIota p w.forward off =
    linearValue w (column 16 (bitsOf (stateBits col (off+1))) p)
      (column 16 (bitsOf (backRowAt last col)) p)
      (column 16 (bitsOf (fun u ↦ chiB (backRowAt last col u))) p):=by
  rw [cycleHost,instance_start,segmentIota_eq,← Six.sum_segmentB (h:=13) hp,linearValue,
      weighted_column,weighted_column,weighted_column,← sum_add_distrib,← sum_add_distrib,
      ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [← mul_add]
  apply congrArg (eqAtF p u * ·)
  simp only [Nat.reducePow]
  rw [add_right_comm,add_right_comm (weightedProduct ..),forwardIota col off u ho w.forward]
  exact congrArg (· + _) (congrArg (_ + ·) (boolProduct _ (backRowAt last col u)))
noncomputable def crossHost (col:Stack) (w:Weights) (p:List E2):List E2→E2 :=
  let v:=inverseRoundWeights (fun j ↦ w.backward.getD j 0)
  let y:=backRowAt true col
  eqCubeSumF p 16 (instanceValue 16 (fun j ↦ w.forward.getD j 0) (fun j ↦ v.getD j 0)
    (fun _ ↦ 0) (bitsOf (beforeChi col 1)) (bitsOf y) (bitsOf (fun u ↦ chiB (y u))))
theorem crossFamily {β:Type} (stk:β→Stack) (w:Weights) (p:List E2) (hp:p.length=16) :
    EqFamilyF (fun q ↦ crossHost (stk q) w p) p 2 :=
  instance_family _ _ hp _ _ _ _ _ _
noncomputable def crossTablesA (col:Stack) (p:List E2) :=
  crossAs (column 16 (bitsOf (beforeChi col 1)) p) (column 16 (bitsOf (backRowAt true col)) p)
noncomputable def crossTablesB (col:Stack) (w:Weights) (p:List E2) :=
  let v:=inverseRoundWeights (fun j ↦ w.backward.getD j 0)
  let y:=backRowAt true col
  crossBs w.forward (fun j ↦ v.getD j 0) (column 16 (bitsOf (beforeChi col 1)) p)
    (column 16 (bitsOf y) p) (column 16 (bitsOf (fun u ↦ chiB (y u))) p)
theorem crossBridge (col:Stack) (w:Weights) (pt p:List E2)
    (hpt:pt.length=16) (hp:p.length=16) :
    crossHost col w pt p=positionFamily (crossTablesA col p) (crossTablesB col w p) []:=by
  rw [crossHost,eqCubeSumF_full _ 16 _ hp hpt,crossTablesA,crossTablesB,position_nil,
    halves_cross_start]
  simp only [instanceValue,weightedDirect,zero_mul,sum_const_zero,add_zero]
private theorem recover_row (w:ℕ→E2) (s:ℕ) (e:KeccakState) :
    let b:=sbit (backStart s e true)
    let y:=chiB (Lb b)
    weightedProduct (fun j ↦ (inverseRoundWeights w).getD j 0) (fun j ↦ bitF (y j))
      (fun j ↦ bitF (chiB y j)) = weightedDirect w (fun j ↦ bitF (sbit (backEnd s e false) j)):=by
  have h:backEnd s e false=backStart s e true:=by
    rw [backEnd]
    exact ite_eq_right (by decide)
  rw [h]
  exact back_cross_value w (backStart s e true)
theorem crossStart (col:Stack) (w:Weights) (p:List E2) (hp:p.length=16) :
    crossHost col w p [] + segmentIota p w.forward 1 =
    weightedDirect (fun j ↦ w.forward.getD j 0) (column 16 (bitsOf (stateBits col 2)) p) +
    weightedDirect (fun j ↦ w.backward.getD j 0)
      (column 16 (bitsOf (fun u ↦ sbit (backEndpoint false col u))) p):=by
  rw [crossHost,instance_start,segmentIota_eq,← Six.sum_segmentB (h:=13) hp,
    weighted_column,weighted_column,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← mul_add,← mul_add]
  refine congrArg (eqAtF p u * ·) ?_
  have empty (t:ℕ→E2):weightedDirect (fun _ ↦ (0:E2)) t=0:=by
    simp only [weightedDirect,zero_mul,sum_const_zero]
  simp only [Nat.reducePow]
  rw [empty,add_zero,add_right_comm,forwardIota col 1 u (by decide) w.forward]
  apply congrArg (_ + ·)
  let m:=(u/8192)%4
  let e:=checkpoint 13 col (yOfB col) (m+1) (u%8192)
  exact recover_row (fun j ↦ w.backward.getD j 0) (6*m) e
end Lvm6.KBB.Four
end
