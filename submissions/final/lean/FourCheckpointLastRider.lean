import FourCheckpointThirdRider
import SixCheckpointFastCaller

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm6.KBB.Six Finset
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

structure LastExit where
  claim : PositionExit
  wirePoint : List E2
  wireValue : E2
  leafPoint : List E2
  leafValue : E2

def lastLayer (pt : List E2) (initial : E2) (carry wireMul treeMul : E2)
    (rootPoint treePrefix : List E2) : VerifierProgram LastExit :=
  e2Sample gC1 >>= fun join ↦
  packRoundsN gC3 pt (initial + join * carry) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 3 (List.replicate 2 none) >>= fun first ↦
  WeightedFamily.treeLastW (join * treeMul) rootPoint (treePrefix ++ first.1) first.2 >>= fun leaf ↦
  sumcheckE2 gC2 leaf.1 3 (List.replicate 6 none) >>= fun middle ↦
  e2Read >>= fun wfin ↦
  sumcheckE2 gC2 (middle.2 + join * wireMul * wfin) 3 (List.replicate 1 none) >>= fun last ↦
  let point := first.1 ++ middle.1 ++ last.1
  pivot false 4 last.2 >>= fun tail ↦
  pure ⟨⟨vp.2,point,tail⟩, first.1 ++ middle.1, wfin, leaf.2.1, leaf.2.2⟩

open Classical in
/-- The fourth layer completes both pending riders on a single Keccak claim. -/
noncomputable def lastLayerSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (pt : List E2) (hpt : pt.length = 16) (initial : E2) (hostA : β → List E2 → E2)
    (as bs : β → List E2 → Fin 4 → ℕ → E2)
    (eqFamily : EqFamilyF hostA pt 2)
    (bridge : ∀ q p, p.length = 16 → hostA q p = positionFamily (as q p) (bs q p) [])
    (rd : Rider β) (γ : E2) (xs wirePre : List E2) (hw : wirePre.length = 13)
    (leaf : β → ℕ → E2) (z treePre : List E2) (hz : z.length = 6) (ht : treePre.length = 4)
    (carry wireMul treeMul : E2) (hb : ((1 : ℕ) : ℝ≥0∞) * errG 3 4 + T ≤ εS) :
    Spec (lastLayer pt initial carry wireMul treeMul z treePre)
      (Doomed C (fun q ↦ initial = hostA q [] ∧
        carry = wireMul * rd.wPl γ xs q wirePre + treeMul * WeightedFamily.treeRound leaf 6 z q treePre ∧ R q))
      (fun out hist ↦ out.claim.point.length = 16 ∧ out.claim.positions.length = 9 ∧ out.claim.tail.sent.length = 4 ∧ out.wirePoint.length = 8 ∧ out.leafPoint.length = 7 ∧
        out.claim.tail.carry = 0 ∧ Doomed C (fun q ↦ (out.claim.tail.carry = 0 ∧ out.claim.Holds (as q) (bs q)) ∧
          out.wireValue = rd.W q γ xs (wirePre ++ out.wirePoint) ∧
          out.leafValue = Tree.mle (leaf q) 7 out.leafPoint ∧ R q) hist) εS 0 T := by
  let pending := fun q ↦ wireMul * rd.wPl γ xs q wirePre + treeMul * WeightedFamily.treeRound leaf 6 z q treePre
  unfold lastLayer
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) (initial)
      carry (fun q ↦ hostA q []) pending R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hk, hr⟩ ↦
      ⟨hc, hk, hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun join ↦ ?_
  refine ((packGNSpec (T := 0) hst hcard R
      ((EqFamilyF.mono eqFamily (by norm_num : 2 ≤ 3)).add_const
        (fun q ↦ join * pending q))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 pt []
      (initial + join * carry) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hr⟩ ↦ ⟨hv, hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hp : vp.2.length = 16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hp (hd.1.trans hpt)) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have two := ((((position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2))).le (by norm_num : 2 ≤ 9)).addMul
    (rd.wPl_shift γ xs wirePre) (by norm_num) (by omega) (join * wireMul)).addMul
    ((treeRound_family leaf 6 z).shift treePre) (by norm_num) (by omega) (join * treeMul)
  refine ((sumcheckGSpec (T := 0) hst hcard R two (count := 3) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_q3 2 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      rw [hv, List.nil_append, bridge q vp.2 hp]
      simp only [pending, List.append_nil, mul_add, mul_assoc, add_assoc], hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun first ↦ ?_
  by_cases hf : first.1.length = 2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hf hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have h6 : (treePre ++ first.1).length = 6 := by simp [ht, hf]
  let rest := fun q ↦ positionFamily (as q vp.2) (bs q vp.2) first.1 +
    join * wireMul * rd.wPl γ xs q (wirePre ++ first.1)
  refine ((WeightedFamily.treeLastWSpec (T := 0) hst hcard (join * treeMul) z (treePre ++ first.1) first.2
    leaf 6 h6 rest R errG_c1).mono
    (fun _ hd ↦ by simpa only [List.nil_append] using hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun lf ↦ ?_
  by_cases hl : lf.2.1.length = 7
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have shared := ((position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)).le (by norm_num : 8 ≤ 9)).addMul
    (rd.wPl_shift γ xs wirePre) (by norm_num) (by omega) (join * wireMul)
  let Side := fun q ↦ lf.2.2 = Tree.mle (leaf q) 7 lf.2.1 ∧ R q
  refine ((sumcheckGSpec (T := 0) hst hcard Side shared (count := 3) (by norm_num) (by norm_num)
      (g := gC2) (by norm_num) errG_c2 6 first.1 lf.1 (by omega)).mono
    (fun _ hd ↦ hd.2) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun mid ↦ ?_
  by_cases hm : mid.1.length = 6
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hm hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let wp := first.1 ++ mid.1
  have h8 : wp.length = 8 := by simp [wp, hf, hm]
  have h21 : (wirePre ++ wp).length = 21 := by simp [hw, h8]
  refine ((e2ReadSpec (T := 0) hst _ zero_le).mono (fun _ hd ↦ hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun wfin ↦ ?_
  let W := fun q ↦ rd.W q γ xs (wirePre ++ wp)
  let SideW := fun q ↦ wfin = W q ∧ Side q
  refine ((sumcheckGSpec (T := 0) hst hcard SideW
    (position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)) (count := 3) (by decide) (by decide)
    (g := gC2) (by decide) errG_c2 1 wp (mid.2 + join * wireMul * wfin) (by omega)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hwfin, hr⟩ ↦ ⟨by
      change wfin = rd.W q γ xs (wirePre ++ wp) at hwfin
      rw [rd.wPl_full γ xs _ h21, ← hwfin, ← hv, add_assoc, CharTwo.add_self_eq_zero, add_zero], hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun last ↦ ?_
  by_cases hn : last.1.length = 1
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hn hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let all := wp ++ last.1
  have h9 : all.length = 9 := by simp [all, h8, hn]
  let aa := fun q (i : Fin 4) ↦ aMle (as q vp.2 i) 0 all
  let bb := fun q (i : Fin 4) ↦ aMle (bs q vp.2 i) 0 all
  refine ((pivotWithBaseSpec (T := T) hst hcard SideW 3 aa bb (fun _ ↦ 0) last.2 last.2 hb).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      rw [position_full _ _ h9]
      simpa only [positionTerms, aa, bb, add_zero] using hv, hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hp, h9, hd.1, h8, hl,
    hd.2.1.trans (sub_self _), Doomed.mono hd.2.2 fun q ⟨hh, hw, hleaf, hr⟩ ↦ ⟨hh,hw,hleaf,hr⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.KBB.Four

namespace Lvm6.KBB.Four.Fast
open LeanVM.Parameters LeanVM.Protocol.Compile Lvm Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.V Lvm6.VBMulti
open Lvm6.KBB.Six.Fast Finset

structure PivotF where
  sent : List FE2
  beta : FE2
  value : FE2
  carry : FE2

def PivotF.dec (p : PivotF) : PivotOut :=
  ⟨p.sent.map FE2.toE2,p.beta.toE2,p.value.toE2,p.carry.toE2⟩

def pivotBaseF (n : ℕ) (total base : FE2) : VF PivotF :=
  VF.bind (fE2Reads n) fun sent => VF.bind (fE2Sample 3) fun beta =>
    VF.pure ⟨sent,beta,base + ∑ i : Fin n, sent.getD i.val 0 * beta^(i.val+1),total-base⟩

def pivotF (split : Bool) (n : ℕ) (total : FE2) : VF PivotF :=
  if split then VF.bind fReadF (pivotBaseF n total) else pivotBaseF n total total

theorem pivotTwin (split : Bool) (n : ℕ) (total : FE2) :
    TwinF PivotF.dec (pivot split n total.toE2) (pivotF split n total) := by
  have baseTwin (base : FE2) : TwinF PivotF.dec (pivotWithBase n total.toE2 base.toE2)
      (pivotBaseF n total base) := by
    unfold pivotWithBase pivotBaseF
    refine tw_bind (tw_e2Reads n) fun m => tw_bind (tw_e2Sample 3) fun x => tw_pure ?_
    simp only [PivotF.dec,pivotValue,values,← coe_tE,map_add,map_sum,map_mul,map_pow,map_getD,map_sub]
  cases split
  · exact baseTwin total
  · exact tw_bind tw_e2Read baseTwin

structure PositionF where
  point : List FE2
  positions : List FE2
  tail : PivotF

def PositionF.dec (p : PositionF) : PositionExit :=
  ⟨p.point.map FE2.toE2,p.positions.map FE2.toE2,p.tail.dec⟩

def secondD (r : PositionF × (List FE2 × FE2 × List FE2) × FE2 × FE2 × FE2 × List FE2 × List FE2) :
    PositionExit × (List E2 × E2 × List E2) × E2 × E2 × E2 × List E2 × List E2 :=
  (r.1.dec, (r.2.1.1.map FE2.toE2, FE2.toE2 r.2.1.2.1, r.2.1.2.2.map FE2.toE2), FE2.toE2 r.2.2.1,
    FE2.toE2 r.2.2.2.1, FE2.toE2 r.2.2.2.2.1, r.2.2.2.2.2.1.map FE2.toE2, r.2.2.2.2.2.2.map FE2.toE2)

def secondF (phiF : List FE2 → FE2) (pt : List FE2) (initial : FE2) (K0 m0 lam : FE2) (pt25 : List FE2) :
    VF (PositionF × (List FE2 × FE2 × List FE2) × FE2 × FE2 × FE2 × List FE2 × List FE2) :=
  VF.guard (ne01F pt) <|
  VF.bind (fE2Samples gC1 5) fun τ' => VF.bind (fE2Sample gC1) fun μ => VF.bind (fE2Sample gC1) fun ρ1 =>
  VF.bind (fPackRoundsN gC3 pt (initial + ρ1 * K0)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 3 (List.replicate 2 none)) fun l2 =>
  VF.bind (fAccEnd phiF lam (ρ1 * m0) (pt25 ++ vp.2 ++ l2.1) l2.2) fun ae =>
  VF.bind (fSumcheckB gC3 ae.1 3 (List.replicate 3 none)) fun l3 =>
  match fWarp τ' (l2.1 ++ l3.1) with
  | none => fun _ _ => none
  | some (zs, x5) =>
  VF.bind (fE2Reads 3) fun abc =>
  VF.bind (fE2Sample gC2) fun γ => VF.bind (fE2Sample gC1) fun ρw =>
  VF.bind (fTreeEndW ae.2.2 ae.2.1 l3.1 (l3.2 +
      μ * (zs * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) +
      ρw * (abc.getD 0 0 + γ * abc.getD 1 0 + γ * γ * abc.getD 2 0))) fun te =>
  VF.bind (fSumcheckB gC3 te.1 3 (List.replicate 4 none)) fun l4 =>
  VF.bind (pivotF true 4 l4.2) fun t =>
  VF.bind (fTreeEndW te.2.2 te.2.1 l4.1 t.carry) fun tb =>
  VF.pure (⟨vp.2,l2.1 ++ l3.1 ++ l4.1,t⟩, (vp.2 ++ x5, γ, l4.1), tb.1, ρw, tb.2.2, tb.2.1, pt25 ++ vp.2 ++ l2.1)

theorem secondTwin (phi : List E2 → E2) (phiF : List FE2 → FE2)
    (hphi : ∀ p, FE2.toE2 (phiF p) = phi (p.map FE2.toE2)) (pt : List FE2) (initial : FE2) (K0 m0 lam : FE2)
    (pt25 : List FE2) :
    TwinP (fun r => r.2.1.2.2.length = 4) secondD
      (secondLayer phi (pt.map FE2.toE2) initial.toE2 (FE2.toE2 K0) (FE2.toE2 m0) (FE2.toE2 lam) (pt25.map FE2.toE2))
      (secondF phiF pt initial K0 m0 lam pt25) := by
  unfold secondLayer secondF
  simp only [fSumcheckB_eq]
  refine tw_guardT _ _ (ne01F_iff pt) ?_
  refine tw_bindG (tw_e2Samples gC1 5) fun τ' => tw_bindG (tw_e2Sample gC1) fun μ =>
    tw_bindG (tw_e2Sample gC1) fun ρ1 =>
    tw_bindG (tw_packRoundsNE gC3 pt _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 3 2 vp.1) fun l2 hl2 => ?_
  · rw [toE2_add', toE2_mul']
  refine twP_bind (tw_accEnd phi phiF hphi lam (ρ1 * m0) (pt25 ++ vp.2 ++ l2.1) l2.2 _ _ _ _ rfl ?_ ?_ rfl)
    fun ae _ => ?_
  · rw [toE2_mul']
  · simp only [pkD, scD, List.map_append]
  refine twP_bind (tw_sumcheckPlainL gC3 3 3 ae.1) fun l3 hl3 => ?_
  have e5 : (scD l2).1 ++ (scD l3).1 = (l2.1 ++ l3.1).map FE2.toE2 := by simp only [scD, List.map_append]
  rw [e5, fWarp_dec]
  cases fWarp τ' (l2.1 ++ l3.1) with
  | none => exact twW_failR
  | some r =>
  obtain ⟨zs, x5⟩ := r
  simp only [Option.map_some, warpD]
  refine tw_bindG (tw_e2Reads 3) fun abc =>
    tw_bindG (tw_e2Sample gC2) fun γ => tw_bindG (tw_e2Sample gC1) fun ρw => ?_
  refine tw_bindG (tw_treeEndWE ae.2.2 ae.2.1 l3.1 _ _ _ _ _ rfl rfl rfl ?_) fun te => ?_
  · simp only [scD, toE2_add', toE2_mul', toE2_getD, pow_two]
  refine twP_bind (tw_sumcheckPlainL gC3 3 4 te.1) fun l4 hl4 => ?_
  refine tw_bindG (pivotTwin true 4 l4.2) fun t => ?_
  refine tw_bindG (tw_treeEndWE te.2.2 te.2.1 l4.1 t.carry _ _ _ _ rfl rfl rfl rfl) fun tb => twP_pure ?_ hl4
  simp only [secondD,PositionF.dec,PivotF.dec,pkD,scD,aeD,List.map_append]

def thirdD (r : PositionF × List FE2 × FE2 × FE2 × FE2 × List FE2 × List FE2) :
    PositionExit × List E2 × E2 × E2 × E2 × List E2 × List E2 :=
  (r.1.dec, r.2.1.map FE2.toE2, FE2.toE2 r.2.2.1, FE2.toE2 r.2.2.2.1, FE2.toE2 r.2.2.2.2.1,
    r.2.2.2.2.2.1.map FE2.toE2, r.2.2.2.2.2.2.map FE2.toE2)

def thirdF (pt : List FE2) (initial : FE2) (K1 σC : FE2) (z5 : List FE2) :
    VF (PositionF × List FE2 × FE2 × FE2 × FE2 × List FE2 × List FE2) :=
  VF.bind (fE2Sample gC1) fun ρ2 =>
  VF.bind (fPackRoundsN gC3 pt (initial + ρ2 * K1)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 3 (List.replicate 5 none)) fun l5 =>
  VF.bind (fTreeEndW (ρ2 * σC) z5 l5.1 l5.2) fun te =>
  VF.bind (fSumcheckB gC3 te.1 3 (List.replicate 4 none)) fun l4 =>
  VF.bind (pivotF true 6 l4.2) fun t =>
  VF.pure (⟨vp.2,l5.1 ++ l4.1,t⟩, l5.1 ++ l4.1, t.carry, ρ2, te.2.2, te.2.1, l4.1)

theorem thirdTwin (pt : List FE2) (initial : FE2) (K1 σC : FE2) (z5 : List FE2) :
    TwinP (fun r => r.2.1.length = 9) thirdD
      (thirdLayer (pt.map FE2.toE2) initial.toE2 (FE2.toE2 K1) (FE2.toE2 σC) (z5.map FE2.toE2)) (thirdF pt initial K1 σC z5) := by
  unfold thirdLayer thirdF
  simp only [fSumcheckB_eq]
  refine tw_bindG (tw_e2Sample gC1) fun ρ2 =>
    tw_bindG (tw_packRoundsNE gC3 pt _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 3 5 vp.1) fun l5 hl5 =>
    tw_bindG (tw_treeEndWE (ρ2 * σC) z5 l5.1 l5.2 _ _ _ _ ?_ rfl rfl rfl) fun te =>
    twP_bind (tw_sumcheckPlainL gC3 3 4 te.1) fun l4 hl4 => ?_
  · rw [toE2_add', toE2_mul']
  · rw [toE2_mul']
  refine tw_bindG (pivotTwin true 6 l4.2) fun t => twP_pure ?_ (by simp [hl5,hl4])
  simp only [thirdD,PositionF.dec,PivotF.dec,pkD,scD,aeD,List.map_append]

structure LastF where
  claim : PositionF
  wirePoint : List FE2
  wireValue : FE2
  leafPoint : List FE2
  leafValue : FE2

def LastF.dec (s : LastF) : LastExit :=
  ⟨s.claim.dec, s.wirePoint.map FE2.toE2, s.wireValue.toE2, s.leafPoint.map FE2.toE2, s.leafValue.toE2⟩

def lastF (pt : List FE2) (initial : FE2) (carry wireMul treeMul : FE2) (root pre : List FE2) : VF LastF :=
  VF.bind (fE2Sample gC1) fun j =>
  VF.bind (fPackRoundsN gC3 pt (initial + j * carry)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 3 (List.replicate 2 none)) fun fst =>
  VF.bind (fTreeLastW (j * treeMul) root (pre ++ fst.1) fst.2) fun leaf =>
  VF.bind (fSumcheckB gC2 leaf.1 3 (List.replicate 6 none)) fun mid =>
  VF.bind fReadF fun w =>
  VF.bind (fSumcheckB gC2 (mid.2 + j * wireMul * w) 3 (List.replicate 1 none)) fun last =>
  let p := fst.1 ++ mid.1 ++ last.1
  VF.bind (pivotF false 4 last.2) fun tail =>
    VF.pure ⟨⟨vp.2,p,tail⟩, fst.1 ++ mid.1, w, leaf.2.1, leaf.2.2⟩

theorem lastTwin (pt : List FE2) (initial : FE2) (carry wireMul treeMul : FE2) (root pre : List FE2) :
    TwinP (fun out => out.wirePoint.length = 8) LastF.dec
      (lastLayer (pt.map FE2.toE2) initial.toE2 carry.toE2 wireMul.toE2 treeMul.toE2 (root.map FE2.toE2) (pre.map FE2.toE2))
      (lastF pt initial carry wireMul treeMul root pre) := by
  unfold lastLayer lastF
  simp only [fSumcheckB_eq]
  refine tw_bindG (tw_e2Sample gC1) fun j => tw_bindG (tw_packRoundsNE gC3 pt _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 3 2 vp.1) fun fst hf => ?_
  · rw [toE2_add', toE2_mul']
  refine tw_bindG (tw_treeLastWE (j * treeMul) root (pre ++ fst.1) fst.2 _ _ _ _ ?_ rfl ?_ rfl) fun leaf =>
    twP_bind (tw_sumcheckPlainL gC2 3 6 leaf.1) fun mid hm =>
    tw_bindG tw_e2Read fun w =>
    twP_bind (tw_sumcheckPlainLE gC2 3 1 (mid.2 + j * wireMul * w) _ ?_) fun last hl => ?_
  · rw [toE2_mul']
  · simp only [scD, List.map_append]
  · simp only [scD, toE2_add', toE2_mul']
  refine tw_bindG (pivotTwin false 4 last.2) fun t => twP_pure ?_ ?_
  · simp only [LastF.dec,PositionF.dec,pkD,scD,aeD,List.map_append]
  · show (fst.1 ++ mid.1).length = 8
    rw [List.length_append,hf,hm]

end Lvm6.KBB.Four.Fast
