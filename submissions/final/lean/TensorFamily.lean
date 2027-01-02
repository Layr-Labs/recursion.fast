import Tensor
import SharedCore
import TripleBlock
import SharedGate
import SharedMatrix
section
namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V Packed674.Shared Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
theorem mixed_degree (n : Nat) (w : Weights) (b : List E2)
    {G : List E2 → E2} (h : Linear G) (y : E2) (pre post : List E2) :
    PolyLEF 2 fun x => mixed n w b G y (pre ++ x::post) :=
  ((tensor_linear w b pre post).mul (h pre post)).add
    ((degree_factor (bitsF 0 n) b pre post).mul (PolyLEF.const 1 y))
theorem conditional_linear (G : List E2 → E2) (h : Linear G) (w : Weights) (n : Nat) :
    Linear (fun r => functional n w (fun s => G (r++s))) := by
  intro pre post
  refine PolyLEF.sum _ fun i _ => ?_
  simpa only [List.append_assoc,List.cons_append] using
    (h pre (post ++ bitsF i n)).const_mul (tensor w [] (bitsF i n))
theorem scale_functional (n : Nat) (w : Weights) (v : E2) (G : List E2 → E2) :
    functional n w (fun s => v * G s) = v * functional n w G := by
  simp only [functional,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem functional_exact (a : List E2) (w : Weights)
    (matchesTable : ∀ p : List E2, p.length = a.length → tensor w [] p = factor a [] p)
    (G : List E2 → E2) (h : Linear G) :
    functional a.length w G = G a := by
  rw [← interpolate_cube G h a, functional,cube_eq,mleYE]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := factor_cube a [] (by simp) i
  simp only [eqAtF_nil,one_mul,show wireScale [] = 1 by rfl] at e
  rw [matchesTable _ (bitsF_length _ _),e]
variable {β : Type} (w : β → Weights) (b : List E2) (G : β → List E2 → E2)
    (y : β → E2) (hG : ∀ q, Linear (G q))
include hG in
theorem mixed_prefix (n : Nat) (hb : b.length ≤ n) :
    EqFamilyF (fun q => eqCubeSumF b n (mixed n (w q) b (G q) (y q))) b 2 :=
  shortFamily b n 2 hb _ (fun q => mixed_degree n (w q) b (hG q) (y q))
include hG in
theorem mixed_suffix (n : Nat) (x : List E2) (m : Nat) :
    PlainFamilyF (fun q => tCubeSumF m (fun p => mixed n (w q) b (G q) (y q) (x++p))) 2 m := by
  refine tCubeSumF_plainFamily m 2 _ fun q pre post => ?_
  simpa only [List.append_assoc] using mixed_degree n (w q) b (hG q) (y q) (x++pre) post
theorem mixed_switch (n : Nat) (x : List E2) (m : Nat) (hx : x.length = b.length) (q : β) :
    eqCubeSumF b (b.length+m) (mixed n (w q) b (G q) (y q)) x =
      tCubeSumF m (fun p => mixed n (w q) b (G q) (y q) (x++p)) [] := by
  rw [eqCubeSumF,tCubeSumF_nil,hx,List.drop_length]
  simp [eqAtF]
end
end Packed674.Columns14.Internal.Algebra
end
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
variable {β : Type}
variable (cols : β → RawColumns) (r tau : List E2)
open Packed674.Columns14.Internal.Algebra
open Packed674.Compact.Matrix Lvm6.PhB
variable (a : β → Weights) (G : β → List E2 → E2) (y : β → E2)
variable (hG : ∀ q, Linear (G q))
include hG
variable [Finite β] {C : List Ev → Set β}
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
include hst hcard
def tripleTopSpec (T S : β → States) (w rzy rc : List E2) (hr : r.length = 15)
    (ht : tau.length = 5) (hy : rzy.length = 9) (init : E2) :
    Spec (triple r 3 3 4 5 init 0 0)
      (Doomed C fun q => (init = FPMitm (T q) (S q) 12 w rzy rc r [] ∧
        0 = rawGates cols r tau q []) ∧ 0 = eqCubeSumF r 23 (mixed 23 (a q) r (G q) (y q)) [])
      (fun (out : E2 × BlockOut) h => let b := out.2; b.2.1.length = r.length ∧ b.2.2.1.length = 5 ∧
        Doomed C (fun q => b.2.2.2 = FXMitm (T q) (S q) 12 w rzy rc b.2.1 b.2.2.1 +
          b.1 * suffix (rawGates cols r tau) tau b.2.1 q b.2.2.1 + out.1 *
          tCubeSumF 8 (fun t => mixed 23 (a q) r (G q) (y q) (b.2.1++t)) b.2.2.1) h) εS 0 0 := by
  have hf := rawFamily cols r tau hr ht
  refine tripleSpec hst hcard init 0 0 (FPMitm_eqFamily T S 12 w rzy rc r hr)
    (takePrefix hf)
    (mixed_prefix a r G y hG 23 (by omega))
    (t := fun x q => tCubeSumF 8 (fun t => mixed 23 (a q) r (G q) (y q) (x++t)))
    (l := fun x q => FXMitm (T q) (S q) 12 w rzy rc x)
    (j := suffix (rawGates cols r tau) tau)
    (fun x _ => restrictPlain (FXMitm_plainFamily T S 12 w rzy rc x) le_rfl (by decide))
    (fun x hx => restrictPlain (ordinarySuffix hf hx) (by decide) (by omega))
    (fun x _ => restrictPlain (mixed_suffix a r G y hG 23 x 8) le_rfl (by decide))
    ?_ (by decide) (by decide) (by decide) errG_c3 errG_c4B
  intro x hx q
  rw [FPMitm_full _ _ _ _ _ _ _ _ hr (hx.trans hr),FXMitm_nil _ _ _ _ _ _ _ hy]
  refine ⟨rfl,by simp [suffix,eqPtPoly],?_⟩
  simpa only [hr] using mixed_switch a r G y 23 x 8 hx q
def tripleMidSpec (es : List EntT) (z : β → ℕ → LeanVM.Parameters.K) (T : β → States) (w : List E2) (hr : r.length = 15)
    (g : E2) (rx : List E2) (init value carryIn : E2) :
    Spec (triple r 2 2 3 6 init value carryIn)
      (Doomed C fun q => (init = FPB (T q) 12 w r [] ∧
        value = eqCubeSumF r yVars (wireTerm es g rx r (z q)) []) ∧
        carryIn = eqCubeSumF r 21 (mixed 21 (a q) r (G q) (y q)) [])
      (fun (out : E2 × BlockOut) h => let b := out.2; b.2.1.length = r.length ∧ b.2.2.1.length = 6 ∧
        Doomed C (fun q => b.2.2.2 = FXB9 (T q) 12 w b.2.1 1 b.2.2.1 +
          b.1 * tCubeSumF 6 (fun y => wireTerm es g rx r (z q) (b.2.1++y)) b.2.2.1 + out.1 *
          tCubeSumF 6 (fun t => mixed 21 (a q) r (G q) (y q) (b.2.1++t)) b.2.2.1) h)
      εS 0 0 := by
  refine tripleSpec hst hcard init value carryIn (FPB_eqFamily 12 w T r hr)
    (wire_prefix es g rx r z hr)
    (mixed_prefix a r G y hG 21 (by omega))
    (t := fun x q => tCubeSumF 6 (fun t => mixed 21 (a q) r (G q) (y q) (x++t)))
    (l := fun x q => FXB9 (T q) 12 w x 1)
    (j := fun x q => tCubeSumF 6 (fun y => wireTerm es g rx r (z q) (x++y)))
    (fun x _ => restrictPlain (FXB9_plainFamily 12 w T x 1) le_rfl (by decide))
    (fun x _ => restrictPlain (wire_suffix es g rx r z x) (by decide) le_rfl)
    (fun x _ => restrictPlain (mixed_suffix a r G y hG 21 x 6) le_rfl (by decide))
    ?_ (by decide) (by decide) (by decide) errG_c2 errG_c3
  intro x hx q
  rw [FPB_full _ _ _ _ _ hr (hx.trans hr),FXB9_nil,one_mul]
  refine ⟨rfl,wire_switch es g rx r (z q) x hr (hx.trans hr),?_⟩
  simpa only [hr] using mixed_switch a r G y 21 x 6 hx q
end
end Packed674.Shared
end
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States inState)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section
variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (cols : β → RawColumns)
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
open Packed674.Columns14.Internal.Algebra
variable (a : β → Weights) (G : β → List E2 → E2) (y : β → E2)
variable (hG : ∀ q, Linear (G q))
structure HiddenGateOut where
  layer : KClaim E2
  endpoint : KClaim E2
  rx : List E2
  abc : List E2
  partialValue : E2
  firstPoint : List E2
def hiddenGateStage (r tau rzy rc : List E2) : VerifierProgram HiddenGateOut :=
  triple r 3 3 4 5 (firstValue r rzy rc) 0 0 >>= fun mix =>
  let b := mix.2
  VerifierProgram.require (∀ x ∈ r, x ≠ 0 ∧ x ≠ 1) >>= fun _ =>
  VerifierProgram.require (b.1 ≠ 0) >>= fun _ =>
  e2Reads 3 >>= fun abc =>
  let x := b.2.1
  let u := b.2.2.1
  let rem := b.2.2.2 + b.1 * (eqPtPoly tau u * zfinE abc)
  sumcheckE2 gC4B rem 5 (List.replicate 3 none) >>= fun h =>
  e2Read >>= fun first =>
  sumcheckE2 gC4B (h.2 + mix.1*first) 5 [none] >>= fun last =>
  let v := (h.1++last.1,last.2)
  let zy := u ++ v.1
  mitmTailB 12 (fun i => Wt9F (firstWeight rzy rc) i zy)
    (fun i => eqPtPoly rzy zy * eqAtF rc i) x (zy,v.2) >>= fun p =>
  pure ⟨p.1,p.2,x++u,abc,first,x++u++h.1⟩
include hst hcard hG
open Classical in
def hiddenGateStageSpec (T S : β → States) (r tau rzy rc : List E2) (hr : r.length = 15)
    (ht : tau.length = 5) (hy : rzy.length = 9) :
    Spec (hiddenGateStage r tau rzy rc)
      (Doomed C fun q => firstValue r rzy rc =
          FPMitm (T q) (topXorRc (S q)) 12 (firstWeight rzy rc) rzy rc r [] ∧
        0 = rawGates cols r tau q [] ∧ 0 = eqCubeSumF r 23 (mixed 23 (a q) r (G q) (y q)) [] ∧ (∀ x ∈ r, x ≠ 0 ∧ x ≠ 1) ∧ R q)
      (fun p h => ClaimShapeB 12 p.layer ∧ ClaimShapeB 12 p.endpoint ∧
        p.rx.length = xVars ∧ p.abc.length = 3 ∧ p.firstPoint.length = 23 ∧
        (∀ x ∈ r, x ≠ 0 ∧ x ≠ 1) ∧
        Doomed C (fun q => ClaimTrueB (T q) 12 p.layer ∧ ClaimTrueB (S q) 12 p.endpoint ∧
          p.abc = rawValues (cols q) p.rx ∧
          p.partialValue = mixed 23 (a q) r (G q) (y q) p.firstPoint ∧ R q) h) εS 0 0 := by
  let w := firstWeight rzy rc
  let U := fun q => topXorRc (S q)
  unfold hiddenGateStage
  by_cases nz : ∀ x ∈ r, x ≠ 0 ∧ x ≠ 1
  swap
  · refine ((tripleTopSpec cols r tau a G y hG
      (keepStable hst (fun _ => False)) (keepBound hcard (fun _ => False))
      T U w rzy rc hr ht hy (firstValue r rzy rc)).mono
      (fun _ _ _ hq => hq.2.elim) (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun _ => ?_
    refine (Spec.require (Post := fun _ _ => False) (fun _ _ h => nz h)).bind' fun _ => Spec.dead
  refine ((tripleTopSpec cols r tau a G y hG (keepStable hst R) (keepBound hcard R)
      T U w rzy rc hr ht hy (firstValue r rzy rc)).mono
    (fun _ hd q hq h => hd q hq.1 ⟨h.1.1,h.1.2,h.2,nz,hq.2⟩)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun mix => ?_
  let b := mix.2
  refine (Spec.require (Post := fun _ h => b.2.1.length = r.length ∧ b.2.2.1.length = 5 ∧
    Doomed (keep C R) (fun q => b.2.2.2 = FXMitm (T q) (U q) 12 w rzy rc b.2.1 b.2.2.1 +
      b.1 * suffix (rawGates cols r tau) tau b.2.1 q b.2.2.1 + mix.1 *
        tCubeSumF 8 (fun t => mixed 23 (a q) r (G q) (y q) (b.2.1++t)) b.2.2.1) h)
    (fun _ hp _ => hp)).bind' fun _ => ?_
  by_cases hx : b.2.1.length = 15
  · by_cases hu : b.2.2.1.length = 5
    · let x := b.2.1
      let u := b.2.2.1
      let A := fun q => b.2.2.2 = FXMitm (T q) (U q) 12 w rzy rc x u +
        b.1 * suffix (rawGates cols r tau) tau x q u + mix.1 * tCubeSumF 8 (fun t => mixed 23 (a q) r (G q) (y q) (x++t)) u
      refine (Spec.require (Post := fun _ h => Doomed (keep C R) A h)
        (fun _ hp _ => hp.2.2)).bind' fun _ => ?_
      refine (e2ReadsSpec (T := 0) (keepStable hst R) A zero_le 2).bind' fun abc => ?_
      dsimp only
      by_cases ha : abc.length = 3
      · let B := fun q => abc = rawValues (cols q) (x++u) ∧ R q
        let rem := b.2.2.2 + b.1 * (eqPtPoly tau u * zfinE abc)
        refine ((sumcheckGSpec (T := 0) hst hcard B
          (plainCombine (FXMitm_plainFamily T U 12 w rzy rc x)
            (mixed_suffix a r G y hG 23 x 8) (by decide) (by decide) mix.1) (count := 5) (by decide)
          (by decide) (g := gC4B) (by decide) errG_c4B 3 u rem (by rw [hu])).mono
          ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun v => ?_
        · intro _ hp q hq good
          apply hp.2 q ⟨hq,good.2.2⟩
          unfold A
          rw [rawFinish cols r tau hr ht q x u hx hu,← good.2.1]
          rw [add_right_comm]
          exact cancelTail _ _ _ good.1
        · by_cases hv : (u++v.1).length = 8
          · let A' := fun q => v.2 = combine (fun q => FXMitm (T q) (U q) 12 w rzy rc x)
              (fun q => tCubeSumF 8 (fun t => mixed 23 (a q) r (G q) (y q) (x++t))) mix.1 q (u++v.1)
            refine ((e2ReadSpec (T := 0) (keepStable hst B) A' zero_le).mono
              (fun _ hp q hq good => hp.2 q hq.1 ⟨good,hq.2⟩)
              (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun first => ?_
            let D := fun q => abc = rawValues (cols q) (x++u) ∧
              first = mixed 23 (a q) r (G q) (y q) (x++u++v.1) ∧ R q
            refine ((sumcheckGSpec (T := 0) hst hcard D
              (FXMitm_plainFamily T U 12 w rzy rc x) (count := 5) (by decide)
              (by decide) (g := gC4B) (by decide) errG_c4B 1 (u++v.1) (v.2 + mix.1*first)
              (by rw [hv])).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun last => ?_
            · intro _ hp q hq good
              apply hp q ⟨hq,good.2.1,good.2.2.2⟩
              simp only [A',combine]
              rw [tCubeSumF_full _ _ hv,← List.append_assoc,← good.2.2.1]
              exact cancelTail _ _ _ good.1
            by_cases hl : last.1.length = 1
            swap
            · exact Spec.dead.mono (fun _ hp => hl hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
            have hz : (u++(v.1++last.1)).length = 9 := by rw [← List.append_assoc,List.length_append,hv,hl]
            refine ((mitmTailSpec hst hcard D T S 12 (by decide) w rzy rc x hx
              (u++(v.1++last.1),last.2) hz _ _ rfl rfl).mono ?_
              (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun p => ?_
            · intro _ hp
              exact Doomed.mono hp.2 fun q h => ⟨by
                rw [List.append_assoc,FXMitm_full _ _ _ _ _ _ _ _ hz]; exact h.1,h.2⟩
            · refine (Spec.ret _).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
              intro _ hp
              exact ⟨hp.1,hp.2.1,by change (x++u).length = _; rw [List.length_append,hx,hu],
                ha,by change (x++u++v.1).length = 23; rw [List.append_assoc,List.length_append,hx,hv],nz,hp.2.2⟩
          · exact Spec.dead.mono (fun _ hp => hv (by rw [List.length_append,hu,hp.1])) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
      · exact Spec.dead.mono (fun _ hp => ha hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ hp => hu hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ hp => hx (hp.1.trans hr)) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
end
end Packed674.Shared
end
section
namespace Packed674.Shared
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6 Lvm6.V Lvm6.KBB Lvm6.VBMulti Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
attribute [local irreducible] liveCache liveLay program liveOk
open Packed674.Columns14.Internal
theorem tripleLengths (r : List FE2) (d g e m : ℕ) (u v w : FE2) :
    TwinP (fun p => p.2.2.1.length = r.length ∧ p.2.2.2.1.length = m) decodeTriple
      (triple (r.map FE2.toE2) d g e m u.toE2 v.toE2 w.toE2)
      (Packed674.Columns14.Internal.fastBlock r d g e m u v w) := by
  unfold Packed674.Columns14.Internal.fastBlock triple
  simp only [fSumcheckB_eq]
  refine tw_bindG (tw_e2Sample 1) fun b => ?_
  refine tw_bindG (tw_e2Sample 1) fun a => ?_
  have h := tw_sumcheckL 2 (d+1) (r.map some) (u+b*v+a*w)
  rw [toE2_add',toE2_add',toE2_mul',toE2_mul',List.map_map,
    show Option.map FE2.toE2 ∘ some = some ∘ FE2.toE2 from rfl,← List.map_map] at h
  refine twP_bind h fun x hx => twP_bind (tw_sumcheckPlainL g (e+1) m x.2) fun t ht => ?_
  exact twP_pure rfl ⟨by simpa using hx,ht⟩
def hiddenGateDecode (t : Packed674.Columns14.Internal.Top) : HiddenGateOut :=
  ⟨t.layer.dec,t.endpoint.dec,t.rx.map FE2.toE2,t.abc.map FE2.toE2,t.partialValue.toE2,t.firstPoint.map FE2.toE2⟩
theorem hiddenGateTwin (r tau : List FE2) (hr : r.length = 27) :
    TwinP (fun t => t.rx.length = 20 ∧ t.firstWeights = r.take 15) hiddenGateDecode
      (hiddenGateStage ((r.take 15).map FE2.toE2) (tau.map FE2.toE2)
        (((r.drop 15).take 9).map FE2.toE2) ((r.drop 24).map FE2.toE2))
      (Packed674.Columns14.Internal.top r tau) := by
  simp only [hiddenGateStage,firstValue,firstWeight,Packed674.Columns14.Internal.top,eqKernelAFB_eq,laneWMitmB_eq,
    fSumcheckB_eq,WRep.dotB_eq,eqPtPolyB_eq,fMitmTailBB_eq,eqAtFB_eq]
  set rxm := r.take 15
  set rzy := (r.drop 15).take 9
  set rc := r.drop 24
  have hrxm : rxm.length = 15 := by simp [rxm,hr]
  have hrzy : rzy.length = 9 := by simp [rzy,hr]
  have hrc : rc.length = 3 := by simp [rc,hr]
  set wFwd : WRep := .tro (z6 rzy) (eqKernelAF (z6 rzy))
    (laneWMitm (eqKernelAF (rzy.drop 6)) (eqKernelAF rc)) (z6_length _) rfl
  have hwDec : wFwd.dec = linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2)) := by
    change linearTransposeF (outerUGF ((eqKernelAF (z6 rzy)).map FE2.toE2)
        ((laneWMitm (eqKernelAF (rzy.drop 6)) (eqKernelAF rc)).map FE2.toE2)) =
      linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2))
    refine congrArg linearTransposeF ?_
    rw [z6_eq (by omega), mitmOutWt_outer _ _ (by simp [hrzy]) (by simp [hrc]),
      ← coe_tE, map_laneWMitm, map_eqKernelAF, map_eqKernelAF, map_eqKernelAF,
      List.map_take, List.map_drop]
  have hinit : iotaSB 12 1 ⟨0, [], rxm.map FE2.toE2, linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2))⟩ =
      FE2.toE2 (iotaGB 12 1 rxm wFwd.rc) := by
    change iotaGB 12 1 (rxm.map tE) (rcRefF (linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2)))) =
      tE (iotaGB 12 1 rxm wFwd.rc)
    rw [VBMulti.map_iotaGB]
    refine congrArg (iotaGB 12 1 _) (funext fun rc_ => ?_)
    rw [← hwDec]
    exact (toE2_rc wFwd rc_).symm
  rw [hinit]
  refine twP_bind (tripleLengths rxm 3 3 4 5 _ 0 0) fun mix hb => ?_
  let b := mix.2
  refine tw_guardG _ _ ?_ ?_
  · have one (u : FE2) : u.toE2 ≠ 1 ↔ u ≠ 1 := by simp only [ne_eq,← toE2_one',toE2_eq_iff,decide_eq_true_iff]
    simp [List.all_eq_true,nzDecode,one]
  have hx : b.2.1.length = 15 := hb.1.trans hrxm
  have hu : b.2.2.1.length = 5 := hb.2
  refine tw_guardG _ _ ((nzDecode b.1).trans decide_eq_true_iff.symm) ?_
  refine tw_bindG (tw_e2Reads 3) fun abc => ?_
  dsimp only [decodeTriple,decodeBlock]
  rw [gateRem]
  refine twP_bind (tw_sumcheckPlainL gC4B 5 3 _) fun v hv => ?_
  refine tw_bindG tw_e2Read fun first => ?_
  dsimp only [scD]
  rw [← toE2_mul',← toE2_add']
  refine twP_bind (tw_sumcheckPlainL gC4B 5 1 _) fun last hl => ?_
  let y := b.2.2.1 ++ (v.1++last.1)
  have hy : y.length = 9 := by simp [y,hu,hv,hl]
  dsimp only [scD]
  simp only [← List.map_append]
  refine tw_bindG (tw_mitmTailB 12 _ _ _ _ (fun x hx => ?_) (fun x _ => ?_)
    b.2.1 (y,last.2) hy) fun p => twP_pure (by simp [hiddenGateDecode]) (by simp [hb.1,hrxm,hb.2,rxm])
  · have hl : (y.map FE2.toE2).length = 9 := by simp [hy]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hx, ite_true,
      Option.map_some, Option.getD_some]
    rw [toE2_dot _ _ (z6_length _), z6_eq (by change 6 ≤ y.length; omega),
      wt9_weightedRef _ _ hl hx, hwDec]
    simp only [← coe_tE, map_eqLx9, map_eqKernelAF, y, b, rzy, List.map_take, List.map_drop]
  · rw [toE2_mul', ← coe_tE, map_eqPtPoly, map_eqAtF]
end Packed674.Shared
end
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States inState)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
open scoped ENNReal
open Packed674.Compact.Matrix Lvm6.PhB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section
structure HiddenMatrixOut where
  layer : KClaim E2
  ry : List E2
  full : E2
  finalValue : E2
  groups : List E2
def hiddenMatrixStage (es : List EntT) (t : HiddenGateOut) (g : E2) : VerifierProgram HiddenMatrixOut :=
  let c := t.layer
  let s := wireScale c.point
  triple c.point 2 2 3 6 (c.value + iotaSB 12 2 c) (s * wBatchE g t.abc) (s*t.partialValue) >>= fun mix =>
  let b := mix.2
  VerifierProgram.require (s ≠ 0 ∧ b.1 ≠ 0) >>= fun _ =>
  e2Read >>= fun full =>
  e2Read >>= fun last =>
  e2Reads 6 >>= fun groups =>
  let ry := b.2.1 ++ b.2.2.1
  let p := changePoint c.point ry
  VerifierProgram.require (p.1 ≠ 0) >>= fun _ =>
  let rem := b.2.2.2 + mix.1*last + b.1 * (p.1 * wireMES es xVars g t.rx p.2 * full)
  sumcheckE2 gC3 rem 4 (List.replicate 3 none) >>= fun v =>
  let zy := b.2.2.1 ++ v.1
  layerTailBW (fun i => Wt9F c.weights i zy) b.2.1 (zy,v.2) >>= fun out =>
  pure ⟨out,ry,full,last,groups⟩
variable {β : Type} [Finite β] {C : List Ev → Set β}
open Packed674.Columns14.Internal.Algebra
variable (es : List EntT) (fit : ∀ e ∈ es, e.x < 2^xVars)
variable (z : β → ℕ → LeanVM.Parameters.K)
variable (a : β → Weights) (G : β → List E2 → E2) (y : β → E2)
variable (hG : ∀ q, Linear (G q))
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
include hst hcard fit hG
open Classical in
def hiddenMatrixStageSpec (T : β → States) (t : HiddenGateOut) (g : E2)
    (hs : ClaimShapeB 12 t.layer) (hr : t.rx.length = xVars) :
    Spec (hiddenMatrixStage es t g)
      (Doomed C fun q => ClaimTrueB (afterRoundB (T q) 2) 12 t.layer ∧
        wireScale t.layer.point * wBatchE g t.abc =
          eqCubeSumF t.layer.point yVars (wireTerm es g t.rx t.layer.point (z q)) [] ∧
        t.partialValue = functional 21 (a q) (G q) + y q ∧ wireScale t.layer.point ≠ 0 ∧ R q)
      (fun p h => ClaimShapeB 12 p.layer ∧ p.ry.length = yVars ∧ p.groups.length = 6 ∧
        Doomed C (fun q => ClaimTrueB (T q) 12 p.layer ∧
          p.full = mleYE p.ry (embed (z q)) ∧
          p.finalValue = mixed 21 (a q) t.layer.point (G q) (y q) p.ry ∧ R q) h) εS 0 0 := by
  let c := t.layer
  let s := wireScale c.point
  let init := c.value + iotaSB 12 2 c
  have hc : c.point.length = 15 := hs.1
  unfold hiddenMatrixStage
  dsimp only
  by_cases hn : s ≠ 0
  · refine ((tripleMidSpec c.point a G y hG (keepStable hst R) (keepBound hcard R) es z
      T c.weights hc g t.rx init (s * wBatchE g t.abc) (s*t.partialValue)).mono
      ?_ (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun mix => ?_
    · intro _ hd q hq h
      refine hd q hq.1 ⟨claimTrueB_of_iota (T q) 2 12 (by decide) c hc h.1.1,h.1.2,?_,hn,hq.2⟩
      have e := mixed_start 21 (a q) c.point (G q) (y q) (by rw [hc]; decide)
      exact mul_left_cancel₀ hn (h.2.trans e)
    · let b := mix.2
      by_cases hx : b.2.1.length = 15
      · by_cases hu : b.2.2.1.length = 6
        · let x := b.2.1
          let u := b.2.2.1
          let ry := x++u
          let p := changePoint c.point ry
          let A := fun q => b.2.2.2 = FXB9 (T q) 12 c.weights x 1 u +
            b.1 * tCubeSumF 6 (fun y => wireTerm es g t.rx c.point (z q) (x++y)) u +
            mix.1 * tCubeSumF 6 (fun t => mixed 21 (a q) c.point (G q) (y q) (x++t)) u
          refine (Spec.require (Post := fun _ h => Doomed (keep C R) A h)
            (fun _ hp _ => hp.2.2)).bind' fun _ => ?_
          refine (e2ReadSpec (T := 0) (keepStable hst R) A zero_le).bind' fun full => ?_
          refine (e2ReadSpec (T := 0) (keepStable hst R) A zero_le).bind' fun last => ?_
          refine (e2ReadsSpec (T := 0) (keepStable hst R) A zero_le 5).bind' fun groups => ?_
          by_cases hg : groups.length = 6
          swap
          · exact Spec.dead.mono (fun _ hp => hg hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
          let B := fun q => full = mleYE ry (embed (z q)) ∧
            last = mixed 21 (a q) c.point (G q) (y q) ry ∧ R q
          let rem := b.2.2.2 + mix.1*last + b.1 * (p.1 * wireMES es xVars g t.rx p.2 * full)
          refine (Spec.require (Post := fun _ h =>
            Doomed C (fun q => rem = FXB9 (T q) 12 c.weights x 1 u ∧ B q) h)
            ?_).bind' fun _ => ?_
          · intro _ hp nz q hq good
            apply hp.2 q ⟨hq,good.2.2.2⟩
            unfold A
            rw [wire_finish c.point es fit z g t.rx hr q x u hu nz,← good.2.1,
              tCubeSumF_full _ _ hu,← good.2.2.1]
            have step := cancelTail _ _ _ good.1
            exact cancelTail _ _ _ step
          · refine (sumcheckGSpec (T := 0) hst hcard B
              (FXB9_plainFamily 12 c.weights T x 1) (count := 4) (by decide)
              (by decide) (g := gC3) (by decide) errG_c3 3 u rem (by rw [hu])).bind' fun v => ?_
            by_cases hv : v.1.length = 3
            · have hz : (u++v.1).length = 9 := by rw [List.length_append,hu,hv]
              refine ((tailSpecMultiW (T := 0) hst hcard B T 12
                (fun i => Wt9F c.weights i (u++v.1)) x hx (u++v.1,v.2) hz errG_c4B).mono ?_
                (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun out => ?_
              · intro _ hp
                exact Doomed.mono hp.2 fun q h => ⟨by
                  rw [FXB9_full _ _ _ _ _ _ hz,one_mul,phiB9]; exact h.1,h.2⟩
              · refine (Spec.ret _).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
                intro _ hp
                exact ⟨hp.1,by change (x++u).length = _; rw [List.length_append,hx,hu],hg,hp.2⟩
            · exact Spec.dead.mono (fun _ hp => hv hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
        · exact Spec.dead.mono (fun _ hp => hu hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
      · exact Spec.dead.mono (fun _ hp => hx (hp.1.trans hc)) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  · refine ((tripleMidSpec c.point a G y hG (keepStable hst (fun _ => False))
      (keepBound hcard (fun _ => False)) es z T c.weights hc g t.rx init (s * wBatchE g t.abc) (s*t.partialValue)).mono
      (fun _ _ _ hq => hq.2.elim) (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun mix => ?_
    refine (Spec.require (Post := fun _ _ => False) (fun _ _ h => hn h.1)).bind' fun _ => Spec.dead
end
end Packed674.Shared
end
section
namespace Packed674.Shared
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6 Lvm6.V Lvm6.KBB Lvm6.VBMulti Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
attribute [local irreducible] liveCache liveLay program liveOk
open Packed674.Columns14.Internal Lvm6.Ty Lvm.Typed Lvm.Loop Lvm6.PhB Packed674.Compact.Matrix
def hiddenMatrixDecode (m : Packed674.Columns14.Internal.Mid) : HiddenMatrixOut :=
  ⟨m.layer.dec,m.ry.map FE2.toE2,m.full.toE2,m.link.last.toE2,m.link.groups.map FE2.toE2⟩
def MatrixCorrect (es : List EntT) (fn : MatrixEval) : Prop :=
  ∀ (g : FE2) (rx y : List FE2), (fn g (rx++y)).toE2 =
    Lvm6.PhB.wireMES es Lvm.Typed.xVars g.toE2 (rx.map FE2.toE2) (y.map FE2.toE2)
variable {es : List EntT} {fn : MatrixEval}
theorem hiddenMatrixRem (h : MatrixCorrect es fn) (g v b full : FE2) (rx a y : List FE2) :
    let p := changePoint (a.map FE2.toE2) (y.map FE2.toE2)
    let u := Packed674.Columns14.Internal.shift a y
    v.toE2 + b.toE2 * (p.1 * Lvm6.PhB.wireMES es Lvm.Typed.xVars g.toE2 (rx.map FE2.toE2) p.2 *
      full.toE2) = (v + b * u.1 * fn g (rx ++ u.2) * full).toE2 := by
  dsimp only
  rw [← shift_eq_spec]
  simp only [toE2_add',toE2_mul',h g rx (Packed674.Columns14.Internal.shift a y).2,mul_assoc]
theorem hiddenMatrixTwin (h : MatrixCorrect es fn) (t : Packed674.Columns14.Internal.Top) (g : FE2) :
    TwinP (fun m => m.link.point = t.firstPoint ++ m.ry ∧
      m.link.weights = t.firstWeights ++ t.layer.point) hiddenMatrixDecode (hiddenMatrixStage es (hiddenGateDecode t) g.toE2)
      (Packed674.Columns14.Internal.middle (fn) t g) := by
  simp only [hiddenMatrixStage,hiddenGateDecode,Packed674.Columns14.Internal.middle,eqKernelAFB_eq,
    fSumcheckB_eq,WRep.dotB_eq,fLayerTailMultiWB_eq]
  let c := t.layer
  have hval : c.dec.value + iotaSB 12 2 c.dec =
      FE2.toE2 (c.value + iotaGB 12 2 c.point c.W.rc) := by
    have hiota : iotaSB 12 2 c.dec = iotaGB 12 2 c.dec.point (rcRefF c.dec.weights) := rfl
    rw [hiota,toE2_add',LClaim.dec]
    congr 1
    rw [← coe_tE,VBMulti.map_iotaGB]
    congr 1
    funext x
    exact (toE2_rc c.W x).symm
  have hs : wireScale t.layer.dec.point = (Packed674.Columns14.Internal.scale t.layer.point).toE2 := (scale_eq _).symm
  have hs' : wireScale c.dec.point * Lvm6.Ty.wBatchE g.toE2 (t.abc.map FE2.toE2) =
      (Packed674.Columns14.Internal.scale c.point * wBatchF g t.abc).toE2 := by dsimp only [c]; rw [hs,toE2_mul',toE2_wBatchF]
  have hc : wireScale t.layer.dec.point * t.partialValue.toE2 =
      (Packed674.Columns14.Internal.scale c.point * t.partialValue).toE2 := by rw [hs,toE2_mul']
  rw [hval,hs',hc]
  refine twP_bind (tripleLengths c.point 2 2 3 6 _ _ _) fun mix hb => ?_
  let b := mix.2
  have hu : b.2.2.1.length = 6 := hb.2
  refine tw_guardG _ _ ?_ ?_
  · simp only [decodeTriple,decodeBlock,hs,nzDecode,decide_eq_true_iff]
  refine tw_bindG tw_e2Read fun full => ?_
  refine tw_bindG tw_e2Read fun last => ?_
  refine tw_bindG (tw_e2Reads 6) fun groups => ?_
  dsimp only [decodeTriple,decodeBlock]
  simp only [← List.map_append]
  refine tw_guardG _ _ ?_ ?_
  · simp only [LClaim.dec,← shift_eq_spec,nzDecode,decide_eq_true_iff]
  rw [show t.layer.dec.point = t.layer.point.map FE2.toE2 from rfl,← toE2_mul',← toE2_add',hiddenMatrixRem h]
  refine twP_bind (tw_sumcheckPlainL gC3 4 3 _) fun v hv => ?_
  let y := b.2.2.1 ++ v.1
  have hy : y.length = 9 := by simp [y,hu,hv]
  dsimp only [scD]
  simp only [← List.map_append]
  refine tw_bindG (tw_layerTailMultiW _ _ (fun x hx => ?_) b.2.1 (y,v.2) hy)
    fun p => twP_pure (by simp [hiddenMatrixDecode]) ⟨rfl,rfl⟩
  have hl : (y.map FE2.toE2).length = 9 := by simp [hy]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hx, ite_true,
    Option.map_some, Option.getD_some]
  rw [toE2_dot _ _ (z6_length _), z6_eq (by change 6 ≤ y.length; omega),
    wt9_weightedRef _ _ hl hx]
  simp only [← coe_tE, map_eqLx9, map_eqKernelAF, y, b, LClaim.dec, List.map_take, List.map_drop]
end Packed674.Shared
end
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
structure HiddenEnd where
  sp : SpOutB
  ry : List E2
  bits : E2
  full : E2
  point : List E2
  weights : List E2
  last : E2
  groups : List E2
def hiddenJoined (es : List EntT) : VerifierProgram HiddenEnd :=
  gPoint 6 26 >>= fun r =>
  e2Samples 1 5 >>= fun tau =>
  hiddenGateStage (r.take 15) tau ((r.drop 15).take 9) (r.drop 24) >>= fun t =>
  e2Sample 2 >>= fun g =>
  hiddenMatrixStage es t g >>= fun m =>
  layer6Multi 12 3 m.layer >>= fun bot =>
  e2Read >>= fun bits =>
  pure ⟨(bot,t.endpoint),m.ry,bits,m.full,t.firstPoint++m.ry,
    r.take 15 ++ t.layer.point,m.finalValue,m.groups⟩
open RecursionFast Lvm.FS Lvm.Replay Lvm Lvm6 Lvm6.V Lvm6.VBMulti Lvm6.Tower32
def decodeEnd (m : Packed674.Columns14.Internal.Output) : HiddenEnd :=
  ⟨(m.sp.1.dec,m.sp.2.dec),m.ry.map FE2.toE2,m.wEval.toE2,m.full.toE2,
    m.link.point.map FE2.toE2,m.link.weights.map FE2.toE2,
    m.link.last.toE2,m.link.groups.map FE2.toE2⟩
theorem joined_eq {es : List EntT} {fn : MatrixEval} (h : MatrixCorrect es fn) :
    TwinF decodeEnd (hiddenJoined es) (Packed674.Columns14.Internal.rounds fn) := by
  unfold hiddenJoined Packed674.Columns14.Internal.rounds
  refine twP_bind (tw_gPointL gMitmStartB 26) fun r hr => ?_
  refine tw_bind (tw_e2Samples 1 5) fun tau => ?_
  simp only [← List.map_take,← List.map_drop,VBMulti.fLayerMultiB_eq]
  refine twP_bind (hiddenGateTwin r tau hr) fun t ht => tw_bind (tw_e2Sample 2) fun g => ?_
  refine twP_bind (hiddenMatrixTwin h t g) fun m hm =>
    tw_bind (VBMulti.tw_layer6Multi 12 3 m.layer) fun bot => ?_
  exact tw_bind tw_e2Read fun bits => tw_pure (by
    simp only [decodeEnd,hiddenMatrixDecode,hiddenGateDecode,toKFB_eq,toKF_dec,
      hm.1,hm.2,ht.2,List.map_append,LClaim.dec])
end
end Packed674.Shared
end
