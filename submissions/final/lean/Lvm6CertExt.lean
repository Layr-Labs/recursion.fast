import Lvm6VGuard
import Lvm6SpPhase
import Lvm6TyFollows
import Lvm6WhirFollow
import Lvm6WhirCommit
import Lvm6WhirBack
import Lvm6VQueries
import Lvm6XCorrect
import Lvm6P17MemoS
import Lvm6NodeFinal
import Lvm6CertRead
import Lvm6NodeAsm
import Lvm6VHdr

-- Lvm6CertPhases.lean
section
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
noncomputable def phasesW (inst:Hdr→Ty.TyInst6):Phases :=
  phases6 (fun sh x => Ty.typedPhase6 sh (inst x)) ringPhase6 (whirAt Whir.whirP)
noncomputable def Φ6 (B:TyBase6) (h:staticOk6 B=true):Phases:=phasesW (inst6 B h)
theorem Φ6_whir (B:TyBase6) (h:staticOk6 B=true):(Φ6 B h).whir=whirAt Whir.whirP:=rfl
theorem prog6_whir (Φ:Phases) (w:Shape→StackClaim6→VerifierProgram Bool) {sh:Shape}
    (hw:w sh=Φ.whir sh):prog6 { Φ with whir:=w } sh=prog6 Φ sh:=by
  funext vk x
  simp only [prog6,rest6,batchJ,hw]
theorem VSasm_whir (Φ:Phases) (w:Shape→StackClaim6→VerifierProgram Bool) {sh:Shape}
    (hw:w sh=Φ.whir sh):VSasm { Φ with whir:=w } sh=VSasm Φ sh:=by
  unfold VSasm F6
  rw [prog6_whir Φ w hw]
theorem whirAt_key {sh:Shape} (hk:openKey sh=true):whirAt Whir.whirP sh=fun cl => Whir.whirP cl :=
  funext fun _ => ite_eq_left hk
theorem VSasm_whirAt (inst:Hdr→Ty.TyInst6) {sh:Shape} (hk:openKey sh=true) :
    VSasm (phasesV inst) sh=VSasm (phasesW inst) sh :=
  (VSasm_whir (phasesV inst) (whirAt Whir.whirP) (whirAt_key hk)).symm
theorem VSasm_whirAtD (inst:Hdr→Ty.TyInst6):VSasm (phasesV inst) P17=VSasm (phasesW inst) P17 :=
  VSasm_whirAt inst openKey_P17
theorem VSasm_Φ6 (B:TyBase6) (h:staticOk6 B=true) :
    VSasm (phasesV (inst6 B h)) P17=VSasm (Φ6 B h) P17 :=
  VSasm_whirAtD (inst6 B h)
theorem queriesD:2 + qOf (toV P17).levs (sched6 P17)≤P17.qS:=by
  rw [sched6_P17_eq]
  decide +kernel
theorem toV_sched (sh:Shape):(toV sh).sched=sched6 sh:=rfl
theorem VS6_queriesD (F:ByteArray→List NV→Bool) (vk c:Digest) (π:Proof) (H:ByteArray→Digest) :
    ((VS6 (toV P17) F vk c π).queries H).length≤P17.qS:=by
  have h:=VS6_queries (toV P17) F vk c π H
  rw [toV_sched] at h
  exact Nat.le_trans h queriesD
theorem queries_VSasm (Φ:Phases) (vk c:Digest) (π:Proof) (H:ByteArray→Digest) :
    ((VSasm Φ P17 vk c π).queries H).length≤P17.qS :=
  VS6_queriesD (F6 Φ P17 vk) vk c π H
theorem queries_VSF6 (B:TyBase6) (vk c:Digest) (π:Proof) (H:ByteArray→Digest) :
    ((VSF6 B P17 vk c π).queries H).length≤P17.qS:=by
  unfold VSF6
  split
  · exact VS6_queriesD _ vk c π H
  · simp [OProg.queries]
theorem whirAt_follows (cl:StackClaim6) :
    Follows (whirAt Whir.whirP P17 cl) (opsOf P17.levs P17.openPart):=by
  rw [whirAt_key openKey_P17]
  exact Whir.whirP_follows cl
theorem phasesFollowW (inst:Hdr→Ty.TyInst6):PhasesFollow (phasesW inst) P17 :=
  SP.phases6_follows (fun x => Ty.typedPhase6_follows P17 rfl (inst x)) (ringPhase6_follows P17)
    whirAt_follows
theorem openGoodW (inst:Hdr→Ty.TyInst6):Stmt.openGoodC Whir.GWDc (phasesW inst).whir :=
  X.openGoodC_W1
theorem listL_I6_of (hk : ∀ sh,openKey sh=true→P17.L₀≤sh.L₀) : ∀ sh,(Whir.I6 sh).L₀≤sh.L₀:=fun sh => by
  by_cases k:openKey sh=true
  · rw [show Whir.I6 sh=Whir.ID from ite_eq_left k]
    exact hk sh k
  · rw [show Whir.I6 sh=Whir.Itriv from ite_eq_right k]
    exact Nat.zero_le _
theorem listL_I6 : ∀ sh,(Whir.I6 sh).L₀≤sh.L₀ :=
  listL_I6_of fun sh hk => by
    simp only [openKey,Bool.and_eq_true,decide_eq_true_eq] at hk
    exact hk.2.ge
theorem phaseSpecsW (inst:Hdr→Ty.TyInst6) :
    PhaseSpecs (phasesW inst) Whir.I6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (inst x) q) :=
  SP.phases6_specs Whir.commitSpec6_W1 (fun sh x => Ty.typedSpec6 sh (inst x)) ringSpec6_asm Whir.openSpec6_W1 listL_I6
    (fun sh x => Ty.typedPhase6_noCommit sh (inst x)) ringPhase6_noCommit (typedPhase6_ma_at inst)
section Φ6
variable (B:TyBase6) (h:staticOk6 B=true)
theorem phasesFollow6:PhasesFollow (Φ6 B h) P17:=phasesFollowW (inst6 B h)
theorem openGood6:Stmt.openGoodC Whir.GWDc (Φ6 B h).whir:=openGoodW (inst6 B h)
theorem phaseSpecs6 :
    PhaseSpecs (Φ6 B h) Whir.I6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (inst6 B h x) q) :=
  phaseSpecsW (inst6 B h)
end Φ6
end Lvm6.V
end

-- Lvm6CertPhasesX.lean
section
set_option autoImplicit false
namespace Lvm6
open RecursionFast Lvm.T
theorem Stmt.node6V_of_eq {VS VS':Shape→SProg} (e:VS P17=VS' P17) {rest:Hdr→Stack→Prop}
    {childOf:Stack→Signed} {sigLeafOf:Stack→Sig} (H:Stmt.node6V VS rest childOf sigLeafOf) :
    Stmt.node6V VS' rest childOf sigLeafOf:=fun vk => e ▸ H vk
end Lvm6
namespace Lvm6.V
open RecursionFast Lvm.T Lvm6.Node Lvm6.Node.Asm Lvm6.Node.Ti Multiproof.SmallCaps
theorem fallbackVS_whirAtD (inst:Hdr→Ty.TyInst6) :
    fallbackVS (phasesV inst)=fallbackVS (phasesW inst):=by
  funext vk c π
  unfold fallbackVS F6
  have h:prog6 (phasesW inst) P17=prog6 (phasesV inst) P17 :=
    prog6_whir (phasesV inst) (whirAt Whir.whirP) (whirAt_key openKey_P17)
  rw [h]
theorem fallbackVS_Φ6 (B:TyBase6) (h:staticOk6 B=true) :
    fallbackVS (phasesV (inst6 B h))=fallbackVS (Φ6 B h) :=
  fallbackVS_whirAtD (inst6 B h)
theorem node6V_phasesW (lay:Lvm.Typed.Lay) (P:PT) (h:staticOk6 (tyBaseOf lay P)=true) :
    Stmt.node6V (fun _ => fallbackVS (phasesW (inst6 (tyBaseOf lay P) h))) (Node.Asm.rest6 (tyBaseOf lay P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  Stmt.node6V_of_eq (fallbackVS_whirAtD _) (node6V_final_fallback lay P h)
theorem node6V_Φ6 (P:PT) (h:staticOk6 (tiOf6 P)=true) :
    Stmt.node6V (fun _ => fallbackVS (Φ6 (tiOf6 P) h)) (Node.Asm.rest6 (tiOf6 P) h)
      (fun q => childFromPhysical (trOfS q) (σOfS q)) σlOfS :=
  Stmt.node6V_of_eq (fallbackVS_Φ6 _ h) (node6V_tiOf6_fallback P h)
end Lvm6.V
end

-- Lvm6CertExt.lean
section
set_option autoImplicit false
namespace Lvm6.Cert
open RecursionFast Lvm.T LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (G6 ExtSpec6 pick6 pick6_mem)
theorem esc_of_forall {D:List Ev→Prop} (hD : ∀ h,D h) :
    ∀ (p:VerifierProgram Bool) (h:List Ev),esc D h p=0
  | .ret true,h => by simp [esc,hD h]
  | .ret false,h => by simp [esc]
  | .fail,h => by simp [esc]
  | .read k,h => by simp [esc,hD h]
  | .grind b k,h => by simp [esc,hD h]
  | .commit ht w k,h => by simp [esc,hD h]
  | .sample k,h => by simp [esc,esc_of_forall hD (k _)]
  | .query i ps k,h => by
    simp only [esc]
    split
    · exact esc_of_forall hD _ _
    · rfl
theorem hdrView_ok (vk c:Digest) (x:List UInt8)
    (h:V.hdrOkWith leafStmt nodeStmt (2 ^ P17.logN) vk c ⟨x.toArray⟩=true) :
    HdrWF P17 (hdrView P17 x)∧stmtOk c (hdrView P17 x)=true∧(hdrView P17 x).vk=vk :=
  hdrView_of_ok P17 vk c x h
theorem hdrView_ok_of {prog:Shape→Digest→List UInt8→VerifierProgram Bool} {vk c:Digest}
    {x:List UInt8} (hok:(schemeOf prog P17 vk).ok c x=true) :
    HdrWF P17 (hdrView P17 x)∧stmtOk c (hdrView P17 x)=true∧(hdrView P17 x).vk=vk :=
  hdrView_ok vk c x hok
theorem pick6_eq {I:OpeningIface} {h:List Ev} {q:Stack} (hp:I.pinned h) (hq:q∈I.cands h) :
    pick6 I h=q :=
  I.pinned_sub h hp (pick6_mem ⟨q,hq⟩) hq
section Ext
open Multiproof.SmallCaps
noncomputable def ExtSpec6F (I:OpeningIface) (_c:Digest) (x:List UInt8) (h:List Ev):Wit :=
  let q:=pick6 I h
  witOf6 (hdrView P17 x) q (childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) (Node.Asm.σlOfS q)
variable {Φ:Phases} {VS:Shape→SProg} {SGood TGood:Hdr→Stack→Prop}
theorem extract6
    (hN:Stmt.node6V VS (fun x q ↦ SGood x q∧TGood x q)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS)
    {vk c:Digest} {x:List UInt8} {h:List Ev} (hok:(schemeOf (prog6 Φ) P17 vk).ok c x=true)
    (hG:G6 SGood TGood x h):Rel (accV (VS P17) vk) c (ExtSpec6F (Whir.I6 P17) c x h):=by
  obtain ⟨⟨hp,q,hq,hT,hS,hTg⟩,-⟩:=hG
  obtain ⟨hwf,hst,hvk⟩:=hdrView_ok_of hok
  unfold ExtSpec6F
  rw [pick6_eq hp hq]
  exact hN vk c (hdrView P17 x) q hwf hst hvk ⟨hT,hS,hTg⟩
noncomputable def XeOf
    (hN:Stmt.node6V VS (fun x q ↦ SGood x q∧TGood x q)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS)
    (vk:Digest):Ext6 (schemeOf (prog6 Φ) P17 vk) (Rel (accV (VS P17) vk)) (G6 SGood TGood) where
  BL _ _:=False
  BL_nil _:=not_false
  BL_read _ _ _ _:=not_false
  BL_commit _ _ _ _ _:=not_false
  BL_group _ _ _ _ _:=by
    rw [esc_of_forall (fun _ => not_false)]
    exact zero_le
  ext:=ExtSpec6F (Whir.I6 P17)
  extract hok _ _ hG _ _:=extract6 hN hok hG
end Ext
section Inst
open Multiproof.SmallCaps
variable {Φ:Phases} {VS:Shape→SProg} (B:V.TyBase6) (hB:V.staticOk6 B=true)
noncomputable def XeB
    (hN:Stmt.node6V VS (Node.Asm.rest6 B hB)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS)
    (vk:Digest) :
    Ext6 (schemeOf (prog6 Φ) P17 vk) (Rel (accV (VS P17) vk))
      (G6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (V.inst6 B hB x) q)) :=
  XeOf hN vk
theorem XeB_ext
    (hN:Stmt.node6V VS (Node.Asm.rest6 B hB)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS)
    (vk:Digest):(XeB (Φ:=Φ) B hB hN vk).ext=ExtSpec6F (Whir.I6 P17) :=
  rfl
end Inst
open Multiproof.SmallCaps in
noncomputable def Xe6 (B:V.TyBase6) (hB:V.staticOk6 B=true)
    (hN:Stmt.node6V (fun _ => fallbackVS (V.Φ6 B hB)) (Node.Asm.rest6 B hB)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS) (vk:Digest) :
    Ext6 (schemeOf (prog6 (V.Φ6 B hB)) P17 vk) (Rel (accV (fallbackVS (V.Φ6 B hB)) vk))
      (G6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (V.inst6 B hB x) q)) :=
  XeB (VS:=fun _ => fallbackVS (V.Φ6 B hB)) B hB hN vk
open Multiproof.SmallCaps in
theorem Xe6_ext (B:V.TyBase6) (hB:V.staticOk6 B=true)
    (hN:Stmt.node6V (fun _ => fallbackVS (V.Φ6 B hB)) (Node.Asm.rest6 B hB)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS) (vk:Digest) :
    (Xe6 B hB hN vk).ext=ExtSpec6F (Whir.I6 P17) :=
  rfl
open Multiproof.SmallCaps in
noncomputable def Xe6T (P:V.PT) (hB:V.staticOk6 (Node.Ti.tiOf6 P)=true) (vk:Digest) :
    Ext6 (schemeOf (prog6 (V.Φ6 (Node.Ti.tiOf6 P) hB)) P17 vk)
      (Rel (accV (fallbackVS (V.Φ6 (Node.Ti.tiOf6 P) hB)) vk))
      (G6 (fun _ q ↦ SP.SGood6 q) (fun x q ↦ Ty.TGood6 (V.inst6 (Node.Ti.tiOf6 P) hB x) q)) :=
  Xe6 (Node.Ti.tiOf6 P) hB (V.node6V_Φ6 P hB) vk
open Multiproof.SmallCaps in
theorem Xe6T_ext (P:V.PT) (hB:V.staticOk6 (Node.Ti.tiOf6 P)=true) (vk:Digest) :
    (Xe6T P hB vk).ext=ExtSpec6F (Whir.I6 P17) :=
  rfl
end Lvm6.Cert
end
