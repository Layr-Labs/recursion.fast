import Lvm6PhBClaims
import Lvm6TyFollows
import Lvm6KBridge
import Lvm6FormatP17B
set_option autoImplicit false
namespace Lvm6.PhB
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 phiVarsE colOf colOf_getD)
open scoped ENNReal
def toPairBS (q:Lvm6.Stack):Column 22 × Column 16:=(colOf 22 q,colOf 16 fun _ ↦ 0)
theorem sOfB_toPairBS (q:Lvm6.Stack) (x:Fin (2 ^ 22)):sOfB (toPairBS q) x=q x :=
  colOf_getD q x.isLt
theorem holds_sOfB_toPairBS (c:Lvm6.StackClaim6) (q:Lvm6.Stack) :
    Lvm6.StackClaim6.Holds 22 c (sOfB (toPairBS q))↔Lvm6.StackClaim6.Holds 22 c q:=by
  unfold Lvm6.StackClaim6.Holds
  simp only [sOfB_toPairBS]
theorem bitHolds_toPairBS (c:Lvm6.BitClaim) (q:Lvm6.Stack) :
    c.Holds 22 (sOfB (toPairBS q))↔c.Holds 22 q:=by
  unfold Lvm6.BitClaim.Holds
  simp only [sOfB_toPairBS]
theorem outTrue_of_claimsB (Ti:TInst6) (pwA:ℕ→FK) (pwB:E2→ℕ→FK) (hTi:Ti.Ok) (hC:ComRegOk Ti)
    (pB:List E2) (out:OutB) (hry:out.ry2.length=yVars + 1) (q:Column 22 × Column 16)
    (hsW:(wBitOf out).Holds 22 (sOfB q))
    (h : ∀ c∈claimsOnStackB Ti out,Lvm6.StackClaim6.Holds 22 c (sOfB q)) :
    OutTrueB Ti pwA pwB pB out q :=
  holds_regionTotalB_and_wBit Ti pwA pwB hTi hC pB out hry q (h _ List.mem_cons_self) hsW
structure StaticB (Ti:TInst6) (acc:List E2 × E2):Prop where
  ok:Ti.Ok
  accLen:acc.1.length=phiVarsE
  comReg:ComRegOk Ti
def TStackB (Ti:TInst6) (pwA:ℕ→FK) (pwB:E2→ℕ→FK) (acc:List E2 × E2)
    (pB:List E2) (q:Lvm6.Stack):Prop :=
  TGoodB Ti pwA pwB pB (toPairBS q)∧AccOkA Ti acc
section Spec
variable (Ti:TInst6) (pwA:ℕ→FK) (pwB:E2→ℕ→FK) (acc:List E2 × E2) (pB:List E2)
open Classical in
noncomputable def spongeROneB (hs:StaticB Ti acc) (R:Lvm6.Stack→Prop) (S:Set Lvm6.Stack)
    (hS:S.Subsingleton) :
    Spec SPB.spongeBodyR
      (Doomed (fun _ ↦ S) (fun q ↦ SPB.SGoodD q∧TStackB Ti pwA pwB acc pB q∧R q))
      (fun out h ↦ out.2.xpt.length=21∧out.2.ry.length=21 ∧
        Doomed (fun _ ↦ S) (fun q ↦ SPB.HoldsD out.1 q ∧
          WireEndB Ti pwA pwB pB out.2 (toPairBS q)∧AccOkA Ti acc∧R q) h) Lvm6.εI 0 0:=by
  haveI:Finite ↥S:=hS.finite.to_subtype
  have hcard : ∀ hh:List Ev,((fun _:List Ev ↦ (Set.univ:Set ↥S)) hh).ncard≤1:=fun _ ↦ by
    rw [Set.ncard_univ]
    haveI:Subsingleton ↥S:=(Set.subsingleton_coe _).2 hS
    exact Finite.card_le_one_iff_subsingleton.2 inferInstance
  refine (SPB.bodySpecR (C:=fun _ ↦ (Set.univ:Set ↥S)) (fun _ _ _ ↦ rfl) hcard
    (riderQ2 Ti.Q Ti.lay hs.ok.1 (fun q : ↥S ↦ zzB Ti pwA pwB pB (toPairBS q.1))) Subtype.val
    (fun q ↦ AccOkA Ti acc∧R q.1)).mono (fun h hp ↦ ?_) (fun out h hp ↦ ?_)
    (le_of_eq Lvm6.K.εS_eq_εI) le_rfl le_rfl
  · intro q _ hq
    exact hp q.1 q.2 ⟨hq.1,⟨fun t ht ↦ wiringRel_of_zeroOnQ2 Ti.Q Ti.lay hs.ok.1 _ hq.2.1 t ht,hq.2.2.1⟩,
      hq.2.2.2⟩
  · exact ⟨hp.1,hp.2.1,fun q hq hA ↦ hp.2.2 ⟨q,hq⟩ (Set.mem_univ _) ⟨hA.1,hA.2.1,hA.2.2.1,hA.2.2.2⟩⟩
open Classical in
noncomputable def spongeRDoomB (hs:StaticB Ti acc) (C:List Ev→Set Lvm6.Stack) (R:Lvm6.Stack→Prop)
    (G:List Ev→Prop) (hCG : ∀ h₀ l,G h₀→C (h₀ ++ l)=C h₀) (hsub : ∀ h,G h→(C h).Subsingleton) :
    Spec SPB.spongeBodyR
      (fun h ↦ G h∧Doomed C (fun q ↦ SPB.SGoodD q∧TStackB Ti pwA pwB acc pB q∧R q) h)
      (fun out h ↦ out.2.xpt.length=21∧out.2.ry.length=21 ∧
        Doomed C (fun q ↦ SPB.HoldsD out.1 q ∧
          WireEndB Ti pwA pwB pB out.2 (toPairBS q)∧AccOkA Ti acc∧R q) h) Lvm6.εI 0 0:=by
  let F : ∀ S:Set Lvm6.Stack,Spec SPB.spongeBodyR
      (fun h ↦ S.Subsingleton ∧
        Doomed (fun _ ↦ S) (fun q ↦ SPB.SGoodD q∧TStackB Ti pwA pwB acc pB q∧R q) h)
      (fun out h ↦ out.2.xpt.length=21∧out.2.ry.length=21 ∧
        Doomed (fun _ ↦ S) (fun q ↦ SPB.HoldsD out.1 q ∧
          WireEndB Ti pwA pwB pB out.2 (toPairBS q)∧AccOkA Ti acc∧R q) h) Lvm6.εI 0 0 :=
    fun S ↦ if hS:S.Subsingleton then (spongeROneB Ti pwA pwB acc pB hs R S hS).mono
      (fun _ hp ↦ hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hS hp.1) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  exact (Lvm.M3.Spec.glue C G hCG F).mono (fun h hp ↦ ⟨hp.1,hsub h hp.1,hp.2⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
open Classical in
noncomputable def typedEndDoomB (hs:StaticB Ti acc) (ro:Lvm6.Ride.RideOut) (hry:ro.ry.length=yVars)
    (C:List Ev→Set Lvm6.Stack) (R:Lvm6.Stack→Prop) (G:List Ev→Prop)
    (hCG : ∀ h₀ l,G h₀→C (h₀ ++ l)=C h₀) :
    Spec (typedEndB Ti pwA pwB acc pB ro)
      (fun h ↦ G h∧Doomed C (fun q ↦ WireEndB Ti pwA pwB pB ro (toPairBS q)∧AccOkA Ti acc∧R q) h)
      (fun out h ↦ Doomed C (fun q ↦ (wBitOf out).Holds 22 q ∧
        (∀ c∈claimsOnStackB Ti out,Lvm6.StackClaim6.Holds 22 c q)∧R q) h)
      Lvm6.εI 0 0:=by
  let F : ∀ S:Set Lvm6.Stack,Spec (typedEndB Ti pwA pwB acc pB ro)
      (fun h ↦ Doomed (fun _ ↦ S) (fun q ↦ WireEndB Ti pwA pwB pB ro (toPairBS q)∧AccOkA Ti acc∧R q) h)
      (fun out h ↦ out.ry2.length=yVars + 1 ∧
        Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out (toPairBS q)∧R q) h) Lvm6.εI 0 0 :=
    fun S ↦ (typedEndSpecB Ti pwA pwB (C:=fun _ ↦ S) (fun _ _ _ ↦ rfl) toPairBS R hs.ok acc pB ro hry).mono
      (fun _ hp ↦ Doomed.mono hp fun q hq ↦ ⟨hq.1,hq.2.2,hq.2.1⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  exact (Lvm.M3.Spec.glue C G hCG F).mono (fun h hp ↦ hp)
    (fun out h hp q hq hA ↦ hp.2 q hq ⟨outTrue_of_claimsB Ti pwA pwB hs.ok hs.comReg pB out hp.1 (toPairBS q)
      ((bitHolds_toPairBS (wBitOf out) q).mpr hA.1)
      (fun c hc ↦ (holds_sOfB_toPairBS c q).mpr (hA.2.1 c hc)),hA.2.2⟩)
    le_rfl le_rfl le_rfl
end Spec
end Lvm6.PhB
