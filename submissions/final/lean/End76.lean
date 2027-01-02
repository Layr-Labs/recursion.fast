import CaptureTwin76
import Finish76
namespace Trial.Entry.Capture
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm.FS Lvm.Replay
open Lvm6 Lvm6.V Lvm6.KBB Lvm6.Tower32
open Packed674 Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open Packed674.Columns14.Internal Packed674.Shared
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Packed674.Halving Lvm6.Ty Lvm.Typed Lvm.Loop
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000
noncomputable section
open LinkFold
open Lvm.ASM
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
private theorem list_inj {x y : List FE2} (h : x.map FE2.toE2 = y.map FE2.toE2) : x = y := by
  induction x generalizing y with
  | nil => simpa using h.symm
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [FE2.toE2_injective h.1,ih h.2]
private theorem claim_inj {x y : KClaimF} (h : x.dec = y.dec) : x = y := by
  cases x
  cases y
  simp only [KClaimF.dec,KClaim.mk.injEq] at h
  obtain ⟨a,b,c,d⟩ := h
  rw [FE2.toE2_injective a,list_inj b,list_inj c,Array.toList_inj.mp (list_inj d)]
theorem output_inj : Function.Injective decodeEnd := by
  rintro ⟨⟨a,b⟩,r,w,f,⟨p,t,l,g⟩⟩ ⟨⟨a',b'⟩,r',w',f',⟨p',t',l',g'⟩⟩ h
  simp only [decodeEnd,HiddenEnd.mk.injEq,Prod.mk.injEq] at h
  obtain ⟨⟨ha,hb⟩,hr,hw,hf,hp,ht,hl,hg⟩ := h
  rw [claim_inj ha,claim_inj hb,list_inj hr,FE2.toE2_injective hw,FE2.toE2_injective hf,
    list_inj hp,list_inj ht,FE2.toE2_injective hl,list_inj hg]
def before (o : Output) : Result := ⟨PrivateGrid.pack o 0 ⟨fun _ => 0,0⟩,o.link,0⟩
variable (z : Idx → E2) (f : ByteArray) (c : Digest)
def pre (p : HiddenEnd) :=
  ∃ o, decodeEnd o = p ∧ o.ry.length = 21 ∧ ready z f c (before o)
def post (e : PrivateGrid.EndClaim) :=
  ∃ o, decodeEnd o = e.p ∧ o.ry.length = 21 ∧ holds z f c (before o) (e.ρ,e.μ,e.a)
theorem post_of_captured {r : Result} {e : PrivateGrid.EndClaim}
    (cap : captured f r e) (len : shape r)
    (ok : holds z f c r (result r)) : post z f c e := by
  obtain ⟨o,rho,mu,a,rfl,rfl⟩ := cap
  refine ⟨o,rfl,len.2.2.1,?_⟩
  simpa only [holds,result,before,LinkFold.residual,scalarDefect,PrivateGrid.pack] using ok
def encodeClaim (x : KClaim E2) : KClaimF :=
  ⟨FE2.ofE2 x.value,x.mu.map FE2.ofE2,x.point.map FE2.ofE2,(x.weights.map FE2.ofE2).toArray⟩
def encodeEnd (x : HiddenEnd) : Output :=
  ⟨(encodeClaim x.sp.1,encodeClaim x.sp.2),x.ry.map FE2.ofE2,FE2.ofE2 x.bits,FE2.ofE2 x.full,
    ⟨x.point.map FE2.ofE2,x.weights.map FE2.ofE2,FE2.ofE2 x.last,x.groups.map FE2.ofE2⟩⟩
theorem decoded_end (x : HiddenEnd) : decodeEnd (encodeEnd x) = x := by
  simp [decodeEnd,encodeEnd,KClaimF.dec,encodeClaim,Function.comp_def]
end
end Trial.Entry.Capture
