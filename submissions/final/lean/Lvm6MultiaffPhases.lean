import Lvm6MultiaffBase
import Lvm6AsmProg
import Lvm6TyStmt
set_option autoImplicit false
namespace Lvm6
open LeanVM.Parameters LeanVM.Protocol.EndToEnd.Front Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
theorem commit6_ma (sh:Shape) :
    RetAll (fun c:StackClaim6 ↦ c.Multiaffine sh.M) (commit6 sh):=by
  unfold commit6
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y ↦ ?_) _)
  exact eqClaim_multiaffine sh.M z y
theorem treeProgS6_ma (sh:Shape) (x:Hdr) :
    RetAll (fun t:TreeOut ↦ ∀ c∈t.claims,c.Multiaffine sh.M) (K.treeProgS6 sh x):=by
  unfold K.treeProgS6
  split_ifs
  · refine RetAll.bind (RetAll.of_forall (fun out ↦ ?_) _)
    exact eqClaims_multiaffine sh.M (K.treeColsS (sh.logN + 1) x.h out)
  all_goals trivial
section Typed
open Lvm6.Mb Lvm6.Ty
theorem isMA_regClaimE (Ti:TInst6) (s:Lvm.Typed.YSrc) (w:ℕ→ℕ) (r:List E2) (v:E2) (ν:ℕ) :
    IsMA ν (regClaimE Ti s w r v).1:=by
  refine (isMA_listSum (fun reg X ↦ if (reg.src == s)=true then ((List.range (2 ^ reg.log)).map
    fun i ↦ eqAtF r (reg.base + i) * eqAtF X (w (reg.base + i))).sum else 0) Ti.lay.yregs
      fun reg _ ↦ ?_).congr fun X _ ↦ by simp only [regClaimE,regSumT,regSumW]
  by_cases hS:(reg.src == s)=true
  · exact (isMA_listSum (fun i X ↦ eqAtF r (reg.base + i) * eqAtF X (w (reg.base + i)))
      (List.range (2 ^ reg.log)) fun i _ ↦ (isMA_eqAtF ν _).smul _).congr fun X _ ↦ by simp [hS]
  · exact (isMA_const 0 ν).congr fun X _ ↦ by simp [hS]
def TypedMA (out:OpenClaimsE):Prop :=
  (∀ c∈out.1,∀ ν,IsMA ν c.1) ∧ ∀ c∈out.2,∀ ν,IsMA ν c.1
theorem typedProgE_ma (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→Lvm.FK) (acc:List E2 × E2) :
    RetAll TypedMA (typedProgE Ti L pw acc):=by
  unfold typedProgE
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun w ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  show TypedMA (typedClaimsE Ti w.1 w.2.2)
  refine ⟨fun c hc ν ↦ ?_,fun c hc ν ↦ ?_⟩
  · simp only [typedClaimsE,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact isMA_regClaimE _ _ _ _ _ ν
    · exact isMA_regClaimE _ _ _ _ _ ν
  · simp only [typedClaimsE,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact isMA_regClaimE _ _ _ _ _ ν
    · exact isMA_regClaimE _ _ _ _ _ ν
theorem typedPhase6_ma (sh:Shape) (i:TyInst6) :
    RetAll (fun out:List StackClaim6 ↦ ∀ c∈out,c.Multiaffine sh.M) (typedPhase6 sh i):=by
  unfold typedPhase6
  split
  · refine RetAll.bind (RetAll.mono (fun out hout ↦ ?_) (typedProgE_ma i.Ti L6 i.pw i.acc))
    show ∀ c∈claimsOnStack out,c.Multiaffine sh.M
    intro c hc
    simp only [claimsOnStack,List.mem_append,List.mem_map] at hc
    rcases hc with ⟨c',hc',rfl⟩ | hc
    · exact (isMA_above ⟨16,recOff⟩ (hout.1 c' hc') sh.M).multiaffine
    · exact (hout.2 c hc sh.M).multiaffine
  · trivial
theorem typedPhase6_ma_at (inst:Hdr→TyInst6) :
    ∀ sh x,RetAll (fun ty:List StackClaim6 ↦ ∀ c∈ty,c.Multiaffine sh.M)
      (typedPhase6 sh (inst x)) :=
  fun sh x ↦ typedPhase6_ma sh (inst x)
end Typed
end Lvm6
