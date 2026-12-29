import Lvm6MultiaffBase
import Lvm6SpProg
set_option autoImplicit false
namespace Lvm6
open LeanVM.Parameters LeanVM.Protocol.EndToEnd.Front Lvm.E2V Finset
open LeanVM.Protocol.Compile hiding Proof Bytes Word
theorem IsMA.parts {μ:ℕ} {f:List E2→E2} (h:IsMA (μ + 1) f) :
    (∀ t p,p.length=μ→f (t :: p)=(1 + t) * f (0 :: p) + t * f (1 :: p)) ∧
      IsMA μ (fun p ↦ f (0 :: p))∧IsMA μ (fun p ↦ f (1 :: p)):=h
theorem isMA_finsetSum {ι:Type} (s:Finset ι) : ∀ {μ:ℕ} (F:ι→List E2→E2),
    (∀ i∈s,IsMA μ (F i))→IsMA μ (fun p ↦ ∑ i∈s,F i p)
  | 0,_,_ => trivial
  | μ + 1,F,h => by
    refine ⟨fun t p hp ↦ ?_,isMA_finsetSum s (fun i p ↦ F i (0 :: p)) fun i hi ↦
      (h i hi).parts.2.1,isMA_finsetSum s (fun i p ↦ F i (1 :: p)) fun i hi ↦ (h i hi).parts.2.2⟩
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ (h i hi).parts.1 t p hp
theorem spongePhase6_ma :
    ∀ sh x,RetAll (fun o:TreeOut ↦ ∀ c∈o.claims,c.Multiaffine sh.M) (SP.spongePhase6 sh x):=by
  intro sh x
  unfold SP.spongePhase6
  split_ifs
  · unfold SP.spongeBody
    refine RetAll.bind (RetAll.of_forall (fun o ↦ ?_) _)
    refine RetAll.bind (RetAll.of_forall (fun lk ↦ ?_) _)
    show ∀ c∈(SP.spS o lk).claims,c.Multiaffine sh.M
    intro c hc
    simp only [SP.spS,List.mem_cons,List.mem_append,List.mem_map,List.mem_range,
      List.not_mem_nil,or_false] at hc
    rcases hc with rfl | ⟨l,-,rfl⟩ | rfl | rfl | rfl | rfl
    · exact eqClaim_multiaffine _ _ _
    · exact eqClaim_multiaffine _ _ _
    all_goals
      refine IsMA.multiaffine ?_
      dsimp only [SP.cY,SP.cIn,SP.cM,SP.cX]
      exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  · trivial
end Lvm6
