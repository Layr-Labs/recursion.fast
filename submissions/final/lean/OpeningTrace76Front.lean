import OpeningTrace76Run
import OpeningLog76
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open Packed674.Machine LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
def base (b c : List FE2) (poly : Array FE2) :=
  message (2^(4+(4+7))) (woven b (woven c (highE poly)))
theorem woven_four (a : List FE2) (sz : a.length = 4) (v : Nat → E2) (i : Nat) :
    woven a v i = kernel a i * v (i/16) := by
  rw [woven,← kernel_mod a i,sz,lane_kernel a sz]
  rfl
theorem lanes (a b c : List FE2) (ha : a.length = 4) (hb : b.length = 4)
    (hc : c.length = 4) (poly : Array FE2) (i : Idx) :
    laneCoefficient 4 15 (i.val%16) (i.val/16)
      (fun x => laneProduct a x • base b c poly) =
    kernel (a ++ b ++ c) i.val * highE poly (i.val/4096) := by
  have hi : i.val/16 < 2^15 := by have hi : i.val < 524288 := i.isLt; omega
  rw [base,show 4+(4+7) = 15 from rfl]
  rw [lane_exact 15 (by decide) _ (laneProduct a) _ _ hi]
  change woven a (woven b (woven c (highE poly))) i.val = _
  rw [woven_four a ha,woven_four b hb,woven_four c hc,kernel_append,kernel_append,
    List.length_append,ha,hb,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
    show (16:Nat)*16*16=4096 from rfl,show (2:Nat)^4=16 from rfl,
    show (2:Nat)^(4+4)=16*16 from rfl,mul_assoc,mul_assoc]
def view (a b : Pairs) (v : Pending) : Tup E2 4 :=
  fun x => laneProduct (alphas a) x • base (alphas b) (alphas v.cs) (low v)
variable {L : Log} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {c t : Wire.Cursor} {v : Pending} {a b : Pairs}
theorem Run.front (run : Run L target initial c v t a b) (ts : List Bridge.Term) :
    (Bridge.project v.eq ts).toE2 =
      frontWeight (Bridge.placed ts) v.eq.lambda.toE2 (view a b v) := by
  obtain ⟨ha,hb,hc,len,lo,sz⟩ := run.split
  rw [Bridge.project_eq,frontWeight_apply]
  unfold view
  simp only [lanes _ _ _ ha hb hc,Bridge.placed_column,← len]
  let term (i : Nat) := (∑ k : Fin 4, v.eq.lambda.toE2 ^ k.val *
    ∑ u : Fin 4, (twists k).symm (Bridge.weight ts i u) * dual u) *
    (kernel v.eq.alphas.toList i * highE (low v) (i/4096))
  change _ = ∑ i : Fin 524288, term i.val
  rw [Fin.sum_univ_eq_sum_range term]
  have sub : range Bridge.capacity ⊆ range 524288 := range_mono (by decide)
  rw [← sum_subset sub (f := term) (by
    intro i _ hi
    have le : Bridge.capacity ≤ i := Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))
    simp [term,Bridge.outside ts i le])]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  unfold Bridge.capacity Bridge.height at h
  have hp : i/4096 < v.eq.poly.size := by rw [lo,Array.size_extract]; omega
  have same : highE v.eq.poly (i/4096) = highE (low v) (i/4096) := by
    rw [lo,extract_high _ (by omega) _ (by omega)]
  unfold term
  rw [← same]
  simp only [highE,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hp,
    Option.getD_some,getElem!_pos v.eq.poly (i/4096) hp]
theorem Run.link_front (run : Run L target initial c v t a b)
    {rest : Capture.Project} {r : Capture.Result}
    (check : Capture.withLink rest r v.eq = v.eq.required) :
    (rest r v.eq).toE2 +
      frontWeight (Bridge.placed (Capture.linkTerms r.link r.rho).toList)
        v.eq.lambda.toE2 (view a b v) = v.eq.required.toE2 := by
  rw [← check,Capture.withLink,FE2.toE2_add,run.front]
theorem accepted {m : Capture.Matrix} {rest : Capture.Project}
    {vk stmt : Digest} {pi : Proof}
    (ok : (terminal true (reader (Capture.build m (Capture.withLink rest))) vk stmt pi).runLog L =
      some true) :
    ∃ o p s f t r v d tag a b, Transport.decode (pi.extract 0 (pi.size-59)) = some o ∧
      Initial.recover stmt pi L = some (p,s) ∧
      Transcript.front vk stmt (pi.extract 0 (pi.size-59)) = some f ∧
      BEEP.Grid.Trace L f (Transcript.start s) t
        (Columns14.Internal.schedule.flatMap BEEP.Grid.atoms) ∧
      Capture.shared (m p.left p.right) f t.acc.reverse = some (r,[]) ∧ Capture.shape r ∧
      Run L (Capture.target stmt f r) (s.cap,s.samples) (initialCursor o t.st) v d a b ∧
      v.high.size = 1616 ∧ v.samples.size = 9 ∧
      (∀ x ∈ v.samples, terminalCheck x (Columns14.Reader.tailPoly v.high) = true) ∧
      (digestBytes d.st ++ v.high,tag) ∈ L ∧ digestBytes tag = o.tag ∧
      (rows v d tag (fun e => e.alphas.size == 12 && e.poly.size == 128 &&
        Capture.withLink rest r e == e.required)).runLog L = some true ∧
      (rest r v.eq).toE2 +
        frontWeight (Bridge.placed (Capture.linkTerms r.link r.rho).toList)
          v.eq.lambda.toE2 (view a b v) = v.eq.required.toE2 := by
  obtain ⟨o,p,s,f,t,r,v,d,tag,ho,hp,hf,tr,hr,good,hs,len,n,_,tests,mem,same,rows,_,_,he⟩ :=
    Capture.accepted ok
  obtain ⟨a,b,run⟩ := run (v:=v) (target:=Capture.target stmt f r)
    (initial:=(s.cap,s.samples)) (c:=initialCursor o t.st) hs
  exact ⟨o,p,s,f,t,r,v,d,tag,a,b,ho,hp,hf,tr,hr,good,run,len,n,tests,mem,same,rows,run.link_front he⟩
end
end Trial.Entry.Opening.Trace
