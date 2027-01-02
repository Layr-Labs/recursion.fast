import OpeningTrace76Blocks
import OpeningTrace76Front
import PrivateLater
import OpeningTrace76Polynomial
section
namespace Trial.Entry.Opening.Trace
open RecursionFast LeanVM.Parameters Lvm Lvm6 Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine Basis BEEP Adaptive Machine.Future Columns14
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def First.ws (a : First) := [a.first.a,a.second.a,a.third.a,a.last.a]
def First.send (a : First) (W : Weight) (r : FE2) (ss : List Adaptive.Check) :=
  transfer (lowRecode 4 (bits 1) (97*2^8)) (a.projected W) r.toE2 ss
theorem First.middle_term (a : First) (b c : BEEP.Block) (alphas poly : Array FE2) (hp : 128 ≤ poly.size)
    (ha : alphas.toList = a.ws ++ b.alphas ++ c.alphas) (z r : FE2) :
    (Term.final ⟨z,r,4⟩ alphas poly).toE2 = r.toE2 * (middleView c poly).eval z.toE2 := by
  rw [terminal_term _ _ _ hp c.alphas rfl (by simp [BEEP.Block.alphas])
    (suffix_alpha alphas _ _ ha (by simp [BEEP.Block.alphas, First.ws])),middleView,← restricted_zero,
    restricted_woven _ _ _ (by decide) _ rfl]
theorem First.base_term (a : First) (b c : BEEP.Block) (alphas poly : Array FE2) (hp : 128 ≤ poly.size)
    (ha : alphas.toList = a.ws ++ b.alphas ++ c.alphas) (z r : FE2) :
    (Term.final ⟨z,r,8⟩ alphas poly).toE2 = r.toE2 * (baseView b c poly).eval z.toE2 := by
  rw [List.append_assoc] at ha
  rw [terminal_term _ _ _ hp (b.alphas++c.alphas) rfl (by simp [BEEP.Block.alphas])
    (suffix_alpha alphas _ _ ha (by simp [BEEP.Block.alphas, First.ws])),baseView,← restricted_zero,
    restricted_woven _ _ _ (by decide) _ rfl,restricted_woven _ _ _ (by decide) _ rfl,
    laneScale_append,mul_assoc]
  rfl
theorem First.terminal_projection (W : Weight) (a : First) (b c : BEEP.Block) (r s t u : FE2)
    (p q : Array FE2) (xs ys : List Adaptive.Check) (alphas poly : Array FE2)
    (ha : alphas.toList = a.ws ++ b.alphas ++ c.alphas) :
    BEEP.projected c (Columns14.transmit 4 2 b (a.send W r xs) s ys) (message 101 (highE poly)) =
      a.projected W (baseView b c (terminalPad poly 97)) +
        finalSum alphas (terminalPad poly 97) (Columns14.mix 4 s q u (Columns14.mix 8 r p t #[] xs).2.1 ys).2.1 := by
  have hp : 128 ≤ (terminalPad poly 97).size := by simp [terminalPad]
  rw [BEEP.projected_expand,Columns14.transmit,transfer_eval,show bits 2 = 7 from rfl,
    show 97*2^4 = (1552:Nat) from rfl,middle_short,
    batchWith,eval_add,eval_C,eval_mul,eval_X,BEEP.projected_expand,First.send,transfer_eval,
    show bits 1 = 11 from rfl,show 97*2^8 = (24832:Nat) from rfl,base_short,
    batchWith,eval_add,eval_C,eval_mul,eval_X,Columns14.mix,
    short_sum_read 4 s q ys _ alphas _ _ (First.middle_term a b c alphas _ hp ha),Columns14.mix,
    short_sum_read 8 r p xs _ alphas _ _ (First.base_term a b c alphas _ hp ha)]
  simp [finalSum,add_assoc]
end
end Trial.Entry.Opening.Trace
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast LeanVM.Parameters Lvm Lvm6 Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine Basis BEEP Adaptive Machine.Future Columns14.Reader Wire
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
structure Handoff where
  samples : Array Packed674.Sample
  claim : FE2
  high : ByteArray
  rows : Array Packed674.Sample
  scalar : FE2
def Handoff.all (d : Handoff) := (d.samples ++ d.rows).toList
def Handoff.step (d : Handoff) (l : Layer) (s : PartialOpening) (a : Pairs)
    (j : PartialOpening) :=
  j = advanceClaim l s a d.samples d.claim d.high j.next d.rows d.scalar
def midWeight (W : Weight) (f : First) (d : Handoff) :=
  f.send W d.scalar d.all
def lastWeight (W : Weight) (f : First) (m : Block) (d e : Handoff) :=
  Columns14.transmit 4 2 m (midWeight W f d) e.scalar e.all
attribute [local irreducible] BEEP.projected First.projected Columns14.mix Columns14.transmit terminalPoly Columns14.terminalPad BEEP.baseView BEEP.finalSum
theorem endpoint76 (W : Weight) (f : First) (m n : Block) (d e : Handoff)
    {j k : PartialOpening} {v : Pending} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {answers : ByteArray} {y : FE2}
    (h₀ : d.step .first (start initial target answers v.eq.lambda) f.challenges j)
    (h₁ : e.step .middle j m.challenges k)
    (h₂ : v.eq = equation k v.eq.lambda n.challenges y (tailPoly v.high))
    (finalCs : n.challenges = v.cs)
    (check : W (view f.challenges m.challenges v) = v.eq.required.toE2) :
    BEEP.projected n (lastWeight W f m d e) (terminalPoly (tailPoly v.high)) = y.toE2 := by
  unfold Handoff.step at h₀ h₁
  have ha := congrArg PartialOpening.alphas h₀
  have hb := congrArg PartialOpening.alphas h₁
  have ta := congrArg PartialOpening.terms h₀
  have tb := congrArg PartialOpening.terms h₁
  simp only [advanceClaim,start] at ha hb ta tb
  have ea : alphas f.challenges = f.ws := by simp only [alphas,Array.toList_map,First.challenges,List.map_cons,List.map_nil]; rfl
  have eb (b : Block) : alphas b.challenges = b.alphas := by simp only [alphas,Array.toList_map,Block.challenges,List.map_cons,List.map_nil]; rfl
  have ws : (k.alphas ++ n.challenges.map Prod.fst).toList = f.ws ++ m.alphas ++ n.alphas := by
    rw [hb,ha,Array.toList_append,Array.toList_append,Array.toList_append,Array.toList_empty,List.nil_append]
    exact congrArg₂ List.append (congrArg₂ List.append ea (eb m)) (eb n)
  have front : f.projected W (baseView m n (low v)) = v.eq.required.toE2 := by
    rw [First.projected_expand]
    unfold view at check
    rw [← finalCs] at check
    rw [eb,eb] at check
    unfold baseView
    exact check
  have req := congrArg (fun q : Equation => q.required.toE2) h₂
  dsimp only [equation] at req
  rw [Columns14.SharedChain.terms_fold,tb,ta] at req
  rw [lastWeight,midWeight,tailPoly,Columns14.terminal_eq,First.terminal_projection _ _ _ _ _ _
    d.claim e.claim (highFour d.high) (highFour e.high) _ _ _ _ ws]
  unfold low tailPoly at front
  rw [Columns14.SharedChain.pad_twice] at front
  rw [front,req]
  simp only [tailPoly,Columns14.SharedChain.pad_twice,Handoff.all,highFour,beq_self_eq_true,ite_true]
  rw [if_neg (by decide : ¬ (Layer.middle == Layer.first) = true),add_assoc,CharTwo.add_self_eq_zero,add_zero]
end
end Trial.Entry.Opening.Trace
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP Route
open _root_.Trial.Entry.Opening.Trace.Auth
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
def Handoff.Seen (h : Handoff) (L : Log) (l : Layer) (s z : PartialOpening) (cs : Pairs) :=
  h.step l s cs z ∧ ∃ size e a t w,
    Openings L l s.next.1 cs #[] e (size,h.rows) a ∧ DrawAt L l s.next.1 cs e t ∧
    SeedView (nextLayer l) t h.high z.next ∧ Success L (group (9+queries l)) a h.scalar w
def Handoff.Played (h : Handoff) (L : Log) (l : Layer) (s z : PartialOpening)
    (cs : Pairs) (c w : Cursor) : Prop :=
  ∃ b v f d e size a,
    Four L l c b s.next.2 s.target cs h.samples h.claim ∧
    Success L (takeBytes 64) b h.high v ∧
    Success L (trialSeed (nextLayer l)) v z.next f ∧
    Success L advance f d e ∧
    Success L (trialRows l s.next.1 cs #[]) e (size,h.rows) a ∧
    Success L (group (9+queries l)) a h.scalar w
variable {L : Log} {l : Layer} {cs : Pairs} {s z : PartialOpening} {c w : Cursor}
theorem Early.observe (ne : l ≠ .last) (early : Early L l s c z w cs)
    (ready : Ready L l s c) : (∃ h : Handoff, h.Seen L l s z cs ∧ highBlock h.high 0 = true ∧ h.Played L l s z cs c w ∧
      ∃ b, Four L l c b s.next.2 s.target cs h.samples h.claim) ∧ Ready L (nextLayer l) z w := by
  obtain ⟨ss,y,b,high,v,initial,f,d,e,size,out,a,r,fold,read,guarded,seed,adv,rows,grouped,eq⟩ := early
  obtain ⟨t,len,start,empty,slot⟩ := ready.tracked
  obtain ⟨u,g,endFold,emp,pairs⟩ := block_track fold start len empty
  have index : u.length = seedIndex (nextLayer l) := by
    rw [g.len,len]
    cases l <;> first | contradiction | rfl
  have taken := read
  obtain ⟨_,_,sz,rfl⟩ := take_ok read
  obtain ⟨j,h,draw,zero,view⟩ := seed_view seed adv endFold index (by
    simp only [emp,ByteArray.empty_append,sz])
  have pen : b.pending ++ high = high := by rw [emp,ByteArray.empty_append]
  rw [show ({b with k := b.k+64,pending := b.pending ++ high} : Cursor).pending = high from pen] at view
  obtain ⟨k,x,afterDraw⟩ := draw_track ne (openings rows) draw
  obtain ⟨m,z1,afterGroup,em⟩ := group_track grouped afterDraw (rows_bound rows zero)
  have length : j.length = drawIndex l := by
    rw [h.len,index]
    cases l <;> first | contradiction | rfl
  have length' : m.length = blockIndex (nextLayer l) := by
    rw [z1.len,x.len,length]
    cases l <;> first | contradiction | rfl
  rw [eq]
  exact ⟨⟨⟨ss,y,high,out,r⟩,⟨rfl,size,e,a,j,w,openings rows,
    ⟨length,draw_hist draw,slot.next (g.trans h),pairs h⟩,view,grouped⟩,guarded,⟨b,_,f,d,e,size,a,fold,taken,seed,adv,rows,grouped⟩,b,fold⟩,
    ⟨m,length',afterGroup,em,view.slot.next (x.trans z1)⟩⟩
end
end Trial.Entry.Opening.Trace
end
