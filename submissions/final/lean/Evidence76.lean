import OpeningTrace76Past
import OpeningTrace76Blocks
import Batteries.Tactic.OpenPrivate
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.Inner4Ary Packed674 Packed674.Wire Columns14.Reader
open Trial.Entry.Opening Trial.Entry.Opening.Trace
open private Lvm6.UnifiedPot.idx_eq_of_snd_nodup from Lvm6UnifiedPot
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
theorem restore {stmt : Digest} {pi : Proof} {L : Log}
    {o : Transport.Opening} {p : PrefixData} {s : Initial.Data}
    {st tag : Digest} {high : ByteArray} (clean : ¬ FS.FullBad L)
    (ho : Transport.decode (pi.extract 0 (pi.size-59)) = some o)
    (hp : Initial.recover stmt pi L = some (p,s))
    (len : high.size = 1616) (mem : (digestBytes st ++ high,tag) ∈ L)
    (same : digestBytes tag = o.tag) :
    recoverBody stmt pi L = some (p,s,patch o.data (high.extract 1024 1168)) := by
  have unique (q : ByteArray) (mq : (q,tag) ∈ L) : q = digestBytes st ++ high := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mq
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    exact (Lvm6.UnifiedPot.idx_eq_of_snd_nodup clean hi hj).2
  have hm := missing_eq mem len unique
  have slice : (digestBytes st ++ high).extract 1056 1200 = high.extract 1024 1168 :=
    ByteArray.extract_append_size_add' (i := 1024) (j := 1168) (k := 32)
      (show 32 = (digestBytes st).size from st.size_toArray.symm)
  rw [slice] at hm
  have sz : o.tag.data.size = 32 := by rw [← same]; exact tag.size_toArray
  have eq : (⟨o.tag.data,sz⟩ : Digest) = tag :=
    Vector.toArray_inj.mp (congrArg ByteArray.data same).symm
  simp [recoverBody,hp,ho,eq,hm]
  exact sz
theorem evidence {plan : Option Checked} {vk stmt : Digest} {pi : Proof} {L : Log}
    (clean : ¬ FS.FullBad L) (special : isS pi = true) (final : Cert.isB pi = true)
    (ok : (Vwith (program plan) vk stmt pi).runLog L = some true) :
    ∃ template : Checked, ∃ o p s f t r, ∃ v : Pending, ∃ d tag a b, plan = some template ∧
      Transport.decode (pi.extract 0 (pi.size-59)) = some o ∧
      Initial.recover stmt pi L = some (p,s) ∧
      recoverBody stmt pi L = some (p,s,patch o.data (v.high.extract 1024 1168)) ∧
      p.left.size = 7 ∧ p.right.size = 4 ∧
      Transcript.front vk stmt (pi.extract 0 (pi.size-59)) = some f ∧
      BEEP.Grid.Trace L f (Transcript.start s) t
        (Columns14.Internal.schedule.flatMap BEEP.Grid.atoms) ∧
      Shared.Fits (DynamicMatrix.entries76 template.val p.left p.right) ∧
      Unified.Terminal.Grid.Compact.CoefficientOk (DynamicMatrix.entries76 template.val p.left p.right)
        (DynamicMatrix.evaluate template.val p.left p.right) ∧
      Capture.shared (DynamicMatrix.evaluate template.val p.left p.right) f t.acc.reverse =
        some (r,[]) ∧ Capture.shape r ∧
      Opening.Trace.Run L (Capture.target stmt f r) (s.cap,s.samples)
        (initialCursor o t.st) v d a b ∧
      v.high.size = 1616 ∧ v.samples.size = 9 ∧
      (∀ x ∈ v.samples, terminalCheck x (tailPoly v.high) = true) ∧
      (digestBytes d.st ++ v.high,tag) ∈ L ∧ digestBytes tag = o.tag ∧
      BEEP.frontWeight (Bridge.placed (allTerms r))
        v.eq.lambda.toE2 (Opening.Trace.view a b v) = v.eq.required.toE2 ∧
      ∃ answers u w j x k y,
        Success L (takeBytes 48) (initialCursor o t.st) answers u ∧
        Success L (group 4) u v.eq.lambda w ∧
        Early L .first (start (s.cap,s.samples) (Capture.target stmt f r) answers v.eq.lambda) w j x a ∧
        Early L .middle j x k y b ∧ Last L v.eq.lambda k y v d ∧
        ∃ (first : First) (mid last : BEEP.Block),
          first.logged L (start (s.cap,s.samples) (Capture.target stmt f r) answers v.eq.lambda) a ∧
          first.seed.query = Initial.question (pi.extract 0 (pi.size-59)) p.state ∧
          logged mid L .middle j b ∧ logged last L .last k v.cs ∧ last.last.out = v.samples.toList := by
  obtain ⟨template,ht,run⟩ := selected special final ok
  obtain ⟨o,p,s,f,t,r,v,d,tag,a,b,ho,hp,hf,tr,coeff,shared,shape,h,len,n,_,tests,mem,same,_,front⟩ :=
    accepted special final run
  have recovered := restore clean ho hp len mem same
  rw [verify,V_S _ _ _ _ special,branches,dispatch,ite_eq_left final] at run
  obtain ⟨q,g,hq,hl,hr,_⟩ := Initial.recover_complete run
  rw [hp] at hq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hq)
  exact ⟨template,o,p,s,f,t,r,v,d,tag,a,b,ht,ho,hp,recovered,hl,hr,hf,tr,
    fits template _ _,coeff,shared,shape,h,len,n,tests,mem,same,front,h.history hp⟩
end Trial.Entry.Public
