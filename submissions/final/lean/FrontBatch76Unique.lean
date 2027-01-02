import OpeningTrace76Average
namespace Trial.Entry.Opening.Trace.Route.FirstBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Packed674 Packed674.Wire BEEP
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (frozenPrefix)
open Machine.Chain (drawsAt)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
open private Trial.Entry.Transcript.front_prefix Trial.Entry.Transcript.lead
  Trial.Entry.Transcript.lead_size from HeaderWords76
open Packed674.Columns14.Internal
variable {vk c : Digest} {raw f : Proof}
theorem front_size (ok : Transcript.front vk c raw = some f) : f.size = logicalSize := by
  simp only [Transcript.front,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok
  · exact expand_size ok
  · simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,v,_,_,guarded,he⟩ := ok
    change some v.1 = some f at he
    cases he
    split at guarded <;> unfold guard at guarded <;> split at guarded
    all_goals first | (rename_i pass; exact pass.2.2) | cases guarded
theorem front_head (ok : Transcript.front vk c raw = some f) :
    f.extract 0 120 =
      Trial.Entry.Transcript.lead ++ (digestBytes c ++ digestBytes zeroDigest ++ digestBytes vk) := by
  obtain ⟨len,b,rfl⟩ := Trial.Entry.Transcript.front_prefix ok
  let h := digestBytes c ++ digestBytes zeroDigest ++ digestBytes vk
  have n : h.size = 96 := by simp only [h,ByteArray.size_append,digest_size]
  have first : (raw.extract 0 8).size = 8 := by rw [ByteArray.size_extract]; omega
  have whole : (raw.extract 0 8 ++ h).size = 104 := by rw [ByteArray.size_append,first,n]
  have e : (unpackHeader vk c raw).extract 8 104 = h := by
    unfold unpackHeader
    rw [ByteArray.append_assoc (a := (raw.extract 0 8)) (b := digestBytes c),
      ByteArray.append_assoc (a := (raw.extract 0 8)) (b := digestBytes c ++ _)]
    change (raw.extract 0 8 ++ h ++ _).extract 8 104 = h
    rw [← whole,ByteArray.extract_append_size_left,ByteArray.size_append,
      ByteArray.extract_append_eq_right first.symm rfl]
  rw [e,ByteArray.extract_append_eq_left (by rw [ByteArray.size_append,Trial.Entry.Transcript.lead_size,n])]
theorem same_wire {hist : Log} {d e c' d' e' : Digest} {wire wire' : ByteArray}
    {l r l' r' : Array Nat}
    (a : Slot hist 1 (digestBytes d ++ Entry.boundSeed true c wire l r) e)
    (b : Slot hist 1 (digestBytes d' ++ Entry.boundSeed true c' wire' l' r') e') :
    c = c' ∧ wire = wire' :=
  (boundSeed_injective (a.query.symm.trans b.query)).2.2
theorem same_arrays {pre : Log} {wire : ByteArray} {a b x y : Array Nat}
    (left : WireReady pre wire a b) (right : WireReady pre wire x y) : a = x ∧ b = y := by
  obtain ⟨u,v,hu,hv,rfl,rfl⟩ := left
  obtain ⟨s,t,hs,ht,rfl,rfl⟩ := right
  rw [Option.some.inj (hu.symm.trans hs),Option.some.inj (hv.symm.trans ht)]
  exact ⟨rfl,rfl⟩
private theorem same_front {w g : Proof} (left : Transcript.front vk c raw = some f)
    (right : Transcript.front vk c w = some g)
    (tails : f.extract 120 f.size = g.extract 120 g.size) : f = g := by
  have n : 120 ≤ f.size := by rw [front_size left]; decide
  have m : 120 ≤ g.size := by rw [front_size right]; decide
  have h := congrArg₂ (fun x y : ByteArray => x ++ y)
    ((front_head left).trans (front_head right).symm) tails
  simp only [ByteArray.extract_append_extract,Nat.min_eq_left (show 0 ≤ 120 by decide),
    Nat.max_eq_right n,Nat.max_eq_right m,ByteArray.extract_zero_size] at h
  exact h
attribute [local irreducible] Capture.shared Capture.target Columns14.Internal.schedule
  DynamicMatrix.evaluate Transcript.front
theorem Fits.unique {t : DynamicMatrix.Template} {pre hist : Log} {x y : Claim}
    (a : Fits vk t pre hist x) (b : Fits vk t pre hist y) : x = y := by
  obtain ⟨wire,c,d,e,l,r,raw,f,z,seed,last,xs,slot,ready,head,size,n,_,history,
    live,rec₁,cap,val,root,samples⟩ := a
  obtain ⟨wire',c',d',e',l',r',raw',f',z',seed',last',xs',slot',ready',head',size',n',_,history',
    live',rec₂,cap',val',root',samples'⟩ := b
  obtain ⟨rfl,rfl⟩ := same_wire slot slot'
  obtain ⟨rfl,rfl⟩ := same_arrays ready ready'
  have eq := List.append_inj_left (history.symm.trans history') (by
    rw [List.length_reverse,List.length_reverse,rec₁.length,rec₂.length])
  have same := List.reverse_inj.mp eq
  subst xs'
  have st := live.digest.symm.trans live'.digest
  subst last'
  have bytes := (packet _ _ size rec₁).symm.trans (packet _ _ size' rec₂)
  have buf := ByteArray.append_inj_left bytes (n.trans n'.symm)
  rw [← buf,ByteArray.append_right_inj] at bytes
  have eqf := same_front head head' bytes
  subst f'
  rw [← buf] at rec₂
  have eqz := rec₁.unique rec₂
  subst z'
  have hr := congrArg Prod.fst (Option.some.inj (cap.symm.trans cap'))
  change x.result = y.result at hr
  have hs : x.samples = y.samples := by
    rw [samples,samples']
    simp only [Initial.build,buf]
  have hv : x.target = y.target := val.trans (by rw [hr]; exact val'.symm)
  have hk := root.trans root'.symm
  cases x; cases y
  simp only [Claim.mk.injEq]
  exact ⟨hr,hv,hk,hs⟩
end
end Trial.Entry.Opening.Trace.Route.FirstBatch
