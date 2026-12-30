import PrivateChain
import PrivateOpened
import SingleDigest
section ScopePrivateTrace
-- Adapted from the maintained shared opening and replay proofs in SharedAcceptance and SharedHeader.

namespace Packed674.Columns14.Internal
open RecursionFast
set_option autoImplicit false
theorem expand_size {pi front : ByteArray} (h : expand pi = some front) :
    front.size = logicalSize := by
  simp only [expand,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,v,_,_,guarded,he⟩ := h
  change some v.1 = some front at he
  cases he
  unfold guard at guarded
  split at guarded
  · split at guarded
    next _ ok => exact ok.2.2
    next => cases guarded
  · split at guarded <;> split at guarded
    next _ ok => exact ok.2.2
    next => cases guarded
    next _ ok => exact ok.2.2
    next => cases guarded

theorem simple_schedule : schedule.all Front.simple := by decide +kernel
end Packed674.Columns14.Internal

namespace Packed674.Columns14.Internal
open Packed674.Columns14.Trial
open RecursionFast Lvm Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
variable {L : Log} {c t : Cursor}
attribute [local irreducible] trialFolds trialRows trialSeed trialDraw trialOpenRows Recover9.fill9
def EarlyTrace (L : Log) (l : Layer) (s : PartialOpening) (c : Cursor)
    (z : PartialOpening) (t : Cursor) : Prop :=
  ∃ cs ss y u high v next w d e bytes rows a r,
    Success L (trialFolds l s.next.2 s.target) c (cs,ss,y) u ∧
    Success L (takeBytes 64) u high v ∧ highBlock high 0 = true ∧
    Success L (trialSeed (if l == .first then .middle else .last)) v next w ∧
    Success L advance w d e ∧
    Success L (trialRows l s.next.1 cs #[]) e (bytes,rows) a ∧
    Success L (group (9+queries l)) a r t ∧ z = advanceClaim l s cs ss y high next rows r

theorem early_trace {l : Layer} {s z : PartialOpening}
    (h : Success L (trialEarly l s) c z t) : EarlyTrace L l s c z t := by
  unfold trialEarly at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨high,v,read,h⟩ := success_bind h
  obtain ⟨_,vg,test,h⟩ := success_bind h
  obtain ⟨nonzero,hvg⟩ := guard_ok test
  subst vg
  obtain ⟨next,w,seeded,h⟩ := success_bind h
  obtain ⟨d,e,adv,h⟩ := success_bind h
  obtain ⟨⟨bytes,rows⟩,a,auth,h⟩ := success_bind h
  obtain ⟨r,wr,grouped,h⟩ := success_bind h
  obtain ⟨out,ht⟩ := pure_ok h
  subst t
  exact ⟨cs,ss,y,u,high,v,next,w,d,e,bytes,rows,a,r,fold,read,nonzero,seeded,adv,auth,grouped,out⟩


def restoredHigh (raw : ByteArray) (r : Array FE2) :=
  raw.extract 0 1024 ++ (List.range 9).foldl (fun b i => b ++ bytesE r[64+i]!) ByteArray.empty ++
    raw.extract 1168 1616

def LastTrace (token : ByteArray) (L : Log) (base : Nat) (lambda : FE2) (s : PartialOpening) (c : Cursor)
    (eq : Equation) (t : Cursor) : Prop :=
  ∃ cs ss y u raw v r tag out,
    let high := restoredHigh raw r
    let poly := tailPoly high
    Success L (trialFolds .last s.next.2 s.target) c (cs,ss,y) u ∧
    (u.k = omitted - 1024 ∧ u.pending.isEmpty = true ∧ ss.size = 9) ∧
    Success L (takeBytes 1616 false) u raw v ∧
    Recover9.fill9 ss (Array.ofFn fun i : Fin 101 => readE raw (16*i.val)) = some r ∧
    r.size = 101 ∧ highBlock high 1552 = true ∧
    (∀ a ∈ ss, terminalCheck a poly = true) ∧
    (taggedQuery (digestBytes u.st ++ high) token).runLog L = some (some tag) ∧
    Success L (trialRows .last s.next.1 cs poly) {v with st := tag, pending := .empty} out t ∧
    t.k = base+13256 ∧ t.path = t.pi.size ∧ eq = equation s lambda cs y poly

theorem last_trace {token : ByteArray} {base : Nat} {lambda : FE2} {s : PartialOpening} {eq : Equation}
    (h : Success L (trialLast token base lambda s) c eq t) : LastTrace token L base lambda s c eq t := by
  unfold trialLast at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨cur,w,got,h⟩ := success_bind h
  obtain ⟨hc,hw⟩ := cursor_ok got
  subst cur w
  obtain ⟨_,ug,test,h⟩ := success_bind h
  obtain ⟨ok,hug⟩ := guard_ok test
  subst ug
  obtain ⟨raw,v,read,h⟩ := success_bind h
  dsimp only at h
  split at h
  · rename_i r fill
    obtain ⟨_,vg,test,h⟩ := success_bind h
    obtain ⟨size,hvg⟩ := guard_ok test
    subst vg
    obtain ⟨_,w,test,h⟩ := success_bind h
    obtain ⟨nonzero,hw⟩ := guard_ok test
    subst w
    obtain ⟨_,w,test,h⟩ := success_bind h
    obtain ⟨checks,hw⟩ := guard_ok test
    subst w
    obtain ⟨d,w,ask,h⟩ := success_bind h
    obtain ⟨logged,hw⟩ := success_oracle ask
    subst w
    cases d with
    | none => cases h
    | some tag =>
      obtain ⟨_,w,upd,h⟩ := success_bind h
      change some (some (),{v with st := tag, pending := .empty}) = some (_,w) at upd
      cases upd
      obtain ⟨out,w,auth,h⟩ := success_bind h
      obtain ⟨cur,wg,got,h⟩ := success_bind h
      obtain ⟨hc,hw⟩ := cursor_ok got
      subst cur wg
      obtain ⟨_,we,endCheck,h⟩ := success_bind h
      obtain ⟨⟨k,path⟩,he⟩ := guard_ok endCheck
      subst we
      obtain ⟨result,ht⟩ := pure_ok h
      subst t
      refine ⟨cs,ss,y,u,raw,v,r,tag,out,fold,ok,read,fill,size,nonzero,?_,logged,auth,k,path,result⟩
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
      exact Array.all_eq_true.mp checks i hi
  · cases h

def OpeningTrace (token : ByteArray) (L : Log) (base : Nat) (target : FE2) (initial : Digest × Array Sample)
    (c : Cursor) (eq : Equation) (t : Cursor) : Prop :=
    ∃ answers u lambda v a w b z,
      Success L (takeBytes 48) c answers u ∧ Success L (group 4) u lambda v ∧
      EarlyTrace L .first (start initial target answers lambda) v a w ∧
      EarlyTrace L .middle a w b z ∧ LastTrace token L base lambda b z eq t

theorem opening_trace {token : ByteArray} {base : Nat} {target : FE2} {initial : Digest × Array Sample}
    {eq : Equation} (h : Success L (trialOpening14 token base target initial) c eq t) :
    OpeningTrace token L base target initial c eq t := by
  unfold trialOpening14 at h
  obtain ⟨answers,u,read,h⟩ := success_bind h
  obtain ⟨lambda,v,grouped,h⟩ := success_bind h
  obtain ⟨a,w,first,h⟩ := success_bind h
  obtain ⟨b,z,middle,last⟩ := success_bind h
  exact ⟨answers,u,lambda,v,a,w,b,z,read,grouped,early_trace first,early_trace middle,last_trace last⟩

end Packed674.Columns14.Internal
end ScopePrivateTrace

section ScopePrivateUnpack

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
attribute [local irreducible] expand afterSeed trialVerifyWith unpackHeader Trial.decode spliceShared

def unpack (vk stmt : Digest) (pi : Proof) :=
  let p := unpackHeader vk stmt pi
  let tag := p.extract omitted (omitted+32)
  Trial.decode packedSize (spliceShared p (tag ++ ByteArray.mk (Array.replicate 112 0)) 32)

theorem physical_tag (vk stmt : Digest) (pi : Proof)
    (room : omitted+32 ≤ (unpackHeader vk stmt pi).size) :
    PolyLog.tokenAt+32 ≤ pi.size ∧
    (unpackHeader vk stmt pi).extract omitted (omitted+32) =
      pi.extract PolyLog.tokenAt (PolyLog.tokenAt+32) := by
  have off : omitted = PolyLog.tokenAt+96 := by decide
  have lo : 8 ≤ PolyLog.tokenAt := by decide
  have sz : (unpackHeader vk stmt pi).size ≤ pi.size+96 := by
    simp only [unpackHeader,ByteArray.size_append,ByteArray.size_extract,digest_size]
    omega
  have fits : PolyLog.tokenAt+32 ≤ pi.size := by omega
  refine ⟨fits,?_⟩
  have suff := (pieces vk stmt pi (by omega)).2.2.2
  have p := congrArg (fun a : Proof => a.extract (PolyLog.tokenAt-8) (PolyLog.tokenAt+32-8)) suff
  rw [ByteArray.extract_extract,ByteArray.extract_extract] at p
  convert p using 2 <;> omega

theorem unpacked {L : Log} {vk c : Digest} {pi : Proof}
    (h : (verify vk c pi).runLog L = some true) :
    PolyLog.tokenAt+32 ≤ pi.size ∧ ∃ logical, unpack vk c pi = some logical ∧
      (trialVerifyWith (pi.extract PolyLog.tokenAt (PolyLog.tokenAt+32)) vk c logical).runLog L =
        some true := by
  unfold verify at h
  dsimp only at h
  split at h
  · cases h
  next room =>
    obtain ⟨fits,eq⟩ := physical_tag vk c pi (le_of_not_gt room)
    split at h
    · cases h
    next logical he =>
      refine ⟨fits,logical,he,?_⟩
      rw [← eq]
      exact limit_accept _ _ _ h

end Packed674.Columns14.Internal
end ScopePrivateUnpack

section ScopePrivateSeed
-- Adapted from the maintained shared opening and replay proofs in SharedAcceptance and SharedHeader.

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
set_option maxRecDepth 10000
set_option maxHeartbeats 650000

set_option autoImplicit false
def frontHeader (pi : Proof) :=
  pushU64LE (pushU64LE (ByteArray.mk Cert.magicB.toArray) 1) 131072 ++ pi.extract 8 104

theorem expand_prefix {pi front : Proof} (h : expand pi = some front) :
    ∃ b, front = frontHeader pi ++ b := by
  simp only [expand,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,v,loop,_,_,he⟩ := h
  change some v.1 = some front at he
  cases he
  rw [← show (slotsFor pi).toArray.toList = slotsFor pi from List.toList_toArray, Array.forIn_toList] at loop
  refine Front.loop_prefix (xs := (slotsFor pi).toArray) (last := v) (init := (frontHeader pi,104,0)) loop ?_
  rintro ⟨n,w⟩ ⟨out,off,bit⟩ z hz
  dsimp only at hz
  split at hz <;> split at hz <;> cases hz
  · refine ⟨_,?_,rfl,?_⟩; swap; dsimp only; rw [pushU64LE_eq,ByteArray.append_assoc]
  · exact ⟨_,_,rfl,rfl⟩
  · exact ⟨_,_,rfl,pushU64LE_eq _ _⟩
  · exact ⟨_,.empty,rfl,by simp⟩

theorem seed_version {pi front : Proof} (h : expand pi = some front) :
    ((front.extract 0 120).extract 0 56).data.getD 7 0 = 3 := by
  obtain ⟨b,hb⟩ := expand_prefix h
  let a := pushU64LE (pushU64LE (ByteArray.mk Cert.magicB.toArray) 1) 131072
  have n : a.size = 24 := by decide
  rw [hb,frontHeader,ByteArray.extract_extract]
  change ((a ++ pi.extract 8 104 ++ b).extract 0 56).data.getD 7 0 = 3
  rw [ByteArray.data_extract,Array.getD_eq_getD_getElem?,Array.getElem?_extract,
    ite_eq_left (by simp only [ByteArray.data_append,Array.size_append]; change _ < min 56 (a.size + _ + _) - 0; omega),
    ByteArray.data_append,ByteArray.data_append,Array.getElem?_append_left (by rw [Array.size_append]; change 0+7 < a.size + _; omega),
    Array.getElem?_append_left (by change 0+7 < a.size; omega)]
  decide

open Machine Packed674.Columns14.Trial
attribute [local irreducible] expand afterSeed trialSeed

def matchesHeader (vk c : Digest) (front : Proof) : Bool :=
  let hdr := front.extract 0 120
  digestAt hdr 24 == c && digestAt hdr 56 == Lvm.zeroDigest && digestAt hdr 88 == vk

structure Start (token : ByteArray) (L : Log) (vk c : Digest) (pi : Proof) : Prop where
  window : 17296 ≤ pi.size
  start : ∃ front a st u initial,
    expand pi = some front ∧ front.size = logicalSize ∧ matchesHeader vk c front = true ∧
    (q0Q,a) ∈ L ∧ (digestBytes a ++ (front.extract 0 120).extract 0 56,st) ∈ L ∧
    Packed674.Wire.Anchored L st ∧
    Packed674.Wire.Success L (trialSeed .first)
      {pi := pi,st,k := packedSize,path := packedSize+13256} initial u ∧
    (afterSeed c token front u initial).runLog L = some true

theorem start_ok {token : ByteArray} {L : Log} {vk c : Digest} {pi : Proof}
    (h : (trialVerifyWith token vk c pi).runLog L = some true) : Start token L vk c pi := by
  unfold trialVerifyWith at h
  split at h
  · cases h
  next room =>
    refine ⟨by omega,?_⟩
    split at h
    next front hf =>
      dsimp only at h
      split at h
      next valid =>
        obtain ⟨a,ha,h₁⟩ := Layer.query_inv h
        obtain ⟨st,hst,h₂⟩ := Layer.query_inv h₁
        obtain ⟨⟨initial,u⟩,seed,rest⟩ := Packed674.Wire.bind_inv h₂
        cases initial with
        | none => cases rest
        | some v =>
          obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
          exact ⟨front,a,st,u,v,hf,expand_size hf,valid,ha,hst,
            ⟨_,Chain.start hi (seed_version hf),hst⟩,seed,rest⟩
      next => cases h
    · cases h

end Packed674.Columns14.Internal
end ScopePrivateSeed

section ScopePrivateAcceptance

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Machine BEEP.Grid Packed674.Columns14.Trial
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
attribute [local irreducible] Compact.eval Unified.Terminal.liveOk checkedData expand trialOpening14
  capture schedule P17B driveN trialSeed Trial.decode spliceShared cachedProject project flagB Extra.claim Extra.combined project14

noncomputable def frontClaim (r : Compact.Result × Extra) (front : Proof) :=
  r.2.combined (r.1.claim (headerView front))

theorem after_with (active : Bool) (cap : VF (Packed674.Compact.Result × Extra))
    (targetOf : Packed674.Compact.Result → Extra → FE2)
    (check : Packed674.Compact.Result → Extra → Equation → Bool)
    {token : ByteArray} {L : Log} {front : ByteArray}
    {u : Packed674.Wire.Cursor} {initial : Digest × Array Sample}
    (h : (afterWith active cap targetOf check token front u initial).runLog L = some true) :
    ∃ last : NS, ∃ r : Compact.Result × Extra, ∃ eq t,
      (Packed674.Wire.Anchored L u.st → Packed674.Wire.Anchored L last.st) ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (privateStart u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      active = true ∧
      cap front last.acc.reverse = some (r,[]) ∧
      Packed674.Wire.Success L (trialOpening14 token packedSize (targetOf r.1 r.2) initial)
        {u with st := last.st,pending := last.buf} eq t ∧
      check r.1 r.2 eq = true := by
  unfold afterWith at h
  obtain ⟨last,hk,ha,hr⟩ := Front.walk_tracks front schedule simple_schedule (privateStart u) _ h
  dsimp only at hk
  split at hk
  · cases hk
  next ok =>
    simp at ok
    split at hk
    next r e claim =>
      have live := Front.live_guard claim
      rw [live] at claim
      obtain ⟨⟨result,t⟩,success,accept⟩ := Packed674.Wire.bind_inv hk
      cases result with
      | none => cases accept
      | some eq =>
        exact ⟨last,(r,e),eq,t,ha,hr,ok.1,ok.2,live,claim,success,Option.some.inj accept⟩
    next => cases hk

theorem after_raw {stmt : Digest} {token : ByteArray} {L : Log} {front : ByteArray}
    {u : Packed674.Wire.Cursor} {initial : Digest × Array Sample}
    (h : (afterSeed stmt token front u initial).runLog L = some true) :
    ∃ last : NS, ∃ r : Compact.Result × Extra, ∃ eq t,
      (Packed674.Wire.Anchored L u.st → Packed674.Wire.Anchored L last.st) ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (privateStart u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      (Unified.Terminal.liveOk && checkedData.1 && flagB) = true ∧
      capture stmt front last.acc.reverse = some (r,[]) ∧
      Packed674.Wire.Success L (trialOpening14 token packedSize ((r.1.outputs (headerView front)).1 + r.2.target) initial)
        {u with st := last.st,pending := last.buf} eq t ∧
      (r.1.sp.1.point.length == 15 && r.1.sp.2.point.length == 15 &&
       eq.alphas.size == 12 && decide (97 ≤ eq.poly.size) &&
       cachedProject r.1 eq + project r.2 eq == eq.required) = true := by
  unfold afterSeed at h
  exact after_with _ _ _ _ h

theorem after_seed {stmt : Digest} {token : ByteArray} {L : Log} {front : ByteArray}
    {u : Packed674.Wire.Cursor} {initial : Digest × Array Sample}
    (h : (afterSeed stmt token front u initial).runLog L = some true) :
    ∃ last : NS, ∃ r : Compact.Result × Extra, ∃ eq t,
      (Packed674.Wire.Anchored L u.st → Packed674.Wire.Anchored L last.st) ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (privateStart u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      (Unified.Terminal.liveOk && checkedData.1 && flagB) = true ∧
      capture stmt front last.acc.reverse = some (r,[]) ∧
      Packed674.Wire.Success L (trialOpening14 token packedSize (frontClaim r front).v initial)
        {u with st := last.st,pending := last.buf} eq t ∧
      eq.alphas.toList.length = 12 ∧ 97 ≤ eq.poly.size ∧
      project14 (frontClaim r front) eq = eq.required := by
  obtain ⟨last,r,eq,t,ha,hr,off,buf,live,claim,success,ok⟩ := after_raw h
  rw [Extra.target_eq] at success
  exact ⟨last,r,eq,t,ha,hr,off,buf,live,claim,success,
    Extra.check (x := headerView front) (r := r.1) (e := r.2) ok⟩

end Packed674.Columns14.Internal
end ScopePrivateAcceptance

section ScopePrivateAccepted

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Machine BEEP.Grid Packed674.Columns14.Trial
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
attribute [local irreducible] Compact.eval Unified.Terminal.liveOk checkedData expand trialOpening14
  capture schedule P17B driveN trialSeed Trial.decode spliceShared cachedProject project flagB
  frontClaim verify unpack OpeningTrace

theorem accepted_opening {L : Log} {vk c : Digest} {pi : Proof}
    (h : (verify vk c pi).runLog L = some true) :
    PolyLog.tokenAt+32 ≤ pi.size ∧
    ∃ logical front a st u initial last r eq t,
      unpack vk c pi = some logical ∧ expand logical = some front ∧
      matchesHeader vk c front = true ∧
      (q0Q,a) ∈ L ∧ (digestBytes a ++ (front.extract 0 120).extract 0 56,st) ∈ L ∧
      Packed674.Wire.Anchored L st ∧
      Packed674.Wire.Success L (trialSeed .first)
        {pi := logical,st,k := packedSize,path := packedSize+13256} initial u ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (privateStart u) k).runLog L = some true) ∧
      (Unified.Terminal.liveOk && checkedData.1 && flagB) = true ∧
      capture c front last.acc.reverse = some (r,[]) ∧
      OpeningTrace (pi.extract PolyLog.tokenAt (PolyLog.tokenAt+32)) L packedSize
        (frontClaim r front).v initial {u with st := last.st,pending := last.buf} eq t ∧
      eq.alphas.toList.length = 12 ∧ 97 ≤ eq.poly.size ∧
      project14 (frontClaim r front) eq = eq.required := by
  obtain ⟨fits,logical,decode,run⟩ := unpacked h
  obtain ⟨_,front,a,st,u,initial,expand,_,hdr,first,second,anchor,seed,rest⟩ := start_ok run
  obtain ⟨last,r,eq,t,_,drive,_,_,guard,cap,opened,check⟩ := after_seed rest
  exact ⟨fits,logical,front,a,st,u,initial,last,r,eq,t,decode,expand,hdr,first,second,
    anchor,seed,drive,guard,cap,opening_trace opened,check⟩

end Packed674.Columns14.Internal
end ScopePrivateAccepted
