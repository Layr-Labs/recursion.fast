import Lvm6VSpec
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast
inductive NV
  | rd (o w:Nat)
  | draw (a:Digest)
  | cap (ht w:Nat)
  | rows (i:Nat) (ps:List Nat) (wd oc lb:Nat) (os:List Nat)
structure NS where
  off:Nat
  buf:ByteArray
  st:Digest
  caps:List (Nat × Nat × Nat)
  ps:List Nat
  acc:List NV
  nr:Nat
abbrev NStep:Type:=NS→(NS→OProg Bool)→OProg Bool
def climbN (π:ByteArray):Nat→Digest→Nat→Nat→(Digest→Nat→OProg Bool)→OProg Bool
  | 0,d,_,off,k => k d off
  | n + 1,d,q,off,k =>
    if π.size < off + 32 then .ret false else
    let cur:=Lvm.digestBytes (Multiproof.TruncatedMerkle.trimDigest d)
    .query (if q % 2=0 then cur ++ π.extract off (off + 32)
      else π.extract off (off + 32) ++ cur)
      fun d' => climbN π n d' (q / 2) (off + 32) k
def capHit (π:ByteArray) (co ht lv p:Nat) (top:Digest):Bool :=
  let idx:=p % 2 ^ ht / 2 ^ (ht - lv)
  decide (idx < 2 ^ lv) && decide (Lvm.digestAt π (co + 32 * idx)=top)
def openN (π:ByteArray) (co ht lv lb:Nat):List Nat→Nat→(Nat→List Nat→OProg Bool)→OProg Bool
  | [],off,k => k off []
  | p :: ps,off,k =>
    if π.size - off < lb then .ret false else
    .query (π.extract off (off + lb)) fun d₀ =>
      climbN π (ht - lv) d₀ (p % 2 ^ ht) (off + lb) fun top off' =>
        if capHit π co ht lv p top then openN π co ht lv lb ps off' fun off'' os => k off'' (off :: os)
        else .ret false
def PN (π:ByteArray) (L:List Lev):Prims NStep where
  skip:=fun ns k => k ns
  seq:=fun f g ns k => f ns fun ns' => g ns' k
  rd:=fun w ns k =>
    if π.size - ns.off < w then .ret false else
    k { ns with off:=ns.off + w,buf:=ns.buf ++ π.extract ns.off (ns.off + w),acc := .rd ns.off w :: ns.acc,
                nr:=ns.nr + 1 }
  draw:=fun chk upd ns k =>
    if 32 + ns.buf.size≤queryCap then
      .query (Lvm.digestBytes ns.st ++ ns.buf) fun a =>
        let N:=Lvm.answerBits a
        if chk N then k { ns with st:=a,buf:=ByteArray.empty,ps:=upd ns.ps N,acc := .draw a :: ns.acc }
        else .ret false
    else .ret false
  cap:=fun ht w ns k =>
    if π.size < ns.off + 32 * 2 ^ capOfL L ht w then .ret false else
    k { ns with off:=ns.off + 32 * 2 ^ capOfL L ht w,
                buf:=ns.buf ++ π.extract ns.off (ns.off + 32 * 2 ^ capOfL L ht w),
                caps:=ns.caps ++ [(ns.off,ht,w)],acc := .cap ht w :: ns.acc }
  reset:=fun ns k => k { ns with ps:=[] }
  opn:=fun i ns k =>
    match ns.caps[i]? with
    | none => .ret false
    | some (co,ht,w) =>
      openN π co ht (capOfL L ht w) (8 * min (occL L ht w) w) ns.ps ns.off fun off' os =>
        k { ns with off:=off',acc := .rows i ns.ps w (occL L ht w) (8 * min (occL L ht w) w) os :: ns.acc }
def driveN (π:ByteArray) (L:List Lev) (s:List Item):NStep:=(PN π L).walk L s
def q0Q:ByteArray:=⟨q06.toArray⟩
def VS6 (sh:VShape) (F:ByteArray→List NV→Bool) (vk c:Digest) (π:Proof):OProg Bool :=
  if hdrLen sh≤π.size then
    if hdrOkWith leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
        decide (32 + hdrLen sh≤queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ π.extract 0 (hdrLen sh))
          fun st => driveN π sh.levs sh.sched ⟨hdrLen sh,ByteArray.empty,st,[],[],[],0⟩ fun ns =>
            .ret (F π ns.acc && decide (π.size≤ns.off))
    else .ret false
  else .ret false
end Lvm6.V
