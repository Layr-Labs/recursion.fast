import ProjectedTranscript
import ProjectedLedger
import ProjectedPack
import Subfield32TwinVTwO
import CompactBCodec
import ShortFrontBDef
namespace Lvm6.ProjectedParser
open RecursionFast Lvm Lvm.FS ProjectedTranscript ProjectedLedger
open CompactB (Reader bitByte extractBitsU64 extractBitsNat)
open ProjectedPack (Wire)
set_option maxRecDepth 8192
def magic:Bytes:=[0x53,0x6c,0x76,0x6d,0x36,0,0,3,0x0c,0x03]
def shiftSlot (slot:ℕ × ℕ):ℕ × ℕ :=
  if slot.2=65∨slot.2=0 then slot
  else if slot.2=64 then (slot.1+16,64)
  else (4138*8 + (slot.1 - 8*CompactB.wireDataEndB),slot.2)
def frontSlots:List (ℕ × ℕ):=(CompactB.frontSlots.take 780).map shiftSlot
theorem front_count:frontSlots.length=780:=by
  rw [frontSlots,List.length_map,List.length_take]
  decide +kernel
def frontSlotOK (slot:ℕ × ℕ):Bool :=
  if slot.2=65∨slot.2=0 then true
  else if slot.2=64 then decide (8*8≤slot.1∧slot.1 + 64≤8*(8+516*8))
  else decide (slot.2 < 64∧8*CompactB.wireDataEndB≤slot.1 ∧
    slot.1 + slot.2≤8*CompactB.wireDataEndB + 831)
set_option maxHeartbeats 1200000 in
theorem front_slots_valid:(CompactB.frontSlots.take 780).all frontSlotOK=true:=by
  decide +kernel
theorem frontSlot_bound {s:ℕ × ℕ} (hs:s∈frontSlots) :
    s.2=65∨s.2=0∨80≤s.1∧s.1 + s.2≤4242*8-1∧s.2≤64:=by
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hs
  have he:=List.all_eq_true.mp front_slots_valid t ht
  unfold shiftSlot frontSlotOK at *
  split_ifs at he ⊢ <;> simp only [decide_eq_true_eq] at he <;> omega
def logicalFront (p:ByteArray):Bytes :=
  frontSlots.flatMap fun s => Lvm.FS.qb (CompactB.inflateWord p s)
theorem logicalFront_length (p:ByteArray):(logicalFront p).length=780*8:=by
  have ha (slots:List (ℕ × ℕ)) :
      (slots.flatMap fun s => Lvm.FS.qb (CompactB.inflateWord p s)).length=slots.length*8:=by
    induction slots with
    | nil => simp
    | cons a slots ih =>
      have h8:(Lvm.FS.qb (CompactB.inflateWord p a)).length=8:=by
        rw [← size_eq_length_qb,CompactB.inflateWord_size]
      rw [List.flatMap_cons,List.length_append,h8,ih,List.length_cons]
      omega
  exact (ha frontSlots).trans (by rw [front_count])
def readFront (p:ByteArray):Option (Bytes × Reader) :=
  if 4242≤p.size∧Lvm.FS.qb (p.extract 0 10)=magic∧CompactB.byteNatD p 4241 < 128 then
    some (logicalFront p,⟨p,4242*8⟩)
  else none
theorem readFront_spec {p:ByteArray} {b:Bytes} {r:Reader} (h:readFront p=some (b,r)) :
    4242≤p.size∧Lvm.FS.qb (p.extract 0 10)=magic∧CompactB.byteNatD p 4241 < 128 ∧
    b.length=780*8∧r.input=p∧r.next=4242*8:=by
  unfold readFront at h
  split at h
  · rename_i he
    cases h
    exact ⟨he.1,he.2.1,he.2.2,logicalFront_length _,rfl,rfl⟩
  · contradiction
def byteBlock (r:Reader) (n:ℕ):Bytes :=
  List.ofFn fun i:Fin n => bitByte r.input (r.next+8*i.val)
@[simp] theorem block_len (r:Reader) (n:ℕ):(byteBlock r n).length=n :=
  List.length_ofFn
private def fastBlock (r:Reader) (n:ℕ) : Bytes :=
  let a := r.input
  let start := r.next / 8
  let off := (r.next % 8).toUInt8
  if off = 0 then
    List.ofFn fun i : Fin n => CompactB.byteAt a (start+i.val)
  else
    List.ofFn fun i : Fin n =>
      (CompactB.byteAt a (start+i.val) >>> off) |||
      (CompactB.byteAt a (start+i.val+1) <<< (8-off))

private theorem fastBlock_eq (r:Reader) (n:ℕ) : fastBlock r n = byteBlock r n := by
  have h (i:ℕ) : (r.next+8*i)/8 = r.next/8+i := by omega
  have g (i:ℕ) : (r.next+8*i)%8 = r.next%8 := by omega
  by_cases ho : (r.next % 8).toUInt8 = 0 <;>
    simp only [fastBlock,byteBlock,bitByte,h,g,ho,ite_true,ite_false]

def readBytes (r:Reader) (n:ℕ):Option (Bytes × Reader) :=
  if r.next + 8*n≤8*r.input.size then
    some (fastBlock r n,{r with next:=r.next+8*n})
  else none
theorem readBytes_spec {r r':Reader} {n:ℕ} {b:Bytes} (h:readBytes r n=some (b,r')) :
    b=byteBlock r n∧b.length=n∧r'.input=r.input∧r'.next=r.next+8*n ∧
    r'.next≤8*r.input.size:=by
  simp only [readBytes,fastBlock_eq] at h
  split at h
  · rename_i he; cases h
    exact ⟨rfl,block_len ..,rfl,rfl,he⟩
  · contradiction
def takeBits (r:Reader) (n:ℕ):Option (ℕ × Reader) :=
  if n < 64∧r.next + n≤8*r.input.size then
    some ((extractBitsU64 r.input r.next n).toNat,{r with next:=r.next+n})
  else none
theorem takeBits_spec {r r':Reader} {n v:ℕ} (h:takeBits r n=some (v,r')) :
    n < 64∧v=extractBitsNat r.input r.next n∧v < 2^n ∧
    r'.input=r.input∧r'.next=r.next+n∧r'.next≤8*r.input.size:=by
  unfold takeBits at h
  split at h
  · rename_i he; cases h
    rw [CompactB.extractBitsU64_toNat _ _ _ he.1]
    exact ⟨he.1,rfl,Nat.mod_lt _ (by positivity),rfl,rfl,he.2⟩
  · contradiction
structure Leaf where
  wide:Fin 23→FK
  narrow:Fin (2^32)
def word8 (b:Bytes) (off:ℕ):Vector UInt8 8 :=
  Vector.ofFn fun i => b.getD (off+i.val) 0
def leafOf (b:Bytes):Leaf :=
  ⟨fun i => FK.ofBytes (word8 b (8*i.val)),⟨ofLE (b.drop 184) % 2^32,Nat.mod_lt _ (by decide)⟩⟩
def readLeaf (b:Bytes):Option Leaf:=if b.length=188 then some (leafOf b) else none
noncomputable def Leaf.wire (p:Leaf):Wire :=
  ⟨fun i => FK.toBF64 (p.wide i),p.narrow⟩
def Leaf.limb (p:Leaf) (i:Fin 24):FK :=
  if h:i.val < 23 then p.wide ⟨i.val,h⟩ else Subfield32.Fast.kOfNat p.narrow.val
def Leaf.body (p:Leaf):Bytes :=
  (List.finRange 24).flatMap fun i => (p.limb i).toBytes.toList
theorem Leaf.payload (p:Leaf) (i:Fin 24) :
    FK.toBF64 (p.limb i)=p.wire.payload i:=by
  unfold limb wire Wire.payload
  dsimp only
  split <;> rfl
theorem Leaf.body_length (p:Leaf):p.body.length=192:=by
  have le (l:List (Fin 24)) :
      (l.flatMap fun i => (p.limb i).toBytes.toList).length=l.length*8:=by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.flatMap_cons,List.length_append,Vector.length_toList,ih,List.length_cons]
      omega
  rw [body,le,List.length_finRange]
theorem readLeaf_total {b:Bytes} (h:b.length=188) : ∃ p,readLeaf b=some p :=
  ⟨leafOf b,by rw [readLeaf,ite_eq_left h]⟩
theorem readLeaf_spec {b:Bytes} {p:Leaf} (h:readLeaf b=some p) :
    b.length=188∧(∀ i:Fin 23,(p.wide i).toBytes=word8 b (8*i.val)) ∧
      p.narrow.val=ofLE (b.drop 184):=by
  unfold readLeaf at h
  split at h
  · rename_i he
    have hn:ofLE (b.drop 184) < 2^32:=by
      have:=ofLE_lt (b.drop 184)
      rw [List.length_drop,he] at this
      exact this
    have heq:leafOf b=p:=Option.some.inj h
    rw [← heq]
    exact ⟨he,fun i => FK.toBytes_ofBytes (word8 b (8*i.val)),Nat.mod_eq_of_lt hn⟩
  · contradiction
def nonceWidth (t:Ticket):ℕ:=Nat.log2 (2^64 / cutoff t)
theorem nonceWidth_spec (t:Ticket) :
    nonceWidth t < 32∧cutoff t * 2^nonceWidth t≤2^64 ∧
    2^64 < cutoff t * 2^(nonceWidth t+1):=by cases t <;> decide +kernel
def ones:ℕ→ℕ→ℕ
  | 0,_ => 0
  | n+1,x => if x%2=0 then 0 else 1 + ones n (x/2)
def headerOnes (r:Reader):ℕ:=ones 7 (extractBitsU64 r.input r.next 7).toNat
def unaryLength (h:ℕ):=if h=7 then 7 else h+1
def lowWidth (h w:ℕ):=if h=7 then 32 else w
theorem ones_spec (x:Fin 128) :
    let h:=ones 7 x.val
    h≤7∧x.val % 2^(unaryLength h) + 1=2^h:=by revert x; decide +kernel
theorem header_spec (r:Reader):headerOnes r≤7 ∧
    extractBitsNat r.input r.next 7 % 2^(unaryLength (headerOnes r)) + 1=2^(headerOnes r):=by
  have h7:extractBitsNat r.input r.next 7 < 128 :=
    Nat.mod_lt _ (by decide:0 < 2^7)
  rw [headerOnes,CompactB.extractBitsU64_toNat _ _ _ (by decide)]
  exact ones_spec ⟨_,h7⟩
def advance (r:Reader) (bits:ℕ):Reader:={ r with next:=r.next + bits }
def nonceValue (h w lo:ℕ):=if h=7 then lo else h*2^w+lo
def readNonce (r:Reader) (t:Ticket):Option (ℕ × Reader) :=
  let h:=headerOnes r
  let w:=nonceWidth t
  match takeBits (advance r (unaryLength h)) (lowWidth h w) with
  | none => none
  | some (lo,r') =>
    let v:=nonceValue h w lo
    if v < 2^32∧(h=7→7≤v / 2^w) then some (v,r') else none
theorem nonce_spec {r r':Reader} {t:Ticket} {v:ℕ} (he:readNonce r t=some (v,r')) :
    let h:=headerOnes r
    let w:=nonceWidth t
    v < 2^32∧h=min 7 (v / 2^w) ∧
    r'.input=r.input∧r'.next=r.next + unaryLength h + lowWidth h w ∧
    r.next < r'.next∧r'.next≤r.next + 39∧r'.next≤8*r.input.size:=by
  have hh:=(header_spec r).1
  have hw:=(nonceWidth_spec t).1
  unfold readNonce at he
  dsimp only at he ⊢
  split at he
  · contradiction
  · rename_i a tail ha
    obtain ⟨_,_,hbound,hi,hj,hk⟩:=takeBits_spec ha
    dsimp only [advance] at hi hj hk
    split at he
    · rename_i hv
      cases he
      refine ⟨hv.1,?_,hi,hj,?_,?_,hk⟩
      · by_cases h7:headerOnes r=7
        · rw [min_eq_left (hv.2 h7),h7]
        · rw [nonceValue,ite_eq_right h7]
          have ha':a < 2^nonceWidth t:=by simpa only [lowWidth,ite_eq_right h7] using hbound
          rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt ha',
            Nat.zero_add,min_eq_right hh]
      · unfold unaryLength lowWidth at hj
        split_ifs at hj <;> omega
      · unfold unaryLength lowWidth at hj
        split_ifs at hj <;> omega
    · contradiction
def readTicketData (r:Reader) (n:ℕ) (t:Ticket):Option (Bytes × ℕ × Reader):=do
  let (p,tmp) ← readBytes r n
  let (v,next) ← readNonce tmp t
  return (p,v,next)
theorem ticketData_spec {r r':Reader} {n v:ℕ} {p:Bytes} {t:Ticket}
    (h:readTicketData r n t=some (p,v,r')) :
    p=byteBlock r n∧p.length=n∧v < 2^32∧r'.input=r.input ∧
    r.next + 8*n < r'.next∧r'.next≤r.next+8*n+39∧r'.next≤8*r.input.size:=by
  cases hread:readBytes r n with
  | none => simp [readTicketData,hread] at h
  | some pr =>
    obtain ⟨p₀,tmp⟩:=pr
    cases hv:readNonce tmp t with
    | none => simp [readTicketData,hread,hv] at h
    | some vr =>
      obtain ⟨v₀,last⟩:=vr
      simp [readTicketData,hread,hv] at h
      obtain ⟨rfl,rfl,rfl⟩:=h
      obtain ⟨hp,hn,hi,hj,_⟩:=readBytes_spec hread
      obtain ⟨hv',_,hi',_,ha,hb,hc⟩:=nonce_spec hv
      rw [hi] at hi' hc
      rw [hj] at ha hb
      exact ⟨hp,hn,hv',hi',ha,hb,hc⟩
def order:List Ticket :=
  [.packing,.outerP0,.outerX0,.outerB0,.outerX1,.outerB1,.outerP2,.outerX2,.outerB2,.outerX3,.outerB3,
   .binding,.outerQueries,.outerCarry,
   .middleP0,.middleX0,.middleB0,.middleX1,.middleB1,.middleP2,.middleX2,.middleB2,.middleX3,.middleB3,
   .middleQueries,.middleCarry]
def layout:Ticket→ℕ × ℕ
  | .packing => (label 0 0 6,0)
  | .outerP0 => (label 0 0 1,154)
  | .outerX0 => (label 0 0 2,0)
  | .outerB0 => (label 0 0 3,0)
  | .outerX1 => (label 0 1 2,0)
  | .outerB1 => (label 0 1 3,0)
  | .outerP2 => (label 0 2 1,84)
  | .outerX2 => (label 0 2 2,0)
  | .outerB2 => (label 0 2 3,0)
  | .outerX3 => (label 0 3 2,0)
  | .outerB3 => (label 0 3 3,0)
  | .binding => (label 1 0 7,32)
  | .outerQueries => (label 0 0 4,5)
  | .outerCarry => (label 0 0 5,0)
  | .middleP0 => (label 1 0 1,74)
  | .middleX0 => (label 1 0 2,0)
  | .middleB0 => (label 1 0 3,0)
  | .middleX1 => (label 1 1 2,0)
  | .middleB1 => (label 1 1 3,0)
  | .middleP2 => (label 1 2 1,64)
  | .middleX2 => (label 1 2 2,0)
  | .middleB2 => (label 1 2 3,0)
  | .middleX3 => (label 1 3 2,0)
  | .middleB3 => (label 1 3 3,0)
  | .middleQueries => (label 1 0 4,3)
  | .middleCarry => (label 1 0 5,0)
theorem layout_exact:order.map layout=tickets:=by rfl
def payloadBytes (outerOpen middleOpen:ℕ):Ticket→ℕ
  | .packing => 16
  | .binding | .outerQueries => 32
  | .outerX1 | .outerX3 | .middleX1 | .middleX3 => 128
  | .outerX0 | .outerX2 | .middleX0 | .middleX2 => 160
  | .outerCarry => outerOpen
  | .middleQueries => 1312
  | .middleCarry => middleOpen
  | _ => 0
theorem payloadTotal (a b:ℕ) :
    (order.map (payloadBytes a b)).sum=16 + 4*(160+128) + 32 + 2*16 + 1312 + a + b:=by
  simp only [order,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,payloadBytes]
  omega
structure Bound (α:Type) (n:ℕ) where
  prog:OProg (Option α)
  cap : ∀ H,(prog.queries H).length≤n
namespace Bound
variable {α β:Type} {n m:ℕ}
def ok (a:α):Bound α n:=⟨.ret (some a),fun _ => Nat.zero_le _⟩
def reject:Bound α n:=⟨.ret none,fun _ => Nat.zero_le _⟩
def opt (a:Option α):Bound α n:=⟨.ret a,fun _ => Nat.zero_le _⟩
def guard (p:Bool):Bound Unit 0:=if p then ok () else reject
def ask (q:ByteArray):Bound Digest 1:=⟨.query q fun d => .ret (some d),fun _ => le_rfl⟩
def weaken (p:Bound α n) (le:n≤m):Bound α m :=
  ⟨p.prog,fun H => (p.cap H).trans le⟩
def next (p:Bound α n) (k:α→Bound β m):Bound β (n+m) :=
  ⟨p.prog.bind fun a => match a with | none => .ret none | some v => (k v).prog,by
    intro H
    rw [OProg.queries_bind,List.length_append]
    refine Nat.add_le_add (p.cap H) ?_
    cases p.prog.run H with
    | none => exact Nat.zero_le _
    | some v => exact (k v).cap _⟩
def applyOpt (p:Bound α n) (k:α→Option β):Bound β n :=
  p.next fun v => opt (n:=0) (k v)
def run (H:ByteArray→Digest) (p:Bound α n):=p.prog.run H
@[simp] theorem run_ok (a:α) (H:ByteArray→Digest):run H (ok (n:=n) a)=some a:=rfl
@[simp] theorem run_reject (H:ByteArray→Digest):run H (reject (α:=α) (n:=n))=none:=rfl
@[simp] theorem run_opt (a:Option α) (H:ByteArray→Digest):run H (opt (n:=n) a)=a:=rfl
@[simp] theorem run_ask (q:ByteArray) (H:ByteArray→Digest):run H (ask q)=some (H q):=rfl
@[simp] theorem run_next (p:Bound α n) (k:α→Bound β m) (H:ByteArray→Digest) :
    run H (p.next k)=(run H p).bind (fun a => run H (k a)):=by
  unfold next run
  rw [OProg.run_bind]
  cases p.prog.run H <;> rfl
@[simp] theorem run_applyOpt (p:Bound α n) (k:α→Option β) (H:ByteArray→Digest) :
    run H (p.applyOpt k)=(run H p).bind k:=by
  simp [applyOpt]
def askMany:(ks:List ByteArray)→Bound (List Digest) ks.length
  | [] => ok []
  | q::qs =>
    ⟨.query q fun d => ((askMany qs).applyOpt fun xs => some (d::xs)).prog,by
      intro H
      rw [OProg.queries,List.length_cons,List.length_cons]
      exact Nat.succ_le_succ (((askMany qs).applyOpt (fun xs => some (H q::xs))).cap H)⟩
theorem run_askMany (H:ByteArray→Digest) (ks:List ByteArray) :
    run H (askMany ks)=some (ks.map H):=by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change run H ((askMany ks).applyOpt fun xs => some (H k::xs))=_
    rw [run_applyOpt,ih]
    rfl
end Bound
structure Public where
  lo:ℕ
  hi:ℕ
  root:Digest
structure Event where
  ticket:Ticket
  payload:Bytes
  nonce:ℕ
  prev:Digest
  seed:Digest
  draw:Digest
  extensions:List Digest
def counterBase:Ticket→ℕ
  | .outerQueries | .middleQueries => 2^63
  | _ => 2^62
def keys (t:Ticket) (draw:Digest):List ByteArray :=
  (List.range (layout t).2).map fun i => coinKey draw (counterBase t+i)
@[simp] theorem keys_length (t:Ticket) (d:Digest):(keys t d).length=(layout t).2:=by
  simp [keys]
def expansions (t:Ticket) (draw:Digest):Bound (List Digest) (layout t).2 :=
  (Bound.askMany (keys t draw)).weaken (keys_length ..).le
def low64 (d:Digest):ℕ:=ofLE (d.toList.take 8)
def checkTicket (pub:Public) (t:Ticket) (p:Bytes) (v:ℕ) (d:Digest) :
    Bound Event (2+(layout t).2) :=
  ((Bound.ask (seedKey pub.lo pub.hi (layout t).1 d p)).next fun seed =>
    (Bound.ask (coinKey seed v)).applyOpt fun draw =>
      if low64 draw < cutoff t then some (seed,draw) else none).next fun pair =>
    (expansions t pair.2).applyOpt fun xs =>
      some ⟨t,p,v,d,pair.1,pair.2,xs⟩
theorem checkTicket_spec (H:ByteArray→Digest) (pub:Public) (t:Ticket) (p:Bytes)
    (v:ℕ) (d:Digest) :
    let s:=H (seedKey pub.lo pub.hi (layout t).1 d p)
    let a:=H (coinKey s v)
    (checkTicket pub t p v d).run H =
      if low64 a < cutoff t then some ⟨t,p,v,d,s,a,(keys t a).map H⟩ else none:=by
  have ex (a:Digest):(expansions t a).run H=some ((keys t a).map H) :=
    Bound.run_askMany H _
  simp only [checkTicket,Bound.run_next,Bound.run_ask,Bound.run_applyOpt,Option.bind_some,ex]
  split <;> rfl
def parseTicket (pub:Public) (t:Ticket) (n:ℕ) (r:Reader) (d:Digest) :
    Bound (Event × Reader) (2+(layout t).2) :=
  match readTicketData r n t with
  | none => .reject
  | some (p,v,r') =>
    if (seedKey pub.lo pub.hi (layout t).1 d p).size≤queryCap then
      (checkTicket pub t p v d).applyOpt fun e => some (e,r')
    else .reject
theorem parseTicket_spec {H:ByteArray→Digest} {pub:Public} {t:Ticket} {n:ℕ}
    {r r':Reader} {d:Digest} {e:Event}
    (h:(parseTicket pub t n r d).run H=some (e,r')) :
    e.ticket=t∧e.prev=d∧e.payload=byteBlock r n∧e.payload.length=n ∧
    e.nonce < 2^32∧e.seed=H (seedKey pub.lo pub.hi (layout t).1 d e.payload) ∧
    e.draw=H (coinKey e.seed e.nonce)∧low64 e.draw < cutoff t ∧
    e.extensions=(keys t e.draw).map H∧e.extensions.length=(layout t).2 ∧
    r'.input=r.input∧r.next+8*n < r'.next∧r'.next≤r.next+8*n+39 ∧
    r'.next≤8*r.input.size:=by
  unfold parseTicket at h
  split at h
  · contradiction
  · rename_i p v tail hv
    split at h
    · rw [Bound.run_applyOpt,checkTicket_spec] at h
      split at h
      · rename_i ha
        simp only [Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩:=h
        obtain ⟨hp,hn,hv',hi,hj,hk,hl⟩:=ticketData_spec hv
        exact ⟨rfl,rfl,hp,hn,hv',rfl,rfl,ha,rfl,(List.length_map ..).trans
          (keys_length ..),hi,hj,hk,hl⟩
      · contradiction
    · contradiction
def fixedCost (ts:List Ticket):=(ts.map fun t => 2+(layout t).2).sum
def parseFixed (pub:Public) :
    (ts:List Ticket)→Reader→Digest→Bound (List Event × Reader × Digest) (fixedCost ts)
  | [],r,d => .ok ([],r,d)
  | t::ts,r,d =>
    (parseTicket pub t (payloadBytes 0 0 t) r d).next fun e =>
      (parseFixed pub ts e.2 e.1.draw).applyOpt fun out => some (e.1::out.1,out.2)
def switchPoint (e:Event) (i:Fin 2) (j:Fin 16):Option Digest :=
  e.extensions[16*i.val+j.val]?
theorem switch_spec {H:ByteArray→Digest} {pub:Public} {r r':Reader} {d:Digest} {e:Event}
    (h:(parseTicket pub .binding 32 r d).run H=some (e,r')) (i:Fin 2) (j:Fin 16) :
    switchPoint e i j=some (H (coinKey e.draw (2^62+(16*i.val+j.val)))):=by
  have he:=(parseTicket_spec h).2.2.2.2.2.2.2.2.1
  have hlt:16*i.val+j.val < 32:=by omega
  rw [switchPoint,he,keys,List.getElem?_map,List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; exact hlt),List.getElem_range]
  rfl
def height:Stage→ℕ | .outer => 22 | .middle => 21
def level:Stage→ℕ | .outer => 0 | .middle => 1
def widthTable:Stage→List ℕ
  | .outer => List.replicate 10 252 ++ [251,243,239,236,233,231,229,227,225,223,221,221]
  | .middle => List.replicate 12 252 ++ [246,241,237,235,232,230,228,226,224]
def widthAt (a:Stage) (depth:ℕ):ℕ :=
  if depth=0 then 256 else (widthTable a).getD (depth-1) 0
def rowBytes:Stage→ℕ | .outer => 188 | .middle => 256
def setupCount:Stage→ℕ | .outer => 3 | .middle => 1
def queryTicket:Stage→Ticket | .outer => .outerQueries | .middle => .middleQueries
def carryTicket:Stage→Ticket | .outer => .outerCarry | .middle => .middleCarry
theorem tree_spec (a:Stage) :
    (widthTable a).length=height a∧a.n=2^height a ∧
    (layout (queryTicket a)).2 * 5=a.draws∧(layout (carryTicket a)).2=0 ∧
    (widthTable a).all (fun n => decide (221≤n∧n≤252))=true:=by
  cases a <;> decide +kernel
def indexAt (a:Stage) (d:Digest) (i:ℕ):ℕ :=
  ofLE (d.toList.take 16) / (2^height a)^i % (2^height a)
def positions (a:Stage) (ds:List Digest):List ℕ :=
  ds.flatMap fun d => (List.range 5).map (indexAt a d)
def sortedUnique (xs:List ℕ):List ℕ:=xs.mergeSort.eraseDups
theorem positions_len (a:Stage) (ds:List Digest) :
    (positions a ds).length=ds.length * 5:=by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold positions at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,List.length_cons]
    omega
theorem positions_live {i:ℕ} {a:Stage} {ds:List Digest}
    (hi:i∈sortedUnique (positions a ds)):i < a.n:=by
  simp only [sortedUnique,List.mem_eraseDups,List.mem_mergeSort,positions,List.mem_flatMap,
    List.mem_map] at hi
  obtain ⟨d,_,j,_,rfl⟩:=hi
  rw [(tree_spec a).2.1]
  exact Nat.mod_lt _ (by positivity)
def trim (bits:ℕ) (d:Digest):Digest :=
  Vector.ofFn fun i:Fin 32 =>
    if (i.val+1)*8≤bits then d[i.val]
    else if bits≤ i.val*8 then 0
    else UInt8.ofNat (d[i.val].toNat % 2^(bits-i.val*8))
theorem trim_root (d:Digest):trim 256 d=d:=by
  ext i hi
  simp only [trim,Vector.getElem_ofFn,ite_eq_left (by omega:(i+1)*8≤256)]
private def siblingBytes (r:Reader) (width:ℕ) : Digest :=
  Vector.ofFn fun i:Fin 32 =>
    if (i.val+1)*8≤width then bitByte r.input (r.next+8*i.val)
    else if width ≤ i.val*8 then 0
    else UInt8.ofNat ((bitByte r.input (r.next+8*i.val)).toNat % 2^(width-i.val*8))

private theorem siblingBytes_eq (r:Reader) (width:ℕ) :
    siblingBytes r width = trim width (Vector.ofFn fun i:Fin 32 => bitByte r.input (r.next+8*i.val)) := by
  ext i hi
  simp only [siblingBytes,trim,Vector.getElem_ofFn]

def sibling (r:Reader) (width:ℕ):Option (Digest × Reader) :=
  if width≤256∧r.next+width≤8*r.input.size then
    some (siblingBytes r width,
          advance r width)
  else none
def setupKey (a:Stage) (j b:ℕ):ByteArray :=
  let domain:=match a with
    | .outer => 0x3153525100000000 + b
    | .middle => 0x7273700000000000 + 4096*65536 + 20*256 + 8
  toQ (enc64 domain ++ enc64 j ++ [0x43])
theorem role_setup (a:Stage) (j b:ℕ):select (setupKey a j b) = .setup:=select_setup ..
def setupKeys (a:Stage) (j:ℕ) :=
  (List.range (setupCount a)).map (setupKey a j)
def mask192 (ds:List Digest):Bytes :=
  List.ofFn fun i:Fin 24 => ds.foldl (fun b d => b ^^^ d[i.val]'(by omega)) (0:UInt8)
def leafKey (a:Stage) (j:ℕ) (ds:List Digest) (body:Bytes):ByteArray :=
  toQ (enc64 (0x6c65616600000000 + level a * 2^29 + height a * 2^23 + j) ++
    mask192 ds ++ body ++ [0x44])
def parentKey (a:Stage) (depth j:ℕ) (l r:Digest):ByteArray :=
  let head := toQ (enc64 (0x6e6f646500000000 + level a * 2^29 + depth * 2^23 + j))
  ((head ++ ⟨l.toArray⟩) ++ ⟨r.toArray⟩).push 0x45
theorem parentKey_eq (a:Stage) (depth j:ℕ) (l r:Digest) :
    parentKey a depth j l r =
      toQ (enc64 (0x6e6f646500000000 + level a * 2^29 + depth * 2^23 + j) ++
        l.toList ++ r.toList ++ [0x45]) := by
  apply ByteArray.ext
  simp [parentKey,toQ,ByteArray.push]
  rfl
theorem parent_role (a:Stage) (depth j:ℕ) (l r:Digest) :
    select (parentKey a depth j l r) = .node:=by
  rw [parentKey_eq]
  apply select_node
  simp
theorem parent_root (a:Stage) (l r:Digest):projRoot (parentKey a 0 0 l r):=by
  have he:parentKey a 0 0 l r=rootKey (level a) l r:=by simp [parentKey_eq,rootKey]
  exact he.symm ▸ root_key (by cases a <;> decide) l r
def decodeBody (a:Stage) (p:Bytes):Option Bytes :=
  match a with
  | .outer => (readLeaf p).map Leaf.body
  | .middle => if p.length=256 then some p else none
theorem leaf_role {a:Stage} {p body:Bytes} (h:decodeBody a p=some body)
    (j:ℕ) (ds:List Digest):select (leafKey a j ds body) = .leaf:=by
  apply select_leaf
  cases a with
  | outer =>
    simp only [decodeBody,Option.map_eq_some_iff] at h
    obtain ⟨x,_,rfl⟩:=h
    exact .inl (by simp [mask192,Leaf.body_length])
  | middle =>
    simp only [decodeBody] at h
    split at h
    · rename_i hp
      cases h
      exact .inr (by simp [mask192,hp])
    · contradiction
structure OpenRow where
  index:ℕ
  body:Bytes
  setup:List Digest
  digest:Digest
-- The first 23 limbs are already in wire order. Only the final
-- four bytes need the subfield conversion.
private theorem wideBytes (b:Bytes) (n:Nat) (hn:8*n≤b.length) :
    ((List.finRange n).flatMap fun i => (word8 b (8*i.val)).toList) = b.take (8*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last,List.flatMap_append,List.flatMap_map,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Nat.mul_succ,List.take_add]
    simp only [Function.comp_def,Fin.val_castSucc,Fin.val_last]
    rw [ih (by omega)]
    congr 1
    apply List.ext_getElem
    · simp only [Vector.length_toList,List.length_take,List.length_drop]
      omega
    · intro i hi hj
      have h:i<8:=by simpa using hi
      simp only [Vector.getElem_toList,word8,Vector.getElem_ofFn,List.getD_eq_getElem?_getD,
        List.getElem_take,List.getElem_drop,List.getElem?_eq_getElem (by omega : 8*n+i<b.length),
        Option.getD_some]

private theorem leafOf_body (b:Bytes) (h:b.length=188) :
    (leafOf b).body = b.take 184 ++ (Subfield32.Fast.kOfNat (leafOf b).narrow.val).toBytes.toList := by
  rw [Leaf.body,List.finRange_succ_last,List.flatMap_append,List.flatMap_map,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  have hw:=wideBytes b 23 (by omega)
  simp only [Function.comp_def,Leaf.limb,Fin.val_castSucc,Fin.val_last,lt_self_iff_false,
    dite_false,dite_eq_left (Fin.isLt _),leafOf,FK.toBytes_ofBytes]
  exact congrArg (· ++ _) hw

def wireBody (a:Stage) (p:Bytes) : Option Bytes :=
  match a with
  | .outer => if p.length=188 then
      some (p.take 184 ++ (Subfield32.Fast.kOfNat (leafOf p).narrow.val).toBytes.toList)
    else none
  | .middle => if p.length=256 then some p else none

theorem wireBody_eq (a:Stage) (p:Bytes) : wireBody a p=decodeBody a p := by
  cases a with
  | middle => rfl
  | outer =>
    simp only [wireBody,decodeBody,readLeaf]
    split
    · rename_i h
      rw [Option.map_some,leafOf_body p h]
    · rfl

def readRow (a:Stage) (j:ℕ) (r:Reader):Bound (OpenRow × Reader) (setupCount a + 1) :=
  match readBytes r (rowBytes a) with
  | none => .reject
  | some (p,r') =>
    match wireBody a p with
    | none => .reject
    | some body =>
      let ks:=setupKeys a j
      let setup:=(Bound.askMany ks).weaken (m:=setupCount a) (by simp [ks,setupKeys])
      setup.next fun ds => (Bound.ask (leafKey a j ds body)).applyOpt fun d =>
        some (⟨j,body,ds,trim (widthAt a (height a)) d⟩,r')
def readRows (a:Stage):(pos:List ℕ)→Reader →
    Bound (List OpenRow × Reader) (pos.length*(setupCount a + 1))
  | [],r => .ok ([],r)
  | j::js,r =>
    ((readRow a j r).next fun row =>
      (readRows a js row.2).applyOpt fun rest => some (row.1::rest.1,rest.2)).weaken
        (by rw [List.length_cons,Nat.succ_mul,Nat.add_comm])
abbrev Node:=ℕ × Digest
def branch (width j:ℕ) (nodes:List Node) (r:Reader) :
    Option (Digest × Digest × Reader) :=
  match nodes.lookup (2*j),nodes.lookup (2*j+1) with
  | some l,some right => some (l,right,r)
  | some l,none => (sibling r width).map fun s => (l,s.1,s.2)
  | none,some right => (sibling r width).map fun s => (s.1,right,s.2)
  | none,none => none
def readParents (a:Stage) (d:ℕ) (ns:List Node) :
    (ps:List ℕ)→Reader→Bound (List Node × Reader) ps.length
  | [],r => .ok ([],r)
  | j::js,r =>
    match branch (widthAt a (d+1)) j ns r with
    | none => .reject
    | some (x,y,r') =>
      ((Bound.ask (parentKey a d j x y)).next fun ans =>
        (readParents a d ns js r').applyOpt fun rem =>
          some ((j,trim (widthAt a d) ans)::rem.1,rem.2)).weaken
          (by rw [List.length_cons,Nat.add_comm])
def climb (a:Stage):(d:ℕ)→List Node→Reader→Digest→Bound Reader (d*a.draws)
  | 0,ns,r,root =>
    if ns=[(0,root)] then .ok r else .reject
  | d+1,ns,r,root =>
    let ps:=(ns.map (fun v => v.1/2)).eraseDups
    if h:ps.length≤a.draws then
      ((readParents a d ns ps r).next fun out => climb a d out.1 out.2 root).weaken
        (by rw [Nat.succ_mul,Nat.add_comm]; exact Nat.add_le_add_left h _)
    else .reject
def authCost (a:Stage):=a.draws*(setupCount a+1) + height a * a.draws
def opening (a:Stage) (exts:List Digest) (root:Digest) (r:Reader) :
    Bound (List OpenRow × ℕ) (authCost a) :=
  let pos:=sortedUnique (positions a exts)
  if h:pos.length≤a.draws then
    ((readRows a pos r).next fun out =>
      let ns:=out.1.map fun row => (row.index,row.digest)
      (climb a (height a) ns out.2 root).applyOpt fun last => do
        let n:=(last.next-r.next+7)/8
        let (slack,_) ← takeBits last (r.next+8*n-last.next)
        if slack=0∧r.next≤last.next then some (out.1,n) else none).weaken
      (Nat.add_le_add (Nat.mul_le_mul_right _ h) le_rfl)
  else .reject
theorem authCost_spec:authCost .outer=650∧authCost .middle=345:=by decide +kernel
structure Samples where
  root:Digest
  values:Bytes
  replies:List Digest
  binding:Digest
def rustChain:(ps:List Bytes)→Digest→Bound (List Digest × Digest) ps.length
  | [],d => .ok ([],d)
  | p::ps,d =>
    ((Bound.ask (rustKey d p)).next fun reply =>
      (rustChain ps reply).applyOpt fun rest => some (reply::rest.1,rest.2)).weaken
      (by rw [List.length_cons,Nat.add_comm])
def runChain (H:ByteArray→Digest):List Bytes→Digest→List Digest × Digest
  | [],d => ([],d)
  | p::ps,d =>
    let a:=H (rustKey d p)
    let rest:=runChain H ps a
    (a::rest.1,rest.2)
theorem run_rustChain (H:ByteArray→Digest) (ps:List Bytes) (d:Digest) :
    (rustChain ps d).run H=some (runChain H ps d):=by
  induction ps generalizing d with
  | nil => rfl
  | cons p ps ih =>
    rw [rustChain]
    change Bound.run H ((Bound.ask _).next _)=_
    rw [Bound.run_next,Bound.run_ask,Option.bind_some,Bound.run_applyOpt,ih]
    rfl
theorem chain_length (H:ByteArray→Digest) (ps:List Bytes) (d:Digest) :
    (runChain H ps d).1.length=ps.length:=by
  induction ps generalizing d with
  | nil => rfl
  | cons p ps ih =>
    simp only [runChain,List.length_cons,ih]
def limb64 (d:Digest) (i:ℕ):=ofLE ((d.toList.drop (8*i)).take 8)
def xiOK (ds:List Digest):Bool :=
  ds.length == 162 && (List.range 80).all fun i =>
    match ds[1+2*i]? with
    | none => false
    | some d => limb64 d 1 != 0
def readSamples (r:Reader) (d:Digest):Bound Samples 162 :=
  match readBytes r 1312 with
  | none => .reject
  | some (head,_) =>
    let root:=dg head
    let ys:=head.drop 32
    ((rustChain (terminalPayloads root ys) d).applyOpt fun result =>
      if xiOK result.1 then some ⟨root,ys,result.1,result.2⟩ else none).weaken
      (terminal_length ..).le
theorem samples_spec {r:Reader} {d:Digest} {H:ByteArray→Digest} {s:Samples}
    (h:(readSamples r d).run H=some s) :
    s.root=dg (byteBlock r 1312)∧s.values=(byteBlock r 1312).drop 32 ∧
    s.values.length=1280∧(s.replies,s.binding)=runChain H (terminalPayloads s.root s.values) d ∧
    xiOK s.replies=true:=by
  unfold readSamples at h
  split at h
  · contradiction
  · rename_i xs tail hr
    obtain ⟨rfl,hlen,_⟩:=readBytes_spec hr
    change (Bound.applyOpt (rustChain _ _) _).run _=_ at h
    rw [Bound.run_applyOpt,run_rustChain,Option.bind_some] at h
    generalize hx:runChain H _ d=result at h
    split at h
    · rename_i hok
      rw [← Option.some.inj h]
      refine ⟨rfl,rfl,?_,?_,hok⟩
      · change ((byteBlock r 1312).drop 32).length=1280
        rw [List.length_drop,hlen]
      · exact hx.symm
    · contradiction
structure Opened where
  challenge:Event
  rows:List OpenRow
  carry:Event
  next:Reader
def openCost (a:Stage):=(2+(layout (queryTicket a)).2) +
  (authCost a + (2+(layout (carryTicket a)).2))
def parseOpen (pub:Public) (a:Stage) (root d:Digest) (r:Reader) :
    Bound Opened (openCost a) :=
  (parseTicket pub (queryTicket a) (payloadBytes 0 0 (queryTicket a)) r d).next fun ask =>
    (opening a ask.1.extensions root ask.2).next fun rows =>
      (parseTicket pub (carryTicket a) rows.2 ask.2 ask.1.draw).applyOpt fun carry =>
        some ⟨ask.1,rows.1,carry.1,carry.2⟩
def outerTickets:List Ticket :=
  [.packing,.outerP0,.outerX0,.outerB0,.outerX1,.outerB1,.outerP2,.outerX2,.outerB2,.outerX3,.outerB3]
def middleTickets:List Ticket :=
  [.middleP0,.middleX0,.middleB0,.middleX1,.middleB1,.middleP2,.middleX2,.middleB2,.middleX3,.middleB3]
theorem wire_order :
    outerTickets ++ [.binding,.outerQueries,.outerCarry] ++ middleTickets ++
      [.middleQueries,.middleCarry]=order:=rfl
structure Parsed where
  outer:List Event
  switch:Event
  first:Opened
  middle:List Event
  samples:Samples
  second:Opened
  suffix:Reader
def Parsed.events (p:Parsed):List Event :=
  p.outer ++ [p.switch,p.first.challenge,p.first.carry] ++ p.middle ++
    [p.second.challenge,p.second.carry]
def readAnchor (r:Reader) (_d:Digest):Option Reader:=do
  let (slack,r') ← takeBits r ((8-r.next%8)%8)
  let (_,last) ← readBytes r' 32
  if slack=0 then some last else none
theorem anchor_spec {r s:Reader} {d:Digest} (h:readAnchor r d=some s) :
    s.input=r.input∧s.next=r.next + ((8-r.next%8)%8) + 256 ∧
    s.next % 8=0∧s.next≤8*r.input.size:=by
  cases hd:takeBits r ((8-r.next%8)%8) with
  | none => simp [readAnchor,hd] at h
  | some a =>
    obtain ⟨v,r'⟩:=a
    cases hb:readBytes r' 32 with
    | none => simp [readAnchor,hd,hb] at h
    | some b =>
      obtain ⟨copy,last⟩:=b
      simp [readAnchor,hd,hb] at h
      obtain ⟨_,rfl⟩:=h
      obtain ⟨_,_,_,hr,hi,_⟩:=takeBits_spec hd
      obtain ⟨_,_,hr',hi',le⟩:=readBytes_spec hb
      rw [hr] at hr' le
      rw [hi] at hi'
      exact ⟨hr',hi',by omega,le⟩
def coreCost:=1 + (fixedCost outerTickets + ((2+(layout .binding).2) +
  (openCost .outer + (fixedCost middleTickets + (162 + openCost .middle)))))
def parseCore (pub:Public) (prev:Digest) (front:Bytes) (r:Reader):Bound Parsed coreCost :=
  if front.length≠780*8 then .reject else
  (Bound.ask (frontKey prev front)).next fun init =>
  (parseFixed pub outerTickets r init).next fun first =>
  (parseTicket pub .binding 32 first.2.1 first.2.2).next fun bind =>
  (parseOpen pub .outer pub.root bind.1.draw bind.2).next fun opened =>
  (parseFixed pub middleTickets opened.next opened.carry.draw).next fun mid =>
  (readSamples mid.2.1 mid.2.2).next fun samples =>
  (parseOpen pub .middle (dg bind.1.payload) samples.binding mid.2.1).applyOpt fun second =>
    (readAnchor second.next second.carry.draw).map fun tail =>
      ⟨first.1,bind.1,opened,mid.1,samples,second,tail⟩
theorem coreCost_eq:coreCost=1626:=by decide +kernel
def finalDomain:Bytes:=[0x70,0x71,0x2d,0x6c,0x61,0x73,0x74,0x31]
def move (r:Reader) (off n kept:ℕ):Bytes :=
  byteBlock (advance r (8*off)) (n+kept) ++ List.replicate (8-kept) 0
def tailPayloads (r:Reader):List Bytes :=
  (finalDomain ++ move r 0 32 1) ::
    ((List.range 11).map (fun i => move r (33*(i+1)) 32 1) ++
    [move r 396 256 2,move r 654 240 2] ++ List.replicate 95 [] ++
    [byteBlock (advance r (896*8)) 1024,move r 1920 0 4,[]])
theorem tail_lengths (r:Reader) :
    (tailPayloads r).map (fun p => 32+p.length)=continuationLengths:=by
  simp only [tailPayloads,move,List.map_cons,List.map_append,List.map_map,
    Function.comp_def,List.map_replicate,List.map_nil,List.length_append,block_len,
    List.length_replicate,List.length_nil]
  rfl
theorem tail_count (r:Reader):(tailPayloads r).length=112:=by
  have h:=congrArg List.length (tail_lengths r)
  rw [List.length_map,continuation_spec.1] at h
  exact h
def atGate (ds:List Digest) (i bits:ℕ):Bool :=
  match ds[i]? with
  | none => false
  | some d => decide (limb64 d 2 < 2^(64-bits))
def tailPass (ds:List Digest):Bool :=
  ds.length == 112 && (List.range 12).all (fun i => atGate ds i 2) &&
  atGate ds 12 5 && (ds[12]?.any fun d => limb64 d 1 != 0) &&
  atGate ds 13 4 && atGate ds 110 15
def tailChain (r:Reader) (d:Digest):Bound (List Digest) 112 :=
  if r.next + 1924*8≤8*r.input.size ∧
    extractBitsU64 r.input (r.next+1916*8) 32=0 then
    ((rustChain (tailPayloads r) d).applyOpt fun out =>
      if tailPass out.1 then some out.1 else none).weaken (tail_count r).le
  else .reject
def terminalPos (ds:List Digest):List ℕ :=
  (positions .outer (ds.drop 110)).take 9
def tailOpen (r:Reader) (ds:List Digest) (cap:Digest) :
    Bound (List CompactB.Prefix) 207 :=
  let ps:=terminalPos ds
  if he:ps.length=9 then
    let auth:Bound (List CompactB.Prefix × Reader) 207 :=
      ⟨CompactB.openCompressed 2 22 22 256 0 0 (fun _ b => b) ps (advance r (1924*8)),
       fun H => (CompactB.openCompressed_queries_le H _ _ _ _ _ _ _ _ _).trans
         (by rw [he])⟩
    auth.applyOpt fun out =>
      if out.1.length=9∧out.1.all (fun row => row.current == cap) ∧
        (out.2.next+7)/8=out.2.input.size∧out.2.slackZero then some out.1 else none
  else .reject
structure Opening where
  core:Parsed
  terminalDraws:List Digest
  terminalRows:List CompactB.Prefix
def parse (pub:Public) (prev:Digest) (packet:ByteArray):Bound Opening 1945 :=
  match readFront packet with
  | none => .reject
  | some (front,r) =>
    ((parseCore pub prev front r).next fun p =>
      (tailChain p.suffix p.second.carry.draw).next fun ds =>
        (tailOpen p.suffix ds p.samples.root).applyOpt fun rows =>
          some ⟨p,ds,rows⟩).weaken (by rw [coreCost_eq])
theorem query_cap (pub:Public) (prev:Digest) (packet:ByteArray) (H:ByteArray→Digest) :
    ((parse pub prev packet).prog.queries H).length≤1945:=(parse pub prev packet).cap H
end Lvm6.ProjectedParser
