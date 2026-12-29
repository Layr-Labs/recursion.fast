import QuadQuery
import RecursionFast.Contract
import LvmVerifier
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
section SourceQuadDraw
namespace Quad.Draw
open RecursionFast Quad.Pending Quad.Query
open scoped NNReal
inductive Stage where
  | first | middle | last
  deriving DecidableEq
def Stage.rows:Stage→Nat
  | .first | .middle => 2^21
  | .last => 2^20
def Stage.blocks:Stage→List Nat
  | .first => Sampling.outer
  | .middle => Sampling.middle
  | .last => Sampling.last
def Stage.cutoff:Stage→Nat
  | .first => 3701343870624
  | .middle => 14703299034024
  | .last => 13665518140482
def Stage.cap:Stage→Nat
  | .first => 138312
  | .middle => 14332
  | .last => 1177
def Stage.choice (j:Stage) (p:Nat→Bool)
    (h:Sampling.count j.rows p≤j.cap):Choice :=
  match j with
  | .first => .stage0 p h
  | .middle => .stage1 p h
  | .last => .stage2 p h
theorem blockCount (j:Stage):j.blocks.length≤6:=by
  cases j <;> decide
def digits (n:Nat):Nat→Nat→List Nat
  | 0,_ => []
  | t+1,v => v % n :: digits n t (v / n)
theorem all_digits (n t x:Nat) (p:Nat→Bool) :
    (digits n t x).all p=Sampling.hit n p t x:=by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [digits,List.all_cons,ih,Sampling.hit]
theorem digits_length (n t x:Nat):(digits n t x).length=t:=by
  induction t generalizing x <;> simp_all [digits]
def draws (a:Digest) (n:Nat):Nat→List Nat→OProg (List Nat)
  | _,[] => .ret []
  | i,t::ts => .query (expand a i) fun d =>
    (draws a n (i+1) ts).bind fun ys => .ret (digits n t (word d).val ++ ys)
def openingRows (xs:List Nat):=(xs.mergeSort (fun u v => u≤v)).eraseDups
theorem opening_mem {x:Nat} {xs:List Nat}:x∈openingRows xs↔x∈xs:=by
  rw [openingRows,List.mem_eraseDups,List.mem_mergeSort]
def sample (j:Stage) (q:ByteArray):OProg (Option (List Nat)) :=
  .query q fun a =>
    if (word a).val % 2^64 < j.cutoff then
      (draws a j.rows 0 j.blocks).bind fun xs => .ret (some (openingRows xs))
    else .ret none
theorem run_bind {α β:Type} (L:Log) (x:OProg α) (k:α→OProg β) :
    (x.bind k).runLog L=(x.runLog L).bind (fun v => (k v).runLog L):=by
  induction x with
  | ret v => rfl
  | query q f ih => simp [OProg.bind,OProg.runLog,Option.bind_assoc,ih]
theorem run_query {α:Type} {L:Log} {q:ByteArray} {k:Digest→OProg α} {v:α}
    (h:(OProg.query q k).runLog L=some v) :
    ∃ a,lookup L q=some (q,a)∧(k a).runLog L=some v:=by
  change (lookup L q).bind _=some v at h
  cases he:lookup L q with
  | none => simp [he] at h
  | some e =>
    obtain ⟨k',a⟩:=e
    unfold lookup at he
    have hk:=List.find?_some he
    have heq:k'=q:=of_decide_eq_true hk
    subst k'
    exact ⟨a,rfl,by simpa only [lookup,he,Option.bind_some] using h⟩
theorem read_draws (L:Log) (a:Digest) (n i:Nat) (ts:List Nat)
    (xs:List Nat) (h:(draws a n i ts).runLog L=some xs) :
    xs.length=ts.sum ∧
    ∀ p:Nat→Bool,xs.all p=true→covered L a n p i ts:=by
  induction ts generalizing i xs with
  | nil =>
    rw [draws,OProg.runLog,Option.some.injEq] at h
    subst xs
    exact ⟨rfl,fun _ _ => trivial⟩
  | cons t ts ih =>
    rw [draws] at h
    obtain ⟨d,hd,hr⟩:=run_query h
    rw [run_bind] at hr
    cases he:(draws a n (i+1) ts).runLog L with
    | none => simp [he] at hr
    | some ys =>
      simp only [he,Option.bind_some,OProg.runLog,Option.some.injEq] at hr
      subst xs
      obtain ⟨hy,hp⟩:=ih (i+1) ys he
      refine ⟨by rw [List.length_append,digits_length,hy,List.sum_cons],?_⟩
      intro p hall
      rw [List.all_append,all_digits,Bool.and_eq_true] at hall
      exact ⟨⟨d,hd,hall.1⟩,hp p hall.2⟩
theorem issue_mem (f:Issue) (pre init post:Log) (q:ByteArray) (a:Digest) :
    f (init ++ pre) q a∈tickets f init (pre ++ (q,a)::post):=by
  induction pre generalizing init with
  | nil => simp [tickets]
  | cons e es ih =>
    obtain ⟨k,b⟩:=e
    rw [List.cons_append,tickets,List.mem_cons]
    right
    simpa only [List.append_assoc,List.singleton_append] using ih (init ++ [(k,b)])
def firstAt (L P:Log) (q:ByteArray) (a:Digest):Prop :=
  (∃ tail,L=P ++ (q,a) :: tail)∧q∉P.map Prod.fst
theorem escape (j:Stage) (s:Select) (L:Log) (q:ByteArray)
    (hq:parse q=none) (xs:List Nat)
    (hl : ∀ t∈tickets (schedule addresses s) [] L,¬ realized L t)
    (h:(sample j q).runLog L=some (some xs)) :
    ∃ P a,firstAt L P q a ∧
      ∀ (p:Nat→Bool) (hp:Sampling.count j.rows p≤j.cap),
        s P q=j.choice p hp → ∃ x∈xs,p x=false:=by
  rw [sample] at h
  obtain ⟨a,ha,hg⟩:=run_query h
  unfold lookup at ha
  obtain ⟨_,P,R,hL,hP⟩:=List.find?_eq_some_iff_append.mp ha
  have hm:schedule addresses s P q a∈tickets (schedule addresses s) [] L:=by
    rw [hL]
    simpa using issue_mem (schedule addresses s) P [] R q a
  refine ⟨P,a,⟨⟨R,hL⟩,?_⟩,?_⟩
  · intro hx
    obtain ⟨e,he,heq⟩:=List.mem_map.mp hx
    simpa [heq] using hP e he
  intro p hp he
  split at hg
  · rename_i ht
    rw [run_bind] at hg
    cases hy:(draws a j.rows 0 j.blocks).runLog L with
    | none => simp [hy] at hg
    | some ys =>
      simp only [hy,Option.bind_some,OProg.runLog,Option.some.injEq] at hg
      subst xs
      by_contra hbad
      have hall:ys.all p=true:=by
        apply List.all_eq_true.mpr
        intro i hi
        exact Bool.eq_true_of_not_eq_false (fun h₀ => hbad ⟨i,opening_mem.mpr hi,h₀⟩)
      have hc:=(read_draws L a j.rows 0 j.blocks ys hy).2 p hall
      have htick:=hl _ hm
      have hid:schedule addresses s P q a=launch addresses P a j.rows j.cutoff p
          j.blocks (blockCount j):=by
        have hq':addresses.read q=none:=hq
        simp only [schedule,hq',↓reduceIte,he]
        cases j <;> rfl
      rw [hid] at htick
      apply htick
      by_cases hu:a∈seen addresses P
      · simp [launch,hu,realized]
      · simp only [launch,hu,↓reduceIte]
        exact ⟨decide_eq_true ht,covered_checks L a j.rows p 0 j.blocks hc⟩
  · simp [OProg.runLog] at hg
end Quad.Draw
end SourceQuadDraw
section SourceQuadFront
namespace Quad.Front
open RecursionFast
def layout:List (Nat × Nat) :=
  [ (190,0),(4,6),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),
    (0,2),(0,2),(0,2),(0,2),(0,5),(6,6),(4,6),(4,6),(4,6),(4,6),
    (4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),
    (4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),
    (8,8),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(4,6),(4,6),(4,6),
    (4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),
    (4,6),(4,6),(4,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,7),(0,2),
    (6,6),(6,6),(6,6),(6,6),(10,8),(0,2),(4,6),(4,6),(4,6),(4,6),
    (4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),
    (4,6),(4,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),(6,6),
    (6,6),(10,8),(0,2),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),(4,6),
    (4,6),(2,6),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),
    (0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(2,5),
    (2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(0,19) ]
def dataWords (l:List (Nat × Nat)):Nat:=(l.map Prod.fst).sum
def widths (l:List (Nat × Nat)):Nat:=(l.map Prod.snd).sum
set_option maxRecDepth 4096 in
theorem layout_sizes:dataWords layout=614∧widths layout=676 ∧
    layout.length=137∧3 + dataWords layout + layout.length=754 ∧
    (layout.all (fun e => e.2≤19))=true:=by decide +kernel
def physical:Nat:=10 + 614 * 8 + (676+7)/8
def logical:Nat:=754 * 8
theorem offsets:physical=5007∧logical=6032:=by decide
def le (bs:List UInt8):Nat :=
  bs.foldr (fun b n => b.toNat + 256*n) 0
def data (w:Proof) (i k:Nat):=w.extract i (i+k)
def rawHeader:ByteArray :=
  ⟨(enc64 216173015878495315 ++ enc64 1 ++ enc64 131072).toArray⟩
def header:ByteArray:=⟨(enc64 216173015878495315 ++ [242,2]).toArray⟩
def unpack (w:Proof):List (Nat × Nat)→Nat→Nat→ByteArray→ByteArray
  | [],_,_,out => out
  | (t,b)::l,i,v,out =>
    let part:=data w i (8*t)
    let nonce:ByteArray:=⟨(enc64 (v % 2^b)).toArray⟩
    unpack w l (i+8*t) (v / 2^b) (out ++ part ++ nonce)
theorem unpack_size (w:Proof) (l:List (Nat × Nat)) (i v:Nat) (out:ByteArray)
    (h:i + 8 * dataWords l≤w.size) :
    (unpack w l i v out).size=out.size + 8 * (dataWords l + l.length):=by
  induction l generalizing i v out with
  | nil => simp [dataWords,unpack]
  | cons a l ih =>
    obtain ⟨t,b⟩:=a
    have ht:dataWords ((t,b)::l)=t + dataWords l:=by simp [dataWords]
    rw [ht] at h
    have hp:(data w i (8*t)).size=8*t:=by
      rw [data,ByteArray.size_extract,min_eq_left (by omega)]
      omega
    rw [unpack,ih _ _ _ (by omega),ht,ByteArray.size_append,ByteArray.size_append,hp]
    simp only [List.length_cons,ByteArray.size,enc64,List.size_toArray,List.length_ofFn]
    omega
def noncePack (w:Proof):=le (data w (10+614*8) 85).data.toList
def valid (w:Proof):Prop :=
  physical≤w.size∧data w 0 10=header∧noncePack w < 2^676
instance (w:Proof):Decidable (valid w):=by unfold valid; infer_instance
def decode (w:Proof):Option (ByteArray × ByteArray) :=
  if valid w then some (unpack w layout 10 (noncePack w) rawHeader,
    w.extract physical w.size) else none
theorem accepted {w f body:ByteArray} (h:decode w=some (f,body)) :
    valid w∧f.size=logical∧body=w.extract physical w.size ∧
    physical + body.size=w.size:=by
  rw [decode] at h
  split at h
  · rename_i hv
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj h)
    have hp:=hv.1
    have hsize:rawHeader.size=24:=by decide
    refine ⟨hv,?_,rfl,?_⟩
    · rw [unpack_size,layout_sizes.1,layout_sizes.2.2.1,hsize]
      · decide
      · rw [layout_sizes.1]
        exact le_trans (by decide:10 + 8*614≤physical) hp
    · rw [ByteArray.size_extract,min_self]
      omega
  · contradiction
def bindInput (prev:Digest) (front:ByteArray):ByteArray :=
  (⟨prev.toArray⟩ ++ front).push 0x47
theorem binding_size {w f body:ByteArray} (prev:Digest)
    (h:decode w=some (f,body)):(bindInput prev f).size=6065:=by
  rw [bindInput,ByteArray.size_push,ByteArray.size_append,(accepted h).2.1]
  have hp:(⟨prev.toArray⟩:ByteArray).size=32:=prev.size_toArray
  rw [hp]
  decide
end Quad.Front
end SourceQuadFront
section SourceQuadNonce
namespace Quad.Nonce
open RecursionFast Pending Query Draw
structure Reader where
  input:ByteArray
  pos:Nat
def take (r:Reader) (bits:Nat):Option (Nat × Reader) :=
  let finish:=r.pos + bits
  if finish≤8 * r.input.size then
    let chunk:=r.input.extract (r.pos / 8) ((finish + 7) / 8)
    let x:=(Front.le chunk.data.toList / 2^(r.pos % 8)) % 2^bits
    some (x,{ r with pos:=finish })
  else none
theorem take_ok {r t:Reader} {b v:Nat} (h:take r b=some (v,t)) :
    v < 2^b∧t.input=r.input∧t.pos=r.pos + b∧t.pos≤8*t.input.size:=by
  simp only [take] at h
  split at h
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj h)
    exact ⟨Nat.mod_lt _ (by positivity),rfl,rfl,by assumption⟩
  · contradiction
def high (r:Reader):Nat→Option (Nat × Reader)
  | 0 => some (0,r)
  | k+1 => do
    let (b,t) ← take r 1
    if b=0 then some (0,t) else
      let (c,u) ← high t k
      some (c+1,u)
theorem high_ok (k:Nat) (r t:Reader) (v:Nat)
    (h:high r k=some (v,t)) :
    v≤k∧t.input=r.input∧t.pos=r.pos + min (v+1) k:=by
  induction k generalizing v r with
  | zero =>
    simp only [high,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩:=h
    simp
  | succ k ih =>
    rw [high] at h
    cases he:take r 1 with
    | none => simp [he] at h
    | some pair =>
      obtain ⟨b,u⟩:=pair
      obtain ⟨_,hu,hp,_⟩:=take_ok he
      by_cases hb:b=0
      · simp [he,hb] at h
        obtain ⟨rfl,rfl⟩:=h
        exact ⟨Nat.zero_le _,hu,by omega⟩
      · cases hc:high u k with
        | none => simp [he,hb,hc] at h
        | some pair =>
          obtain ⟨a,w⟩:=pair
          simp [he,hb,hc] at h
          obtain ⟨rfl,rfl⟩:=h
          obtain ⟨ha,hw,hw'⟩:=ih u a hc
          exact ⟨by omega,hw.trans hu,by omega⟩
def width (cutoff:Nat):=Nat.log2 (2^64 / cutoff)
def decode (r:Reader) (cutoff:Nat):Option (Nat × Reader):=do
  let w:=width cutoff
  guard (w < 32)
  let (a,t) ← high r 7
  let (x,u) ← take t (if a=7 then 32 else w)
  let v:=if a=7 then x else a * 2^w + x
  if v < 2^32∧(a=7→7 * 2^w≤v) then some (v,u) else none
theorem decoded (r t:Reader) (v T:Nat) (h:decode r T=some (v,t)) :
    v < 2^32∧t.input=r.input∧r.pos < t.pos ∧
    t.pos≤r.pos + 39∧t.pos≤8 * t.input.size:=by
  by_cases hw:width T < 32
  · cases hh:high r 7 with
    | none => simp [decode,hw,hh] at h
    | some pair =>
      obtain ⟨a,u⟩:=pair
      obtain ⟨ha,hu,hp⟩:=high_ok 7 r u a hh
      cases hv:take u (if a=7 then 32 else width T) with
      | none => simp [decode,hw,hh,hv] at h
      | some pair =>
        obtain ⟨x,t'⟩:=pair
        obtain ⟨_,ht,htp,hend⟩:=take_ok hv
        have step:r.pos < t'.pos∧t'.pos≤r.pos + 39:=by
          split at htp <;> omega
        simp [decode,hw,hh,hv] at h
        obtain ⟨hg,rfl,rfl⟩:=h
        exact ⟨hg.1,ht.trans hu,step.1,step.2,hend⟩
  · simp [decode,hw] at h
def requestKey (seed:Digest) (v:Nat) :=
  nonce seed v.toUInt8 (v/256).toUInt8 (v/65536).toUInt8 (v/16777216).toUInt8
theorem disjoint (seed a:Digest) (v i:Nat):requestKey seed v≠expand a i :=
  distinct _ _ _ _ _ _ _
def prefixInput (claim prev:ByteArray) (tag:Nat) (payload:ByteArray):ByteArray :=
  let pad:=(8 - payload.size % 8) % 8
  let bytes:=enc64 0x7657000000000002 ++ enc64 111680622 ++ claim.data.toList ++
    enc64 tag ++ enc64 payload.size ++ prev.data.toList ++ payload.data.toList ++
    List.replicate pad 0 ++ [0x46]
  ⟨bytes.toArray⟩
def stageIndex:Stage→Nat
  | .first => 0
  | .middle => 1
  | .last => 2
def label (j:Stage):=0x7072730000000000 + stageIndex j * 65536 + 4
def read (j:Stage) (r:Reader) (seed:Digest):OProg (Option (List Nat × Reader)) :=
  match decode r j.cutoff with
  | none => .ret none
  | some (v,t) =>
    (sample j (requestKey seed v)).bind fun rows =>
      .ret (rows.map fun xs => (xs,t))
theorem read_ok (s:Select) (L:Log) (j:Stage) (r t:Reader)
    (seed:Digest) (xs:List Nat)
    (hl : ∀ k∈tickets (schedule addresses s) [] L,¬ realized L k)
    (h:(read j r seed).runLog L=some (some (xs,t))) :
    ∃ v P a,decode r j.cutoff=some (v,t)∧v < 2^32 ∧
      firstAt L P (requestKey seed v) a ∧
      ∀ (p:Nat→Bool) (hp:Sampling.count j.rows p≤j.cap),
        s P (requestKey seed v)=j.choice p hp → ∃ x∈xs,p x=false:=by
  rw [read] at h
  cases hv:decode r j.cutoff with
  | none => simp [hv,OProg.runLog] at h
  | some pair =>
    obtain ⟨v,u⟩:=pair
    simp only [hv,run_bind] at h
    cases ha:(sample j (requestKey seed v)).runLog L with
    | none => simp [ha] at h
    | some rows =>
      cases rows with
      | none => simp [ha,OProg.runLog] at h
      | some ys =>
        simp [ha,OProg.runLog] at h
        obtain ⟨rfl,rfl⟩:=h
        obtain ⟨P,a,hh,hr⟩:=escape j s L (requestKey seed v)
          (parse_nonce _ _ _ _ _) ys hl ha
        exact ⟨v,P,a,rfl,(decoded _ _ _ _ hv).1,hh,hr⟩
end Quad.Nonce
end SourceQuadNonce
section SourceQuadBridge
namespace Quad.Bridge
open RecursionFast Pending Draw Query
open scoped NNReal
def projected (π:Proof):Bool :=
  π.extract 0 8 == (⟨#[83,108,118,109,54,0,0,3]⟩:ByteArray)
structure Components (State:Type) where
  ordinary:Lvm.T.SProg
  front:Digest→Digest→ByteArray→OProg (Option (Digest × State))
  opening:State→Digest→ByteArray→OProg Bool
variable {State:Type}
def verify (p:Components State):Lvm.T.SProg:=fun vk x π =>
  if projected π then
    match Front.decode π with
    | none => .ret false
    | some (f,suffix) =>
        (p.front vk x f).bind fun
        | none => .ret false
        | some (prev,c) =>
          .query (Front.bindInput prev f) fun a => p.opening c a suffix
  else p.ordinary vk x π
def accepted (p:Components State) (vk x:Digest) (π:Proof) (L:Log):Prop :=
  (projected π=false∧(p.ordinary vk x π).runLog L=some true) ∨
  (projected π=true ∧ ∃ f suffix prev c a,
    Front.decode π=some (f,suffix)∧Front.valid π∧f.size=6032 ∧
    suffix=π.extract 5007 π.size∧5007 + suffix.size=π.size ∧
    (p.front vk x f).runLog L=some (some (prev,c)) ∧
    (Front.bindInput prev f).size=6065 ∧
    lookup L (Front.bindInput prev f)=some (Front.bindInput prev f,a) ∧
    (p.opening c a suffix).runLog L=some true)
theorem decompose (p:Components State) (vk x:Digest) (π:Proof) (L:Log)
    (h:(verify p vk x π).runLog L=some true):accepted p vk x π L:=by
  cases hp:projected π with
  | false => exact Or.inl ⟨hp,by simpa only [verify,hp,Bool.false_eq_true,ite_false] using h⟩
  | true =>
    refine Or.inr ⟨hp,?_⟩
    simp only [verify,hp,ite_true] at h
    cases hf:Front.decode π with
    | none => simp [hf,OProg.runLog] at h
    | some pair =>
      obtain ⟨f,suffix⟩:=pair
      simp only [hf,run_bind] at h
      cases hs:(p.front vk x f).runLog L with
      | none => simp [hs] at h
      | some st =>
        cases st with
        | none => simp [hs,OProg.runLog] at h
        | some z =>
          obtain ⟨prev,c⟩:=z
          simp only [hs,Option.bind_some] at h
          obtain ⟨a,ha,ho⟩:=run_query h
          obtain ⟨hv,hl,hb,hw⟩:=Front.accepted hf
          exact ⟨f,suffix,prev,c,a,rfl,hv,hl,hb,hw,hs,Front.binding_size prev hf,ha,ho⟩
def reads (s:Select) (L:Log):Prop :=
  ∀ (j:Stage) (r t:Nonce.Reader) (seed:Digest) (xs:List Nat),
    (Nonce.read j r seed).runLog L=some (some (xs,t)) →
    ∃ v P a,Nonce.decode r j.cutoff=some (v,t)∧v < 2^32 ∧
      firstAt L P (Nonce.requestKey seed v) a ∧
      ∀ (p:Nat→Bool) (hp:Sampling.count j.rows p≤j.cap),
        s P (Nonce.requestKey seed v)=j.choice p hp → ∃ x∈xs,p x=false
def core (p:Components State) (e:Digest→Proof→Log→Option Wit) (m:XProg) :
    Core:=⟨verify p,e,m⟩
noncomputable def compactBound (p:Components State)
    (e:Digest→Proof→Log→Option Wit) (m:XProg) (vk:Digest) (s:Select)
    (rest:Log→ℝ≥0) (empty:rest []=0)
    (step : ∀ L q,L.length < logCap→ rest L < 1→q∉L.map Prod.fst →
      (∑ a:Digest,rest (L ++ [(q,a)])) + reserve addresses s L q * Q ≤
        (rest L + errorCap) * Q)
    (recover : ∀ L x π,L.length≤logCap→ rest L < 1→ reads s L →
      Lvm.T.isS π=true→accepted p vk x π L →
      ∃ w,e x π L=some w∧Rel ((candidate (core p e m)).acc vk) x w) :
    CompactBound (core p e m) vk :=
  withLate (s:=s) (b:=addresses) {
    rest:=rest
    empty:=empty
    fresh:=step
    recover:=by
      intro L x π hL hb hl hs hv
      exact recover L x π hL hb (fun j r t seed xs =>
        Nonce.read_ok s L j r t seed xs hl) hs (decompose p vk x π L hv)
  }
end Quad.Bridge
end SourceQuadBridge
section SourceQuadMarks
namespace Quad.Marks
open RecursionFast Pending
open scoped NNReal
noncomputable section
abbrev Mark:=Log→ByteArray→Digest→Bool
def scan (m:Mark) (P:Log):Log→List ByteArray
  | [] => []
  | (q,a)::t => (if m P q a then [q] else []) ++ scan m (P ++ [(q,a)]) t
theorem scan_append (m:Mark) (P L:Log) (q:ByteArray) (a:Digest) :
    scan m P (L ++ [(q,a)]) =
      scan m P L ++ (if m (P ++ L) q a then [q] else []):=by
  induction L generalizing P with
  | nil => simp [scan]
  | cons z zs ih =>
    obtain ⟨k,b⟩:=z
    simp [scan,ih,List.append_assoc]
def rate:ℝ≥0:=3 / 2^128
def fee:ℝ≥0:=(logCap:ℝ≥0)*rate*rate
def risk (k t:Nat):ℝ≥0 :=
  if k=0 then 0 else if k=1 then (logCap-t:Nat)*rate else 1
def potential (m:Mark) (L:Log):=risk (scan m [] L).length L.length
theorem single {m:Mark} {L:Log} (h:potential m L < 1) :
    (scan m [] L).length≤1:=by
  by_contra! hc
  simp [potential,risk,show (scan m [] L).length≠0 by omega,
    show (scan m [] L).length≠1 by omega] at h
theorem zero (m:Mark):potential m []=0:=rfl
theorem step (m:Mark) (L:Log) (q:ByteArray) (hl:L.length < logCap)
    (hs:potential m L < 1)
    (hp:(∑ a:Digest,bit (m L q a))≤rate * Q) :
    (∑ a:Digest,potential m (L ++ [(q,a)]))≤(potential m L + fee) * Q:=by
  have hm:=single hs
  have hlen : ∀ a,potential m (L ++ [(q,a)]) =
      risk ((scan m [] L).length + (if m L q a then 1 else 0)) (L.length+1):=by
    intro a
    rw [potential,scan_append]
    cases h:m L q a <;> simp [h]
  have ht:(logCap-(L.length+1):Nat)+1=logCap-L.length:=by omega
  let c:ℝ≥0:=(logCap-(L.length+1):Nat)*rate
  rcases Nat.eq_zero_or_pos (scan m [] L).length with hz|ho
  · have he : ∀ a,potential m (L ++ [(q,a)])=c * bit (m L q a):=by
      intro a
      rw [hlen,hz]
      cases m L q a <;> simp [risk,c,bit]
    simp_rw [he]
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left hp zero_le).trans
    have hc:c≤(logCap:ℝ≥0) * rate :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) zero_le
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hc zero_le).trans le_add_self) zero_le
  · have he:(scan m [] L).length=1:=by omega
    have hb : ∀ a,potential m (L ++ [(q,a)])≤c + bit (m L q a):=by
      intro a
      rw [hlen,he]
      cases m L q a <;> simp [risk,c,bit]
    have heq:potential m L=c + rate:=by
      unfold potential risk
      simp only [he,one_ne_zero,ite_false,ite_true]
      rw [← ht,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => hb a)).trans
    rw [Finset.sum_add_distrib,const_sum]
    apply (add_le_add_right hp _).trans
    rw [← add_mul,← heq]
    exact mul_le_mul_of_nonneg_right le_self_add zero_le
theorem small:allowance + fee≤errorCap:=by
  unfold allowance fee rate logCap errorCap
  rw [inv_pow,← one_div]
  norm_num
  exact (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr (by norm_num)
theorem accumulated {I J:Type} [DecidableEq I] (m:Mark) (L:Log)
    (h:potential m L < 1) (S:Finset J) (key:J→ByteArray)
    (inj:Set.InjOn key ↑S) (gain:J→Finset I) (d:Nat)
    (hb : ∀ j∈S,(gain j).card≤d)
    (hm : ∀ j∈S,(gain j).Nonempty→key j∈scan m [] L) :
    (S.biUnion gain).card≤d:=by
  by_cases he : ∃ j∈S,(gain j).Nonempty
  · obtain ⟨j,hj,hu⟩:=he
    have hc:(scan m [] L).toFinset.card≤1 :=
      (List.toFinset_card_le _).trans (single h)
    apply le_trans _ (hb j hj)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i,hi,ht⟩:=Finset.mem_biUnion.mp hx
    have heq:=Finset.card_le_one.mp hc (key i)
      (List.mem_toFinset.mpr (hm i hi ⟨x,ht⟩)) (key j) (List.mem_toFinset.mpr (hm j hj hu))
    exact (inj hi hj heq) ▸ ht
  · have hn:S.biUnion gain = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x h'
      obtain ⟨i,hi,hm'⟩:=Finset.mem_biUnion.mp h'
      exact he ⟨i,hi,x,hm'⟩
    simp [hn]
theorem bill (a b c d:ℝ≥0):a + (d+c) + b=(a + (b+c)) + d:=by ac_rfl
def combine (c:Core) (vk:Digest) (s:Select) (m:Mark) (rest:Log→ℝ≥0)
    (empty:rest []=0)
    (hm : ∀ L q,L.length < logCap→ rest L < 1→q∉L.map Prod.fst →
      (∑ a:Digest,bit (m L q a))≤rate * Q)
    (fresh : ∀ L q,L.length < logCap→ rest L < 1→q∉L.map Prod.fst →
      (∑ a:Digest,rest (L ++ [(q,a)])) +
        (reserve Query.addresses s L q + fee) * Q≤(rest L + errorCap) * Q)
    (recover : ∀ L x π,L.length≤logCap→ rest L < 1→(scan m [] L).length≤1 →
      Bridge.reads s L→Lvm.T.isS π=true→(c.verify vk x π).runLog L=some true →
      ∃ w,c.extract x π L=some w∧Rel ((candidate c).acc vk) x w) :
    CompactBound c vk :=
  withLate (s:=s) (b:=Query.addresses) {
    rest:=fun L => rest L + potential m L
    empty:=by rw [empty,zero,add_zero]
    fresh:=by
      intro L q hl hr hq
      have h₁:=lt_of_le_of_lt le_self_add hr
      have h₂:=lt_of_le_of_lt le_add_self hr
      have ha:=fresh L q hl h₁ hq
      have hb:=step m L q hl h₂ (hm L q hl h₁ hq)
      rw [Finset.sum_add_distrib]
      rw [add_mul] at ha hb
      apply (add_le_add_left (add_le_add_right hb _) _).trans
      rw [add_right_comm (rest L),add_mul (rest L + errorCap)]
      rw [bill]
      exact add_le_add_left ha _
    recover:=by
      intro L x π hl hr ht
      exact recover L x π hl (lt_of_le_of_lt le_self_add hr)
        (single (lt_of_le_of_lt le_add_self hr))
        (fun j r t seed xs => Nonce.read_ok s L j r t seed xs ht)
  }
end
end Quad.Marks
end SourceQuadMarks
section SourceQuadProbe
namespace Quad.Probe
open MvPolynomial Finset
open scoped NNRat
variable {F:Type} [Field F] {d:Nat}
abbrev Table (F:Type) (d:Nat):=(Fin d→Bool)→F
abbrev Point (F:Type) (d:Nat):=Fin d→F
abbrev Triple (F:Type) (d:Nat):=Point F d × Point F d × Point F d
noncomputable section
def factor (i:Fin d) (b:Bool):MvPolynomial (Fin d) F :=
  if b then X i else 1 + C (-1) * X i
def poly (v:Table F d):MvPolynomial (Fin d) F :=
  ∑ b,C (v b) * ∏ i,factor i (b i)
theorem degree (v:Table F d):(poly v).totalDegree≤d:=by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro b _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _i:Fin d,1:=by
      apply sum_le_sum
      intro i _
      rw [factor]
      split
      · exact (totalDegree_X i).le
      apply (totalDegree_add _ _).trans
      apply max_le
      · simp
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])
    _=d:=by simp
def point (b:Fin d→Bool):Point F d:=fun i => if b i then 1 else 0
theorem on_cube (v:Table F d) (b:Fin d→Bool) :
    eval (point b) (poly v)=v b:=by
  rw [poly,map_sum,sum_eq_single b]
  · rw [map_mul,eval_C,map_prod]
    have he : ∀ i,eval (point b) (factor i (b i))=(1:F):=by
      intro i
      cases hb:b i <;> simp [factor,point,hb]
    simp [he]
  · intro c _ h
    obtain ⟨i,hi⟩:=Function.ne_iff.mp h
    rw [map_mul,map_prod,prod_eq_zero (mem_univ i),mul_zero]
    cases h₁:c i <;> cases h₂:b i <;> simp_all [factor,point]
  · simp
theorem poly_ne {v:Table F d} (h:v≠0):poly v≠0:=by
  intro he
  apply h
  funext b
  rw [← on_cube v b,he,map_zero]
  rfl
variable [DecidableEq F] [Fintype F]
def zeros (v:Table F d):Finset (Point F d) :=
  univ.filter fun z => eval z (poly v)=0
def misses (v:Table F d):Finset (Triple F d) :=
  zeros v ×ˢ (zeros v ×ˢ zeros v)
theorem zero_count {v:Table F d} (hv:v≠0) :
    (zeros v).card * Fintype.card F≤d * Fintype.card F ^ d:=by
  have h:=schwartz_zippel_totalDegree (poly_ne hv) (univ:Finset F)
  rw [Fintype.piFinset_univ,card_univ] at h
  have hq:(0:ℚ≥0) < Fintype.card F:=by exact_mod_cast Fintype.card_pos
  have he:=(div_le_div_iff₀ (pow_pos hq d) hq).mp h
  apply le_trans _ (Nat.mul_le_mul_right _ (degree v))
  unfold zeros
  exact_mod_cast he
theorem three_count {v:Table F d} (hv:v≠0) :
    (misses v).card * (Fintype.card F)^3≤d^3 * Fintype.card (Triple F d):=by
  have h:=Nat.pow_le_pow_left (zero_count hv) 3
  rw [mul_pow,mul_pow] at h
  simp only [misses,card_product,Triple,Point,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin]
  rw [pow_succ (zeros v).card,pow_succ (Fintype.card F ^ d),sq,sq] at h
  simpa only [mul_assoc] using h
end
end Quad.Probe
end SourceQuadProbe
section SourceQuadPair
namespace Quad.Pair
variable {I:Type}
def scan (key:I→Nat):List I→Option (I × I)
  | [] => none
  | [_] => none
  | x :: y :: xs => if key x=key y then some (x,y) else scan key (y::xs)
def find (key:I→Nat) (xs:List I) :=
  scan key (xs.mergeSort (fun a b => key a≤key b))
theorem scan_some (key:I→Nat) (xs:List I) (hd:xs.Nodup)
    (i j:I) (h:scan key xs=some (i,j)):i≠j∧key i=key j:=by
  induction xs using scan.induct key with
  | case1 | case2 => simp [scan] at h
  | case3 a b xs he =>
    rw [scan,ite_eq_left he] at h
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj h)
    exact ⟨fun h => (List.nodup_cons.mp hd).1 (by simp [h]),he⟩
  | case4 a b xs he ih =>
    simp only [scan,he,↓reduceIte] at h
    exact ih (List.nodup_cons.mp hd).2 h
theorem strict (key:I→Nat) (xs:List I)
    (hs:xs.Pairwise (fun a b => key a≤key b)) (h:scan key xs=none) :
    xs.Pairwise (fun a b => key a < key b):=by
  induction xs using scan.induct key with
  | case1 | case2 => simp
  | case3 a b xs he => simp [scan,he] at h
  | case4 a b xs he ih =>
    simp only [scan,he,↓reduceIte] at h
    obtain ⟨hab,hbs⟩:=List.pairwise_cons.mp hs
    have hab':key a < key b:=lt_of_le_of_ne (hab b (by simp)) he
    refine List.pairwise_cons.mpr ⟨?_,ih hbs h⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hab'
    · exact lt_of_lt_of_le hab' ((List.pairwise_cons.mp hbs).1 _ hm)
theorem unique (key:I→Nat) (xs:List I)
    (h:xs.Pairwise (fun x y => key x < key y))
    (i j:I) (hi:i∈xs) (hj:j∈xs) (he:key i=key j):i=j:=by
  induction xs with
  | nil => simp at hi
  | cons a tail ih =>
    obtain ⟨ha,ht⟩:=List.pairwise_cons.mp h
    rcases List.mem_cons.mp hi with rfl | hiTail
    · rcases List.mem_cons.mp hj with rfl | hjTail
      · rfl
      · exact False.elim ((ha _ hjTail).ne he)
    rcases List.mem_cons.mp hj with rfl | hjTail
    · exact False.elim ((ha _ hiTail).ne he.symm)
    exact ih ht hiTail hjTail
theorem found (key:I→Nat) (xs:List I) (hd:xs.Nodup)
    (i j:I) (h:find key xs=some (i,j)):i≠j∧key i=key j :=
  scan_some key _ ((List.mergeSort_perm xs _).nodup_iff.mpr hd) i j h
theorem missing (key:I→Nat) (xs:List I) (h:find key xs=none)
    (i j:I) (hi:i∈xs) (hj:j∈xs) (he:key i=key j):i=j:=by
  have hs:=List.pairwise_mergeSort (le:=fun a b => decide (key a≤key b))
    (by intro a b c hab hbc; simp_all; omega)
    (by intro a b; simp; omega) xs
  simp only [decide_eq_true_eq] at hs
  exact unique key _ (strict key _ hs h) i j
    (List.mem_mergeSort.mpr hi) (List.mem_mergeSort.mpr hj) he
end Quad.Pair
end SourceQuadPair
