import LvmReassemble
import TruncatedDigest
set_option autoImplicit false
namespace Lvm6.Q
open RecursionFast Lvm Lvm.Replay
def q06:List UInt8:=[0x6C,0x76,0x6D,0x36,0x2F,0x31,0x00]
def q06Query:ByteArray:=⟨q06.toArray⟩
def drawN (a:Digest):ℕ:=u64At (digestBytes a) 0 + 2 ^ 64 * u64At (digestBytes a) 8
def powLane (a:Digest):ℕ:=u64At (digestBytes a) 16
def powOK (g:ℕ) (a:Digest):Bool:=decide (powLane a < 2 ^ (64 - g))
def ppa (h:ℕ):ℕ:=128 / h
inductive It where
  | E (k:ℕ)
  | K (k:ℕ)
  | cap (i:ℕ)
  | G (g:ℕ)
  | D (k:ℕ)
  | B
  | «open» (i:ℕ)
  deriving DecidableEq,Repr,Inhabited
structure Lv where
  ht:ℕ
  lv:ℕ
  leaf:ℕ
  t:ℕ
  gap:ℕ
  deriving DecidableEq,Repr,Inhabited
def Lv.d (L:Lv):ℕ:=(L.t + ppa L.ht - 1) / ppa L.ht
def Lv.path (L:Lv):ℕ:=L.ht - L.lv
inductive EK6 where
  | q0
  | seed
  | fs (st g:ℕ)
  | leaf
  | node (pd sh h lvl:ℕ) (cap:Option (ℕ × ℕ × ℕ))
  deriving DecidableEq,Repr,Inhabited
structure PE6 where
  k:EK6
  len:ℕ
  deriving DecidableEq,Repr,Inhabited
structure WS6 where
  i:ℕ
  pend:ℕ
  st:ℕ
  pcaps:List (ℕ × ℕ × ℕ)
  caps:List (ℕ × ℕ × ℕ × ℕ)
  run:ℕ
  ok:Bool
  deriving Repr
def WS6.settle (w:WS6):WS6 :=
  { w with caps:=w.pcaps.map (fun c => (c.1,w.i,32 + c.2.1,c.2.2)) ++ w.caps,pcaps:=[] }
def openPlan6 (L:Lv) (pd0 ce co:ℕ):List PE6 :=
  (List.range L.t).flatMap fun j => ⟨.leaf,L.leaf⟩ :: (List.range L.path).map fun lvl =>
    ⟨.node (pd0 + j / ppa L.ht) (j % ppa L.ht * L.ht) L.ht lvl
      (if lvl + 1=L.path then some (ce,co,L.path) else none),64⟩
def walkIt (lv:ℕ→Lv) (w:WS6):It→List PE6 × WS6
  | .E k => ([],{ w with pend:=w.pend + 16 * k })
  | .K k => ([],{ w with pend:=w.pend + 8 * k })
  | .cap i => ([],{ w with pcaps:=(i,w.pend,32 * 2 ^ (lv i).lv) :: w.pcaps,
                             pend:=w.pend + 32 * 2 ^ (lv i).lv })
  | .G g => ([⟨.fs w.st g,40 + w.pend⟩],
      { w.settle with i:=w.i + 1,pend:=0,st:=w.i,run:=1,
                      ok:=w.ok && decide (1≤g) && decide (g≤23) })
  | .B => ([⟨.fs w.st 0,32 + w.pend⟩],
      { w.settle with i:=w.i + 1,pend:=0,st:=w.i,run:=0 })
  | .D k => ((List.range k).map (fun m => ⟨.fs (if m=0 then w.st else w.i + m - 1) 0,32⟩),
      { w with i:=w.i + k,st:=if k=0 then w.st else w.i + k - 1,run:=w.run + k,
               ok:=w.ok && w.pend == 0 && w.pcaps.isEmpty && decide (1≤w.run) })
  | .open i =>
    let L:=lv i
    match w.caps.find? (·.1 == i) with
    | none => ([],{ w with ok:=false })
    | some (_,ce,co,nb) =>
      (openPlan6 L (w.i - 1 - L.gap - (L.d - 1)) ce co,
        { w with i:=w.i + L.t * (1 + L.path),run:=0,
                 ok:=w.ok && w.pend == 0 && w.pcaps.isEmpty && decide (1≤L.d) &&
                   decide (L.d + L.gap=w.run) && decide (1≤L.path) &&
                   decide (L.lv≤L.ht) && decide (1≤L.ht) && decide (L.ht≤128) &&
                   decide (nb=32 * 2 ^ L.lv) })
def walk (lv:ℕ→Lv):WS6→List It→List PE6 × WS6
  | w,[] => ([],w)
  | w,it :: its =>
    let a:=walkIt lv w it
    let b:=walk lv a.2 its
    (a.1 ++ b.1,b.2)
def w06:WS6:=⟨2,0,1,[],[],0,true⟩
def plan6 (lv:ℕ→Lv) (hdrLen:ℕ) (its:List It):List PE6 :=
  ⟨.q0,7⟩ :: ⟨.seed,64 + hdrLen⟩ :: (walk lv w06 its).1
def walkOK (lv:ℕ→Lv) (its:List It):Bool :=
  let w:=(walk lv w06 its).2
  w.ok && w.pend == 0 && w.pcaps.isEmpty
def refsOK1 (i:ℕ) (e:PE6):Bool :=
  match e.k with
  | .q0 => i == 0 && e.len == 7
  | .seed => i == 1 && decide (64≤e.len)
  | .fs st _ => decide (st < i) && decide (32≤e.len)
  | .leaf => decide (1≤ i)
  | .node pd _ h _ cap => decide (pd < i) && decide (1≤ i) && e.len == 64 && decide (1≤h) &&
      match cap with
      | none => true
      | some (ce,_,path) => decide (ce < i) && decide (path≤h)
def refsFrom:ℕ→List PE6→Bool
  | _,[] => true
  | i,e :: es => refsOK1 i e && refsFrom (i + 1) es
def refsOK (P:List PE6):Bool:=refsFrom 0 P
theorem refsFrom_get : ∀ (P:List PE6) (i k:ℕ),refsFrom i P=true→k < P.length →
    refsOK1 (i + k) (P.getD k default)=true
  | [],_,_,_,hk => absurd hk (Nat.not_lt_zero _)
  | e :: es,i,0,h,_ => by
    simp only [refsFrom,Bool.and_eq_true] at h; simpa using h.1
  | e :: es,i,k + 1,h,hk => by
    simp only [refsFrom,Bool.and_eq_true] at h
    have:=refsFrom_get es (i + 1) k h.2 (by simpa using hk)
    rw [show i + (k + 1)=i + 1 + k by omega]; simpa using this
theorem refsOK_get {P:List PE6} (h:refsOK P=true) {k:ℕ} (hk:k < P.length) :
    refsOK1 k (P.getD k default)=true:=by
  simpa using refsFrom_get P 0 k h hk
def posOf (tr:Trace) (pd sh h:ℕ):ℕ:=(drawN (aOf tr pd) >>> sh) % 2 ^ h
def Good6With (project:Digest→Digest) (c:Digest) (tr:Trace) (i:ℕ) (e:PE6):Prop :=
  (qOf tr i).size=e.len ∧
  match e.k with
  | .q0 => bl (qOf tr i)=q06
  | .seed => (bl (qOf tr i)).take 64=(aOf tr 0).toList ++ c.toList
  | .fs st _ => (bl (qOf tr i)).take 32=(aOf tr st).toList
  | .leaf => True
  | .node pd sh h lvl cap =>
    (if (posOf tr pd sh h >>> lvl) % 2=0 then (bl (qOf tr i)).take 32 else (bl (qOf tr i)).drop 32) =
        (project (aOf tr (i - 1))).toList ∧
      match cap with
      | none => True
      | some (ce,co,path) => aOf tr i=digestAt (qOf tr ce) (co + 32 * (posOf tr pd sh h >>> path))
abbrev Good6:=Good6With Multiproof.TruncatedMerkle.trimDigest
abbrev LegacyGood6:=Good6With id
def PowOK6 (P:List PE6) (tr:Trace):Prop :=
  ∀ i < P.length,∀ st g,(P.getD i default).k = .fs st g→powOK g (aOf tr i)=true
def LinkOk6 (P:List PE6) (c:Digest) (tr:Trace):Prop :=
  tr.length=P.length ∧ ∀ i < tr.length,Good6 c tr i (P.getD i default)
def LegacyLinkOk6 (P:List PE6) (c:Digest) (tr:Trace):Prop :=
  tr.length=P.length ∧ ∀ i < tr.length,LegacyGood6 c tr i (P.getD i default)
def contrib6 (tr:Trace) (i:ℕ) (e:PE6):List UInt8 :=
  match e.k with
  | .q0 => []
  | .seed => (bl (qOf tr i)).drop 64
  | .fs _ _ => (bl (qOf tr i)).drop 32
  | .leaf => bl (qOf tr i)
  | .node .. =>
    if (bl (qOf tr i)).take 32=(Multiproof.TruncatedMerkle.trimDigest (aOf tr (i - 1))).toList then (bl (qOf tr i)).drop 32
    else (bl (qOf tr i)).take 32
def bodyTo (tr:Trace) (P:List PE6) (k:ℕ):List UInt8 :=
  (List.range k).flatMap fun i => contrib6 tr i (P.getD i default)
def reassemble6 (P:List PE6) (tr:Trace):ByteArray:=⟨(bodyTo tr P P.length).toArray⟩
def mkQ (c:Digest) (π:ByteArray) (off:ℕ) (tr:Trace) (i:ℕ) (e:PE6):ByteArray × ℕ :=
  match e.k with
  | .q0 => (q06Query,off)
  | .seed => (digestBytes (aOf tr 0) ++ digestBytes c ++ π.extract off (off + (e.len - 64)),
      off + (e.len - 64))
  | .fs st _ => (digestBytes (aOf tr st) ++ π.extract off (off + (e.len - 32)),off + (e.len - 32))
  | .leaf => (π.extract off (off + e.len),off + e.len)
  | .node pd sh h lvl _ =>
    let sib:=π.extract off (off + 32)
    let cur:=digestBytes (Multiproof.TruncatedMerkle.trimDigest (aOf tr (i - 1)))
    (if (posOf tr pd sh h >>> lvl) % 2=0 then cur ++ sib else sib ++ cur,off + 32)
def postOK (tr:Trace) (i:ℕ) (e:PE6):Bool :=
  match e.k with
  | .node pd sh h _ (some (ce,co,path)) =>
    aOf tr i == digestAt (qOf tr ce) (co + 32 * (posOf tr pd sh h >>> path))
  | _ => true
def drv (c:Digest) (π:ByteArray) (F:Trace→Bool):List PE6→ℕ→ℕ→Trace→OProg Bool
  | [],_,off,tr => .ret (off == π.size && F tr)
  | e :: es,i,off,tr =>
    let qo:=mkQ c π off tr i e
    .query qo.1 fun a =>
      if postOK (tr ++ [(qo.1,a)]) i e then drv c π F es (i + 1) qo.2 (tr ++ [(qo.1,a)])
      else .ret false
def drive6 (P:List PE6) (c:Digest) (π:ByteArray) (F:Trace→Bool):OProg Bool :=
  drv c π F P 0 0 []
end Lvm6.Q
