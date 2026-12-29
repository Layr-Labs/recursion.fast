import Lvm6LayI
import Lvm6TyProg
import Std.Data.HashMap
import Std.Data.HashSet
set_option autoImplicit false
namespace Lvm6.Phi
open Lvm Lvm.Loop Lvm.Typed Lvm6.LayI
structure CEnt where
  o:ℕ
  i:ℕ
  d:ℕ
  w:ℕ
  c:FE2
  s:ℕ:=0
  deriving Inhabited
structure PCls where
  g:CGeom
  tpl:List CEnt
  deriving Inhabited
structure LEnt where
  o:ℕ
  r:ℕ
  w:ℕ
  ss:List ℕ
  c:FE2
  deriving Inhabited
structure LCls where
  g:LGeom
  tpl:List LEnt
  deriving Inhabited
structure PhiCls where
  cls:List PCls
  rest:List EntT
  wb:ℕ
  lcls:List LCls:=[]
  deriving Inhabited
def PCls.instEnts (k:PCls) (j:ℕ):List EntT :=
  k.tpl.filterMap fun e ↦
    let x:=k.g.xb + j * 2 ^ k.g.a + e.i
    if e.d=2 then some ⟨e.o,x,e.w,e.c⟩
    else if e.d=3 then some ⟨e.o,x,e.w + j * 2 ^ e.s,e.c⟩
    else if e.d≤j then some ⟨e.o,x,k.g.yb + (j - e.d) * 2 ^ k.g.b + e.w,e.c⟩ else none
def PCls.ents (k:PCls):List EntT:=(List.range k.g.n).flatMap k.instEnts
def LEnt.y (g:LGeom) (e:LEnt) (jf:ℕ):ℕ:=e.w + dot e.ss (unflat g.dims jf)
def LCls.ents (k:LCls):List EntT :=
  (List.range (2 ^ k.g.l)).flatMap fun jf ↦ k.tpl.map fun e ↦ ⟨e.o,k.g.xb + e.r * 2 ^ k.g.l + jf,e.y k.g jf,e.c⟩
def PhiCls.ents (T:PhiCls):List EntT:=T.cls.flatMap PCls.ents ++ T.lcls.flatMap LCls.ents ++ T.rest
def ck (c:FE2):UInt64 × UInt64:=(c.re.val,c.im.val)
def fX:FE2:=⟨0,1⟩
def mergeE (es:List EntT):Std.HashMap (ℕ × ℕ × ℕ) FE2 :=
  es.foldl (fun m e ↦ m.insert (e.o,e.x,e.y) (m.getD (e.o,e.x,e.y) 0 + e.c)) {}
def mergedL (es:List EntT):List EntT :=
  (mergeE es).fold (fun l k c ↦ if c == 0 then l else ⟨k.1,k.2.1,k.2.2,c⟩ :: l) []
def PCls.tplOkB (k:PCls):Bool :=
  k.tpl.all fun e ↦ decide (e.o < 4) && decide (e.i < 2 ^ k.g.a) && decide (e.d≤3) &&
    (e.d≥2 || decide (e.w < 2 ^ k.g.b)) &&
    (e.d != 3 || (e.w / 2 ^ e.s) % 2 ^ clog2 k.g.n == 0)
def natSs (dims:List ℕ):List ℕ:=(List.range dims.length).map fun d ↦ 2 ^ (dims.take d).sum
def pow2B (s:ℕ):Bool:=s != 0 && 2 ^ Nat.log2 s == s
def flatS (g:LGeom) (e:LEnt):Option ℕ :=
  let ns:=natSs g.dims
  let f:=match (List.range g.dims.length).find? (fun d ↦ g.dims.getD d 0 != 0) with
    | some d => e.ss.getD d 0 / ns.getD d 1
    | none => 0
  if e.ss.length == g.dims.length &&
      (List.range g.dims.length).all (fun d ↦ g.dims.getD d 0 == 0 || e.ss.getD d 0 == f * ns.getD d 1) then
    some f else none
def LEnt.kind (g:LGeom) (e:LEnt):ℕ :=
  match flatS g e with
  | some 0 => 2
  | some 1 => if e.w % 2 ^ g.l == 0 then 0 else 4
  | some f => if pow2B f && (e.w / f) % 2 ^ g.l == 0 then 3 else 4
  | none => 4
def LCls.okB (k:LCls):Bool :=
  k.g.dims.sum == k.g.l && k.g.xb % 2 ^ (k.g.l + clog2 k.g.nc) == 0 &&
    decide (k.g.xb + k.g.nc * 2 ^ k.g.l≤2 ^ xVars) &&
    k.tpl.all fun e ↦ decide (e.o < 4) && decide (e.r < k.g.nc) && e.ss.length == k.g.dims.length &&
      decide (e.y k.g (2 ^ k.g.l - 1) < 2 ^ yVars)
def clsOkB (T:PhiCls) (es:List EntT):Bool :=
  T.cls.all (fun k ↦ k.g.okB && k.tplOkB) && T.lcls.all LCls.okB &&
    (mergeE (es ++ T.ents)).fold (fun ok _ c ↦ ok && c == 0) true
def place (g:CGeom) (e:EntT):Option (ℕ × CEnt) :=
  if e.x < g.xb || g.xb + g.n * 2 ^ g.a≤e.x then none else
  let j:=(e.x - g.xb) / 2 ^ g.a
  let i:=(e.x - g.xb) % 2 ^ g.a
  let y0:=g.yb + j * 2 ^ g.b
  if y0≤e.y && e.y < y0 + 2 ^ g.b then some (j,⟨e.o,i,0,e.y - y0,e.c,0⟩)
  else if 1≤j && y0 - 2 ^ g.b≤e.y && e.y < y0 then some (j,⟨e.o,i,1,e.y - (y0 - 2 ^ g.b),e.c,0⟩)
  else some (j,⟨e.o,i,2,e.y,e.c,0⟩)
def CEnt.key (e:CEnt):ℕ × ℕ × ℕ × ℕ × UInt64 × UInt64:=(e.o,e.i,e.d,e.w,ck e.c)
def loopAt (srt:Array (ℕ × ℕ × ℕ)) (x:ℕ):Option ℕ:=Id.run do
  let mut lo:=0
  let mut hi:=srt.size
  for _ in [0:64] do
    if lo < hi then
      let mid:=(lo + hi) / 2
      let (b,t,k):=srt.getD mid (0,0,0)
      if x < b then hi:=mid
      else if t≤x then lo:=mid + 1
      else return some k
  return none
def loopSrt (loops:List LGeom):Array (ℕ × ℕ × ℕ) :=
  ((List.range loops.length).map fun k ↦
    let g:=loops.getD k default
    (g.xb,g.xb + g.nc * 2 ^ g.l,k)).toArray.qsort fun a b ↦ a.1 < b.1
def mkLCls (es:List EntT) (loops:List LGeom):List LCls × List EntT:=Id.run do
  let m:Std.HashMap (ℕ × ℕ × ℕ) FE2:=es.foldl (fun m e ↦ m.insert (e.o,e.x,e.y) e.c) {}
  let byS:Std.HashMap (ℕ × ℕ) (List ℕ):=es.foldl (fun m e ↦ m.insert (e.o,e.x) (e.y :: m.getD (e.o,e.x) [])) {}
  let mut used:Std.HashSet (ℕ × ℕ × ℕ):={}
  let mut out:Array LCls := #[]
  let srt:=loopSrt loops
  let mut buck:Array (Array EntT):=Array.replicate loops.length #[]
  for e in es do
    match loopAt srt e.x with
    | some k =>
      let g:=loops.getD k default
      if (e.x - g.xb) % 2 ^ g.l == 0 then buck:=buck.modify k (·.push e)
    | none => pure ()
  for kk in [0:loops.length] do
    let g:=loops.getD kk default
    let n:=2 ^ g.l
    let us:=natSs g.dims
    let e0s:=buck.getD kk #[]
    let mut tpl:Array LEnt := #[]
    for e in e0s do
      if used.contains (e.o,e.x,e.y) then continue
      let cands:List (List ℕ):=(List.range g.dims.length).map fun d ↦
        if g.dims.getD d 0 == 0 then [0] else
        ((byS.getD (e.o,e.x + us.getD d 0) []).filter fun y ↦
          decide (e.y≤y) && m.get? (e.o,e.x + us.getD d 0,y) == some e.c).map (· - e.y)
      let combos:List (List ℕ):=(cands.foldr (fun cs acc ↦ (cs.flatMap fun c ↦ acc.map (c :: ·)).take 16) [[]])
      let ok (ss:List ℕ):Bool:=(List.range n).all fun jf ↦
        let y:=e.y + dot ss (unflat g.dims jf)
        m.get? (e.o,e.x + jf,y) == some e.c && !used.contains (e.o,e.x + jf,y)
      match combos.find? ok with
      | some ss =>
        tpl:=tpl.push ⟨e.o,(e.x - g.xb) / n,e.y,ss,e.c⟩
        for jf in [0:n] do
          used:=used.insert (e.o,e.x + jf,e.y + dot ss (unflat g.dims jf))
      | none => pure ()
    out:=out.push ⟨g,tpl.toList⟩
  return (out.toList,es.filter fun e ↦ (loopAt srt e.x).isSome && !used.contains (e.o,e.x,e.y))
def mkCls (es:List EntT) (geo:List CGeom) (wb:ℕ) (loops:List LGeom:=[]):PhiCls:=Id.run do
  let gs:=geo.toArray
  let srt:=loopSrt loops
  let inL (x:ℕ):Bool:=(loopAt srt x).isSome
  let ml:=mergedL es
  let (lc,lrest):=mkLCls (ml.filter fun e ↦ inL e.x) loops
  let mut per:Array (Array (ℕ × CEnt)):=Array.replicate gs.size #[]
  let mut rest:Array EntT:=lrest.toArray
  for e in ml do
    if inL e.x then continue
    match (List.range gs.size).findSome? fun k ↦ (place (gs.getD k default) e).map (k,·) with
    | some (k,je) => per:=per.modify k (·.push je)
    | none => rest:=rest.push e
  let mut cls:Array PCls := #[]
  for k in [0:gs.size] do
    let g:=gs.getD k default
    let mut cnt:Std.HashMap (ℕ × ℕ × ℕ × ℕ × UInt64 × UInt64) (ℕ × CEnt):={}
    let mut seen:Std.HashSet (ℕ × ℕ × ℕ × ℕ × ℕ × UInt64 × UInt64):={}
    for (j,ce) in per.getD k #[] do
      cnt:=cnt.insert ce.key ((cnt.getD ce.key (0,ce)).1 + 1,ce)
      seen:=seen.insert (j,ce.key)
    let tpl:=cnt.fold (fun l _ v ↦
      let m:=if v.2.d=1 then g.n - 1 else g.n
      if 2 * v.1 > m then v.2 :: l else l) []
    let tk:Std.HashSet (ℕ × ℕ × ℕ × ℕ × UInt64 × UInt64):=tpl.foldl (fun s e ↦ s.insert e.key) {}
    let mut grp:Std.HashMap (ℕ × ℕ × UInt64 × UInt64) (FE2 × Array (ℕ × ℕ)):={}
    if g.n≥2 then
      for (j,ce) in per.getD k #[] do
        if ce.d == 2 && !tk.contains ce.key then
          grp:=grp.insert (ce.o,ce.i,ck ce.c) (ce.c,((grp.getD (ce.o,ce.i,ck ce.c) (ce.c,#[])).2.push (j,ce.w)))
    let mut tpl3:Array CEnt := #[]
    let mut took:Std.HashSet (ℕ × ℕ × ℕ × ℕ × ℕ × UInt64 × UInt64):={}
    if g.n≥2 then
      for (key,cjy) in grp.toList do
        let jy:=cjy.2
        let js:=((jy.map (·.1)).qsort (· < ·)).toList.eraseDups
        if js.length * 2≤g.n then continue
        let j0:=js.getD 0 0
        let j1:=js.getD 1 0
        let y0s:=(jy.filter (·.1 == j0)).map (·.2)
        let y1s:=(jy.filter (·.1 == j1)).map (·.2)
        let c:Option FE2:=some cjy.1
        let mut done:=false
        for y0 in y0s do
          for y1 in y1s do
            if done then continue
            if !(y0 < y1 && (y1 - y0) % (j1 - j0) == 0) then continue
            let st:=(y1 - y0) / (j1 - j0)
            if !(pow2B st && j0 * st≤y0) then continue
            let w0:=y0 - j0 * st
            let s:=Nat.log2 st
            if (w0 / 2 ^ s) % 2 ^ clog2 g.n != 0 then continue
            let hit:=js.filter fun j ↦ jy.any fun p ↦ p.1 == j && p.2 == w0 + j * st
            if 2 * hit.length > g.n then
              tpl3:=tpl3.push ⟨key.1,key.2.1,3,w0,c.getD 0,s⟩
              for j in hit do
                took:=took.insert (j,key.1,key.2.1,2,w0 + j * st,key.2.2.1,key.2.2.2)
              done:=true
    for (j,ce) in per.getD k #[] do
      if !tk.contains ce.key && !took.contains (j,ce.key) then
        rest:=rest.push ((PCls.instEnts ⟨g,[ce]⟩ j).headD default)
    for j in [0:g.n] do
      for ce in tpl do
        if (ce.d≤j || ce.d=2) && !seen.contains (j,ce.key) then
          rest:=rest.push ((PCls.instEnts ⟨g,[ce]⟩ j).headD default)
      for ce in tpl3 do
        if !took.contains (j,ce.o,ce.i,2,ce.w + j * 2 ^ ce.s,(ck ce.c).1,(ck ce.c).2) then
          rest:=rest.push ((PCls.instEnts ⟨g,[ce]⟩ j).headD default)
    cls:=cls.push ⟨g,tpl ++ tpl3.toList⟩
  return ⟨cls.toList,rest.toList,wb,lc⟩
def blockGeo (L:LayI) (es:List EntT) (A:ℕ):List CGeom:=Id.run do
  let gs:=(L.geo.map (·.2)).toArray
  let inCls (x:ℕ):Bool:=gs.any fun g ↦ decide (g.xb≤x∧x < g.xb + g.n * 2 ^ g.a)
  let mut ks:Std.HashSet ℕ:={}
  let mut seen:Std.HashSet ℕ:={}
  for e in es do
    if e.x < L.slotsP && !ks.contains (e.x / 2 ^ A) && !seen.contains e.x then
      seen:=seen.insert e.x
      if !inCls e.x then ks:=ks.insert (e.x / 2 ^ A)
  let kl:=(ks.toArray.qsort (· < ·)).toList
  return kl.map fun k ↦ ⟨k * 2 ^ A,A,L.wb + 2 * (k * 2 ^ A),A + 1,1⟩
def splitTab:ℕ:=7168
def costW (v:ℕ) (xs:List ℕ):ℕ :=
  (xs.foldl (fun (acc:ℕ × Option ℕ) x ↦ match acc.2 with
    | none => (acc.1 + 6 * v,some x)
    | some p => if x≤p + 17 then (acc.1 + 3 * (x - p - 1),some x) else (acc.1 + 6 * v,some x)) (0,none)).1
abbrev Ent4:=ℕ × ℕ × ℕ × FE2
def twinItems (es:List Ent4):List (ℕ × ℕ × (ℕ × Bool) × FE2) :=
  let m:Std.HashMap (ℕ × ℕ × ℕ) FE2:=es.foldl (fun m (o,x,y,c) ↦ m.insert (o,x,y) c) {}
  es.filterMap fun (o,x,y,c) ↦
    if y % 2=0 && m.get? (o,x,y + 1) == some (c * fX) then some (o,x,(y / 2,true),c)
    else if y % 2=1 && (m.get? (o,x,y - 1)).any (fun c' ↦ c' * fX == c) then none
    else some (o,x,(y,false),c)
def costCover (tabs:Bool) (es:List Ent4):ℕ:=Id.run do
  let its:=twinItems es
  let mut xs:Std.HashSet ℕ:={}
  let mut ys:Std.HashSet (ℕ × Bool):={}
  let mut dx:Std.HashMap (ℕ × ℕ) ℕ:={}
  let mut dy:Std.HashMap (ℕ × ℕ × Bool) ℕ:={}
  let mut n:=0
  for (o,x,k,c) in its do
    xs:=xs.insert x
    ys:=ys.insert k
    dx:=dx.insert (o,x) (dx.getD (o,x) 0 + 1)
    dy:=dy.insert (o,k.1,k.2) (dy.getD (o,k.1,k.2) 0 + 1)
    if c != 1 then n:=n + 1
  let mut gx:Std.HashSet (ℕ × ℕ):={}
  let mut gy:Std.HashSet (ℕ × ℕ × Bool):={}
  for (o,x,k,_) in its do
    if dx.getD (o,x) 0≥dy.getD (o,k.1,k.2) 0 then gx:=gx.insert (o,x) else gy:=gy.insert (o,k.1,k.2)
  return (if tabs then xs.size + ys.size else 0) + gx.size + gy.size + n
def splitW (base:ℕ) (es:List Ent4):List ℕ × List Ent4 :=
  let m:Std.HashMap (ℕ × ℕ) FE2 :=
    es.foldl (fun m (o,x,y,c) ↦ if o=3 then m.insert (x,y) c else m) {}
  let isW (x:ℕ):Bool:=m.get? (x,base + 2 * x) == some 1 && m.get? (x,base + 2 * x + 1) == some fX
  let ws:=(es.filterMap fun (o,x,y,_) ↦ if o=3 && y=base + 2 * x && isW x then some x else none)
  let others:=es.filter fun (o,x,y,_) ↦ !(o=3 && (y=base + 2 * x || y=base + 2 * x + 1) && isW x)
  ((ws.toArray.qsort (· < ·)).toList,others)
def PCls.cost (k:PCls):ℕ :=
  let rel:=k.tpl.filter (·.d < 2)
  let fix:=k.tpl.filter (·.d=2)
  let al:=k.tpl.filter (·.d=3)
  let alS:Std.HashSet ℕ:=al.foldl (fun s e ↦ s.insert e.s) {}
  let alW:Std.HashSet (ℕ × ℕ):=al.foldl (fun s e ↦ s.insert (e.w,e.s)) {}
  let (ws,rel0):=splitW 0 ((rel.filter (·.d=0)).map fun e ↦ (e.o,e.i,e.w,e.c))
  let rel1:=(rel.filter (·.d=1)).map fun e ↦ (e.o + 4,e.i,e.w,e.c)
  let fixW:Std.HashSet ℕ:=fix.foldl (fun s e ↦ s.insert e.w) {}
  3 * k.g.n + 6 + (if rel1.isEmpty then 0 else k.g.n) + (if fix.isEmpty then 0 else k.g.n) +
    costW k.g.a ws + costCover false (rel0 ++ rel1) +
    costCover false (fix.map fun e ↦ (e.o,e.i,e.w,e.c)) + fixW.size +
    k.g.n * alS.size + costCover false (al.map fun e ↦ (e.o,e.i,e.w,e.c)) + alW.size
def LCls.cost (k:LCls):ℕ :=
  let rs:Std.HashSet ℕ:=k.tpl.foldl (fun s e ↦ s.insert e.r) {}
  let kd:=k.tpl.map fun e ↦ (e,e.kind k.g)
  let wOwn:Std.HashSet ℕ:=kd.foldl (fun s p ↦ if p.2=0 then s.insert (p.1.w / 2 ^ k.g.l) else s) {}
  let wFix:Std.HashSet ℕ:=kd.foldl (fun s p ↦ if p.2=2 then s.insert p.1.w else s) {}
  let wAl:Std.HashSet ℕ:=kd.foldl (fun s p ↦ if p.2=3 then s.insert p.1.w else s) {}
  6 + 2 * rs.size + 2 * wOwn.size + wFix.size + 2 * wAl.size +
    (kd.map fun p ↦ 1 + (if p.1.c == 1 then 0 else 1) +
      (if p.2=4 then 2 * 2 ^ k.g.l else 0)).sum
def loopShared (ls:List LCls):ℕ :=
  let lOwn:=ls.foldl (fun m k ↦ if k.tpl.any (fun e ↦ e.kind k.g=0) then max m k.g.l else m) 0
  let fs:Std.HashMap ℕ ℕ:=ls.foldl (fun s k ↦ k.tpl.foldl (fun s e ↦
    if e.kind k.g=3 then
      let lg:=Nat.log2 ((flatS k.g e).getD 1)
      s.insert lg (max (s.getD lg 0) k.g.l)
    else s) s) {}
  lOwn + fs.fold (fun n _ l ↦ n + l) 0
def phiCost (T:PhiCls):ℕ :=
  let am:=T.cls.foldl (fun m k ↦ max m k.g.a) 0
  let bm:=T.cls.foldl (fun m k ↦ max m k.g.b) 0
  let (ws,others):=splitW T.wb (T.rest.map fun e ↦ (e.o,e.x,e.y,e.c))
  splitTab + (if T.cls.isEmpty then 0 else 2 ^ am + 2 ^ (bm - 1)) + (T.cls.map PCls.cost).sum +
    (T.lcls.map LCls.cost).sum + loopShared T.lcls + costW xVars ws + costCover true others
end Lvm6.Phi
