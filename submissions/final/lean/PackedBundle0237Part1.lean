import Lvm6VPhiCons
import Lvm6PhiStrF
import PackedBundle0171Part2
import PackedBundle0212
import PackedBundle0220Part1
import Lvm6VHdr
import Lvm6FSCert
import Lvm6MultiaffBase
import Lvm6WhirProg
import Lvm6XBExp
import PackedBundle0202
import LvmKeccakCallerTape
import LvmQSigPre
import PackedBundle0181
import LvmMPXNtt
section
section ScopeLvm6VPhiLoad
set_option autoImplicit false
namespace Lvm6.V
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
def kwTok (k : Nat) : Nat := 4611686018427387904 + k
def isKw (l : Array Nat) (k : Nat) : Bool := l.getD 0 0 == kwTok k
@[inline] def hexNib (c : UInt8) : UInt8 :=
  if c ≤ 57 then c - 48 else c - 87
def hexGo (u : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | fuel + 1, k, out => hexGo u fuel (k + 2) (out.push (hexNib (u.get! k) * 16 + hexNib (u.get! (k + 1))))
def hexToBytes (s : String) : ByteArray :=
  let u := s.toUTF8
  hexGo u (u.size / 2) 0 (ByteArray.emptyWithCapacity (u.size / 2))
@[inline] def rdVar (b : ByteArray) (i : Nat) : Nat × Nat := Id.run do
  let mut v : UInt64 := 0
  let mut sh : UInt64 := 0
  let mut j := i
  while j < b.size do
    let c := b.get! j
    v := v ||| ((c &&& 127).toUInt64 <<< sh)
    sh := sh + 7
    j := j + 1
    if c < 128 then break
  return (v.toNat, j)
@[inline] def rdW64 (b : ByteArray) (i : Nat) : Nat := Id.run do
  let mut v : UInt64 := 0
  for k in [0:8] do
    v := v ||| ((b.get! (i + k)).toUInt64 <<< (8 * k).toUInt64)
  return v.toNat
def phbGo (b : ByteArray) (dict : Array Nat) (nl : Nat) : Nat → Nat → UInt64 → UInt64 → Nat → Array Nat →
    Array (Array Nat) → Array (Array Nat)
  | 0, _, _, _, _, _, out => out
  | fuel + 1, i, v, sh, left, l, out =>
    if out.size ≥ nl || i ≥ b.size then out else
    let c := b.get! i
    let v := v ||| ((c &&& 127).toUInt64 <<< sh)
    if c ≥ 128 then phbGo b dict nl fuel (i + 1) v (sh + 7) left l out
    else if left == 0 then
      if v == 0 then phbGo b dict nl fuel (i + 1) 0 0 0 #[] (out.push #[])
      else phbGo b dict nl fuel (i + 1) 0 0 v.toNat (Array.mkEmpty v.toNat) out
    else
      let tv := if v % 4 == 1 then kwTok (v / 4).toNat
        else if v % 4 == 2 then dict.getD (v / 4).toNat 0 else (v / 4).toNat
      let l := l.push tv
      if left == 1 then phbGo b dict nl fuel (i + 1) 0 0 0 #[] (out.push l)
      else phbGo b dict nl fuel (i + 1) 0 0 (left - 1) l out
def phbLines (b : ByteArray) : Array (Array Nat) := Id.run do
  let (_, i0) := rdVar b 0
  let (_, i1) := rdVar b i0
  let (nd, i2) := rdVar b i1
  let mut i := i2
  let mut dict : Array Nat := Array.mkEmpty nd
  for _ in [0:nd] do
    dict := dict.push (rdW64 b i)
    i := i + 8
  let (nl, i3) := rdVar b i
  return phbGo b dict nl (b.size - i3) i3 0 0 0 #[] (Array.mkEmpty nl)
def mkGKL (l : Nat) (ls : Array (Nat × Nat × Nat × Nat × FE2)) : GK := Id.run do
  let mut rows : Array (Nat × Nat × Nat × Nat) := #[]
  let mut gh : Array Nat := #[]
  let mut go : Array Nat := #[0]
  let mut cw : Array Nat := #[]
  let mut co : Array Nat := #[0]
  let mut lj : Array Nat := #[]
  let mut lk : Array Nat := #[]
  let mut cv : ByteArray := ByteArray.empty
  let mut nv := 0
  let mut cI : Std.HashMap (UInt64 × UInt64) Nat := {}
  let mut q := 0
  while q < ls.size do
    let (x0, o, _) := ls[q]!
    let mut q1 := q
    while q1 < ls.size && ls[q1]!.1 == x0 && ls[q1]!.2.1 == o do q1 := q1 + 1
    let row0 := ls.extract q q1
    let srt := Id.run do
      let mut ok := true
      for j in [1:row0.size] do
        if row0[j]!.2.2.2.1 < row0[j - 1]!.2.2.2.1 then ok := false
      return ok
    let row := if srt then row0 else row0.qsort fun a b => a.2.2.2.1 < b.2.2.2.1
    q := q1
    let g0 := gh.size
    let mut k := 0
    while k < row.size do
      let h := row[k]!.2.2.2.1 / 2048
      gh := gh.push h
      while k < row.size && row[k]!.2.2.2.1 / 2048 == h do
        let y := row[k]!.2.2.2.1
        cw := cw.push (y % 2048)
        while k < row.size && row[k]!.2.2.2.1 == y do
          let c := row[k]!.2.2.2.2
          lj := lj.push row[k]!.2.2.1
          if c == 1 then lk := lk.push 0
          else
            match cI.get? (c.re.val, c.im.val) with
            | some x => lk := lk.push x
            | none =>
              for j in [0:8] do cv := cv.push (c.re.val >>> (8 * j).toUInt64).toUInt8
              for j in [0:8] do cv := cv.push (c.im.val >>> (8 * j).toUInt64).toUInt8
              nv := nv + 1
              cI := cI.insert (c.re.val, c.im.val) nv
              lk := lk.push nv
          k := k + 1
        co := co.push lj.size
      go := go.push cw.size
    rows := rows.push (x0, o, g0, gh.size)
  return ⟨l, rows, gh, go, cw, co, lj, lk, cv⟩
def recogBitsL (xb a yb bb n : Nat) (tpl : Array Lvm6.Phi.CEnt) : Option (BKB × Array Lvm6.Phi.CEnt) := Id.run do
  let key (e : Lvm6.Phi.CEnt) : Nat × Nat × Nat × Nat := (e.o, e.i, e.d, e.w)
  let mut cm : Std.HashMap (Nat × Nat × Nat × Nat) FE2 := {}
  for e in tpl do cm := cm.insert (key e) e.c
  let bo := ((tpl.filter fun e => e.i == 0 && e.d == 0 && e.w == 0 && e.c == 1).map (·.o)).toList.eraseDups
  if bo.isEmpty then return none
  let has (o i w : Nat) (c : FE2) : Bool := cm.get? (o, i, 0, w) == some c
  let mut nb := 0
  while nb < 2 ^ (min a bb) && bo.all (fun o => has o nb nb 1) do nb := nb + 1
  if nb < 8 then return none
  let β := Nat.log2 (nb - 1) + 1
  let isB (e : Lvm6.Phi.CEnt) : Bool := e.d == 0 && e.i == e.w && e.w < nb && e.c == 1 && bo.contains e.o
  let cands := tpl.filter fun e => e.d == 0 && e.w == 1 && !isB e
  for c in cands do
    let g := c.c
    if (List.range nb).all fun z => has c.o c.i z (gpw g z) then
      let isW (e : Lvm6.Phi.CEnt) : Bool := e.d == 0 && e.o == c.o && e.i == c.i && e.w < nb && e.c == gpw g e.w
      let L := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1
      return some (⟨xb, a, yb, bb, n, L, β, nb, bo, c.i, c.o, g⟩, tpl.filter fun e => !(isB e || isW e))
  return none
@[inline] def pk3 (o x y : Nat) : Nat := (o * 1048576 + x) * 2097152 + y
@[inline] def pk3Ok (o x y : Nat) : Bool := o < 16 && x < 1048576 && y < 2097152
def radixPass (a : Array Nat) (sh : Nat) : Array Nat := Id.run do
  let mut cnt : Array Nat := Array.replicate 2049 0
  for v in a do
    let d := (v >>> sh) % 2048
    cnt := cnt.set! (d + 1) (cnt[d + 1]! + 1)
  for d in [0:2048] do
    cnt := cnt.set! (d + 1) (cnt[d + 1]! + cnt[d]!)
  let mut out : Array Nat := Array.replicate a.size 0
  for v in a do
    let d := (v >>> sh) % 2048
    let p := cnt[d]!
    out := out.set! p v
    cnt := cnt.set! d (p + 1)
  return out
def sortNat (a : Array Nat) : Array Nat := Id.run do
  if a.size < 4096 then return a.qsort (· < ·)
  let mx := a.foldl max 0
  if mx ≥ 2 ^ 64 then return a.qsort (· < ·)
  let mut r := a
  let mut sh := 0
  while sh < 64 && mx >>> sh > 0 do
    r := radixPass r sh
    sh := sh + 11
  return r
def lowerB (ks : Array Nat) (t : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let m := (lo + hi) / 2
      if ks[m]! < t then lowerB ks t fuel (m + 1) hi else lowerB ks t fuel lo m
    else lo
def lastOf (ks : Array Nat) (key : Nat) : Option Nat :=
  let p := lowerB ks ((key + 1) * 262144) 64 0 ks.size
  if p == 0 then none else
    let k := ks[p - 1]!
    if k / 262144 == key then some (k % 262144) else none
def sortDedup (a : Array Nat) : Array Nat := Id.run do
  let s := sortNat a
  let mut out : Array Nat := Array.mkEmpty s.size
  for h : j in [0:s.size] do
    if j == 0 || s[j] != s[j - 1]! then out := out.push s[j]
  return out
@[inline] def idxOfS (a : Array Nat) (x : Nat) : Nat := lowerB a x 64 0 a.size
structure IdxTab where
  a : Array Nat
  lo : Nat
  dense : Array Nat
  useD : Bool
def IdxTab.mk' (a : Array Nat) : IdxTab :=
  let lo := a.getD 0 0
  let hi := a.back?.getD 0
  if a.size > 0 && hi - lo < 4 * a.size + 4096 then
    let d := Id.run do
      let mut d : Array Nat := Array.replicate (hi - lo + 1) 0
      for h : i in [0:a.size] do
        d := d.set! (a[i] - lo) i
      return d
    ⟨a, lo, d, true⟩
  else ⟨a, lo, #[], false⟩
@[inline] def IdxTab.get (t : IdxTab) (x : Nat) : Nat :=
  if t.useD then t.dense.getD (x - t.lo) 0 else idxOfS t.a x
def mkCovS (es : Array EntT) (ks : Array Nat) : Cov := Id.run do
  let mut edges : Array (Array Nat) := Array.replicate 8 #[]
  let mut sgl : Array CSgl := #[]
  let mut skip := false
  for h : q in [0:ks.size] do
    if skip then
      skip := false
    else
      let k := ks[q]
      let e := es[k % 262144]!
      let key := k / 262144
      let pairs := e.c == 1 && e.o < 4 && e.y + 1 < 2097152 &&
        (match ks[q + 1]? with
          | some k' => k' / 262144 == key + 1 && (es[k' % 262144]!).c == xF
          | none => false)
      if pairs then
        let al := e.y % 2 == 0
        let β := 2 * e.o + (if al then 1 else 0)
        let cl := if al then e.y / 2 else (e.y - 1) / 2
        edges := edges.modify β (·.push (e.x * 2097152 + cl))
        skip := true
      else
        sgl := sgl.push ⟨e.o, e.x, e.c, e.y⟩
  let allE := edges.flatten
  let slots := sortDedup (allE.map (· / 2097152))
  let als := sortDedup ((List.range 4).toArray.flatMap fun o => edges[2 * o + 1]!.map (· % 2097152))
  let ods := sortDedup ((List.range 4).toArray.flatMap fun o => edges[2 * o]!.map (· % 2097152))
  let tS := IdxTab.mk' slots
  let tA := IdxTab.mk' als
  let tO := IdxTab.mk' ods
  let mut rowsB : Array (Array CGrp) := #[]
  let mut colsB : Array (Array CGrp) := #[]
  for β in [0:8] do
    let ed := edges[β]!
    let al := β % 2 == 1
    let tC := if al then tA else tO
    let nr := Id.run do
      let mut c := 0
      for h : j in [0:ed.size] do
        if j == 0 || ed[j] / 2097152 != ed[j - 1]! / 2097152 then c := c + 1
      return c
    let byCl := sortNat ((Array.range ed.size).map fun j => (ed[j]! % 2097152) * 262144 + j)
    let nc := Id.run do
      let mut c := 0
      for h : j in [0:byCl.size] do
        if j == 0 || byCl[j] / 262144 != byCl[j - 1]! / 262144 then c := c + 1
      return c
    let byRow := nr ≤ nc
    let ord := if byRow then (Array.range ed.size).map fun j => (ed[j]! / 2097152) * 262144 + j else byCl
    let mut gs : Array CGrp := #[]
    let mut q := 0
    while q < ord.size do
      let g := ord[q]! / 262144
      let mut mem : Array CMem := #[]
      while q < ord.size && ord[q]! / 262144 == g do
        let v := ed[ord[q]! % 262144]!
        mem := mem.push (if byRow then ⟨tC.get (v % 2097152), v % 2097152⟩
          else ⟨tS.get (v / 2097152), v / 2097152⟩)
        q := q + 1
      gs := gs.push ⟨if byRow then tS.get g else tC.get g, g, mem⟩
    if byRow then
      rowsB := rowsB.push gs; colsB := colsB.push #[]
    else
      rowsB := rowsB.push #[]; colsB := colsB.push gs
  return ⟨slots, als, ods, rowsB, colsB, sgl⟩
def pkSort (es : Array EntT) : Array Nat := Id.run do
  let mut ks : Array Nat := Array.mkEmpty es.size
  for h : i in [0:es.size] do
    let e := es[i]
    ks := ks.push (pk3 e.o e.x e.y * 262144 + i)
  return sortNat ks
def pkAll (es : Array EntT) : Bool := es.size < 262144 && es.all fun e => pk3Ok e.o e.x e.y
def mkRCovF (es : Array EntT) (runs : Bool) : RCov := Id.run do
  if !pkAll es then return mkRCov es.toList runs
  let ks := pkSort es
  if !runs then return ⟨FCov.ofCov (mkCovS es ks), #[]⟩
  let cOf (o x y : Nat) : Option FE2 :=
    if pk3Ok o x y then (lastOf ks (pk3 o x y)).map fun i => (es[i]!).c else none
  let isW (x : ℕ) : Bool := cOf 3 x (2 * x) == some 1 && cOf 3 x (2 * x + 1) == some xF
  let ws := sortNat (es.filterMap fun e => if e.o == 3 && e.y == 2 * e.x && isW e.x then some e.x else none)
  let wOut (e : EntT) : Bool := e.o == 3 && (e.y == 2 * e.x || e.y == 2 * e.x + 1) && isW e.x
  let ks' := ks.filter fun k => !wOut es[k % 262144]!
  let mut runs : Array (ℕ × ℕ) := #[]
  for x in ws do
    match runs.back? with
    | some (s, e) => if e == x then runs := runs.pop.push (s, x + 1) else if e < x + 1 then runs := runs.push (x, x + 1)
    | none => runs := runs.push (x, x + 1)
  return ⟨FCov.ofCov (mkCovS es ks'), runs⟩
def recogBitsLF (xb a yb bb n : Nat) (tpl : Array Lvm6.Phi.CEnt) : Option (BKB × Array Lvm6.Phi.CEnt) := Id.run do
  let ok (o i d w : Nat) : Bool := o < 16 && i < 4096 && d < 4 && w < 2097152
  if !(tpl.size < 262144 && tpl.all fun e => ok e.o e.i e.d e.w) then return recogBitsL xb a yb bb n tpl
  let key (o i d w : Nat) : Nat := ((o * 4096 + i) * 4 + d) * 2097152 + w
  let mut ks : Array Nat := Array.mkEmpty tpl.size
  for h : q in [0:tpl.size] do
    let e := tpl[q]
    ks := ks.push (key e.o e.i e.d e.w * 262144 + q)
  ks := sortNat ks
  let bo := ((tpl.filter fun e => e.i == 0 && e.d == 0 && e.w == 0 && e.c == 1).map (·.o)).toList.eraseDups
  if bo.isEmpty then return none
  let has (o i w : Nat) (c : FE2) : Bool := ok o i 0 w && ((lastOf ks (key o i 0 w)).map fun q => (tpl[q]!).c) == some c
  let mut nb := 0
  while nb < 2 ^ (min a bb) && bo.all (fun o => has o nb nb 1) do nb := nb + 1
  if nb < 8 then return none
  let β := Nat.log2 (nb - 1) + 1
  let isB (e : Lvm6.Phi.CEnt) : Bool := e.d == 0 && e.i == e.w && e.w < nb && e.c == 1 && bo.contains e.o
  let cands := tpl.filter fun e => e.d == 0 && e.w == 1 && !isB e
  for c in cands do
    let g := c.c
    if (List.range nb).all fun z => has c.o c.i z (gpw g z) then
      let isW (e : Lvm6.Phi.CEnt) : Bool := e.d == 0 && e.o == c.o && e.i == c.i && e.w < nb && e.c == gpw g e.w
      let L := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1
      return some (⟨xb, a, yb, bb, n, L, β, nb, bo, c.i, c.o, g⟩, tpl.filter fun e => !(isB e || isW e))
  return none
def PT.ofClsF (cls : Array Lvm6.Phi.PCls) (rest : Array EntT) (wb : ℕ) : PT :=
  let cs := cls.map fun k =>
    let part (d : ℕ) : Array EntT := (k.tpl.toArray.filter (·.d == d)).map fun e => ⟨e.o, e.i, e.w, e.c⟩
    (⟨k.g.xb, k.g.a, k.g.yb, k.g.b, k.g.n, (if k.g.n ≤ 1 then 0 else Nat.log2 (k.g.n - 1) + 1),
      mkRCovF (part 0) true, mkRCovF (part 1) false, mkRCovF (part 2) false⟩ : CTpl)
  ⟨cs, mkRCovF rest (wb == 0), #[], #[], #[], #[], ⟨#[]⟩⟩
def aeKey (t : AE) : Nat := ((if t.fx then 0 else 1 + t.ek) * 1024 + t.o) * 2097152 + t.y
def AK.sortRows (k : AK) : AK :=
  { k with rows := k.rows.map fun r => (r.1, r.2.qsort fun s t => aeKey s < aeKey t) }
def RCov.sortSgl (key : Nat → Nat) (rc : RCov) : RCov :=
  { rc with fc := { rc.fc with sgl := rc.fc.sgl.qsort fun s t =>
    s.o < t.o || (s.o == t.o && (key s.y < key t.y || (key s.y == key t.y &&
      (s.y < t.y || (s.y == t.y && s.x < t.x))))) } }
def CTpl.sortSgl (k : CTpl) : CTpl where
  xb := k.xb
  a := k.a
  yb := k.yb
  bb := k.bb
  n := k.n
  L := k.L
  t0 := k.t0.sortSgl fun y => y % 2
  t1 := k.t1.sortSgl fun y => y % 2
  t2 := k.t2.sortSgl fun y => y / 2048
def PT.ofLines (ls : Array (Array Nat)) (rmode : Nat := 2) : PT := Id.run do
  let nums (l : Array Nat) : Array Nat := l
  let hdr (l : Array Nat) : Array Nat := l.extract 1 l.size
  let fe2 (a b : Nat) : FE2 := ⟨⟨a.toUInt64⟩, ⟨b.toUInt64⟩⟩
  let ver := (hdr ls[0]!)[0]!
  let wb := (hdr ls[1]!)[0]!
  let nc := (hdr ls[2]!)[0]!
  let mut i := 3
  let mut cls : Array Lvm6.Phi.PCls := #[]
  let mut aks : Array AK := #[]
  let mut bks : Array BKB := #[]
  let mut extra : Array EntT := #[]
  for _ in [0:nc] do
    let h := hdr ls[i]!
    i := i + 1
    let (xb, a, yb, bb, n) := (h[0]!, h[1]!, h[2]!, h[3]!, h[4]!)
    let L := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1
    let mut tpl : Array Lvm6.Phi.CEnt := #[]
    let mut ext : List (Nat × Nat × Nat × Nat × FE2 × Nat) := []
    for _ in [0:h[5]!] do
      let v := nums ls[i]!
      let sv := if ver ≥ 2 then v[6]! else 0
      let (o, ii, d, w, c) := (v[0]!, v[1]!, v[2]!, v[3]!, fe2 v[4]! v[5]!)
      if a == 0 && bb == 0 then
        if d == 1 then
          for j in [1:n] do extra := extra.push ⟨o, xb + j + ii, yb + (j - 1) + w, c⟩
        else ext := ext ++ [(o, xb + ii, (if d == 2 then 2 else 3), (if d == 2 then w else yb + w), c, (if d == 3 then sv else 0))]
      else if d == 3 then ext := ext ++ [(o, xb + ii, 3, w, c, sv)]
      else tpl := tpl.push { o := o, i := ii, d := d, w := w, c := c }
      i := i + 1
    if a == 0 && bb == 0 then aks := aks.push (AK.ofEnts 0 L n ext)
    else if bb == 0 || a + L > 20 || bb + L > 21 || xb % 2 ^ (a + L) != 0 || yb % 2 ^ (bb + L) != 0 then
      for e in tpl do
        for j in [0:n] do
          let x := xb + j * 2 ^ a + e.i
          let y := if e.d == 0 then yb + j * 2 ^ bb + e.w else if e.d == 1 then yb + (j - 1) * 2 ^ bb + e.w else e.w
          if e.d != 1 || j ≥ 1 then extra := extra.push ⟨e.o, x, y, e.c⟩
      if !ext.isEmpty then aks := aks.push (AK.ofEnts a L n ext)
    else
      let tplR := match recogBitsLF xb a yb bb n tpl with
        | some (k, rest) => (some k, rest)
        | none => (none, tpl)
      if let some k := tplR.1 then bks := bks.push k
      if !tplR.2.isEmpty then cls := cls.push ⟨⟨xb, a, yb, bb, n⟩, tplR.2.toList⟩
      if !ext.isEmpty then aks := aks.push (AK.ofEnts a L n ext)
  let mut strs : Array SRunF := #[]
  if isKw ls[i]! 4 then
    let nl := (hdr ls[i]!)[0]!
    i := i + 1
    for _ in [0:nl] do
      let h := hdr ls[i]!
      i := i + 1
      let xb := h[1]!
      let l := h[2]!
      let ncr := h[3]!
      let D := h[4]!
      let t := h[5 + D]!
      let hb := if ncr ≤ 1 then 0 else Nat.log2 (ncr - 1) + 1
      let mut grp : Array ((Nat × Nat) × Array (FE2 × Nat × Nat × Nat)) := #[]
      for _ in [0:t] do
        let v := nums ls[i]!
        i := i + 1
        let key := (v.getD 5 0, v.getD 6 0)
        let rd : FE2 × Nat × Nat × Nat := (fe2 v[3]! v[4]!, v[0]!, v[1]!, v[2]!)
        match grp.findIdx? (·.1 == key) with
        | some j => grp := grp.modify j fun g => (g.1, g.2.push rd)
        | none => grp := grp.push (key, #[rd])
      let (a, n) := if D == 1 then (0, h[5]!) else (h[5]!, h[6]!)
      for g in grp do
        let (R₁, R) := if D == 1 then (0, g.1.1) else (g.1.1, g.1.2)
        strs := strs.push (strLoopF xb a n hb R₁ R g.2.toList)
  let mut gks : Array GK := #[]
  if isKw ls[i]! 6 then
    let ng := (hdr ls[i]!)[0]!
    i := i + 1
    for _ in [0:ng] do
      let h := hdr ls[i]!
      i := i + 1
      let xb := h[1]!
      let l := h[2]!
      let t := h[4]!
      let mut gl : Array (Nat × Nat × Nat × Nat × FE2) := #[]
      for _ in [0:t] do
        let v := nums ls[i]!
        i := i + 1
        gl := gl.push (xb + v[1]! * 2 ^ l, v[0]!, v[2]!, v[3]!, fe2 v[4]! v[5]!)
      gks := gks.push (mkGKL l gl)
  if isKw ls[i]! 8 then
    let nsr := (hdr ls[i]!)[0]!
    i := i + 1
    for _ in [0:nsr] do
      let h := hdr ls[i]!
      i := i + 1
      let (p, n, R, g) := (h[0]!, h[1]!, h[2]!, h[3]!)
      let mut grpE : Array (Nat × Array (FE2 × Nat × Nat)) := #[]
      for _ in [0:g] do
        let sk := nums ls[i]!
        i := i + 1
        let mut ats : Array (FE2 × Nat × Nat) := #[]
        for _ in [0:sk[1]!] do
          let v := nums ls[i]!
          i := i + 1
          ats := ats.push (fe2 v[2]! v[3]!, v[0]!, v[1]!)
        grpE := grpE.push (sk[0]!, ats)
      let rowsA := grpE.flatMap fun gr => gr.2.map fun a => a.2.2 / 2 ^ (p + n)
      let lo := rowsA.foldl min (rowsA.getD 0 0)
      let hi := rowsA.foldl max 0
      let hb := (List.range 21).find? (fun b => lo / 2 ^ b == hi / 2 ^ b) |>.getD 20
      let mut tpl : Array (FE2 × Nat × Nat) := #[]
      let mut grp : Array (Nat × Array (Nat × Nat)) := #[]
      for gr in grpE do
        let mut ek : Array (Nat × Nat) := #[]
        for a in gr.2 do
          let r := a.2.2 / 2 ^ (p + n) % 2 ^ hb
          let key : FE2 × Nat × Nat := (a.1, a.2.1, r)
          let e := (tpl.findIdx? (· == key)).getD tpl.size
          if e == tpl.size then tpl := tpl.push key
          ek := ek.push (e, a.2.2 % 2 ^ p)
        grp := grp.push (gr.1, ek)
      strs := strs.push ⟨p, n, R, hb, lo / 2 ^ hb, tpl, grp⟩
  let nr := (hdr ls[i]!)[0]!
  i := i + 1
  let mut rest : Array EntT := #[]
  for _ in [0:nr] do
    let v := nums ls[i]!
    rest := rest.push ⟨v[0]!, v[1]!, v[2]!, fe2 v[3]! v[4]!⟩
    i := i + 1
  if rmode ≥ 1 && rest.size > 0 && pkAll rest then
    let cm : Std.HashMap Nat FE2 := rest.foldl (fun m e => m.insert (pk3 e.o e.x e.y) e.c) {}
    let get (o x y : Nat) : Option FE2 := if pk3Ok o x y then cm.get? (pk3 o x y) else none
    let isW (x : Nat) : Bool := get 3 x (2 * x) == some 1 && get 3 x (2 * x + 1) == some xF
    let paired (e : EntT) : Bool := (e.o < 4 && e.c == 1 && get e.o e.x (e.y + 1) == some xF) ||
      (e.o < 4 && e.c == xF && e.y > 0 && get e.o e.x (e.y - 1) == some 1) ||
      (e.o == 3 && (e.y == 2 * e.x || e.y == 2 * e.x + 1) && isW e.x)
    let toG := if rmode == 1 then rest else rest.filter fun e => !paired e
    let keep := if rmode == 1 then #[] else rest.filter paired
    if toG.size > 0 then
      let mut ks : Array Nat := Array.mkEmpty toG.size
      for h : q in [0:toG.size] do
        let e := toG[q]
        ks := ks.push (((((e.x / 2048) * 16 + e.o) * 2097152 + e.y) * 262144) + q)
      ks := sortNat ks
      let gl := ks.map fun k => let e := toG[k % 262144]!; (e.x / 2048 * 2048, e.o, e.x % 2048, e.y, e.c)
      gks := gks.push (mkGKL 11 gl)
    rest := keep
  else if rmode ≥ 1 && rest.size > 0 then
      let key (o x y : Nat) : Nat × Nat × Nat := (o, x, y)
      let cm : Std.HashMap (Nat × Nat × Nat) FE2 := rest.foldl (fun m e => m.insert (key e.o e.x e.y) e.c) {}
      let isW (x : Nat) : Bool := cm.get? (3, x, 2 * x) == some 1 && cm.get? (3, x, 2 * x + 1) == some xF
      let paired (e : EntT) : Bool := (e.o < 4 && e.c == 1 && cm.get? (key e.o e.x (e.y + 1)) == some xF) ||
        (e.o < 4 && e.c == xF && e.y > 0 && cm.get? (key e.o e.x (e.y - 1)) == some 1) ||
        (e.o == 3 && (e.y == 2 * e.x || e.y == 2 * e.x + 1) && isW e.x)
      let toG := if rmode == 1 then rest else rest.filter fun e => !paired e
      let keep := if rmode == 1 then #[] else rest.filter paired
      if toG.size > 0 then
        let gl := (toG.map fun e => (e.x / 2048 * 2048, e.o, e.x % 2048, e.y, e.c)).qsort fun a b =>
          a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
        gks := gks.push (mkGKL 11 gl)
      rest := keep
  let P := PT.ofClsF cls (rest ++ extra) wb
  let P := { P with cls := P.cls.map CTpl.sortSgl, rest := P.rest.sortSgl fun y => y / 2048 }
  return { P with ak := aks.map AK.sortRows, str := strs, gk := gks, bk := bks, rk := ⟨#[]⟩ }
end Lvm6.V
end ScopeLvm6VPhiLoad
section ScopeLvm6QCFinM
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm6.QK
variable {c : Ctx} {M : Mem}
noncomputable def cmF (ρ lam Y : List E2) (c X L : ℕ) : E2 :=
  ∑ x ∈ Finset.range X, ∑ l ∈ Finset.range L,
    E2V.eqAtF ρ x * E2V.eqAtF lam l * E2V.eqAtF Y (17 * x + l + c)
theorem cmF_congr (ρ lam Y : List E2) {c c' X X' L L' : ℕ} (h1 : c = c') (h2 : X = X') (h3 : L = L') :
    cmF ρ lam Y c X L = cmF ρ lam Y c' X' L' := by
  subst h1 h2 h3; rfl
def cmHd : List E2 → ℕ → E2
  | [], _ => 1
  | r :: _, a => if a = 1 then r else 1 + r
theorem eqAtF_two (ρ : List E2) (x a : ℕ) (ha : a < 2) :
    E2V.eqAtF ρ (2 * x + a) = cmHd ρ a * E2V.eqAtF ρ.tail x := by
  cases ρ with
  | nil => simp [cmHd, E2V.eqAtF]
  | cons r rs =>
    rw [E2V.eqAtF_succ, show (2 * x + a) / 2 = x by omega, List.tail_cons]
    simp only [cmHd]
    by_cases h : a = 1
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
def cmHalf (X a : ℕ) : ℕ := (X + 1 - a) / 2
theorem sum_par (g : ℕ → E2) (X : ℕ) :
    ∑ x ∈ Finset.range X, g x = ∑ x ∈ Finset.range (cmHalf X 0), g (2 * x + 0) +
      ∑ x ∈ Finset.range (cmHalf X 1), g (2 * x + 1) := by
  simp only [cmHalf, add_zero, Nat.sub_zero, Nat.add_sub_cancel]
  rcases Nat.even_or_odd' X with ⟨n, rfl | rfl⟩
  · rw [E2V.sum_range_two_mulW, Finset.sum_add_distrib, show (2 * n + 1) / 2 = n by omega,
      show 2 * n / 2 = n by omega]
  · rw [Finset.sum_range_succ, E2V.sum_range_two_mulW, Finset.sum_add_distrib,
      show (2 * n + 1 + 1) / 2 = n + 1 by omega, show (2 * n + 1) / 2 = n by omega,
      Finset.sum_range_succ]
    ring
theorem sum2_par (g : ℕ → ℕ → E2) (X L : ℕ) :
    ∑ x ∈ Finset.range X, ∑ l ∈ Finset.range L, g x l =
      ∑ x ∈ Finset.range (cmHalf X 0), ∑ l ∈ Finset.range (cmHalf L 0), g (2 * x + 0) (2 * l + 0) +
      ∑ x ∈ Finset.range (cmHalf X 0), ∑ l ∈ Finset.range (cmHalf L 1), g (2 * x + 0) (2 * l + 1) +
      (∑ x ∈ Finset.range (cmHalf X 1), ∑ l ∈ Finset.range (cmHalf L 0), g (2 * x + 1) (2 * l + 0) +
      ∑ x ∈ Finset.range (cmHalf X 1), ∑ l ∈ Finset.range (cmHalf L 1), g (2 * x + 1) (2 * l + 1)) := by
  rw [sum_par (fun x ↦ ∑ l ∈ Finset.range L, g x l) X]
  simp only [sum_par (g _) L, Finset.sum_add_distrib]
def cmW (ρ lam : List E2) (y : E2) (c a b : ℕ) : E2 :=
  cmHd ρ a * cmHd lam b * (if (a + b + c) % 2 = 1 then y else 1 + y)
theorem cmF_cons (ρ lam Y : List E2) (y : E2) (c X L : ℕ) :
    cmF ρ lam (y :: Y) c X L =
      cmW ρ lam y c 0 0 * cmF ρ.tail lam.tail Y ((17 * 0 + 0 + c) / 2) (cmHalf X 0) (cmHalf L 0) +
      cmW ρ lam y c 0 1 * cmF ρ.tail lam.tail Y ((17 * 0 + 1 + c) / 2) (cmHalf X 0) (cmHalf L 1) +
      (cmW ρ lam y c 1 0 * cmF ρ.tail lam.tail Y ((17 * 1 + 0 + c) / 2) (cmHalf X 1) (cmHalf L 0) +
      cmW ρ lam y c 1 1 * cmF ρ.tail lam.tail Y ((17 * 1 + 1 + c) / 2) (cmHalf X 1) (cmHalf L 1)) := by
  have key : ∀ a b, a < 2 → b < 2 → ∀ Xr Lr, (∑ x ∈ Finset.range Xr, ∑ l ∈ Finset.range Lr,
      E2V.eqAtF ρ (2 * x + a) * E2V.eqAtF lam (2 * l + b) *
        E2V.eqAtF (y :: Y) (17 * (2 * x + a) + (2 * l + b) + c)) =
      cmW ρ lam y c a b * cmF ρ.tail lam.tail Y ((17 * a + b + c) / 2) Xr Lr := by
    intro a b ha hb Xr Lr
    rw [cmF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eqAtF_two ρ x a ha, eqAtF_two lam l b hb, E2V.eqAtF_succ,
      show (17 * (2 * x + a) + (2 * l + b) + c) / 2 = 17 * x + l + (17 * a + b + c) / 2 by omega]
    unfold cmW
    by_cases h : (a + b + c) % 2 = 1
    · rw [if_pos (show (17 * (2 * x + a) + (2 * l + b) + c) % 2 = 1 by omega), if_pos h]
      ring
    · rw [if_neg (show ¬ (17 * (2 * x + a) + (2 * l + b) + c) % 2 = 1 by omega), if_neg h]
      ring
  rw [cmF, sum2_par (fun x l ↦ E2V.eqAtF ρ x * E2V.eqAtF lam l * E2V.eqAtF (y :: Y) (17 * x + l + c))]
  rw [key 0 0 (by norm_num) (by norm_num), key 0 1 (by norm_num) (by norm_num),
    key 1 0 (by norm_num) (by norm_num), key 1 1 (by norm_num) (by norm_num)]
theorem cmF_nil (ρ lam : List E2) (c X L : ℕ) :
    cmF ρ lam [] c X L = ltS (fpE ρ []) X * ltS (fpE lam []) L := by
  have h0 : ∀ n, E2V.eqAtF ([] : List E2) n = 1 := fun _ ↦ rfl
  rw [cmF, ltS, ltS, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [termP_fpE, termP_fpE, h0, h0, h0]
  ring
noncomputable def cmTab (ρ lam Y : List E2) (X L j : ℕ) : E2 :=
  cmF ρ lam Y (j / 4) (X + j / 2 % 2) (L + j % 2)
def cmIdx (a b c X' L' X L : ℕ) : ℕ :=
  (17 * a + b + c) / 2 * 4 + (cmHalf X' a - X / 2) * 2 + (cmHalf L' b - L / 2)
theorem cmTab_cons (ρ lam Y : List E2) (y : E2) (X L i : ℕ) :
    cmTab ρ lam (y :: Y) X L i =
      cmW ρ lam y (i / 4) 0 0 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 0 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) +
      cmW ρ lam y (i / 4) 0 1 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 0 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) +
      (cmW ρ lam y (i / 4) 1 0 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 1 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) +
      cmW ρ lam y (i / 4) 1 1 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 1 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L)) := by
  have e : ∀ a b, a < 2 → b < 2 → cmF ρ.tail lam.tail Y ((17 * a + b + i / 4) / 2)
      (cmHalf (X + i / 2 % 2) a) (cmHalf (L + i % 2) b) =
      cmTab ρ.tail lam.tail Y (X / 2) (L / 2) (cmIdx a b (i / 4) (X + i / 2 % 2) (L + i % 2) X L) := by
    intro a b ha hb
    unfold cmTab cmIdx
    have hx1 : cmHalf (X + i / 2 % 2) a ≤ X / 2 + 1 := by unfold cmHalf; omega
    have hx2 : X / 2 ≤ cmHalf (X + i / 2 % 2) a := by unfold cmHalf; omega
    have hl1 : cmHalf (L + i % 2) b ≤ L / 2 + 1 := by unfold cmHalf; omega
    have hl2 : L / 2 ≤ cmHalf (L + i % 2) b := by unfold cmHalf; omega
    generalize cmHalf (X + i / 2 % 2) a = hX at *
    generalize cmHalf (L + i % 2) b = hL at *
    generalize (17 * a + b + i / 4) / 2 = q
    exact cmF_congr _ _ _ (by omega) (by omega) (by omega)
  show cmF ρ lam (y :: Y) (i / 4) (X + i / 2 % 2) (L + i % 2) = _
  rw [cmF_cons, e 0 0 (by norm_num) (by norm_num), e 0 1 (by norm_num) (by norm_num),
    e 1 0 (by norm_num) (by norm_num), e 1 1 (by norm_num) (by norm_num)]
theorem cmIdx_lt {a b i X L : ℕ} (ha : a < 2) (hb : b < 2) (hi : i < 72) :
    cmIdx a b (i / 4) (X + i / 2 % 2) (L + i % 2) X L < 72 := by
  unfold cmIdx
  have hx1 : cmHalf (X + i / 2 % 2) a ≤ X / 2 + 1 := by unfold cmHalf; omega
  have hl1 : cmHalf (L + i % 2) b ≤ L / 2 + 1 := by unfold cmHalf; omega
  have hq : (17 * a + b + i / 4) / 2 ≤ 17 := by omega
  generalize cmHalf (X + i / 2 % 2) a = hX at *
  generalize cmHalf (L + i % 2) b = hL at *
  generalize (17 * a + b + i / 4) / 2 = q at *
  omega
theorem hs_mapB_eq {f : ℕ → BM C2} {g : ℕ → E2} : ∀ (l : List ℕ),
    (∀ i ∈ l, Hs c M (f i) fun o ↦ ev2 M o = g i) →
      Hs c M (mapB f l) fun os ↦ os.map (ev2 M) = l.map g
  | [], _ => hs_pure rfl
  | i :: l, h => hs_bind (h i (List.mem_cons_self ..)) fun o ho ↦
      hs_bind (hs_mapB_eq l fun j hj ↦ h j (List.mem_cons_of_mem _ hj)) fun os hos ↦
        hs_pure (by rw [List.map_cons, List.map_cons, ho, hos])
theorem ev2_getD_tab {l : List C2} {g : ℕ → E2} {n j : ℕ} (h : l.map (ev2 M) = (List.range n).map g)
    (hj : j < n) (z : C2) : ev2 M (l.getD j z) = g j := by
  have hl : l.length = n := by simpa using congrArg List.length h
  have h2 := congrArg (fun l' ↦ l'[j]?) h
  simp only [List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem (hl ▸ hj),
    Option.map_some, Option.some.injEq] at h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hj), Option.getD_some, h2]
def cmHdC (one : C2) : List C2 → BM (C2 × C2)
  | [] => pure (one, one)
  | r :: _ => g2One r >>= fun r1 ↦ pure (r1, r)
theorem hs_cmHdC {one : C2} (hone : ev2 M one = 1) : ∀ ρc : List C2, Hs c M (cmHdC one ρc) fun p ↦
    ev2 M p.1 = cmHd (ρc.map (ev2 M)) 0 ∧ ev2 M p.2 = cmHd (ρc.map (ev2 M)) 1
  | [] => hs_pure ⟨by simp [cmHd, hone], by simp [cmHd, hone]⟩
  | r :: _ => hs_bind (hs_g2One r) fun r1 h1 ↦ hs_pure ⟨by simp [cmHd, ev2_onePlus h1], by simp [cmHd]⟩
def cmSel (z : C2) (ws : List (C2 × C2)) (a b e : ℕ) : C2 :=
  if e % 2 = 1 then (ws.getD (2 * a + b) (z, z)).2 else (ws.getD (2 * a + b) (z, z)).1
def cmEntryG (z : C2) (ws : List (C2 × C2)) (nxt : List C2) (X L i : ℕ) : BM C2 :=
  g2Mul (cmSel z ws 0 0 (0 + 0 + i / 4)) (nxt.getD (cmIdx 0 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z)
      z >>= fun t1 ↦
    g2Mul (cmSel z ws 0 1 (0 + 1 + i / 4))
      (nxt.getD (cmIdx 0 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z) t1 >>= fun t2 ↦
    g2Mul (cmSel z ws 1 0 (1 + 0 + i / 4))
      (nxt.getD (cmIdx 1 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z) t2 >>= fun t3 ↦
    g2Mul (cmSel z ws 1 1 (1 + 1 + i / 4))
      (nxt.getD (cmIdx 1 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z) t3
def cmLevelG (z one : C2) (ρc lc : List C2) (y : C2) (X L : ℕ) (nxt : List C2) : BM (List C2) :=
  cmHdC one ρc >>= fun hr ↦ cmHdC one lc >>= fun hl ↦ g2One y >>= fun y1 ↦
    g2Mul hr.1 hl.1 z >>= fun u00 ↦ g2Mul hr.1 hl.2 z >>= fun u01 ↦
    g2Mul hr.2 hl.1 z >>= fun u10 ↦ g2Mul hr.2 hl.2 z >>= fun u11 ↦
    g2Mul u00 y1 z >>= fun w000 ↦ g2Mul u00 y z >>= fun w001 ↦
    g2Mul u01 y1 z >>= fun w010 ↦ g2Mul u01 y z >>= fun w011 ↦
    g2Mul u10 y1 z >>= fun w100 ↦ g2Mul u10 y z >>= fun w101 ↦
    g2Mul u11 y1 z >>= fun w110 ↦ g2Mul u11 y z >>= fun w111 ↦
    mapB (cmEntryG z [(w000, w001), (w010, w011), (w100, w101), (w110, w111)] nxt X L)
      (List.range 72)
theorem hs_cmLevelG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (ρc lc : List C2) (y : C2)
    (X L : ℕ) (nxt : List C2) (Y : List E2)
    (hn : nxt.map (ev2 M) = (List.range 72).map
      (cmTab (ρc.map (ev2 M)).tail (lc.map (ev2 M)).tail Y (X / 2) (L / 2))) :
    Hs c M (cmLevelG z one ρc lc y X L nxt) fun t ↦
      t.map (ev2 M) = (List.range 72).map (cmTab (ρc.map (ev2 M)) (lc.map (ev2 M)) (ev2 M y :: Y) X L) := by
  have z0 := ev2_of_zero hz
  refine hs_bind (hs_cmHdC hone ρc) fun hr hhr ↦ hs_bind (hs_cmHdC hone lc) fun hl hhl ↦
    hs_bind (hs_g2One y) fun y1 hy1 ↦
    hs_bind (hs_g2Mul _ _ z) fun u00 h00 ↦ hs_bind (hs_g2Mul _ _ z) fun u01 h01 ↦
    hs_bind (hs_g2Mul _ _ z) fun u10 h10 ↦ hs_bind (hs_g2Mul _ _ z) fun u11 h11 ↦
    hs_bind (hs_g2Mul _ _ z) fun w000 g000 ↦ hs_bind (hs_g2Mul _ _ z) fun w001 g001 ↦
    hs_bind (hs_g2Mul _ _ z) fun w010 g010 ↦ hs_bind (hs_g2Mul _ _ z) fun w011 g011 ↦
    hs_bind (hs_g2Mul _ _ z) fun w100 g100 ↦ hs_bind (hs_g2Mul _ _ z) fun w101 g101 ↦
    hs_bind (hs_g2Mul _ _ z) fun w110 g110 ↦ hs_bind (hs_g2Mul _ _ z) fun w111 g111 ↦ ?_
  set ρ := ρc.map (ev2 M)
  set lam := lc.map (ev2 M)
  have hy : ev2 M y1 = 1 + ev2 M y := ev2_onePlus hy1
  have hsel : ∀ a b k, a < 2 → b < 2 → ev2 M (cmSel z [(w000, w001), (w010, w011), (w100, w101),
      (w110, w111)] a b (a + b + k)) = cmW ρ lam (ev2 M y) k a b := by
    intro a b k ha hb
    unfold cmSel cmW
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    all_goals
      simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add, List.getD_cons_zero,
        List.getD_cons_succ]
      split_ifs
      all_goals
        first
        | rw [ev2_mul g001, ev2_mul h00, hhr.1, hhl.1, z0]; ring
        | rw [ev2_mul g000, ev2_mul h00, hhr.1, hhl.1, hy, z0]; ring
        | rw [ev2_mul g011, ev2_mul h01, hhr.1, hhl.2, z0]; ring
        | rw [ev2_mul g010, ev2_mul h01, hhr.1, hhl.2, hy, z0]; ring
        | rw [ev2_mul g101, ev2_mul h10, hhr.2, hhl.1, z0]; ring
        | rw [ev2_mul g100, ev2_mul h10, hhr.2, hhl.1, hy, z0]; ring
        | rw [ev2_mul g111, ev2_mul h11, hhr.2, hhl.2, z0]; ring
        | rw [ev2_mul g110, ev2_mul h11, hhr.2, hhl.2, hy, z0]; ring
  refine hs_mapB_eq (List.range 72) fun i hi ↦ ?_
  have hi' : i < 72 := List.mem_range.mp hi
  refine hs_bind (hs_g2Mul _ _ z) fun t1 h1 ↦ hs_bind (hs_g2Mul _ _ t1) fun t2 h2 ↦
    hs_bind (hs_g2Mul _ _ t2) fun t3 h3 ↦ hs_mono (hs_g2Mul _ _ t3) fun t4 h4 ↦ ?_
  rw [ev2_mul h4, ev2_mul h3, ev2_mul h2, ev2_mul h1, z0,
    hsel 0 0 _ (by norm_num) (by norm_num), hsel 0 1 _ (by norm_num) (by norm_num),
    hsel 1 0 _ (by norm_num) (by norm_num), hsel 1 1 _ (by norm_num) (by norm_num),
    ev2_getD_tab hn (cmIdx_lt (by norm_num) (by norm_num) hi') z,
    ev2_getD_tab hn (cmIdx_lt (by norm_num) (by norm_num) hi') z,
    ev2_getD_tab hn (cmIdx_lt (by norm_num) (by norm_num) hi') z,
    ev2_getD_tab hn (cmIdx_lt (by norm_num) (by norm_num) hi') z, cmTab_cons]
  ring
def cmTabG (z one : C2) : List C2 → List C2 → List C2 → ℕ → ℕ → BM (List C2)
  | ρc, lc, [], X, L => fpG z ρc [] >>= fun fr ↦ fpG z lc [] >>= fun fl ↦
      ltG z one fr X >>= fun r0 ↦ ltG z one fr (X + 1) >>= fun r1 ↦
      ltG z one fl L >>= fun l0 ↦ ltG z one fl (L + 1) >>= fun l1 ↦
      g2Mul r0.1 l0.1 z >>= fun p00 ↦ g2Mul r0.1 l1.1 z >>= fun p01 ↦
      g2Mul r1.1 l0.1 z >>= fun p10 ↦ g2Mul r1.1 l1.1 z >>= fun p11 ↦
      pure ((List.range 72).map fun j ↦
        if j / 2 % 2 = 1 then (if j % 2 = 1 then p11 else p10) else (if j % 2 = 1 then p01 else p00))
  | ρc, lc, y :: Y, X, L => cmTabG z one ρc.tail lc.tail Y (X / 2) (L / 2) >>= fun nxt ↦
      cmLevelG z one ρc lc y X L nxt
theorem hs_cmTabG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) :
    ∀ (Yc ρc lc : List C2) (X L : ℕ), Hs c M (cmTabG z one ρc lc Yc X L) fun t ↦
      t.map (ev2 M) = (List.range 72).map (cmTab (ρc.map (ev2 M)) (lc.map (ev2 M)) (Yc.map (ev2 M)) X L)
  | [], ρc, lc, X, L => by
    have z0 := ev2_of_zero hz
    refine hs_bind (hs_fpG hz ρc []) fun fr hfr ↦ hs_bind (hs_fpG hz lc []) fun fl hfl ↦
      hs_bind (hs_ltG hz hone fr X) fun r0 hr0 ↦ hs_bind (hs_ltG hz hone fr (X + 1)) fun r1 hr1 ↦
      hs_bind (hs_ltG hz hone fl L) fun l0 hl0 ↦ hs_bind (hs_ltG hz hone fl (L + 1)) fun l1 hl1 ↦
      hs_bind (hs_g2Mul _ _ z) fun p00 g00 ↦ hs_bind (hs_g2Mul _ _ z) fun p01 g01 ↦
      hs_bind (hs_g2Mul _ _ z) fun p10 g10 ↦ hs_bind (hs_g2Mul _ _ z) fun p11 g11 ↦ hs_pure ?_
    rw [List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply, cmTab, List.map_nil, cmF_nil]
    rw [hfr] at hr0 hr1
    rw [hfl] at hl0 hl1
    simp only [List.map_nil] at hr0 hr1 hl0 hl1
    split_ifs with h1 h2 h2
    · rw [ev2_mul g11, hr1.1, hl1.1, z0, add_zero, h1, h2]
    · rw [ev2_mul g10, hr1.1, hl0.1, z0, add_zero, h1, show j % 2 = 0 by omega, add_zero]
    · rw [ev2_mul g01, hr0.1, hl1.1, z0, add_zero, show j / 2 % 2 = 0 by omega, h2, add_zero]
    · rw [ev2_mul g00, hr0.1, hl0.1, z0, add_zero, show j / 2 % 2 = 0 by omega,
        show j % 2 = 0 by omega, add_zero, add_zero]
  | y :: Y, ρc, lc, X, L =>
    hs_bind (hs_cmTabG hz hone Y ρc.tail lc.tail (X / 2) (L / 2)) fun nxt hn ↦
      hs_cmLevelG hz hone ρc lc y X L nxt _ (by rw [hn, List.map_tail, List.map_tail])
theorem cMW_eqG (M r s X : ℕ) (hX : 17 * X ≤ 2 ^ r) (lam ρ pt : List E2) :
    ∑ i ∈ Finset.range 17 ×ˢ Finset.range X, E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ r * s) M) pt =
    E2V.eqAtF ((pt.take M).drop r) s * cmTab ρ lam ((pt.take M).take r) X 17 0 := by
  rw [show cmTab ρ lam ((pt.take M).take r) X 17 0 =
    cmF ρ lam ((pt.take M).take r) 0 X 17 from rfl, cmF, Finset.mul_sum, Finset.sum_product,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hx' := Finset.mem_range.mp hx
  have hl' := Finset.mem_range.mp hl
  have hlt : 17 * x + l < 2 ^ r := by omega
  rw [eqPt_comm, eqPt_bitsF, show 17 * x + l + 2 ^ r * s = 2 ^ r * s + (17 * x + l) by ring,
    eqAtF_aligned (m := r) (Nat.mul_mod_right _ _) hlt, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r),
    add_zero]
  ring
end Lvm6.QC
end ScopeLvm6QCFinM
end
section
section ScopeLvm6XDescTr0
set_option autoImplicit false
namespace Lvm6.X
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
theorem sizeIR_foldsIR (h : ℕ) : ∀ m j (bf ch : ℕ → ℕ), sizeIR (foldsIR h m j bf ch) = 1 + 197 * j
  | _, 0, _, _ => by simp [foldsIR, sizeIR, blkSteps]
  | m, j + 1, bf, ch => by
    simp only [foldsIR, sizeIR, sizeIR_foldIR, sizeIR_foldsIR h m j]
    ring
theorem sizeIR_wrsIR : ∀ l : List (ℕ × ℕ), sizeIR (wrsIR l) = 1 + 12 * l.length
  | [] => by simp [wrsIR, sizeIR, blkSteps]
  | (a, v) :: l => by
    simp only [wrsIR, wrIR, sizeIR, sizeIR_sIR, sSize, sizeIR_wrsIR l, List.length_cons]
    ring
theorem sizeIR_tabsIR (j m tb tS : ℕ) (bf : ℕ → ℕ) : ∀ n, sizeIR (tabsIR j m tb tS bf n) = 1 + 50 * n
  | 0 => by simp [tabsIR, sizeIR, blkSteps]
  | n + 1 => by
    simp only [tabsIR, sizeIR, sizeIR_tabsIR j m tb tS bf n, sizeIR_wrsIR, tabL, List.length_cons,
      List.length_nil]
    ring
end Lvm6.X
end ScopeLvm6XDescTr0
section ScopeLvm6XDescLv
set_option autoImplicit false
namespace Lvm6.X
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Classical in
noncomputable def sbList (M₀ : Mem) (N ℓ d tS r : ℕ) (C : ℕ → ℕ → BF64) : List ℕ :=
  ((List.range (2 ^ ℓ)).filter fun j ↦ decide (∀ q < tbOcc M₀ tS r,
    fwdRun ptK N ℓ (fun x ↦ if x < d + 1 then C q x else 0) j =
      rdK M₀ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j))).take (d + 3)
noncomputable def colsL (M₀ : Mem) (N ℓ d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) : ℕ → ℕ → ℕ → BF64
  | 0 => C₀
  | r + 1 => fun q x ↦ fd1 N ℓ (sbList M₀ N ℓ d tS r (colsL M₀ N ℓ d tb tS C₀ r)) (ysF M₀ tb r q) x
def ColsAt (M : Mem) (colB str d nc : ℕ) (C : ℕ → ℕ → BF64) : Prop :=
  ∀ q < nc, ∀ x < d + 1, rdK M (colB + str * q + x) = C q x
def QL (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ) (r : ℕ) (s : St) : Prop :=
  ColsAt s.M colB str d (nc r) (colsL M₀ N ℓ d tb tS C₀ r) ∧ ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x
theorem heapPred_QL (M₀ : Mem) {N ℓ B colB str d tb tS : ℕ} (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ)
    (hc : regs ≤ colB) (r : ℕ) : HeapPred (QL M₀ N ℓ B colB str d tb tS C₀ nc r) := by
  intro s s' _ _ he ⟨h1, h2⟩
  refine ⟨fun q hq x hx ↦ ?_, fun x hx hxB ↦ (he x hx).trans (h2 x hx hxB)⟩
  rw [← h1 q hq x hx]
  simp only [rdK]
  rw [he _ (le_trans hc (by omega))]
theorem sbSpec_eq_sbList {M M₀ : Mem} {N ℓ colB str d tS r : ℕ} {C : ℕ → ℕ → BF64}
    (hb : tbBase M tS r = tbBase M₀ tS r) (ho : tbOcc M tS r = tbOcc M₀ tS r)
    (hw : ∀ q < tbOcc M₀ tS r, ∀ j < 2 ^ ℓ, rdK M (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) =
      rdK M₀ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j))
    (hc : ColsAt M colB str d (tbOcc M₀ tS r) C) :
    sbSpec M N ℓ colB str d tS r = sbList M₀ N ℓ d tS r C := by
  rw [sbSpec_eq, sbList]
  refine congrArg (List.take (d + 3)) (List.filter_congr fun j hj ↦ decide_eq_decide.2 ?_)
  have hj' : j < 2 ^ ℓ := List.mem_range.1 hj
  simp only [GoodB, encRow, hb, ho]
  refine forall₂_congr fun q hq ↦ ?_
  rw [hw q hq j hj']
  have e : (fun x ↦ if x < d + 1 then rdK M (colB + str * q + x) else 0) =
      (fun x ↦ if x < d + 1 then C q x else 0) := by
    funext x
    split_ifs with h
    · exact hc q hq x h
    · rfl
  rw [e]
def GrpOK (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ) (sz : ℕ) (g : GroupX)
    (r : ℕ) : Prop :=
  ∃ K, g.sb = sbIR N ℓ B colB str d tS K ∧ g.ld = ldF tb B ℓ ∧ g.m = d + 3 ∧ K < 2 ^ 64 ∧
    colB + str * g.n < 2 ^ 64 ∧ colB + str * g.n ≤ sz ∧ r + g.nr < 2 ^ 64 ∧
    ∀ j < g.nr, tS + 2 * (r + j) + 1 < B ∧ tb + 2 * (r + j) + 2 ≤ B ∧ tbOcc M₀ tS (r + j) ≤ K ∧
      tbOcc M₀ tS (r + j) ≤ nc (r + j) ∧ nc (r + j) ≤ g.n ∧ nc (r + (j + 1)) ≤ g.n ∧
      tbOcc M₀ tb (r + j) ≤ 4096 ∧
      (∀ q < tbOcc M₀ tS (r + j), ∀ p < 2 ^ ℓ, regs ≤ tbBase M₀ tS (r + j) + q + tbOcc M₀ tS (r + j) * p ∧
        tbBase M₀ tS (r + j) + q + tbOcc M₀ tS (r + j) * p < B) ∧
      (∀ q < g.n, regs ≤ tbBase M₀ tb (r + j) + q ∧
        ∀ p < 2 ^ ℓ, tbBase M₀ tb (r + j) + q + tbOcc M₀ tb (r + j) * p < B) ∧
      (sbList M₀ N ℓ d tS (r + j) (colsL M₀ N ℓ d tb tS C₀ (r + j))).length = d + 3
theorem groupSem_L (I : Array Word) {N ℓ B colB str d tb tS : ℕ} (M₀ : Mem) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ)
    {sz : ℕ} (g : GroupX) (r : ℕ) (hN : N ≤ 64) (hN1 : 1 ≤ N) (hℓN : ℓ ≤ N) (hB : regs ≤ B)
    (hE : fdEnd B ℓ < 2 ^ 64) (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 3 ≤ 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB)
    (hstr : 2 ^ ℓ ≤ str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (hg : GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r) :
    GroupSem I N ℓ B colB str M₀ (fun r ↦ sbList M₀ N ℓ d tS r (colsL M₀ N ℓ d tb tS C₀ r))
      (fun r ↦ ysF M₀ tb r) (QL M₀ N ℓ B colB str d tb tS C₀ nc) sz g r := by
  obtain ⟨K, hsb, hld, hgm, hK, h64, hsz, hr64, hR⟩ := hg
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have eS : sA B = B + 4096 := rfl
  refine ⟨h64, hsz, hr64, fun j hj ↦ by rw [hgm]; exact (hR j hj).2.2.2.2.2.2.2.2.2, by omega,
    fun j _ x hx ↦ List.mem_range.1 (List.mem_filter.1 (List.mem_of_mem_take hx)).1,
    by rw [hsb]; exact wf_sbIR .., by rw [hsb]; exact allBelow_sbIR .., by rw [hld]; exact wf_ldF ..,
    by rw [hld]; exact allBelow_ldF .., ?_, ?_, ?_⟩
  ·
    rintro j hj s ⟨⟨hC, h0⟩, hRd⟩ hM hsz'
    obtain ⟨t1, -, hK', hnc, hncn, -, -, hWd, -, -⟩ := hR j hj
    rw [hsb]
    have hb : tbBase s.M tS (r + j) = tbBase M₀ tS (r + j) := by
      simp only [tbBase]; rw [h0 _ (le_trans htS (by omega)) (by omega)]
    have ho : tbOcc s.M tS (r + j) = tbOcc M₀ tS (r + j) := by
      simp only [tbOcc]; rw [h0 _ (le_trans htS (by omega)) (by omega)]
    have hok := sbIR_okW I (N := N) (ℓ := ℓ) (B := B) (colB := colB) (str := str) (d := d) (tS := tS) (K := K)
      (r := r + j) s.M hN hN1 hℓN hB hE hNN hd hK (by rw [ho]; exact hK')
      ⟨le_trans htS (by omega), Or.inl (by omega)⟩ ⟨le_trans htS (by omega), Or.inl (by omega)⟩ (by omega)
      (fun q hq p hp ↦ by
        rw [ho] at hq
        rw [hb, ho]
        obtain ⟨a1, a2⟩ := hWd q hq p hp
        exact ⟨⟨a1, Or.inl (by omega)⟩, by omega⟩)
      (fun q hq ↦ by
        rw [ho] at hq
        have hm : str * (q + 1) ≤ str * g.n := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at hm
        exact ⟨fun x hx ↦ ⟨le_trans hB (by omega), Or.inr (by omega)⟩, by omega⟩)
    have e := sbSpec_eq_sbList (N := N) (colB := colB) (str := str) (d := d)
      (C := colsL M₀ N ℓ d tb tS C₀ (r + j)) hb ho
      (fun q hq p hp ↦ by
        obtain ⟨a1, a2⟩ := hWd q hq p hp
        simp only [rdK]; rw [h0 _ a1 a2])
      (fun q hq x hx ↦ hC q (by omega) x hx)
    rw [e] at hok
    exact hok s ⟨hRd, fun _ _ _ ↦ rfl⟩ hM hsz'
  ·
    intro j hj q hq
    obtain ⟨-, t2, -, -, -, -, hocc, -, hL, -⟩ := hR j hj
    obtain ⟨a1, a2⟩ := hL q hq
    rw [hld]
    exact ldF_ok I M₀ htb t2 hocc a1 a2 hE
  ·
    rintro j hj s s' ⟨_, h0⟩ ⟨-, -, -, hcols, hfr⟩
    obtain ⟨-, -, -, -, -, hn1, -⟩ := hR j hj
    refine ⟨fun q hq x hx ↦ ?_, fun x hx hxB ↦ (hfr x hx (Or.inl hxB)).trans (h0 x hx hxB)⟩
    rw [hcols q (by omega) x (by omega)]
    rfl
def GrpsOK (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ) (sz : ℕ) :
    List GroupX → ℕ → Prop
  | [], _ => True
  | g :: gs, r => GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r ∧ GrpsOK M₀ N ℓ B colB str d tb tS C₀ nc sz gs (r + g.nr)
theorem groupsSem_L (I : Array Word) {N ℓ B colB str d tb tS : ℕ} (M₀ : Mem) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ)
    {sz : ℕ} (hN : N ≤ 64) (hN1 : 1 ≤ N) (hℓN : ℓ ≤ N) (hB : regs ≤ B)
    (hE : fdEnd B ℓ < 2 ^ 64) (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 3 ≤ 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB)
    (hstr : 2 ^ ℓ ≤ str) (htb : regs ≤ tb) (htS : regs ≤ tS) :
    ∀ (gs : List GroupX) (r : ℕ), GrpsOK M₀ N ℓ B colB str d tb tS C₀ nc sz gs r →
      GroupsSem I N ℓ B colB str M₀ (fun r ↦ sbList M₀ N ℓ d tS r (colsL M₀ N ℓ d tb tS C₀ r))
        (fun r ↦ ysF M₀ tb r) (QL M₀ N ℓ B colB str d tb tS C₀ nc) sz gs r
  | [], _, _ => trivial
  | g :: gs, r, ⟨h1, h2⟩ =>
    ⟨groupSem_L I M₀ C₀ nc g r hN hN1 hℓN hB hE hNN hd hcol hstr htb htS h1,
      groupsSem_L I M₀ C₀ nc hN hN1 hℓN hB hE hNN hd hcol hstr htb htS gs (r + g.nr) h2⟩
end Lvm6.X
end ScopeLvm6XDescLv
section ScopeLvm6NodeDeploy
set_option autoImplicit false
namespace Lvm6.Node.Dep
section Consts
open Lvm.Typed
def sbC : ℕ := 0
def pbC : ℕ := 2 ^ 19
def sgC : ℕ := 2 ^ 19 + 2 ^ 11
def ksC : ℕ := 2 ^ 20
def xsC : ℕ := ksC
def ysC : ℕ := ksC + 2 ^ 15
def mdC : ℕ := ksC + 2 ^ 15 + 2 ^ 13
def zC : ℕ := 2 ^ 20 + 2 ^ 18
def X0 : ℕ := 2 ^ 20 + 2 ^ 18 + 2 ^ 16
def qtC : ℕ := X0
def bbC : ℕ := X0 + 2 ^ 13
def obC : ℕ := X0 + 2 * 2 ^ 13
def hdC : ℕ := X0 + 4 * 2 ^ 13 + 2 ^ 11
def ccbC : ℕ := X0 + 5 * 2 ^ 13
def nK : ℕ := X0 + 6 * 2 ^ 13
def ksT : Lvm6.KSP.KSTgt :=
  ⟨2 ^ 21 + 224 * 2 ^ 12, 2 ^ 21 + 200 * 2 ^ 12, 2 ^ 12, 2 ^ 10, 3072, 3584, 2953⟩
def ksCD : Lvm6.KSP.KSCells := ⟨xsC, ysC, ysC + 4 * 2 ^ 10, mdC, 17, 912, 10, 4, 449, 10, 400, 9⟩
def ksP : Lvm6.KSP.KSParams := ksT.params ksCD
def ksWOf (lay : Lay) : ℕ → ℕ := Lvm6.KSP.ksWOf ksP lay
def regW6 (tgt : YReg → ℕ) (lay : Lay) (s : YSrc) (y : ℕ) : ℕ :=
  match lay.yregs.find? fun r ↦ r.src == s && decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log) with
  | some r => tgt r + (y - r.base)
  | none => 0
end Consts
section CC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6 Lvm6.QK Lvm6.QC
def hdrLaneC (l : ℕ) : Cell := kc (11 + l)
def sflatBgOf (lay : Lvm.Typed.Lay) : ℕ := (((lay.yregs.filter fun r ↦ r.src == .sflat).head?).map (·.base)).getD 0
def sigBgOf (lay : Lvm.Typed.Lay) : ℕ := (((lay.yregs.filter fun r ↦ r.src == .sigma).head?).map (·.base)).getD 0
end CC
section Cells
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (Layout6 qlink6 opensP17 qsig6)
def sigI : SigIn :=
  ⟨pbC + 1, pbC + 11, pbC + 7, pbC + 18, hdC, sgC, mdC, ysC, ysC + 4 * 430, ysC + 4 * 447, ysC + 4 * 448,
    obC, obC + 18, obC + 274, obC + 284, obC + 3476, obC + 4540, obC + 4820, obC + 4796, obC + 4804, obC + 4812,
    xsC, 18⟩
def powAnsOf (P : List Lvm6.Q.PE6) : List (ℕ × ℕ) :=
  let A := (Lvm6.Q.offsL P 1).toArray
  let PA := P.toArray
  (List.range P.length).filterMap fun i ↦ match (PA.getD i default).k with
    | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLaneF A PA P.length i, g) else none
    | _ => none
def gateC : Cell := kc (pbC + 1)
def tiOf (lay : Lay) : Lvm6.Ty.TInst6 := ⟨toProgram 0 0 (pure ()), lay, id, ksWOf lay, id, id, fun _ ↦ 0⟩
end Cells
end Lvm6.Node.Dep
end ScopeLvm6NodeDeploy
end
