import PackedBundle0235
import Lvm6PhiStrF
import PackedBundle0171Part2
import PackedBundle0212
import PackedBundle0224
import PackedBundle0183Part1
import PackedBundle0204
import Lvm6MultiaffBase
import PackedBundle0183

section ScopeLvm6VPhiLoad
-- New for lvm6 (ST-4, STARTUP2 P4): the embedded class table's reader. Untrusted: `phiChk` checks whatever it decodes.




/-!
# Reading the embedded class table

The exporter's `.cls` (PHICLS 3) is embedded as lowercase hex (`Lvm6DataPhi`, format PHB 1, `phb.py`):
`varint 0x5048`, `varint 1`; a dictionary (`varint D`, then `D` little-endian 8-byte words); `varint L` lines, each
`varint n` and `n` tokens (`4k + 1`: keyword `k`; `4v`: the number `v`; `4d + 2`: dictionary word `d`).
`PT.ofHex` decodes with index loops (no `StateT`, no `Except`) and builds the table as the bench's `loadPT` does
(`PT.ofLines`, `restH`). No proof: a wrong byte makes `phiChk` false.
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- Keyword `k`'s token value (`0 PHICLS 1 WB 2 CLASSES 3 CLASS 4 LOOPS 5 LOOP 6 GATHERS 7 GATHER 8 SRUNS 9 SRUN
10 REST 11 END`). -/
def kwTok (k : Nat) : Nat := 4611686018427387904 + k

/-- Whether a line starts with keyword `k`. -/
def isKw (l : Array Nat) (k : Nat) : Bool := l.getD 0 0 == kwTok k

/-- A hex digit's value (`0` for any other byte). -/
@[inline] def hexNib (c : UInt8) : UInt8 :=
  if c ≤ 57 then c - 48 else c - 87

/-- `hexToBytes`'s loop (tail-recursive on the bytes left). -/
def hexGo (u : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | fuel + 1, k, out => hexGo u fuel (k + 2) (out.push (hexNib (u.get! k) * 16 + hexNib (u.get! (k + 1))))

/-- **Bytes of lowercase hex** (one tail-recursive pass). -/
def hexToBytes (s : String) : ByteArray :=
  let u := s.toUTF8
  hexGo u (u.size / 2) 0 (ByteArray.emptyWithCapacity (u.size / 2))

/-- A LEB128 varint at `i`: (value, next index). -/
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

/-- A little-endian 8-byte word at `i`. -/
@[inline] def rdW64 (b : ByteArray) (i : Nat) : Nat := Id.run do
  let mut v : UInt64 := 0
  for k in [0:8] do
    v := v ||| ((b.get! (i + k)).toUInt64 <<< (8 * k).toUInt64)
  return v.toNat

/-- The token loop of `phbLines`: varint bytes from `i` (`v`, `sh` the varint so far), `left` tokens left in the
line `l`; tail-recursive on `fuel` (the bytes left), so its scalars stay unboxed. -/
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

/-- **The lines of a PHB 1 byte string** (keywords as `kwTok`). SU2: one tail-recursive pass over the token
bytes, varints in `UInt64` (no `Nat` powers; a varint past 64 bits wraps, which `phiChk` rejects). -/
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

/-- The bench's `mkGK` (a gather kind from loop lines). -/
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

/-- The bench's `recogBits`. -/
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

/-! ## SU2: packed keys

`(o, x, y)` with `o < 16`, `x < 2^20`, `y < 2^21` packs into `o·2^41 + x·2^21 + y` (a scalar `Nat`), with an entry
index `< 2^18` below it for sorting (`< 2^63`). Each fast builder checks the bounds and otherwise falls back to the
reference (`mkCov`, `mkRCov`, …). -/

/-- The packed `(o, x, y)`. -/
@[inline] def pk3 (o x y : Nat) : Nat := (o * 1048576 + x) * 2097152 + y

/-- The packing applies (`o < 16`, `x < 2^20`, `y < 2^21`). -/
@[inline] def pk3Ok (o x y : Nat) : Bool := o < 16 && x < 1048576 && y < 2097152

/-- One LSD radix pass on the 11-bit digit at `sh` (stable). -/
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

/-- **Sort an array of naturals below `2^64`** (LSD radix on 11-bit digits for large arrays, `qsort` below 4096 or
for a larger maximum). -/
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

/-- The first position in `[lo, hi)` of the sorted `ks` whose entry is `≥ t` (bisection, `fuel` steps). -/
def lowerB (ks : Array Nat) (t : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let m := (lo + hi) / 2
      if ks[m]! < t then lowerB ks t fuel (m + 1) hi else lowerB ks t fuel lo m
    else lo

/-- In the sorted `key·2^18 + index` array `ks`: the index of the last entry with key `key` (as a `HashMap` built
in index order would keep it). -/
def lastOf (ks : Array Nat) (key : Nat) : Option Nat :=
  let p := lowerB ks ((key + 1) * 262144) 64 0 ks.size
  if p == 0 then none else
    let k := ks[p - 1]!
    if k / 262144 == key then some (k % 262144) else none

/-- The distinct values of `a`, sorted. -/
def sortDedup (a : Array Nat) : Array Nat := Id.run do
  let s := sortNat a
  let mut out : Array Nat := Array.mkEmpty s.size
  for h : j in [0:s.size] do
    if j == 0 || s[j] != s[j - 1]! then out := out.push s[j]
  return out

/-- `x`'s index in the sorted distinct `a`. -/
@[inline] def idxOfS (a : Array Nat) (x : Nat) : Nat := lowerB a x 64 0 a.size

/-- A lookup table for the sorted distinct `a`: dense (`x - a[0]` ↦ index) when the range is small, else
bisection. -/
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

/-- **`mkCov` on presorted keys** `ks` (`pk3 o x y · 2^18 + i`, sorted) of the entries `es`: the same pairs and
singles; the slot and word tables sorted (not in order of first use), groups by sorting. Same cover up to the
order of the tables and groups. -/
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
    -- the edges of a bucket are in `(x, y)` order: slots are runs; words sorted once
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

/-- The sorted packed keys of `es` (`pk3 o x y · 2^18 + i`). -/
def pkSort (es : Array EntT) : Array Nat := Id.run do
  let mut ks : Array Nat := Array.mkEmpty es.size
  for h : i in [0:es.size] do
    let e := es[i]
    ks := ks.push (pk3 e.o e.x e.y * 262144 + i)
  return sortNat ks

/-- Every entry packs, and there are fewer than `2^18`. -/
def pkAll (es : Array EntT) : Bool := es.size < 262144 && es.all fun e => pk3Ok e.o e.x e.y

/-- **`mkRCov`, packed** (the reference when an entry does not pack): one sort; the `W` lookups by bisection. -/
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

/-- `recogBitsL` on sorted packed keys `((o·2^12 + i)·4 + d)·2^21 + w` (the reference when an entry does not pack). -/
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

/-- **`PT.ofCls`, packed** (`mkRCovF`). -/
def PT.ofClsF (cls : Array Lvm6.Phi.PCls) (rest : Array EntT) (wb : ℕ) : PT :=
  let cs := cls.map fun k =>
    let part (d : ℕ) : Array EntT := (k.tpl.toArray.filter (·.d == d)).map fun e => ⟨e.o, e.i, e.w, e.c⟩
    (⟨k.g.xb, k.g.a, k.g.yb, k.g.b, k.g.n, (if k.g.n ≤ 1 then 0 else Nat.log2 (k.g.n - 1) + 1),
      mkRCovF (part 0) true, mkRCovF (part 1) false, mkRCovF (part 2) false⟩ : CTpl)
  ⟨cs, mkRCovF rest (wb == 0), #[], #[], #[], #[], ⟨#[]⟩⟩

/-- PHIV7: a line's sort key for `AK.rowW2`: fixed lines by `(o, y)`, then strided lines by `(ek, o, y)` (equal high
word parts end up adjacent). Packed, so lexicographic only for `o < 1024`, `y < 2^21`; past that the grouping is
still correct, only less effective. -/
def aeKey (t : AE) : Nat := ((if t.fx then 0 else 1 + t.ek) * 1024 + t.o) * 2097152 + t.y

/-- PHIV7: each row's lines sorted by group (`AK.rowW2` flushes once per group). Only permutes `AK.ents`. -/
def AK.sortRows (k : AK) : AK :=
  { k with rows := k.rows.map fun r => (r.1, r.2.qsort fun s t => aeKey s < aeKey t) }

/-- PHIV7: a cover's singles sorted by `(o, key y)` (`sglSumK` flushes once per group), ties by `(y, x)` (few
distinct keys: no long runs of equal keys for `qsort`). Only permutes the entries. -/
def RCov.sortSgl (key : Nat → Nat) (rc : RCov) : RCov :=
  { rc with fc := { rc.fc with sgl := rc.fc.sgl.qsort fun s t =>
    s.o < t.o || (s.o == t.o && (key s.y < key t.y || (key s.y == key t.y &&
      (s.y < t.y || (s.y == t.y && s.x < t.x))))) } }

/-- PHIV7: a class's singles sorted: `t0`, `t1` by `(o, y % 2)`, `t2` by `(o, y / 2048)`. -/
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

/-- **The class table of a `.cls`'s lines** (the bench's `loadPT`, `restH`). -/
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
      -- ST-4: a class `CTpl.okB` rejects (e.g. a one-word block, `b = 0`) is expanded into the rest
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
  -- PHIV3: `LOOPS m` (PHICLS 2): per loop with strided entries `LOOP blk xb l nc D d_1 … d_D t`, then `t` lines
  -- `o r w c0 c1 ss_1 … ss_D`; grouped per `(ss_1, ss_2)` into `strLoopF` runs (`D ≤ 2`).
  let mut intervals : Array (Nat × Nat) := #[]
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
  -- PHIV3: `GATHERS g` (PHICLS 3, LAY4's lever G): per loop `GATHER blk xb l nc t`, then `t` lines `o r j y c0 c1`
  -- (slot `xb + r·2^l + j`, word `y`); one gather kind per loop, rows per `(r, o)`, columns per word.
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
      -- PHIV4: the loop's lines `(x₀, o, j, y, c)`, rows per consecutive `(x₀, o)` (`mkGK`)
      let mut gl : Array (Nat × Nat × Nat × Nat × FE2) := #[]
      for _ in [0:t] do
        let v := nums ls[i]!
        i := i + 1
        gl := gl.push (xb + v[1]! * 2 ^ l, v[0]!, v[2]!, v[3]!, fe2 v[4]! v[5]!)
      gks := gks.push (mkGKL l gl)
  -- PHIV5: `SRUNS m` (LAY5, STR's explicit runs): per run `SRUN p n R g`, then `g` groups `s k`, each with `k` atom
  -- lines `o x₀ c0 c1`: entries `(c, o, x₀ + 2^p·j, s + R·j)`, `j < 2^n`. Factored as `SRunF` (a hint): template rows
  -- `x₀ / 2^(p+n)` in one aligned block of `2^hb`, atoms `(template, x₀ % 2^p)`.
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
      -- A pair of adjacent output words with coefficients 1 and X
      -- is exactly a W interval. Keep the general path for all other runs.
      if rmode == 2 && p == 0 && n ≤ 20 && R == 2 && grpE.size == 2 then
        let (y0, a0) := grpE[0]!
        let (y1, a1) := grpE[1]!
        if a0.size == 1 && a1.size == 1 then
          let x := a0[0]!.2.2
          if y0 == 2*x && y1 == 2*x+1 && a0[0]! == ((1 : FE2), 3, x) &&
              a1[0]! == (xF, 3, x) && x % (2^n) == 0 then
            intervals := intervals.push (x, x + 2^n)
            continue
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
  -- PHIV5 (`rmode` 1): the `REST` entries as one gather kind with `l = 11` (rows `(x / 2^11, o)`), not the cover;
  -- (`rmode` 2): only the entries the cover would leave single (not a `(1, X)` pair at words `y, y + 1`, not a `W` run)
  if rmode ≥ 1 && rest.size > 0 && pkAll rest then
    -- SU2: the reference's step on packed keys (`pk3`), the gather rows sorted on `(x / 2^11, o)` keys
    let cm : Std.HashMap Nat FE2 := rest.foldl (fun m e => m.insert (pk3 e.o e.x e.y) e.c) {}
    let get (o x y : Nat) : Option FE2 := if pk3Ok o x y then cm.get? (pk3 o x y) else none
    let isW (x : Nat) : Bool := get 3 x (2 * x) == some 1 && get 3 x (2 * x + 1) == some xF
    let paired (e : EntT) : Bool := (e.o < 4 && e.c == 1 && get e.o e.x (e.y + 1) == some xF) ||
      (e.o < 4 && e.c == xF && e.y > 0 && get e.o e.x (e.y - 1) == some 1) ||
      (e.o == 3 && (e.y == 2 * e.x || e.y == 2 * e.x + 1) && isW e.x)
    let mut toG : Array EntT := if rmode == 1 then rest else rest.filter fun e => !paired e
    let keep := if rmode == 1 then #[] else rest.filter paired
    -- Expand short strided runs into the same gather as the singleton rows.
    -- The startup circuit check still checks every expanded entry.
    if rmode == 2 then
      let mut longRuns : Array SRunF := #[]
      for run in strs do
        if run.p + run.n ≤ 4 then
          for (c,o,x,y) in run.ents do
            toG := toG.push ⟨o,x,y,c⟩
        else
          longRuns := longRuns.push run
      strs := longRuns
    if toG.size > 0 then
      let radix := max 262144 toG.size
      let mut ks : Array Nat := Array.mkEmpty toG.size
      for h : q in [0:toG.size] do
        let e := toG[q]
        ks := ks.push (((((e.x / 2048) * 16 + e.o) * 2097152 + e.y) * radix) + q)
      ks := sortNat ks
      let gl := ks.map fun k => let e := toG[k % radix]!; (e.x / 2048 * 2048, e.o, e.x % 2048, e.y, e.c)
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
  -- PHIV7: the singles sorted for the grouped sums of `PT.evalW7` (`CTpl.val2`, `rsumK`)
  let P := { P with cls := P.cls.map CTpl.sortSgl, rest := P.rest.sortSgl fun y => y / 2048 }
  -- Joining adjacent intervals preserves every entry and its multiplicity.
  let mut wr := P.rest.wr
  for (x,y) in intervals.qsort (fun a b => a.1 < b.1) do
    match wr.back? with
    | some (s,e) => if e == x then wr := wr.pop.push (s,y) else wr := wr.push (x,y)
    | none => wr := wr.push (x,y)
  let P := { P with rest := { P.rest with wr := wr } }
  return { P with ak := aks.map AK.sortRows, str := strs, gk := gks, bk := bks, rk := ⟨#[]⟩ }


/-- **The embedded class table from its hex.** -/
def PT.ofHex (s : String) : PT := PT.ofLines (phbLines (hexToBytes s))

end Lvm6.V

end ScopeLvm6VPhiLoad

section ScopeLvm6VTwF
-- New for lvm6 (WP V1c): the fast decision `F` of `prog6` assembled from the phase twins, and `F = F6`.
-- The deployed phases: `commit6`, K2's `treeProgS6`, SPH's `spongePhase6`, Y1's `typedPhase6` at an instance map (fast: PHIV's factored region claims, `fTypedPhase6X`),
-- ASM's `batchJ` and `ringPhase6`, W1's `whirP`. The fast typed phase evaluates `Φ_Q` with PHIV's `PT.eval`, which
-- `ptCheck` licenses (`phiOk_pt`); the fast opening needs the batched claim multiaffine (`tw_whirP`'s `hma`), here
-- a hypothesis on the phases (`MAOK`: the same facts W1's `openSpecD` asks).
-- C1 (2026-11-23): `MAOK` restated over S's `Multiaffine sh.M` (MA's theorems; `MAW` was unprovable: no `padD`, tails
-- of every length); the twins take `sh.M = P17.M` (PORT17 L1; was `P18.M`) and read the opening's hypothesis by
-- `Whir.MA_w₀` (`tw_whirPw`).








/-!
# The fast decision `F`

* `retAll_replayP`, **`tw_bindRA`** (a bind whose first value carries a `RetAll` property of the program).
* `MAW c` (W1's `MA 24` of the rotated weight; no longer used); **`MAOK inst`**: every phase's claims are
  multiaffine on `sh.M` variables (S's `Multiaffine`), and the ring phase keeps it.
* `phasesV inst` = `phases6 (typedPhase6 · (inst ·)) ringPhase6 whirP`.
* `fRest6`, `fProg6`; **`tw_prog6`**: `TwinF id (prog6 (phasesV inst) sh vk x) (fProg6 …)`.
* **`F`**, **`F_eq`**: `F … π acc = F6 (phasesV inst) sh vk π acc`, so `VS6` with `F` is `VSasm` (`F_VS`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## Binds with a property of the specification's value -/

theorem retAll_replayP {α : Type} {Q : α → Prop} :
    ∀ (p : VerifierProgram α) (tr : List Val) (r : α × List Val), RetAll Q p → replayP p tr = some r → Q r.1 := by
  intro p
  induction p with
  | ret a =>
    intro tr r hQ h
    have e : replayP (VerifierProgram.ret a) tr = some (a, tr) := rfl
    rw [e] at h
    cases h
    exact hQ
  | fail => intro tr r _ h; rw [replayP_fail] at h; cases h
  | grind g k _ =>
    intro tr r _ h
    have e : ∀ tr', replayP (VerifierProgram.grind g k : VerifierProgram α) tr' = none := fun tr' => by
      cases tr' <;> rfl
    rw [e] at h; cases h
  | read k ih =>
    intro tr r hQ h
    rcases tr with _ | ⟨v, tr⟩
    · cases h
    · cases v with
      | e x => exact ih x tr r (hQ x) h
      | _ => cases h
  | sample k ih =>
    intro tr r hQ h
    rcases tr with _ | ⟨v, tr⟩
    · cases h
    · cases v with
      | c x => exact ih x tr r (hQ x) h
      | _ => cases h
  | commit ht w k ih =>
    intro tr r hQ h
    rcases tr with _ | ⟨v, tr⟩
    · cases h
    · cases v with
      | cap ht' w' =>
        have e : replayP (VerifierProgram.commit ht w k) (Val.cap ht' w' :: tr) =
            if ht = ht' ∧ w = w' then replayP k tr else none := rfl
        rw [e] at h
        split at h
        · exact ih tr r hQ h
        · cases h
      | _ => cases h
  | query i ps k ih =>
    intro tr r hQ h
    rcases tr with _ | ⟨v, tr⟩
    · cases h
    · cases v with
      | rows i' ps' rr =>
        have e : replayP (VerifierProgram.query i ps k) (Val.rows i' ps' rr :: tr) =
            if i = i' ∧ ps = ps' then replayP (k rr) tr else none := rfl
        rw [e] at h
        split at h
        · exact ih rr tr r (hQ rr) h
        · cases h
      | _ => cases h

theorem tw_bindRA {α β α' β' : Type} {d : β → α} {R' : ByteArray → β' → α' → Prop} {Q : α → Prop}
    {p : VerifierProgram α} {fp : VF β} {f : α → VerifierProgram α'} {fg : β → VF β'} (hp : TwinF d p fp)
    (hR : RetAll Q p) (hf : ∀ b, Q (d b) → Twin R' (f (d b)) (fg b)) : Twin R' (p >>= f) (VF.bind fp fg) := by
  intro π tr
  show Option.Rel _ ((fp π tr).bind fun r => fg r.1 π r.2) (replayP (p.bind f) (tr.map (NV.val π)))
  rw [replayP_bind]
  have h := hp π tr
  rcases hf1 : fp π tr with _ | b <;> rcases hr1 : replayP p (tr.map (NV.val π)) with _ | a <;> rw [hf1, hr1] at h
  · exact Option.Rel.none
  · cases h
  · cases h
  · cases h with
    | some h =>
      obtain ⟨hd, hrest⟩ := h
      have hQ : Q a.1 := retAll_replayP p _ a hR hr1
      simp only [Option.bind_some]
      rw [hrest, ← hd]
      rw [← hd] at hQ
      exact hf b.1 hQ π b.2

/-! ## The deployed phases and the multiaffinity they owe -/

/-- W1's multiaffinity of a claim's weight in the opening's rotated order (C1: no longer in `MAOK`). -/
def MAW (c : StackClaim6) : Prop := Whir.MA 22 fun y => c.1 (y.drop 5 ++ y.take 5)

/-- The phases of `prog6` at a typed instance map. -/
noncomputable def phasesV (inst : Hdr → Ty.TyInst6) : Phases :=
  phases6 (fun sh x => Ty.typedPhase6 sh (inst x)) ringPhase6 (fun _ cl => Whir.whirP cl)

/-- **The multiaffinity the fast opening needs** (W1's `openSpecD` asks the same, through `MA_w₀`): every phase's
claims are multiaffine on `sh.M` variables (S's `Multiaffine`), and the ring phase keeps it. -/
structure MAOK (inst : Hdr → Ty.TyInst6) : Prop where
  commit : ∀ sh, RetAll (fun c : StackClaim6 => c.Multiaffine sh.M) (commit6 sh)
  tree : ∀ sh x, RetAll (fun t : TreeOut => ∀ c ∈ t.claims, c.Multiaffine sh.M) (K.treeProgS6 sh x)
  sponge : ∀ sh x, RetAll (fun t : TreeOut => ∀ c ∈ t.claims, c.Multiaffine sh.M) (SP.spongePhase6 sh x)
  typed : ∀ sh x, RetAll (fun ty : List StackClaim6 => ∀ c ∈ ty, c.Multiaffine sh.M) (Ty.typedPhase6 sh (inst x))
  ring : ∀ sh sl st, (∀ c ∈ st, c.Multiaffine sh.M) →
    RetAll (fun c : StackClaim6 => c.Multiaffine sh.M) (ringPhase6 sh sl st)

/-! ## The fast program -/

/-- The fast tree phase as a `PhF`. -/
def fTreePh (sh : Lvm6.Shape) (x : Hdr) : VF PhF := VF.bind (fTreeProgS6 sh x) fun t => VF.pure (treePhF t)

theorem tw_treePh (sh : Lvm6.Shape) (x : Hdr) : TwinF PhF.dec (K.treeProgS6 sh x) (fTreePh sh x) := by
  have h := tw_bind (f := pure) (fg := fun t => VF.pure (treePhF t)) (tw_treeProgS6 sh x)
    (fun t => tw_pure (treePhF_dec t))
  intro π tr
  have h2 := h π tr
  rwa [show (K.treeProgS6 sh x >>= pure) = K.treeProgS6 sh x from VerifierProgram.bind_ret _] at h2

/-- **The fast program after the commitment** (`rest6`). -/
def fRest6 (inst : Hdr → Ty.TyInst6) (P : PT) (sh : Lvm6.Shape) (x : Hdr) (c0 : FClaim) : VF Bool :=
  VF.bind (fTreePh sh x) fun t =>
  VF.bind (fSpongePhase6 sh) fun s =>
  VF.bind (fTypedPhase6X sh (inst x) P.eval) fun ty =>
  VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ ty))).length ≤ sh.J₀))
    (VF.bind (fRingPhase6 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))) fun cl => fWhir cl.f cl.v)

/-- **The fast program** on the header view `x`. -/
def fProg6 (inst : Hdr → Ty.TyInst6) (P : PT) (sh : Lvm6.Shape) (x : Hdr) : VF Bool :=
  VF.bind (fCommit6 sh) fun c0 => fRest6 inst P sh x c0

theorem stacked_dec (c0 : FClaim) (t s : PhF) (ty : List FClaim) :
    stackedOf c0.dec t.dec s.dec (ty.map FClaim.dec) = (c0 :: (t.2 ++ (s.2 ++ ty))).map FClaim.dec := by
  simp [stackedOf, PhF.dec, List.map_append]

theorem tw_rest6 (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, ptCheck P (Ty.entsE (inst x).Ti.Q (inst x).Ti.lay) = true)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (x : Hdr) (c0 : FClaim) (h0 : c0.dec.Multiaffine sh.M) :
    TwinF id (rest6 (phasesV inst) sh x c0.dec) (fRest6 inst P sh x c0) := by
  unfold rest6 fRest6
  refine tw_bindRA (tw_treePh sh x) (hMA.tree sh x) fun t ht => ?_
  refine tw_bindRA (tw_spongePhase6 sh x) (hMA.sponge sh x) fun s hs => ?_
  refine tw_bindRA (tw_typedPhase6X sh (inst x) (hlay x) (hreg x) (phiOk_pt (hpt x))) (hMA.typed sh x) fun ty hty => ?_
  show TwinF id ((batchJ (phasesV inst) sh [t.dec.slices, s.dec.slices]
    (stackedOf c0.dec t.dec s.dec (ty.map FClaim.dec))) >>= fun cl => Whir.whirP cl) _
  rw [stacked_dec]
  unfold batchJ
  refine (congrArg (fun p => TwinF id p _) (VerifierProgram.bind_assoc _ _ _)).mpr ?_
  refine tw_guard _ _ ?_ ?_
  · rw [decide_eq_true_iff, List.length_map]; exact Iff.rfl
  have hst : ∀ c ∈ (c0 :: (t.2 ++ (s.2 ++ ty))).map FClaim.dec, c.Multiaffine sh.M := by
    intro c hc
    simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc | hc
    · exact h0
    · exact ht c hc
    · exact hs c hc
    · exact hty c hc
  have hring := tw_ringPhase6 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))
  refine tw_bindRA hring (hMA.ring sh _ _ hst) fun cl hcl => ?_
  rw [hM] at hcl
  exact tw_whirPw cl.f cl.v (Whir.MA_w₀ cl.dec hcl)

theorem tw_prog6 (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, ptCheck P (Ty.entsE (inst x).Ti.Q (inst x).Ti.lay) = true)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (x : List UInt8) :
    TwinF id (prog6 (phasesV inst) sh vk x) (fProg6 inst P sh (hdrView sh x)) := by
  unfold prog6 fProg6
  exact tw_bindRA (tw_commit6 sh) (hMA.commit sh) fun c0 h0 => tw_rest6 inst P hlay hpt hreg hMA sh hM _ c0 h0

/-! ## The decision -/

/-- The header bytes of `π`. -/
def hdrBytes (sh : Lvm6.Shape) (π : ByteArray) : List UInt8 := bl (π.extract 0 (hdrLen (toV sh)))

theorem hdrBytes_eq (sh : Lvm6.Shape) (π : ByteArray) : hdrBytes sh π = (bl π).take (hdrLen (toV sh)) := by
  rw [hdrBytes, bl_extract, List.drop_zero, Nat.sub_zero]

/-- **The fast decision**: the fast program on the driver's transcript (oldest first), accepting when it returns
`true` with the transcript used up. -/
def F (inst : Hdr → Ty.TyInst6) (P : PT) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  match fProg6 inst P sh (hdrView sh (hdrBytes sh π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- **`F` is the decision of `prog6`** (`F6`, ASM). -/
theorem F_eq (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, ptCheck P (Ty.entsE (inst x).Ti.Q (inst x).Ti.lay) = true)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (π : ByteArray) (acc : List NV) :
    F inst P sh π acc = F6 (phasesV inst) sh vk π acc := by
  unfold F F6
  rw [replay_eq, ← List.map_reverse, ← hdrBytes_eq]
  have h := tw_prog6 inst P hlay hpt hreg hMA sh hM vk (hdrBytes sh π) π acc.reverse
  revert h
  generalize fProg6 inst P sh (hdrView sh (hdrBytes sh π)) π acc.reverse = u
  generalize replayP (prog6 (phasesV inst) sh vk (hdrBytes sh π)) (acc.reverse.map (NV.val π)) = w
  intro h
  cases h with
  | none => rfl
  | some h =>
    obtain ⟨hb, hrest⟩ := h
    rename_i b a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    simp only [id] at hb hrest
    subst hb hrest
    cases b2 <;> rfl

/-- **`V_S` with `F` is ASM's `VSasm`** on the deployed phases. -/
theorem F_VS (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, ptCheck P (Ty.entsE (inst x).Ti.Q (inst x).Ti.lay) = true)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (c : Digest) (π : Proof) :
    VS6 (toV sh) (F inst P sh) vk c π = VSasm (phasesV inst) sh vk c π := by
  unfold VSasm
  rw [show F inst P sh = F6 (phasesV inst) sh vk from funext fun π' => funext fun acc =>
    F_eq inst P hlay hpt hreg hMA sh hM vk π' acc]

end Lvm6.V

end ScopeLvm6VTwF

section ScopeLvm6QCFinM
-- New for lvm6 (WP CLG, second slice). Claim 44's gadget (FORMAT6 §6.5: the sponge link's stream
-- claim `Σ_{ℓ<17, x<7168} eq(λ, ℓ)·eq(ρ', x)·M(x, ℓ)`, `M(x, ℓ)` the stream word `17x + ℓ`): the
-- weight's extension at the point by a carry recursion over the point's 19 low coordinates.


/-!
# Claim 44 (CLG)

`F(c, X, L) = Σ_{x<X, ℓ<L} eq(ρ, x)·eq(λ, ℓ)·eq(Y, 17x + ℓ + c)` satisfies, with `Y = y :: Y'` and
`x = 2x' + a`, `ℓ = 2ℓ' + b` (`cmF_cons`):

`F(c, X, L) = Σ_{a,b ∈ {0,1}} h_ρ(a)·h_λ(b)·e(y, (a+b+c) mod 2)·F'((17a+b+c)/2, ⌊(X+1−a)/2⌋, ⌊(L+1−b)/2⌋)`

(`h_ρ(a)` the low coordinate's factor, `1` once `ρ` is exhausted), and at `Y = []` it is
`(Σ_{x<X} eq(ρ, x))·(Σ_{ℓ<L} eq(λ, ℓ))` (`cmF_nil`, CLG's `ltS`). Carries stay `≤ 17` and the bounds at
level `k` are `⌊X/2^k⌋ + {0, 1}`, so each level is a table of `18·2·2 = 72` cells (`cmTab`), each
cell four products of the next level's table (`cmEntryG`). The weight of claim 44 at `pt` is
`eq(pt_{19..25}, 33)·F(0, 7168, 17)` at `Y = pt_{<19}` (`cMW_eq`).

**Gadget** `cMG` (one instance), **`cM_ok : ClaimAt Pre (SP.cM lk) (cMG lc ρc)`**.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm6.QK

variable {c : Ctx} {M : Mem}

/-! ## The recursion -/

/-- `F(c, X, L) = Σ_{x<X, ℓ<L} eq(ρ, x)·eq(λ, ℓ)·eq(Y, 17x + ℓ + c)`. -/
noncomputable def cmF (ρ lam Y : List E2) (c X L : ℕ) : E2 :=
  ∑ x ∈ Finset.range X, ∑ l ∈ Finset.range L,
    E2V.eqAtF ρ x * E2V.eqAtF lam l * E2V.eqAtF Y (17 * x + l + c)

theorem cmF_congr (ρ lam Y : List E2) {c c' X X' L L' : ℕ} (h1 : c = c') (h2 : X = X') (h3 : L = L') :
    cmF ρ lam Y c X L = cmF ρ lam Y c' X' L' := by
  subst h1 h2 h3; rfl

/-- The low coordinate's factor at bit `a` (`1` once the point is exhausted). -/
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

/-- `⌊(X + 1 − a)/2⌋`: the bound on `x'` for `x = 2x' + a < X`. -/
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

/-- The weight of branch `(a, b)` at carry `c`. -/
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

/-! ## The level tables -/

/-- Entry `j` of a level's table: carry `j/4`, bounds `X + (j/2 mod 2)`, `L + (j mod 2)`. -/
noncomputable def cmTab (ρ lam Y : List E2) (X L j : ℕ) : E2 :=
  cmF ρ lam Y (j / 4) (X + j / 2 % 2) (L + j % 2)

/-- Where branch `(a, b)` of a state lands in the next level's table (base `X/2`, `L/2`). -/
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

/-! ## Gadgets -/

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

/-- The low coordinate's two factors as cells (`(1, 1)` once the point is exhausted). -/
def cmHdC (one : C2) : List C2 → BM (C2 × C2)
  | [] => pure (one, one)
  | r :: _ => g2One r >>= fun r1 ↦ pure (r1, r)

theorem hs_cmHdC {one : C2} (hone : ev2 M one = 1) : ∀ ρc : List C2, Hs c M (cmHdC one ρc) fun p ↦
    ev2 M p.1 = cmHd (ρc.map (ev2 M)) 0 ∧ ev2 M p.2 = cmHd (ρc.map (ev2 M)) 1
  | [] => hs_pure ⟨by simp [cmHd, hone], by simp [cmHd, hone]⟩
  | r :: _ => hs_bind (hs_g2One r) fun r1 h1 ↦ hs_pure ⟨by simp [cmHd, ev2_onePlus h1], by simp [cmHd]⟩

/-- Branch `(a, b)`'s weight cell at parity `e mod 2`. -/
def cmSel (z : C2) (ws : List (C2 × C2)) (a b e : ℕ) : C2 :=
  if e % 2 = 1 then (ws.getD (2 * a + b) (z, z)).2 else (ws.getD (2 * a + b) (z, z)).1

/-- **One table entry** (one instance per entry): four products of the next level's table. -/
def cmEntryG (z : C2) (ws : List (C2 × C2)) (nxt : List C2) (X L i : ℕ) : BM C2 :=
  g2Mul (cmSel z ws 0 0 (0 + 0 + i / 4)) (nxt.getD (cmIdx 0 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z)
      z >>= fun t1 ↦
    g2Mul (cmSel z ws 0 1 (0 + 1 + i / 4))
      (nxt.getD (cmIdx 0 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z) t1 >>= fun t2 ↦
    g2Mul (cmSel z ws 1 0 (1 + 0 + i / 4))
      (nxt.getD (cmIdx 1 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z) t2 >>= fun t3 ↦
    g2Mul (cmSel z ws 1 1 (1 + 1 + i / 4))
      (nxt.getD (cmIdx 1 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z) t3

/-- **One level** (one instance per coordinate of `Y`): the eight branch weights, then 72 entries. -/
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

/-- **The tables** (recursion on `Y`'s cells): at `Y = []` the four products `ltS·ltS`. -/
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

/-! ## Claim 44 -/

/-- **Claim 44's weight in closed form on any shape**: the stream words `17x + ℓ` of `C_rec`'s window
`⟨r, 2^r·s⟩` (`x < X`, `17·X ≤ 2^r`) on a stack of `2^M` words: `eq(pt_{r..M}, s)·F(0, X, 17)` at
`Y = pt_{<r}`. -/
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

/-- **Claim 44's weight in closed form** (`P17`): `eq(pt_{16..22}, 45)·F(0, 3072, 17)` at `Y = pt_{<16}`. -/
theorem cMW_eq (lam ρ pt : List E2) :
    ∑ i ∈ Finset.range 17 ×ˢ Finset.range 3072, E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ 16 * 45) 22) pt =
    E2V.eqAtF ((pt.take 22).drop 16) 45 * cmTab ρ lam ((pt.take 22).take 16) 3072 17 0 :=
  cMW_eqG 22 16 45 3072 (by norm_num) lam ρ pt

theorem cM_weight (lk : SP.LinkOut) (pt : List E2) :
    (SP.cM lk).1 pt = E2V.eqAtF ((pt.take 22).drop 16) 45 *
      cmTab lk.2.1.1 (lk.1.drop 12) ((pt.take 22).take 16) 3072 17 0 := by
  rw [← cMW_eq]
  unfold SP.cM
  dsimp only

/-- **Claim 44's gadget on any shape** (one instance): the selector bits `s` on `M − r` bits, the tables over
`r` coordinates, `X` rows, entry `0`. -/
def cMGG (M r s X : ℕ) (lc ρc : List C2) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦
    eqAtG z one ((x.take M).drop r) s >>= fun sv ↦
      cmTabG z one ρc lc ((x.take M).take r) X 17 >>= fun t ↦ g2Mul sv (t.getD 0 z) z

/-- **Claim 44's gadget** (one instance, `P17`): the selector bits `45`, the tables, entry `0`. -/
def cMG (lc ρc : List C2) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦
    eqAtG z one ((x.take 22).drop 16) 45 >>= fun s ↦
      cmTabG z one ρc lc ((x.take 22).take 16) 3072 17 >>= fun t ↦ g2Mul s (t.getD 0 z) z

theorem cMG_eq_G : cMG = cMGG 22 16 45 3072 := rfl

/-- **Claim 44 on any shape**: the weight `Σ_{ℓ<17, x<X} eq(λ, ℓ)·eq(ρ', x)·[stack word 17x + ℓ + 2^r·s]` on
`2^M` words. -/
theorem cM_okG (M r s X : ℕ) (hX : 17 * X ≤ 2 ^ r) (Pre : Mem → Prop) (lam ρ : List E2) (v : E2)
    (lc ρc : List C2) (h : ∀ M, Pre M → lc.map (ev2 M) = lam ∧ ρc.map (ev2 M) = ρ) :
    ClaimAt Pre ((fun pt ↦ ∑ i ∈ Finset.range 17 ×ˢ Finset.range X, E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ r * s) M) pt), v) (cMGG M r s X lc ρc) := by
  intro c Mm hP x gate _
  obtain ⟨hl, hr⟩ := h Mm hP
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_bind (hs_eqAtG hz (ev2_one' hone) _ _) fun sv hs ↦
      hs_bind (hs_cmTabG hz (ev2_one' hone) _ ρc lc X 17) fun t ht ↦
        hs_mono (hs_g2Mul sv (t.getD 0 z) z) fun o ho ↦ ?_)
  show ev2 Mm o = ∑ i ∈ Finset.range 17 ×ˢ Finset.range X, E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ r * s) M) (x.map (ev2 Mm))
  rw [cMW_eqG M r s X hX, ev2_mul ho, ev2_of_zero hz, add_zero, hs, ev2_getD_tab ht (by norm_num) z, hl, hr]
  simp only [List.map_take, List.map_drop]

/-- **Claim 44** (`Σ_{ℓ<17, x<3072} eq(λ, ℓ)·eq(ρ', x)·[stream word 17x + ℓ]`): `λ`, `ρ'` as cells. -/
theorem cM_ok (Pre : Mem → Prop) (lk : SP.LinkOut) (lc ρc : List C2)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lk.1.drop 12 ∧ ρc.map (ev2 M) = lk.2.1.1) :
    ClaimAt Pre (SP.cM lk) (cMG lc ρc) :=
  cM_okG 22 16 45 3072 (by norm_num) Pre _ _ _ lc ρc h

end Lvm6.QC

end ScopeLvm6QCFinM

section ScopeLvm6VTwFPhi
-- New for lvm6 (ST-4; additive; moved into `lean/` at V1c4, used by `Lvm6VGuard.VSF6_eq` with `phiChk_ok`):
-- `F_VS` with `hpt` weakened to `PhiOk P.eval …`. `Lvm6VTwF`'s statements are unchanged; `F_VS` is `F_VS_phi` at
-- `fun x => phiOk_pt (hpt x)`. C1: `MAOK` restated (see `Lvm6VTwF`); every theorem takes `hM : sh.M = P17.M`
-- (PORT17 L1; was `P18.M`).


/-!
# The fast decision under `PhiOk`

* `tw_rest6_phi`, `tw_prog6_phi`, `F_eq_phi`, **`F_VS_phi`**: `Lvm6VTwF`'s `tw_rest6`, `tw_prog6`, `F_eq`, `F_VS`
  with `hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay` (argument order unchanged).
* `F_VS_of_phi`: `F_VS` again, from `F_VS_phi` (the reference route through `ptCheck`).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

theorem tw_rest6_phi (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (x : Hdr) (c0 : FClaim) (h0 : c0.dec.Multiaffine sh.M) :
    TwinF id (rest6 (phasesV inst) sh x c0.dec) (fRest6 inst P sh x c0) := by
  unfold rest6 fRest6
  refine tw_bindRA (tw_treePh sh x) (hMA.tree sh x) fun t ht => ?_
  refine tw_bindRA (tw_spongePhase6 sh x) (hMA.sponge sh x) fun s hs => ?_
  refine tw_bindRA (tw_typedPhase6X sh (inst x) (hlay x) (hreg x) (hpt x)) (hMA.typed sh x) fun ty hty => ?_
  show TwinF id ((batchJ (phasesV inst) sh [t.dec.slices, s.dec.slices]
    (stackedOf c0.dec t.dec s.dec (ty.map FClaim.dec))) >>= fun cl => Whir.whirP cl) _
  rw [stacked_dec]
  unfold batchJ
  refine (congrArg (fun p => TwinF id p _) (VerifierProgram.bind_assoc _ _ _)).mpr ?_
  refine tw_guard _ _ ?_ ?_
  · rw [decide_eq_true_iff, List.length_map]; exact Iff.rfl
  have hst : ∀ c ∈ (c0 :: (t.2 ++ (s.2 ++ ty))).map FClaim.dec, c.Multiaffine sh.M := by
    intro c hc
    simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc | hc
    · exact h0
    · exact ht c hc
    · exact hs c hc
    · exact hty c hc
  have hring := tw_ringPhase6 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))
  refine tw_bindRA hring (hMA.ring sh _ _ hst) fun cl hcl => ?_
  rw [hM] at hcl
  exact tw_whirPw cl.f cl.v (Whir.MA_w₀ cl.dec hcl)

theorem tw_prog6_phi (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (x : List UInt8) :
    TwinF id (prog6 (phasesV inst) sh vk x) (fProg6 inst P sh (hdrView sh x)) := by
  unfold prog6 fProg6
  exact tw_bindRA (tw_commit6 sh) (hMA.commit sh) fun c0 h0 => tw_rest6_phi inst P hlay hpt hreg hMA sh hM _ c0 h0

/-- **`F` is the decision of `prog6`**, the evaluator by `PhiOk` (`F_eq` with `hpt` weakened). -/
theorem F_eq_phi (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (π : ByteArray) (acc : List NV) :
    F inst P sh π acc = F6 (phasesV inst) sh vk π acc := by
  unfold F F6
  rw [replay_eq, ← List.map_reverse, ← hdrBytes_eq]
  have h := tw_prog6_phi inst P hlay hpt hreg hMA sh hM vk (hdrBytes sh π) π acc.reverse
  revert h
  generalize fProg6 inst P sh (hdrView sh (hdrBytes sh π)) π acc.reverse = u
  generalize replayP (prog6 (phasesV inst) sh vk (hdrBytes sh π)) (acc.reverse.map (NV.val π)) = w
  intro h
  cases h with
  | none => rfl
  | some h =>
    obtain ⟨hb, hrest⟩ := h
    rename_i b a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    simp only [id] at hb hrest
    subst hb hrest
    cases b2 <;> rfl

/-- **`V_S` with `F` is ASM's `VSasm`**, the evaluator by `PhiOk` (`F_VS` with `hpt` weakened; same argument order). -/
theorem F_VS_phi (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk P.eval (inst x).Ti.Q (inst x).Ti.lay)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (c : Digest) (π : Proof) :
    VS6 (toV sh) (F inst P sh) vk c π = VSasm (phasesV inst) sh vk c π := by
  unfold VSasm
  rw [show F inst P sh = F6 (phasesV inst) sh vk from funext fun π' => funext fun acc =>
    F_eq_phi inst P hlay hpt hreg hMA sh hM vk π' acc]

/-- `F_VS` through `F_VS_phi` (`phiOk_pt` gives `PhiOk` from `ptCheck`). -/
theorem F_VS_of_phi (inst : Hdr → Ty.TyInst6) (P : PT) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, ptCheck P (Ty.entsE (inst x).Ti.Q (inst x).Ti.lay) = true)
    (hreg : ∀ x, regsOkB (inst x).Ti = true) (hMA : MAOK inst)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (c : Digest) (π : Proof) :
    VS6 (toV sh) (F inst P sh) vk c π = VSasm (phasesV inst) sh vk c π :=
  F_VS_phi inst P hlay (fun x => phiOk_pt (hpt x)) hreg hMA sh hM vk c π

end Lvm6.V

end ScopeLvm6VTwFPhi
