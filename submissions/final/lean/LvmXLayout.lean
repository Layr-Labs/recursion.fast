import LvmSchedule
import RecursionFast.Library.Fast
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import PackedBundle0043

section BroadPackedBundle0062
section ScopeLvmDriver



/-!
# `V_S`'s parse and query driver (BLUEPRINT §2.1, §2.2, §5 steps 1–2; §11 A1, A3)

**Parse** (`parseOk`, before any query). The `S` proof is

```
'S' pad[7] | b u64 | vk[32] | c_L[32] | s[32] | n u64 | h[32] | σ_leaf (idx u64 ‖ 133×32 ‖ 16×32)
| body: the prover messages in schedule order
```
(header 5,984 B, `headerBytes`). `V_S` rejects unless `|π| = piSize`, `π[0] = 'S'` and the pad is
zero (bytes 0–7 are in no query, so `reassemble` needs them constant), `b ∈ {0, 1}` (A3), the
copy of `vk` is the argument, `1 ≤ n ≤ 2^20` (A1) and `n ≤ 2^logN` (the chain table's height:
the same bound at `P20`, the test set's smaller table at `P8`), and

* `b = 0`: `c_L` and `σ_leaf` are zero bytes and `c = leafStmt h n`;
* `b = 1`: `c = nodeStmt c_L (leafStmt h n)` and `SigOk vk (traceDigest []) σ_leaf`.

The hashes are the Library's fast twins (`Library/Fast.lean`: `leafStmtF`, `nodeStmtF`,
`SigOkF`, `traceDigestF`, each proved equal to the contract's function).

**Drive** (`drive`). `q₀ = "lvm/1\0\0"`; the seed `a₀ ‖ header[8..]`; then the schedule
(`LvmSchedule.schedule`): a `read`/`cap` item moves the body cursor, a `sample` asks `st ‖
pending` (the pending bytes are the body bytes since the last FS query: one slice of π), a
`positions` item asks `⌈t/8⌉` such queries (8 positions of `height` bits per answer, low
first), an `opening` item asks per position the leaf query (the row) and the node queries
`left ‖ right` (the current node is the left child iff the position's bit at that level is 0),
then compares the top with the cap node `pos >> path` (a comparison, not a query). A cap mismatch
rejects at once. A level whose leaf row exceeds the contract's `queryCap` is rejected (WP-11b, A15). Opened rows and siblings are never absorbed by an FS query (the next one starts
after them). On every accepting path the driver asks exactly `qS p` queries
(`LvmSchedule.qS`; the compiled test checks it).

**The stream** (`streamOf`). The driver records its trace and hands the decision `F` the bytes
`Σ = tagTrace ‖ traceBytes tr` (`Library/Fast.lean`'s `traceBytesB`, equal to
`tagTrace :: traceBytes tr`): BLUEPRINT §2.2's stream, a whole number of lanes. `F` reads every
message, challenge, position and row out of `Σ` at the offsets the schedule fixes (`LvmDecide*`).
-/

set_option autoImplicit false

namespace Lvm

open RecursionFast

/-! ## Bytes -/

/-- The number with the 8 little-endian bytes of `b` at `o` (`get!`: a byte beyond the end reads
as 0; the callers check sizes first). -/
def u64At (b : ByteArray) (o : Nat) : Nat :=
  let g (i : Nat) : UInt64 := (b.get! (o + i)).toUInt64 <<< (8 * i).toUInt64
  (g 0 ||| g 1 ||| g 2 ||| g 3 ||| g 4 ||| g 5 ||| g 6 ||| g 7).toNat

/-- The 32 bytes of `b` at `o` as a digest (`get!`, as `u64At`). -/
def digestAt (b : ByteArray) (o : Nat) : Digest := Vector.ofFn fun i => b.get! (o + i.val)

/-- A digest's bytes as a byte array. -/
def digestBytes (d : Digest) : ByteArray := ⟨d.toArray⟩

/-- Every byte of `b` in `[o, o + n)` is zero. -/
def zeroBytes (b : ByteArray) (o : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => b.get! o == 0 && zeroBytes b (o + 1) n

/-- The all-zero digest. -/
def zeroDigest : Digest := Vector.replicate 32 0

/-! ## The header (BLUEPRINT §2.1) -/

/-- Byte offsets of the header fields in π. -/
def offB : Nat := 8
/-- Offset of the `vk` copy. -/
def offVk : Nat := 16
/-- Offset of `c_L`. -/
def offCL : Nat := 48
/-- Offset of the chain start `s`. -/
def offS : Nat := 80
/-- Offset of the chain length `n`. -/
def offN : Nat := 112
/-- Offset of the chain end `h`. -/
def offH : Nat := 120
/-- Offset of `σ_leaf`. -/
def offSig : Nat := 152

/-- The fields of an `S` header. -/
structure Header where
  /-- The flag: 0 a leaf statement, 1 a node statement. -/
  b : Nat
  /-- The copy of the public key. -/
  vk : Digest
  /-- The left child's statement (`b = 1`). -/
  cL : Digest
  /-- The chain start. -/
  s : Digest
  /-- The chain length. -/
  n : Nat
  /-- The chain end. -/
  h : Digest
  /-- The leaf signature on `traceDigest []` (`b = 1`). -/
  sig : Sig

/-- The signature at byte `o`: `idx u64 ‖ 133 chain values ‖ 16 siblings`. -/
def sigAt (b : ByteArray) (o : Nat) : Sig :=
  ⟨u64At b o, (List.range wotsLen).map fun k => digestAt b (o + 8 + 32 * k),
    (List.range sigHeight).map fun k => digestAt b (o + 8 + 32 * wotsLen + 32 * k)⟩

/-- The header of a proof (meaningful once `|π| ≥ headerBytes`). -/
def Header.ofProof (π : ByteArray) : Header :=
  ⟨u64At π offB, digestAt π offVk, digestAt π offCL, digestAt π offS, u64At π offN,
    digestAt π offH, sigAt π offSig⟩

/-- The chain's statement `leafStmt h n`. -/
def Header.leaf (hd : Header) : Digest := leafStmtF hd.h hd.n

/-- **The statement an `S` header proves**: `leafStmt h n` (`b = 0`) or
`nodeStmt c_L (leafStmt h n)` (`b = 1`). -/
def Header.stmt (hd : Header) : Digest :=
  if hd.b = 0 then hd.leaf else nodeStmtF hd.cL hd.leaf

/-- **The executable checks of step 1** (BLUEPRINT §5, §11 A1, A3), in order of cost. -/
def parseOk (p : Params) (vk c : Digest) (π : ByteArray) : Bool :=
  π.size == piSize p && π.get! 0 == 0x53 && zeroBytes π 1 7 &&
    let hd := Header.ofProof π
    (hd.b == 0 || hd.b == 1) && hd.vk == vk && 1 ≤ hd.n && hd.n ≤ leafCap && hd.n ≤ 2 ^ p.logN &&
    (if hd.b = 0 then hd.cL == zeroDigest && zeroBytes π offSig sigBytes && c == hd.stmt
     else c == hd.stmt && SigOkF vk (traceDigestF []) hd.sig)

/-! ## The driver -/

/-- The driver's state. -/
structure DSt where
  /-- The next unread body byte of π. -/
  off : Nat
  /-- The first body byte not yet absorbed by an FS query. -/
  pend : Nat
  /-- The Fiat–Shamir state: the last FS answer. -/
  st : Digest
  /-- The trace so far, newest entry first. -/
  log : List (ByteArray × Digest)
  /-- The π offset of each cap read so far. -/
  caps : List (Ref × Nat)
  /-- The current oracle's positions. -/
  pos : List Nat

/-- The challenge bits of an answer: lanes 0–2 as one 192-bit number, lane 0 lowest. -/
def answerBits (a : Digest) : Nat :=
  let b := digestBytes a
  u64At b 0 + 2 ^ 64 * u64At b 8 + 2 ^ 128 * u64At b 16

/-- Ask `q`, logging the entry. -/
@[inline] def ask (q : ByteArray) (s : DSt) (k : DSt → Digest → OProg Bool) : OProg Bool :=
  .query q fun a => k { s with log := (q, a) :: s.log } a

/-- One FS query `st ‖ pending`; its answer is the new state. -/
@[inline] def fsQuery (π : ByteArray) (s : DSt) (k : DSt → Digest → OProg Bool) : OProg Bool :=
  ask (digestBytes s.st ++ π.extract s.pend s.off) s fun s a => k { s with st := a, pend := s.off } a

/-- The positions of `t` queries of `h` bits: `n` FS queries, `rem` positions still to draw,
8 per answer (BLUEPRINT §2.2). -/
def posLoop (π : ByteArray) (h : Nat) : (n rem : Nat) → DSt → (DSt → OProg Bool) → OProg Bool
  | 0, _, s, k => k s
  | n + 1, rem, s, k => fsQuery π s fun s a =>
      let cnt := min positionsPerAnswer rem
      let bits := answerBits a
      let ps := (List.range cnt).map fun j => (bits >>> (j * h)) % 2 ^ h
      posLoop π h n (rem - cnt) { s with pos := s.pos ++ ps } k

/-- Walk a Merkle path from the node `cur` of position `q` at level `lvl`: `j` more levels, each
sibling the next 32 body bytes, each step one node query `left ‖ right`. -/
def climb (π : ByteArray) (q : Nat) :
    (j lvl : Nat) → Digest → DSt → (DSt → Digest → OProg Bool) → OProg Bool
  | 0, _, cur, s, k => k s cur
  | j + 1, lvl, cur, s, k =>
    let sib := π.extract s.off (s.off + 32)
    let nodeQ := if (q >>> lvl) % 2 = 0 then digestBytes cur ++ sib else sib ++ digestBytes cur
    ask nodeQ { s with off := s.off + 32 } fun s a => climb π q j (lvl + 1) a s k

/-- Open the oracle of level `L` at each position: the leaf query, the path, the cap check
(the cap read at `capOff`); reject at the first mismatch. -/
def openLoop (π : ByteArray) (L : Level) (capOff : Nat) :
    List Nat → DSt → (DSt → OProg Bool) → OProg Bool
  | [], s, k => k s
  | q :: qs, s, k =>
    ask (π.extract s.off (s.off + L.row)) { s with off := s.off + L.row } fun s leaf =>
      climb π q L.path 0 leaf s fun s top =>
        if top == digestAt π (capOff + nodeBytes * (q >>> L.path)) then openLoop π L capOff qs s k
        else .ret false

/-- The π offset of the cap of `r` (read before its opening; `none` never happens on the
schedule, and the driver rejects if it does). -/
def capOffset (s : DSt) (r : Ref) : Option Nat := (s.caps.find? (·.1 == r)).map (·.2)

/-- **Run the items** of the schedule from the state `s`, then `k`. -/
def driveItems (p : Params) (π : ByteArray) :
    List Item → DSt → (DSt → OProg Bool) → OProg Bool
  | [], s, k => k s
  | .read m :: rest, s, k => driveItems p π rest { s with off := s.off + eBytes * m } k
  | .readW m w :: rest, s, k => driveItems p π rest { s with off := s.off + w * m } k
  | .cap c r :: rest, s, k =>
    driveItems p π rest { s with caps := (r, s.off) :: s.caps, off := s.off + nodeBytes * 2 ^ c } k
  | .sample :: rest, s, k => fsQuery π s fun s _ => driveItems p π rest s k
  | .positions r :: rest, s, k =>
    let L := p.level r
    posLoop π L.height L.nPosQ L.t { s with pos := [] } fun s => driveItems p π rest s k
  | .opening r :: rest, s, k =>
    match capOffset s r with
    | none => .ret false
    | some capOff =>
      -- WP-11b-QL (A15): every leaf query of the level is a row of `(p.level r).row` bytes; check it
      -- against the contract's `queryCap` (a static bound, so the check costs nothing).
      if (p.level r).row ≤ queryCap then
        openLoop π (p.level r) capOff s.pos s fun s =>
          driveItems p π rest { s with pend := s.off } k
      else .ret false

/-- **The stream** `Σ = tagTrace ‖ traceBytes tr` of the trace logged newest first. -/
def streamOf (log : List (ByteArray × Digest)) : ByteArray := traceBytesB log.reverse

/-- The first query, `q₀`. -/
def q0Query : ByteArray := ⟨q0Bytes.toArray⟩

/-- The seed query: the salt `a₀` and the header from byte 8 to `hb` (the stage's header bytes, `headerBytesP p`;
`headerBytes` at stage `0`). -/
def seedQuery (π : ByteArray) (a₀ : Digest) (hb : Nat := headerBytes) : ByteArray :=
  digestBytes a₀ ++ π.extract 8 hb

/-- At a record with `accVars` header variables, off stage `2`, the header is `headerBytes`. -/
theorem headerBytesP_of {p : Params} (h : p.accV = accVars) (hS : p.stage < 2) : headerBytesP p = headerBytes := by
  rw [headerBytesP_ne2 hS, h, Nat.sub_self, Nat.mul_zero, Nat.add_zero]

/-- **The driver** (BLUEPRINT §5 step 2): `q₀`, the seed (the header to `headerBytesP p`), the schedule; at the
end, with the body used up, the decision `F` on the stream. -/
def drive (p : Params) (π : ByteArray) (F : ByteArray → Bool) : OProg Bool :=
  .query q0Query fun a₀ =>
    let sq := seedQuery π a₀ (headerBytesP p)
    .query sq fun st₀ =>
      driveItems p π (schedule p)
        ⟨headerBytesP p, headerBytesP p, st₀, [(sq, st₀), (q0Query, a₀)], [], []⟩
        fun s => .ret (s.off == π.size && F (streamOf s.log))

/-- **The driver at a record with `accVars` header variables** (stage `0`: `P20`, `P8`) has today's header. -/
theorem drive_of {p : Params} (h : p.accV = accVars) (hS : p.stage < 2) (π : ByteArray) (F : ByteArray → Bool) :
    drive p π F = .query q0Query fun a₀ =>
      .query (seedQuery π a₀) fun st₀ =>
        driveItems p π (schedule p)
          ⟨headerBytes, headerBytes, st₀, [(seedQuery π a₀, st₀), (q0Query, a₀)], [], []⟩
          fun s => .ret (s.off == π.size && F (streamOf s.log)) := by
  rw [drive, headerBytesP_of h hS]

end Lvm

end ScopeLvmDriver

section ScopeLvmReassemble
-- New for lvm (WP-11b-QL); the pattern is FR's A.5 `reassemble`
-- (rf-k/submissions/flock-recursive/lean/FRFormat.lean@8bff272b: a walk over the item sequence that
-- puts every absorbed message, opened row and sibling half back into the proof), re-cut for lvm's
-- driver: no fields, the body is the concatenation of the entries' contributions in trace order.


/-!
# The trace plan, `reassemble`, and what Q_link asserts (BLUEPRINT §2.2, §4.6)

The driver (`LvmDriver.drive`) asks a fixed sequence of queries. **The plan** (`plan p`) describes
the trace entry by entry, statically (no trace, no oracle): its class, its query length, and what
links it to earlier entries. It is computed by a walk over the schedule (`planItem`) that mirrors
`driveItems` item for item:

* `q0`: the 7 bytes `"lvm/1\0\0"`;
* `fs st`: a Fiat–Shamir query (the seed too): it starts with the answer of entry `st` (the
  current state; the seed's is `q₀`'s answer `a₀`), the rest is the message;
* `leaf`: an opened row;
* `node pe h j lvl cap`: the node query at level `lvl` of position `j` of an oracle whose positions
  come from the answers of entries `pe, pe + 1, …` (`h` bits each, 8 per answer, low first:
  `posVal`); the current node is its left half iff bit `lvl` of the position is `0`; on the last
  level `cap = some (ce, co, path)`: the answer must be the cap node `pos >> path`, the 32 bytes
  at `co + 32 · (pos >> path)` of entry `ce`'s query (the FS query that absorbed the cap).

`planItems` also accumulates a static flag `ok` (`PlanOk`): every opening finds its cap, follows
its own positions with nothing pending, has a path and a cap large enough for `pos >> path`, and
a leaf row within `queryCap`; the schedule ends with nothing pending. `decide` checks it per
parameter set.

* **`Good tr i e`**: entry `i` of `tr` has the plan's length and link (what Q_link asserts on the
  stream; `LinkOk p tr`: every entry is `Good`, and `tr` has the plan's length).
* **`contrib tr i e`**: the proof bytes entry `i` carries: an FS query its message (`q[32..]`), a
  leaf query the row, a node query the sibling (the right half iff the left half is the previous
  answer: the *compare rule*, equal to the position bit's choice on every `Good` entry).
* **`reassemble p tr`** = `'S' ‖ 0^7 ‖` the contributions in trace order (BLUEPRINT §2.2). The seed's
  contribution is the header from byte 8, so π's first 8 bytes are the only ones in no query
  (`parseOk` fixes them: `'S'`, zero padding).
-/

set_option autoImplicit false

namespace Lvm.Replay

open RecursionFast Lvm

/-! ## Bytes and entries -/

/-- The bytes of a byte array, as a list. -/
def bl (b : ByteArray) : List UInt8 := b.data.toList

/-- The empty entry (past the end of a trace). -/
def dflt : ByteArray × Digest := (ByteArray.empty, zeroDigest)

/-- Entry `i`'s query. -/
def qOf (tr : Trace) (i : Nat) : ByteArray := (tr.getD i dflt).1

/-- Entry `i`'s answer. -/
def aOf (tr : Trace) (i : Nat) : Digest := (tr.getD i dflt).2

/-- Position `j` of an oracle whose positions answers start at entry `pe`, `h` bits per position,
8 per answer, low first (the driver's `posLoop`). -/
def posVal (tr : Trace) (pe h j : Nat) : Nat := (answerBits (aOf tr (pe + j / 8)) >>> (j % 8 * h)) % 2 ^ h

/-! ## The plan -/

/-- What an entry is and what links it to earlier entries. -/
inductive EK where
  /-- The first query. -/
  | q0
  /-- A Fiat–Shamir query (or the seed) starting with entry `st`'s answer. -/
  | fs (st : Nat)
  /-- An opened row. -/
  | leaf
  /-- A node query (level `lvl`, position `j`, positions from entry `pe` on, `h` bits); on the last
  level the cap: entry, byte offset of the cap in its query, path length. -/
  | node (pe h j lvl : Nat) (cap : Option (Nat × Nat × Nat))
  deriving DecidableEq, Repr, Inhabited

/-- A planned entry: what it is, its query length. -/
structure PE where
  /-- What the entry is. -/
  k : EK
  /-- Its query's length in bytes. -/
  len : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The walk's state (mirrors the driver's `DSt`, with entry indices instead of values). -/
structure WS where
  /-- The next entry. -/
  i : Nat
  /-- Message bytes read since the last FS query. -/
  pend : Nat
  /-- The entry whose answer is the FS state. -/
  st : Nat
  /-- Caps read but not yet absorbed (newest first): ref, offset in the pending bytes, bytes. -/
  pcaps : List (Ref × Nat × Nat)
  /-- Absorbed caps (newest first): ref, entry, byte offset in its query, bytes. -/
  caps : List (Ref × Nat × Nat × Nat)
  /-- The first positions entry of the current oracle. -/
  pe : Nat
  /-- The oracle of the last positions item. -/
  posRef : Option Ref
  /-- Every static condition held so far. -/
  ok : Bool
  deriving Repr

/-- An FS query at entry `i` absorbs the pending caps. -/
def WS.settle (w : WS) : WS :=
  { w with caps := w.pcaps.map (fun c => (c.1, w.i, 32 + c.2.1, c.2.2)) ++ w.caps, pcaps := [] }

/-- The entries of an opening of level `L` at positions entries `pe`, cap `(ce, co)`. -/
def openPlan (L : Level) (pe ce co : Nat) : List PE :=
  (List.range L.t).flatMap fun j => ⟨.leaf, L.row⟩ :: (List.range L.path).map fun lvl =>
    ⟨.node pe L.height j lvl (if lvl + 1 = L.path then some (ce, co, L.path) else none), 64⟩

/-- **One item of the walk**: the entries it plans and the next state (`driveItems`, item for
item). -/
def planItem (p : Params) (w : WS) : Item → List PE × WS
  | .read m => ([], { w with pend := w.pend + eBytes * m })
  | .readW m wd => ([], { w with pend := w.pend + wd * m })
  | .cap c r => ([], { w with pcaps := (r, w.pend, nodeBytes * 2 ^ c) :: w.pcaps,
                              pend := w.pend + nodeBytes * 2 ^ c })
  | .sample => ([⟨.fs w.st, 32 + w.pend⟩], { w.settle with i := w.i + 1, pend := 0, st := w.i })
  | .positions r =>
    let n := (p.level r).nPosQ
    ((List.range n).map (fun k => if k = 0 then ⟨.fs w.st, 32 + w.pend⟩ else ⟨.fs (w.i + k - 1), 32⟩),
      { w.settle with i := w.i + n, pend := 0, st := w.i + n - 1, pe := w.i, posRef := some r,
                      ok := w.ok && decide (1 ≤ n) })
  | .opening r =>
    let L := p.level r
    match w.caps.find? (·.1 == r) with
    | none => ([], { w with ok := false })
    | some (_, ce, co, nb) =>
      (openPlan L w.pe ce co,
        { w with i := w.i + L.t * (1 + L.path),
                 ok := w.ok && w.pend == 0 && w.pcaps.isEmpty && w.posRef == some r &&
                   decide (1 ≤ L.path) && decide (L.path ≤ L.height) &&
                   decide (nodeBytes * 2 ^ (L.height - L.path) ≤ nb) && decide (L.row ≤ queryCap) &&
                   decide (positionsPerAnswer * (L.nPosQ - 1) < L.t) && decide (L.t ≤ positionsPerAnswer * L.nPosQ) })

/-- The walk over a list of items. -/
def planItems (p : Params) : WS → List Item → List PE × WS
  | w, [] => ([], w)
  | w, it :: its =>
    let a := planItem p w it
    let b := planItems p a.2 its
    (a.1 ++ b.1, b.2)

/-- The walk's start: entry 2 (after `q₀` and the seed), state = the seed's answer. -/
def w0 : WS := ⟨2, 0, 1, [], [], 0, none, true⟩

/-- The walk over the schedule. -/
def planAll (p : Params) : List PE × WS := planItems p w0 (schedule p)

/-- **The plan**: `q₀`, the seed, then the schedule's entries. -/
def plan (p : Params) : List PE := ⟨.q0, 7⟩ :: ⟨.fs 0, seedLenP p⟩ :: (planAll p).1

/-- **The static conditions** of the plan (decided per parameter set). -/
def PlanOk (p : Params) : Prop :=
  (planAll p).2.ok = true ∧ (planAll p).2.pend = 0 ∧ (planAll p).2.pcaps = []

instance (p : Params) : Decidable (PlanOk p) := by unfold PlanOk; infer_instance

/-! ## What Q_link asserts, and what an entry carries -/

/-- **Entry `i` of `tr` meets its plan**: its query has the planned length, and its link. -/
def Good (tr : Trace) (i : Nat) (e : PE) : Prop :=
  (qOf tr i).size = e.len ∧
  match e.k with
  | .q0 => qOf tr i = q0Query
  | .fs st => (bl (qOf tr i)).take 32 = (aOf tr st).toList
  | .leaf => True
  | .node pe h j lvl cap =>
    (if (posVal tr pe h j >>> lvl) % 2 = 0 then (bl (qOf tr i)).take 32 else (bl (qOf tr i)).drop 32) =
        (aOf tr (i - 1)).toList ∧
      match cap with
      | none => True
      | some (ce, co, path) =>
        aOf tr i = Vector.ofFn fun x => (qOf tr ce).get! (co + nodeBytes * (posVal tr pe h j >>> path) + x.val)

/-- **The trace is a trace of the schedule** (BLUEPRINT §4.6, Q_link): the plan's length, and every
entry meets its plan. -/
def LinkOk (p : Params) (tr : Trace) : Prop :=
  tr.length = (plan p).length ∧ ∀ i < tr.length, Good tr i ((plan p).getD i default)

/-- **The proof bytes entry `i` carries**: an FS query its message, a leaf its row, a node query the
sibling: the right half if the left half is the previous answer (the current node), else the left
half. This *compare rule* (WP-13a's, so that the extractor needs no position bits) picks the half the
position bit does on every trace that meets its plan (`Good`): when both halves are the current
node they are equal. -/
def contrib (tr : Trace) (i : Nat) (e : PE) : List UInt8 :=
  match e.k with
  | .q0 => []
  | .fs _ => (bl (qOf tr i)).drop 32
  | .leaf => bl (qOf tr i)
  | .node .. =>
    if (bl (qOf tr i)).take 32 = (aOf tr (i - 1)).toList then (bl (qOf tr i)).drop 32 else (bl (qOf tr i)).take 32

/-- The contributions of the entries `i, i + 1, …` of the plan `P`. -/
def bodyFrom (tr : Trace) (P : List PE) (i : Nat) : List UInt8 :=
  (List.range' i (P.length - i)).flatMap fun k => contrib tr k (P.getD k default)

/-- The bytes of `π` before its body: `'S'` and seven zero bytes. -/
def hdr8 : List UInt8 := [0x53, 0, 0, 0, 0, 0, 0, 0]

/-- **`reassemble p tr`**: the proof the trace carries (BLUEPRINT §2.2): `'S' ‖ 0^7 ‖` every entry's
contribution in order. -/
def reassemble (p : Params) (tr : Trace) : ByteArray := ⟨(hdr8 ++ bodyFrom tr (plan p) 0).toArray⟩

end Lvm.Replay

end ScopeLvmReassemble

section ScopeLvmReplayBase
-- New for lvm (WP-11b-QL). Byte-list helpers follow FR's `FRNodeReadCore` (`toList_extract`,
-- `traceBytes_cons'`; rf-k/submissions/flock-recursive/lean@8bff272b); the plan lemmas are new.




/-!
# Replay, part 1: bytes, the body, the plan walk

Proof-help lemmas for `LvmReplay`: byte arrays as lists (`bl`), the body as consecutive
contributions (`bodyFrom_cons`), and the walk's bookkeeping (`planItems_i`, `ok` monotone, the
plan as the walk's entries at their indices: `Al`).
-/

set_option autoImplicit false

namespace Lvm.Replay

open RecursionFast Lvm

/-! ## Byte arrays as lists -/

theorem ba_ext {a b : ByteArray} (h : bl a = bl b) : a = b :=
  ByteArray.ext (Array.ext' h)

theorem bl_append (a b : ByteArray) : bl (a ++ b) = bl a ++ bl b := by
  simp [bl, ByteArray.data_append]

theorem bl_extract (b : ByteArray) (i j : Nat) : bl (b.extract i j) = ((bl b).drop i).take (j - i) := by
  rw [bl, ByteArray.data_extract, Array.toList_extract, List.extract]; rfl

theorem bl_digestBytes (d : Digest) : bl (digestBytes d) = d.toList := by
  simp [bl, digestBytes, Vector.toList]

theorem size_bl (b : ByteArray) : b.size = (bl b).length := by
  rw [bl, Array.length_toList]; rfl

theorem get!_bl (b : ByteArray) (i : Nat) : b.get! i = (bl b).getD i 0 := by
  rw [ByteArray.get!, getElem!_def, List.getD_eq_getElem?_getD, bl, Array.getElem?_toList]
  rfl

theorem bl_mk (l : List UInt8) : bl ⟨l.toArray⟩ = l := rfl

theorem digest_ext {d e : Digest} (h : d.toList = e.toList) : d = e :=
  Vector.toList_inj.mp h

/-! ## The body -/

theorem bodyFrom_cons (tr : Trace) (P : List PE) {i : Nat} (hi : i < P.length) :
    bodyFrom tr P i = contrib tr i (P.getD i default) ++ bodyFrom tr P (i + 1) := by
  unfold bodyFrom
  rw [show P.length - i = (P.length - (i + 1)) + 1 by (clear * - P i hi; omega), List.range'_succ, List.flatMap_cons]

theorem bodyFrom_end (tr : Trace) (P : List PE) {i : Nat} (hi : P.length ≤ i) : bodyFrom tr P i = [] := by
  simp [bodyFrom, show P.length - i = 0 by (clear * - P i hi; omega)]

/-! ## The walk -/

theorem planItem_i (p : Params) (w : WS) (it : Item) :
    (planItem p w it).2.i = w.i + (planItem p w it).1.length := by
  cases it with
  | read m => simp [planItem]
  | readW m wd => simp [planItem]
  | cap c r => simp [planItem]
  | sample => simp [planItem, WS.settle]
  | positions r => simp [planItem, WS.settle]
  | opening r =>
    simp only [planItem]
    split
    · simp
    · simp [openPlan, List.length_flatMap]; left; ring

theorem planItems_i (p : Params) : ∀ (w : WS) (its : List Item),
    (planItems p w its).2.i = w.i + (planItems p w its).1.length
  | w, [] => by simp [planItems]
  | w, it :: its => by
    simp only [planItems, List.length_append]
    rw [planItems_i p _ its, planItem_i]; (clear * - w p it its; omega)

theorem planItem_ok (p : Params) (w : WS) (it : Item) (h : (planItem p w it).2.ok = true) : w.ok = true := by
  cases it with
  | read m => simpa [planItem] using h
  | readW m wd => simpa [planItem] using h
  | cap c r => simpa [planItem] using h
  | sample => simpa [planItem, WS.settle] using h
  | positions r => simp only [planItem, WS.settle, Bool.and_eq_true] at h; exact h.1
  | opening r =>
    simp only [planItem] at h
    split at h
    · simp at h
    · simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1

theorem planItems_ok (p : Params) : ∀ (w : WS) (its : List Item),
    (planItems p w its).2.ok = true → w.ok = true
  | w, [] => by simp [planItems]
  | w, it :: its => fun h => planItem_ok p w it (planItems_ok p _ its h)

/-- The entries `es` sit at indices `i, i + 1, …` of the plan `P`. -/
def Al (P : List PE) (i : Nat) (es : List PE) : Prop :=
  i + es.length ≤ P.length ∧ ∀ x < es.length, P.getD (i + x) default = es.getD x default

theorem Al_append {P : List PE} {i : Nat} {es₁ es₂ : List PE} :
    Al P i (es₁ ++ es₂) ↔ Al P i es₁ ∧ Al P (i + es₁.length) es₂ := by
  simp only [Al, List.length_append]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨⟨by (clear * - hl; omega), fun x hx => ?_⟩, ⟨by (clear * - hl; omega), fun x hx => ?_⟩⟩
    · rw [h x (by (clear * - hx; omega)), List.getD_append _ _ _ _ hx]
    · rw [Nat.add_assoc, h _ (by (clear * - hx; omega)), List.getD_append_right _ _ _ _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - es₁ x; omega)))]
      simp
  · rintro ⟨⟨hl1, h1⟩, ⟨hl2, h2⟩⟩
    refine ⟨by (clear * - hl2; omega), fun x hx => ?_⟩
    by_cases hx1 : x < es₁.length
    · rw [h1 x hx1, List.getD_append _ _ _ _ hx1]
    · have := h2 (x - es₁.length) (by (clear * - hx hx1; omega))
      rw [show i + es₁.length + (x - es₁.length) = i + x by (clear * - hx1; omega)] at this
      rw [this, List.getD_append_right _ _ _ _ (by (clear * - hx1; omega))]

theorem Al_planItems (p : Params) {P : List PE} {w : WS} {it : Item} {its : List Item}
    (h : Al P w.i (planItems p w (it :: its)).1) :
    Al P w.i (planItem p w it).1 ∧ Al P (planItem p w it).2.i (planItems p (planItem p w it).2 its).1 := by
  simp only [planItems] at h
  rw [Al_append] at h
  rw [planItem_i]; exact h

theorem Al_head {P : List PE} {i : Nat} {e : PE} {es : List PE} (h : Al P i (e :: es)) :
    i < P.length ∧ P.getD i default = e := by
  refine ⟨by have := h.1; simp at this; (clear * - this; omega), by simpa using h.2 0 (by simp)⟩

theorem Al_tail {P : List PE} {i : Nat} {e : PE} {es : List PE} (h : Al P i (e :: es)) :
    Al P (i + 1) es := by
  have := (Al_append (es₁ := [e]) (es₂ := es)).mp h
  simpa using this.2

end Lvm.Replay

end ScopeLvmReplayBase

section ScopeLvm6QPlan
-- New for lvm6 (WP CA). Re-targets season 1's trace plan (`LvmReassemble`: `plan`, `Good`, `contrib`,
-- `reassemble`) to FORMAT6 v2.2 §3–§6: the `q₀` of lvm6, the seed `a₀ ‖ c ‖ HDR`, binds, grinds on the
-- ground draws, positions `⌊128/ht⌋` per draw from `N = c₀ + 2^64·c₁`, caps absorbed and never hashed.



/-!
# The lvm6 trace plan (CA-1)

`V_S` (FORMAT6 §6) asks a fixed sequence of oracle queries. **The plan** describes that sequence
entry by entry, with no trace and no oracle: the entry's class (FORMAT6 §3), its query length, and
what links it to earlier entries. It is computed by a walk (`walk`) over the schedule's items
(`It`, FORMAT6 §S's `Item`) and the level geometry (`Lv`, FORMAT6 §5).

* `q0`: the 7 bytes `"lvm6/1", 0`;
* `seed`: `a₀ ‖ c ‖ HDR` (`vk` is a field of `HDR`, checked by `V_S`'s parse: `ChildHdr6`);
* `fs st g`: a chain query `st ‖ buf` (§4), `st` the answer of entry `st`; `g ≥ 1` on a ground draw
  (`PowOK6`: its PoW lane, bytes 16–23 of the answer, is `< 2^(64-g)`; checked by the decision `F`),
  `g = 0` on a further draw or a bind `B`;
* `leaf`: an opened leaf;
* `node pd sh h lvl cap`: a node query `left ‖ right` at height `lvl` of the position
  `(N(a_pd) >> sh) mod 2^h` (§5: `N` the draw's 128-bit value); the current node is the left half iff
  bit `lvl` of the position is `0`; on the last height `cap = some (ce, co, path)`: the answer is the
  cap node `pos >> path`, the 32 bytes at `co + 32·(pos >> path)` of entry `ce`'s query (the chain
  query that absorbed the cap).

**`Good6 c tr i e`** is what `Q_link` asserts of entry `i` (CA-1); **`LinkOk6`** says every entry
is good and the trace has the plan's length. **`reassemble6`** is the proof the trace carries:
the seed's `HDR`, then every message, leaf and sibling in trace order. **`drive6`** is the
plan-driven query program: it builds every query from `π` and the earlier answers, checks every
cap, and at the end returns the decision `F tr` if `π` is used up (`Lvm6QDrive`:
`replay6`, a linked trace replays it).
-/

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay

/-! ## Bytes of an answer (FORMAT6 §1, §4, §5) -/

/-- `q₀`: `"lvm6/1"`, 0 (FORMAT6 §3). -/
def q06 : List UInt8 := [0x6C, 0x76, 0x6D, 0x36, 0x2F, 0x31, 0x00]

/-- The first query as a byte array. -/
def q06Query : ByteArray := ⟨q06.toArray⟩

/-- The draw value `N = c₀ + 2^64·c₁` of an answer (lanes 0–1; FORMAT6 §5 positions). -/
def drawN (a : Digest) : ℕ := u64At (digestBytes a) 0 + 2 ^ 64 * u64At (digestBytes a) 8

/-- The PoW lane of an answer (lane 2, FORMAT6 §4). -/
def powLane (a : Digest) : ℕ := u64At (digestBytes a) 16

/-- The ground-draw rule at grind `g` (`g = 0`: no condition). -/
def powOK (g : ℕ) (a : Digest) : Bool := decide (powLane a < 2 ^ (64 - g))

/-- The positions per draw at `h` bits (FORMAT6 §5: `⌊128/h⌋`). -/
def ppa (h : ℕ) : ℕ := 128 / h

/-! ## The schedule's items and the level geometry -/

/-- FORMAT6 §S's `Item` (CA's copy; WP-S's `Lvm6.Item` maps onto it constructor for constructor).
`E k`: `k` scalars (16 B); `K k`: `k` words (8 B); `cap i`: level `i`'s cap; `G g`: a nonce (8 B)
then one draw at grind `g`; `D k`: `k` further draws; `B`: a bind (one draw, value ignored; FORMAT6
v2.2 §4); `open i`: level `i`'s openings. -/
inductive It where
  | E (k : ℕ)
  | K (k : ℕ)
  | cap (i : ℕ)
  | G (g : ℕ)
  | D (k : ℕ)
  | B
  | «open» (i : ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- A Merkle level (FORMAT6 §5): `2^ht` positions, a cap of `2^lv` nodes, leaves of `leaf` bytes,
`t` openings; its positions are the `⌈t/⌊128/ht⌋⌉` draws that end `gap` draws before the opening
(`gap = 1` at levels 0–3, where `λ` is drawn in between; `0` at level 4). -/
structure Lv where
  ht : ℕ
  lv : ℕ
  leaf : ℕ
  t : ℕ
  gap : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The number of position draws of a level. -/
def Lv.d (L : Lv) : ℕ := (L.t + ppa L.ht - 1) / ppa L.ht

/-- The path length (node queries per opening). -/
def Lv.path (L : Lv) : ℕ := L.ht - L.lv

/-! ## The plan -/

/-- What an entry is and what links it to earlier entries. -/
inductive EK6 where
  | q0
  | seed
  | fs (st g : ℕ)
  | leaf
  | node (pd sh h lvl : ℕ) (cap : Option (ℕ × ℕ × ℕ))
  deriving DecidableEq, Repr, Inhabited

/-- A planned entry: what it is, its query's length in bytes. -/
structure PE6 where
  k : EK6
  len : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The walk's state. -/
structure WS6 where
  /-- The next entry. -/
  i : ℕ
  /-- Bytes read since the last draw. -/
  pend : ℕ
  /-- The entry whose answer is the chain state. -/
  st : ℕ
  /-- Caps read, not yet absorbed: level, offset in the pending bytes, bytes. -/
  pcaps : List (ℕ × ℕ × ℕ)
  /-- Caps absorbed: level, entry, offset in its query, bytes. -/
  caps : List (ℕ × ℕ × ℕ × ℕ)
  /-- The draws of the current group so far (its ground draw `G` and the further draws after it; 0 after a
  bind or an opening): the positions of an opening are exactly the last group's first `d` draws. -/
  run : ℕ
  /-- Every static condition so far. -/
  ok : Bool
  deriving Repr

/-- A draw at entry `i` absorbs the pending caps. -/
def WS6.settle (w : WS6) : WS6 :=
  { w with caps := w.pcaps.map (fun c => (c.1, w.i, 32 + c.2.1, c.2.2)) ++ w.caps, pcaps := [] }

/-- The entries of the openings of level `L`: positions from entry `pd0` on, cap `(ce, co)`. -/
def openPlan6 (L : Lv) (pd0 ce co : ℕ) : List PE6 :=
  (List.range L.t).flatMap fun j => ⟨.leaf, L.leaf⟩ :: (List.range L.path).map fun lvl =>
    ⟨.node (pd0 + j / ppa L.ht) (j % ppa L.ht * L.ht) L.ht lvl
      (if lvl + 1 = L.path then some (ce, co, L.path) else none), 64⟩

/-- **One item of the walk**: its entries and the next state. -/
def walkIt (lv : ℕ → Lv) (w : WS6) : It → List PE6 × WS6
  | .E k => ([], { w with pend := w.pend + 16 * k })
  | .K k => ([], { w with pend := w.pend + 8 * k })
  | .cap i => ([], { w with pcaps := (i, w.pend, 32 * 2 ^ (lv i).lv) :: w.pcaps,
                             pend := w.pend + 32 * 2 ^ (lv i).lv })
  | .G g => ([⟨.fs w.st g, 40 + w.pend⟩],
      { w.settle with i := w.i + 1, pend := 0, st := w.i, run := 1,
                      ok := w.ok && decide (1 ≤ g) && decide (g ≤ 23) })
  | .B => ([⟨.fs w.st 0, 32 + w.pend⟩],
      { w.settle with i := w.i + 1, pend := 0, st := w.i, run := 0 })
  | .D k => ((List.range k).map (fun m => ⟨.fs (if m = 0 then w.st else w.i + m - 1) 0, 32⟩),
      { w with i := w.i + k, st := if k = 0 then w.st else w.i + k - 1, run := w.run + k,
               ok := w.ok && w.pend == 0 && w.pcaps.isEmpty && decide (1 ≤ w.run) })
  | .open i =>
    let L := lv i
    match w.caps.find? (·.1 == i) with
    | none => ([], { w with ok := false })
    | some (_, ce, co, nb) =>
      (openPlan6 L (w.i - 1 - L.gap - (L.d - 1)) ce co,
        { w with i := w.i + L.t * (1 + L.path), run := 0,
                 ok := w.ok && w.pend == 0 && w.pcaps.isEmpty && decide (1 ≤ L.d) &&
                   decide (L.d + L.gap = w.run) && decide (1 ≤ L.path) &&
                   decide (L.lv ≤ L.ht) && decide (1 ≤ L.ht) && decide (L.ht ≤ 128) &&
                   decide (nb = 32 * 2 ^ L.lv) })

/-- The walk over a list of items. -/
def walk (lv : ℕ → Lv) : WS6 → List It → List PE6 × WS6
  | w, [] => ([], w)
  | w, it :: its =>
    let a := walkIt lv w it
    let b := walk lv a.2 its
    (a.1 ++ b.1, b.2)

/-- The walk's start: entry 2 (after `q₀` and the seed), state = the seed's answer. -/
def w06 : WS6 := ⟨2, 0, 1, [], [], 0, true⟩

/-- **The plan** of a schedule: `q₀`, the seed (`64 + |HDR|` bytes), then the items' entries. -/
def plan6 (lv : ℕ → Lv) (hdrLen : ℕ) (its : List It) : List PE6 :=
  ⟨.q0, 7⟩ :: ⟨.seed, 64 + hdrLen⟩ :: (walk lv w06 its).1

/-- **The walk's static conditions**: every check held, nothing is pending at the end (FORMAT6 §4:
after the last draw nothing is read). -/
def walkOK (lv : ℕ → Lv) (its : List It) : Bool :=
  let w := (walk lv w06 its).2
  w.ok && w.pend == 0 && w.pcaps.isEmpty

/-! ## References point backwards -/

/-- Entry `i`'s links name only earlier entries (and an entry after the seed has a predecessor). -/
def refsOK1 (i : ℕ) (e : PE6) : Bool :=
  match e.k with
  | .q0 => i == 0 && e.len == 7
  | .seed => i == 1 && decide (64 ≤ e.len)
  | .fs st _ => decide (st < i) && decide (32 ≤ e.len)
  | .leaf => decide (1 ≤ i)
  | .node pd _ h _ cap => decide (pd < i) && decide (1 ≤ i) && e.len == 64 && decide (1 ≤ h) &&
      match cap with
      | none => true
      | some (ce, _, path) => decide (ce < i) && decide (path ≤ h)

/-- The entries `es` from index `i` on: every link points backwards. -/
def refsFrom : ℕ → List PE6 → Bool
  | _, [] => true
  | i, e :: es => refsOK1 i e && refsFrom (i + 1) es

/-- **Every link of the plan points backwards** (decided per `Shape`). -/
def refsOK (P : List PE6) : Bool := refsFrom 0 P

theorem refsFrom_get : ∀ (P : List PE6) (i k : ℕ), refsFrom i P = true → k < P.length →
    refsOK1 (i + k) (P.getD k default) = true
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | e :: es, i, 0, h, _ => by
    simp only [refsFrom, Bool.and_eq_true] at h; simpa using h.1
  | e :: es, i, k + 1, h, hk => by
    simp only [refsFrom, Bool.and_eq_true] at h
    have := refsFrom_get es (i + 1) k h.2 (by simpa using hk)
    rw [show i + (k + 1) = i + 1 + k by omega]; simpa using this

theorem refsOK_get {P : List PE6} (h : refsOK P = true) {k : ℕ} (hk : k < P.length) :
    refsOK1 k (P.getD k default) = true := by
  simpa using refsFrom_get P 0 k h hk

/-! ## What `Q_link` asserts, what an entry carries -/

/-- The position of a node entry: `(N(a_pd) >> sh) mod 2^h`. -/
def posOf (tr : Trace) (pd sh h : ℕ) : ℕ := (drawN (aOf tr pd) >>> sh) % 2 ^ h

/-- **Entry `i` of `tr` meets its plan** (FORMAT6 §3–§5), for the statement `c` the trace's verifier
was run on. -/
def Good6With (project : Digest → Digest) (c : Digest) (tr : Trace) (i : ℕ) (e : PE6) : Prop :=
  (qOf tr i).size = e.len ∧
  match e.k with
  | .q0 => bl (qOf tr i) = q06
  | .seed => (bl (qOf tr i)).take 64 = (aOf tr 0).toList ++ c.toList
  | .fs st _ => (bl (qOf tr i)).take 32 = (aOf tr st).toList
  | .leaf => True
  | .node pd sh h lvl cap =>
    (if (posOf tr pd sh h >>> lvl) % 2 = 0 then (bl (qOf tr i)).take 32 else (bl (qOf tr i)).drop 32) =
        (project (aOf tr (i - 1))).toList ∧
      match cap with
      | none => True
      | some (ce, co, path) => aOf tr i = digestAt (qOf tr ce) (co + 32 * (posOf tr pd sh h >>> path))

abbrev Good6 := Good6With Multiproof.TruncatedMerkle.trimDigest

abbrev LegacyGood6 := Good6With id

/-- **Every grind of the trace holds** (FORMAT6 §4; part of the decision `F`, not of `Q_link`). -/
def PowOK6 (P : List PE6) (tr : Trace) : Prop :=
  ∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g → powOK g (aOf tr i) = true

/-- **The trace is a trace of the plan** (CA-1): the plan's length, every entry good. -/
def LinkOk6 (P : List PE6) (c : Digest) (tr : Trace) : Prop :=
  tr.length = P.length ∧ ∀ i < tr.length, Good6 c tr i (P.getD i default)

def LegacyLinkOk6 (P : List PE6) (c : Digest) (tr : Trace) : Prop :=
  tr.length = P.length ∧ ∀ i < tr.length, LegacyGood6 c tr i (P.getD i default)

/-- **The proof bytes entry `i` carries**: the seed its `HDR`, a chain query its message, a leaf
its bytes, a node query its sibling (the compare rule: the right half if the left half is the
previous answer, else the left half). -/
def contrib6 (tr : Trace) (i : ℕ) (e : PE6) : List UInt8 :=
  match e.k with
  | .q0 => []
  | .seed => (bl (qOf tr i)).drop 64
  | .fs _ _ => (bl (qOf tr i)).drop 32
  | .leaf => bl (qOf tr i)
  | .node .. =>
    if (bl (qOf tr i)).take 32 = (Multiproof.TruncatedMerkle.trimDigest (aOf tr (i - 1))).toList then (bl (qOf tr i)).drop 32
    else (bl (qOf tr i)).take 32

/-- The contributions of the first `k` entries of `P`. -/
def bodyTo (tr : Trace) (P : List PE6) (k : ℕ) : List UInt8 :=
  (List.range k).flatMap fun i => contrib6 tr i (P.getD i default)

/-- **`reassemble6 P tr`**: the proof the trace carries, `HDR ‖ BODY` (FORMAT6 §2). -/
def reassemble6 (P : List PE6) (tr : Trace) : ByteArray := ⟨(bodyTo tr P P.length).toArray⟩

/-! ## The plan-driven query program -/

/-- The query entry `i` asks, from `π` at the cursor `off` and the earlier entries `tr`, with the
next cursor. -/
def mkQ (c : Digest) (π : ByteArray) (off : ℕ) (tr : Trace) (i : ℕ) (e : PE6) : ByteArray × ℕ :=
  match e.k with
  | .q0 => (q06Query, off)
  | .seed => (digestBytes (aOf tr 0) ++ digestBytes c ++ π.extract off (off + (e.len - 64)),
      off + (e.len - 64))
  | .fs st _ => (digestBytes (aOf tr st) ++ π.extract off (off + (e.len - 32)), off + (e.len - 32))
  | .leaf => (π.extract off (off + e.len), off + e.len)
  | .node pd sh h lvl _ =>
    let sib := π.extract off (off + 32)
    let cur := digestBytes (Multiproof.TruncatedMerkle.trimDigest (aOf tr (i - 1)))
    (if (posOf tr pd sh h >>> lvl) % 2 = 0 then cur ++ sib else sib ++ cur, off + 32)

/-- The check after entry `i`'s answer (the last entry of `tr`): a cap. (Grinds are the decision's,
`PowOK6`, as in season 1, where the PoW rows are the typed backend's.) -/
def postOK (tr : Trace) (i : ℕ) (e : PE6) : Bool :=
  match e.k with
  | .node pd sh h _ (some (ce, co, path)) =>
    aOf tr i == digestAt (qOf tr ce) (co + 32 * (posOf tr pd sh h >>> path))
  | _ => true

/-- Run the entries `es` from entry `i`, cursor `off`, earlier entries `tr` (in order). -/
def drv (c : Digest) (π : ByteArray) (F : Trace → Bool) : List PE6 → ℕ → ℕ → Trace → OProg Bool
  | [], _, off, tr => .ret (off == π.size && F tr)
  | e :: es, i, off, tr =>
    let qo := mkQ c π off tr i e
    .query qo.1 fun a =>
      if postOK (tr ++ [(qo.1, a)]) i e then drv c π F es (i + 1) qo.2 (tr ++ [(qo.1, a)])
      else .ret false

/-- **The plan-driven query program**: every entry of `P` in order, then `F` on the trace if `π` is
used up. -/
def drive6 (P : List PE6) (c : Digest) (π : ByteArray) (F : Trace → Bool) : OProg Bool :=
  drv c π F P 0 0 []

end Lvm6.Q

end ScopeLvm6QPlan

section ScopeLvm6QP18
-- New for lvm6 (WP CA). FORMAT6 v2.2 §6's fixed part as CA items, and the kernel's check of its counts.


/-!
# The plan of FORMAT6's fixed schedule at `P18` (CA-1 instance)

`sched18 mid`: FORMAT6 §6.1, §6.2, the §6.3 core, then `mid` (the sub-schedules of §T: sponge
caller and link, typed phases, mini-bus, owned by CB/CD), then §6.5 and §6.6. `lv18` is §5's table. `lv18`, `s61`, `s62`, `s66`, `sched18` and the checks are (in `Lvm6P18Park` since INT11); the
pieces `R`, `rep`, `layer`, `core`, `s63`, `s65`, `hdrLen` stay here (`Lvm6QP17` uses them).
Kernel checks (`plan18_ok`): with `mid = []` the walk's static conditions hold, every link points
backwards, and the plan has `2 + 3,868 + 298` entries (FORMAT6 §7's `qS` without `Q_sp + Q_ty + Q_mb`).
WP-S's `sched6 P18` is to equal `sched18 mid` item for item (its own kernel check).
-/

set_option autoImplicit false

namespace Lvm6.Q

/-- A sumcheck round `R(n, g)`: `E(n)` then `G(g)`. -/
def R (n g : ℕ) : List It := [.E n, .G g]

/-- `k` copies of a list of items. -/
def rep (k : ℕ) (l : List It) : List It := (List.replicate k l).flatten

/-- One layer of `verify_layer` with `e` eq-mode rounds (§6.2 row 8). -/
def layer (e : ℕ) : List It := [.E 47, .G 6] ++ rep e (R 2 2) ++ rep 11 (R 3 2) ++ [.E 3, .G 2]

/-- §6.2 rows 6–10 at `e` eq-mode rounds and `r` input-opening rounds. -/
def core (e r : ℕ) : List It :=
  [.G 3, .D 5, .E 1] ++ rep 12 (layer e) ++ rep 6 (R 2 2) ++ [.E 1] ++ rep r (R 2 2) ++ [.E 64]

/-- §6.3: the sponge batch's reduction core (`κ_s = 13`). -/
def s63 : List It := core 10 10

/-- §6.5: ring switching and batching. -/
def s65 : List It := [.B, .G 17, .D 32]

/-- The `BODY` bytes the entries carry (`contrib6`'s lengths): a chain query its message, a leaf
its bytes, a node query its sibling. -/
def bodyBytes (P : List PE6) : ℕ :=
  (P.map fun e => match e.k with
    | .fs _ _ => e.len - 32
    | .leaf => e.len
    | .node .. => 32
    | _ => 0).sum

/-- `|HDR|` at `v` accumulator variables (FORMAT6 v2.2 §2). -/
def hdrLen (v : ℕ) : ℕ := 136 + 16 * v

end Lvm6.Q

end ScopeLvm6QP18

section ScopeLvm6QDrive
-- New for lvm6 (WP CA). The replay argument of season 1's `LvmReplay.drive_replayP`, re-done for the
-- plan-driven program `drive6` (no schedule walk inside the program: the plan is data).



/-!
# A linked trace replays the plan-driven program (CA-1)

**`replay6`**: if every link of the plan points backwards (`refsOK`, decided per `Shape`) and the
trace meets its plan (`LinkOk6`, what `Q_link` asserts), then `drive6` on the proof the trace
carries (`reassemble6`) asks exactly the trace's queries, in order, and returns `F tr`:
`runSeq tr (drive6 P c (reassemble6 P tr) F) = some (F tr)`.

The proof walks the plan with the cursor at the length of the contributions so far (`bodyTo`); at
each entry the query `mkQ` builds is the trace's (`mkQ_eq`), and the cap check after it
holds (`postOK_eq`).
-/

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay

/-! ## Prefixes of a trace -/

theorem getD_take_lt (tr : Trace) {k j : ℕ} (h : j < k) (d : ByteArray × Digest) :
    (tr.take k).getD j d = tr.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h]

theorem aOf_take (tr : Trace) {k j : ℕ} (h : j < k) : aOf (tr.take k) j = aOf tr j := by
  simp only [aOf, getD_take_lt tr h]

theorem qOf_take (tr : Trace) {k j : ℕ} (h : j < k) : qOf (tr.take k) j = qOf tr j := by
  simp only [qOf, getD_take_lt tr h]

theorem posOf_take (tr : Trace) {k pd : ℕ} (h : pd < k) (sh hh : ℕ) :
    posOf (tr.take k) pd sh hh = posOf tr pd sh hh := by
  simp only [posOf, aOf_take tr h]

theorem take_succ_eq (tr : Trace) {k : ℕ} (hk : k < tr.length) :
    tr.take (k + 1) = tr.take k ++ [(qOf tr k, aOf tr k)] := by
  rw [List.take_succ, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, qOf, aOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some]

theorem drop_eq_cons (tr : Trace) {k : ℕ} (hk : k < tr.length) :
    tr.drop k = (qOf tr k, aOf tr k) :: tr.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk]
  simp only [qOf, aOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-! ## The body as a growing prefix -/

theorem bodyTo_succ (tr : Trace) (P : List PE6) (k : ℕ) :
    bodyTo tr P (k + 1) = bodyTo tr P k ++ contrib6 tr k (P.getD k default) := by
  simp only [bodyTo, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem bodyTo_prefix (tr : Trace) (P : List PE6) (k : ℕ) :
    ∀ m, ∃ R, bodyTo tr P (k + m) = bodyTo tr P k ++ R
  | 0 => ⟨[], by simp⟩
  | m + 1 => by
    obtain ⟨R, hR⟩ := bodyTo_prefix tr P k m
    exact ⟨R ++ contrib6 tr (k + m) (P.getD (k + m) default), by
      rw [← Nat.add_assoc, bodyTo_succ, hR, List.append_assoc]⟩

/-- At entry `k < n`, the rest of the body starts with entry `k`'s contribution. -/
theorem body_at (tr : Trace) (P : List PE6) {k : ℕ} (hk : k < P.length) :
    ∃ R, (bl (reassemble6 P tr)).drop (bodyTo tr P k).length = contrib6 tr k (P.getD k default) ++ R := by
  obtain ⟨R, hR⟩ := bodyTo_prefix tr P (k + 1) (P.length - (k + 1))
  rw [show k + 1 + (P.length - (k + 1)) = P.length by omega, bodyTo_succ] at hR
  refine ⟨R, ?_⟩
  rw [reassemble6, bl_mk, hR, List.append_assoc, List.drop_left]

/-! ## Byte facts -/

theorem bl_size (b : ByteArray) : (bl b).length = b.size := (size_bl b).symm

theorem take_drop_eq (l : List UInt8) (n : ℕ) : l.take n ++ l.drop n = l := List.take_append_drop n l

theorem ba_of_bl {a b : ByteArray} (h : bl a = bl b) : a = b := ba_ext h

/-- The bytes `[a, a + n)` of `π`, inside the body read at `a` (season 1's `bl_extract_body`). -/
theorem bl_extract_body {π : ByteArray} {a : ℕ} {c rest : List UInt8} (h : (bl π).drop a = c ++ rest)
    {n : ℕ} (hn : c.length = n) : bl (π.extract a (a + n)) = c := by
  rw [bl_extract, h, Nat.add_sub_cancel_left, List.take_left' hn]

/-! ## Each entry's query is the trace's -/

section
variable {P : List PE6} {c : Digest} {tr : Trace}

theorem mkQ_eq (hR : refsOK P = true) (hL : LinkOk6 P c tr) {k : ℕ} (hk : k < P.length) :
    mkQ c (reassemble6 P tr) (bodyTo tr P k).length (tr.take k) k (P.getD k default) =
      (qOf tr k, (bodyTo tr P (k + 1)).length) := by
  have hkt : k < tr.length := hL.1 ▸ hk
  have hG := hL.2 k hkt
  have hr : refsOK1 k (P.getD k default) = true := refsOK_get hR hk
  obtain ⟨R, hB⟩ := body_at tr P hk
  rw [bodyTo_succ, List.length_append]
  generalize P.getD k default = e at hG hr hB
  obtain ⟨hsz, hG⟩ := hG
  have hsz' : (bl (qOf tr k)).length = e.len := by rw [bl_size, hsz]
  rcases e with ⟨ek, len⟩
  cases ek with
  | q0 =>
    simp only [refsOK1, Bool.and_eq_true, beq_iff_eq] at hr
    simp only [mkQ, contrib6, List.length_nil, Nat.add_zero, Prod.mk.injEq, and_true]
    exact ba_of_bl (by rw [hG]; rfl)
  | seed =>
    simp only [refsOK1, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
    simp only [contrib6] at hB ⊢
    have hl : ((bl (qOf tr k)).drop 64).length = len - 64 := by rw [List.length_drop, hsz']
    simp only [mkQ, hl, Prod.mk.injEq, and_true]
    apply ba_of_bl
    rw [bl_append, bl_append, bl_digestBytes, bl_digestBytes,
      bl_extract_body hB hl, aOf_take tr (by omega), ← hG, take_drop_eq]
  | fs st g =>
    simp only [refsOK1, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [contrib6] at hB ⊢
    have hl : ((bl (qOf tr k)).drop 32).length = len - 32 := by rw [List.length_drop, hsz']
    simp only [mkQ, hl, Prod.mk.injEq, and_true]
    apply ba_of_bl
    rw [bl_append, bl_digestBytes, bl_extract_body hB hl, aOf_take tr hr.1, ← hG, take_drop_eq]
  | leaf =>
    simp only [contrib6] at hB ⊢
    simp only [mkQ, hsz', Prod.mk.injEq, and_true]
    exact ba_of_bl (bl_extract_body hB hsz')
  | node pd sh h lvl cap =>
    simp only [refsOK1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨hpd, hk1⟩, hlen⟩, -⟩, -⟩ := hr
    subst hlen
    have hcl : (contrib6 tr k ⟨.node pd sh h lvl cap, 64⟩).length = 32 := by
      simp only [contrib6]; split <;> simp [hsz']
    simp only [mkQ, hcl, Prod.mk.injEq, and_true]
    rw [posOf_take tr hpd, aOf_take tr (by omega)]
    apply ba_of_bl
    have hsib := bl_extract_body hB hcl
    obtain ⟨hlink, -⟩ := hG
    have ht : ((bl (qOf tr k)).take 32).length = 32 := by rw [List.length_take, hsz']; rfl
    split
    · next hb =>
      rw [if_pos hb] at hlink
      rw [bl_append, bl_digestBytes, hsib]
      simp only [contrib6]
      rw [if_pos hlink, ← hlink, take_drop_eq]
    · next hb =>
      rw [if_neg hb] at hlink
      rw [bl_append, bl_digestBytes, hsib, ← hlink]
      simp only [contrib6]
      split
      · next he =>
        have e2 : (bl (qOf tr k)).take 32 = (bl (qOf tr k)).drop 32 := he.trans hlink.symm
        rw [show (bl (qOf tr k)).drop 32 ++ (bl (qOf tr k)).drop 32 =
          (bl (qOf tr k)).take 32 ++ (bl (qOf tr k)).drop 32 by rw [e2], take_drop_eq]
      · exact take_drop_eq _ _

theorem postOK_eq (hR : refsOK P = true) (hL : LinkOk6 P c tr) {k : ℕ} (hk : k < P.length) :
    postOK (tr.take k ++ [(qOf tr k, aOf tr k)]) k (P.getD k default) = true := by
  have hkt : k < tr.length := hL.1 ▸ hk
  have hG := hL.2 k hkt
  have hr : refsOK1 k (P.getD k default) = true := refsOK_get hR hk
  rw [← take_succ_eq tr hkt]
  generalize P.getD k default = e at hG hr
  obtain ⟨-, hG⟩ := hG
  rcases e with ⟨ek, len⟩
  cases ek with
  | fs st g => rfl
  | node pd sh h lvl cap =>
    cases cap with
    | none => rfl
    | some cp =>
      obtain ⟨ce, co, path⟩ := cp
      simp only [refsOK1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      simp only [postOK]
      rw [aOf_take tr (Nat.lt_succ_self k), qOf_take tr (by omega), posOf_take tr (by omega), hG.2]
      exact beq_self_eq_true _
  | q0 => rfl
  | seed => rfl
  | leaf => rfl

/-- The replay, from entry `k` on. -/
theorem replay_from (hR : refsOK P = true) (hL : LinkOk6 P c tr) (F : Trace → Bool) :
    ∀ m k, k + m = P.length →
      OProg.runSeq (tr.drop k) (drv c (reassemble6 P tr) F (P.drop k) k (bodyTo tr P k).length (tr.take k)) =
        some (F tr)
  | 0, k, hkm => by
    have hk : k = P.length := by omega
    subst hk
    rw [List.drop_eq_nil_of_le (by rw [hL.1]), List.drop_eq_nil_of_le (le_refl _),
      List.take_of_length_le (by rw [hL.1])]
    simp only [drv, OProg.runSeq, reassemble6, ByteArray.size, List.size_toArray, beq_self_eq_true,
      Bool.true_and]
  | m + 1, k, hkm => by
    have hk : k < P.length := by omega
    have hkt : k < tr.length := hL.1 ▸ hk
    rw [List.drop_eq_getElem_cons hk, drop_eq_cons tr hkt]
    have hgd : P[k] = P.getD k default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    rw [hgd]
    simp only [drv, OProg.runSeq, mkQ_eq hR hL hk, if_true, postOK_eq hR hL hk]
    rw [← take_succ_eq tr hkt]
    exact replay_from hR hL F m (k + 1) (by omega)

/-- **A linked trace replays the plan-driven program** (CA-1). -/
theorem replay6 (hR : refsOK P = true) (hL : LinkOk6 P c tr) (F : Trace → Bool) :
    OProg.runSeq tr (drive6 P c (reassemble6 P tr) F) = some (F tr) := by
  have := replay_from hR hL F P.length 0 (by omega)
  simpa [drive6, bodyTo] using this

end

end Lvm6.Q

end ScopeLvm6QDrive
end BroadPackedBundle0062

section BroadLvmXLayout
-- New for lvm (WP-13a): the extractor's static layout, read off `V_S`'s schedule (`LvmSchedule`,
-- `LvmDriver`). FR's counterpart is `FRXChainFlock`'s `fsMsgs` (adapted: lvm's FS queries are
-- `st ‖ pending` with no tag, `LvmDriver.fsQuery`).


-- (GOLF2: 4 declarations that `certified` does not use moved verbatim to `LvmXOutSegOff`, outside its import closure.)

/-!
# The extractor's layout (BLUEPRINT §2, §6.2)

Everything the extractor program needs about an `S` proof and its child's stream, computed from
the parameter record `p` (production: `pX = P20`) by the schedule, so that `V_S`, the circuit and
the extractor read one definition.

* **Fiat–Shamir messages** `fsMsgs p`: per position `p ≥ 1` of the chain the π range `(o, len)` the
  query absorbs (position 1 is the seed: `a₀ ‖ π[8, 5984)`; position `k ≥ 2` the `k − 1`-th FS
  query `st ‖ π[pend, off)`), over the whole schedule as `LvmDriver.driveItems` reads it (an
  opening's rows and siblings are skipped, never absorbed).
* `nChain p`: the chain's targets `0 … nChain − 1` (0 is `q₀`), through the fold samples of
  `C_rec`'s level 1 (lvm2 S4: `openRec` = `ρ`, intro, `α₀` ×6, level 1's cap, level 0's positions,
  `λ`, opening, intro, `α₁` ×4, `f₂`); `alphaPos p j` / `alpha1Pos p j` the positions of `α₀_j` /
  `α₁_j`; `capRec1Off p` the π offset of level 1's cap, `f2Off p` of the final `f₂` (`2^9` `E`
  scalars), `capRecOff p` of `C_rec`'s (level 0's) cap.
* **The child's stream** (`Σ = tagTrace ‖ traceBytes tr`, lanes): `blocks p`, the trace entries
  after the seed as blocks (one query, or an opening of `t` positions); lane offsets follow.
-/

namespace Lvm.X

open RecursionFast Lvm

/-- The extractor's parameter set. -/
abbrev pX : Params := P20

/-! ## The Fiat–Shamir chain -/

/-- The FS messages `(π offset, length)` of the items, from the body offset `off` with the pending
bytes starting at `pend`, exactly as `LvmDriver.driveItems` moves them: a read or a cap advances `off`
(the cap's bytes stay pending), an FS query absorbs `π[pend, off)`, a positions item is `nPosQ` queries
(the first absorbs what is pending, the rest the state alone), and an opening skips its
`t · (row + 32 · path)` bytes, which no query absorbs (`pend := off`). -/
def fsPre (p : Params) : List Item → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | .read m :: r, off, pend => fsPre p r (off + eBytes * m) pend
  | .readW m w :: r, off, pend => fsPre p r (off + w * m) pend
  | .cap c _ :: r, off, pend => fsPre p r (off + nodeBytes * 2 ^ c) pend
  | .sample :: r, off, pend => (pend, off - pend) :: fsPre p r off off
  | .positions ref :: r, off, pend =>
      (pend, off - pend) :: (List.replicate ((p.level ref).nPosQ - 1) (off, 0) ++ fsPre p r off off)
  | .opening ref :: r, off, _ =>
      fsPre p r (off + (p.level ref).t * ((p.level ref).row + nodeBytes * (p.level ref).path))
        (off + (p.level ref).t * ((p.level ref).row + nodeBytes * (p.level ref).path))

/-- **The chain's messages**: position `k ≥ 1` absorbs `fsMsgs p` entry `k − 1` (the seed first). -/
def fsMsgs (p : Params) : List (ℕ × ℕ) :=
  (8, headerBytes - 8) :: fsPre p (schedule p) headerBytes headerBytes

/-- The FS queries before `C_rec`'s opening phase. -/
def nPre (p : Params) : ℕ :=
  (fsPre p (((phases p).take 7).flatMap (·.2)) headerBytes headerBytes).length

/-- `C_rec`'s level `j`. -/
def recL (p : Params) (j : ℕ) : Level := p.level ⟨.crec, j⟩

/-- The FS queries of a level's proof of work (`LvmSchedule.grindI`): the separator and the PoW
challenge, none without grinding. -/
def gQs (p : Params) : ℕ := if p.grind = 0 then 0 else 2

/-- The FS queries of level 0's out-of-domain point (lvm2 J2P-VQP, J2′: `κ₀` samples after level 1's cap,
JB-L §3), none without OOD. -/
def oQs (p : Params) : ℕ := if p.recOod then (recL p 0).kappa else 0

/-- **The chain's targets** `0 … nChain p − 1`: `q₀`, the seed, the FS queries before `openRec`,
`openRec`'s first sample (`ρ`), the fold samples of `C_rec`'s level 0 (`α₀`), its OOD point (J2′), its
proof of work (separator, PoW challenge; S2J), its positions queries, its `λ`, and the fold samples of
level 1 (`α₁`). -/
def nChain (p : Params) : ℕ :=
  nPre p + 4 + (recL p 0).fold + oQs p + gQs p + (recL p 0).nPosQ + (recL p 1).fold

/-- The chain position of level 0's fold challenge `α_j` (`j < 6`). -/
def alphaPos (p : Params) (j : ℕ) : ℕ := nPre p + 3 + j

/-- The chain position of level 1's fold challenge `α₁_j` (`j < 4`): after level 0's OOD point, proof
of work, positions queries and `λ`. -/
def alpha1Pos (p : Params) (j : ℕ) : ℕ :=
  nPre p + 4 + (recL p 0).fold + oQs p + gQs p + (recL p 0).nPosQ + j

/-- The π offset of `C_rec`'s level-1 cap (after level 0's last fold round's 2 scalars; v1's `f₁`
offset). -/
def capRec1Off (p : Params) : ℕ :=
  ((fsMsgs p).getD (nPre p + 2 + (recL p 0).fold) (0, 0)).1 + 2 * eBytes

/-- The π offset of `C_rec`'s final `f₂` (`2^9` `E` scalars, after level 1's last fold round's 2
scalars). -/
def f2Off (p : Params) : ℕ := ((fsMsgs p).getD (nChain p - 1) (0, 0)).1 + 2 * eBytes

/-- The π offset of `C_rec`'s cap (after `C_main`'s, BLUEPRINT §2.1 commit phase). -/
def capRecOff (p : Params) : ℕ := headerBytes + nodeBytes * 2 ^ (p.level ⟨.main, 0⟩).cap

/-! ## The child's stream -/

/-- A run of trace entries: one query of class `c` and length `len`, or the openings of `t`
positions (a leaf query of `row` bytes, then `path` node queries of 64 bytes each). -/
inductive Blk where
  | one (c : QClass) (len : ℕ)
  | opn (t row path : ℕ)
  deriving DecidableEq, Repr

/-- The blocks of the items, with `pend` bytes pending (`LvmSchedule.itemQueries`). -/
def itemBlks (p : Params) : List Item → ℕ → List Blk
  | [], _ => []
  | .read m :: r, pend => itemBlks p r (pend + eBytes * m)
  | .readW m w :: r, pend => itemBlks p r (pend + w * m)
  | .cap c _ :: r, pend => itemBlks p r (pend + nodeBytes * 2 ^ c)
  | .sample :: r, pend => .one .fs (32 + pend) :: itemBlks p r 0
  | .positions ref :: r, pend =>
      .one .fs (32 + pend) :: (List.replicate ((p.level ref).nPosQ - 1) (.one .fs 32) ++
        itemBlks p r 0)
  | .opening ref :: r, _ =>
      .opn (p.level ref).t (p.level ref).row (p.level ref).path :: itemBlks p r 0

/-- **The trace after `q₀`**: the seed, then the schedule's blocks. -/
def blocks (p : Params) : List Blk := .one .seed (seedLenP p) :: itemBlks p (schedule p) 0

/-- A block's queries `(class, length)`. -/
def Blk.queries : Blk → List (QClass × ℕ)
  | .one c len => [(c, len)]
  | .opn t row path => (List.replicate t ((.leaf, row) :: List.replicate path (.node, 64))).flatten

/-- A block's lanes in the stream (an entry is `|q|`, `q`, the answer). -/
def Blk.lanes : Blk → ℕ
  | .one _ len => 5 + len / 8
  | .opn t row path => t * (5 + row / 8 + 13 * path)

/-- A block's bytes in the reassembled proof (BLUEPRINT §2.2: a seed contributes `header[8..]`, an FS
query its message, an opening its rows and siblings). -/
def Blk.pBytes : Blk → ℕ
  | .one .seed len => len - 32
  | .one .fs len => len - 32
  | .one _ _ => 0
  | .opn t row path => t * (row + 32 * path)

/-- A block's `traceBytes` length: `8 + |q| + 32` per entry. -/
def Blk.trBytes : Blk → ℕ
  | .one _ len => 40 + len
  | .opn t row path => t * (40 + row + 104 * path)

/-- A block's entries. -/
def Blk.count : Blk → ℕ
  | .one _ _ => 1
  | .opn t _ path => t * (1 + path)

/-- A block's query lengths are lane-aligned and at least 32 bytes (`LvmXOut`'s `blkLensOk`). -/
def blkLensOkL : Blk → Bool
  | .one _ len => len % 8 == 0 && 32 ≤ len
  | .opn _ row _ => row % 8 == 0 && 32 ≤ row

/-- **The leaf lengths at `pX`**: the rows of both commitments' levels (`leafLens_rows`), a leaf
carrying its row's occupied words (`C_main`'s root: 47 of 64, 376 B (lvm2 roll 11, M′ `S2GM`; no `C_rec`); the later
levels' 48, 384 B; lvm2 PORT-17 and CR-Z2, Z2 after #17). The reassembly copies a query of one of
these lengths whole (a leaf), and the length rule (`LvmSchedule.lengthRule`) keeps every FS query off them. -/
def leafLens : List ℕ := [376, 384]

/-- A leaf is not a node query. -/
theorem ne64_of_leaf {len : ℕ} (h : len ∈ leafLens) : len ≠ 64 := by
  simp only [leafLens, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- The words a query of `len` bytes contributes to the proof (`LvmXOut`'s `pieceLen`). -/
def pieceLenL (len : ℕ) : ℕ :=
  if len = 64 then 4 else if len ∈ leafLens then len / 8 else (len - 32) / 8

/-- A block's contribution to the proof in words (`LvmXOut`'s `blkPieceLen`). -/
def blkPieceLenL : Blk → ℕ
  | .one _ len => pieceLenL len
  | .opn t row path => t * (pieceLenL row + path * pieceLenL 64)

/-! Per block, the measures of its output segments (`LvmXTop.segAll`): `segCost`, `segOuts` and
`segSize` (`LvmXSeg`) of `blkPSeg 0 b` and `blkTSeg 0 b` (`LvmXOutSeg`), each `+ 1` for its `cat`
where the measure counts it. -/

/-- `segCost (blkPSeg 0 b) + 1`. -/
def blkPCostL : Blk → ℕ
  | .one .seed len | .one .fs len => 14 + 36 * ((len - 32) / 8) + 1
  | .one _ _ => 1 + 1
  | .opn t row path => 12 + t * (14 + 36 * (row / 8) + (12 + path * (457 + 7)) + 1 + 7) + 1

/-- `segOuts (blkPSeg 0 b)`. -/
def blkPOutsL : Blk → ℕ
  | .one .seed len | .one .fs len => (len - 32) / 8
  | .one _ _ => 0
  | .opn t row path => t * (row / 8 + path * 4)

/-- `segSize (blkPSeg 0 b) + 1`. -/
def blkPSizeL : Blk → ℕ
  | .one .seed _ | .one .fs _ => 50 + 1
  | .one _ _ => 1 + 1
  | .opn _ _ _ => 50 + (399 + 19) + 1 + 19 + 1

/-- `segCost (blkTSeg 0 b) + 1`. -/
def blkTCostL : Blk → ℕ
  | .one _ len => 3 + (14 + 36 * (len / 8 + 4)) + 1 + 1
  | .opn t row path =>
    12 + t * (3 + (14 + 36 * (row / 8 + 4)) + 1 + (12 + path * (3 + (14 + 36 * 12) + 1 + 7)) + 1 + 7) + 1

/-- `segOuts (blkTSeg 0 b)`. -/
def blkTOutsL : Blk → ℕ
  | .one _ len => 1 + (len / 8 + 4)
  | .opn t row path => t * (1 + (row / 8 + 4) + path * (1 + 12))

/-- `segSize (blkTSeg 0 b) + 1`. -/
def blkTSizeL : Blk → ℕ
  | .one _ _ => 3 + 50 + 1 + 1
  | .opn _ _ _ => 3 + 50 + 1 + (3 + 50 + 1 + 19) + 1 + 19 + 1

/-! ## All the static numbers at `P20`, in one kernel evaluation

`layout_P20`, `blocks_tally`, `blocks_sizes` and the chain's facts (`LvmXChainL`: `piSize_eq`,
`msgs_cap`, `msgs_ok`; `LvmXOut`: `blocks_lens`; `LvmXTop`: the segments' measures) all evaluate the schedule, the blocks, the tally or the FS messages at `pX`;
one decision evaluates each of them once (separately they cost 1–3 s of kernel time each). -/

/-! Proof help (GOLF-DEC3): the fifteen block sums and checks of `layout_all_P20` in one walk of the blocks with
`Nat.add` accumulators (`bW`), instead of fifteen `map`/`sum` walks (about 0.6 M kernel heartbeats each). -/

/-- Fifteen sums over the blocks in one walk (proof help). -/
private def bW (f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : Blk → ℕ) :
    List Blk → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | [], a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15 =>
    [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]
  | b :: bs, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15 =>
    bW f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 bs (Nat.add a1 (f1 b)) (Nat.add a2 (f2 b))
      (Nat.add a3 (f3 b)) (Nat.add a4 (f4 b)) (Nat.add a5 (f5 b)) (Nat.add a6 (f6 b)) (Nat.add a7 (f7 b))
      (Nat.add a8 (f8 b)) (Nat.add a9 (f9 b)) (Nat.add a10 (f10 b)) (Nat.add a11 (f11 b)) (Nat.add a12 (f12 b))
      (Nat.add a13 (f13 b)) (Nat.add a14 (f14 b)) (Nat.add a15 (f15 b))

private theorem bW_eq (f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : Blk → ℕ) : ∀ (bs : List Blk)
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ),
    bW f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 bs a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =
      [a1 + (bs.map f1).sum, a2 + (bs.map f2).sum, a3 + (bs.map f3).sum, a4 + (bs.map f4).sum,
        a5 + (bs.map f5).sum, a6 + (bs.map f6).sum, a7 + (bs.map f7).sum, a8 + (bs.map f8).sum,
        a9 + (bs.map f9).sum, a10 + (bs.map f10).sum, a11 + (bs.map f11).sum, a12 + (bs.map f12).sum,
        a13 + (bs.map f13).sum, a14 + (bs.map f14).sum, a15 + (bs.map f15).sum]
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp only [bW, List.map_nil, List.sum_nil, Nat.add_zero]
  | b :: bs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [bW, bW_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bs, List.map_cons, List.sum_cons, Nat.add_eq, Nat.add_assoc]

/-- A check as a count of failures (proof help). -/
private theorem all_of_sum (p : Blk → Bool) : ∀ (bs : List Blk), (bs.map fun b => cond (p b) 0 1).sum = 0 →
    bs.all p = true
  | [], _ => rfl
  | b :: bs, h => by
    rw [List.map_cons, List.sum_cons] at h
    cases hb : p b <;> rw [hb] at h
    · exact absurd h (by simp)
    · rw [List.all_cons, hb, Bool.true_and]; exact all_of_sum p bs (by simpa using h)

/-- The FS messages' length and their two checks as failure counts, in one walk (proof help): every message
within `queryCap`, and the first `k` lane-aligned and inside `π` of `pi` bytes. -/
private def mW (pi : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List ℕ
  | [], _, n, b1, b2 => [n, b1, b2]
  | m :: l, k, n, b1, b2 => mW pi l (Nat.sub k 1) (Nat.add n 1)
      (Nat.add b1 (cond (32 + m.2 ≤ queryCap) 0 1))
      (Nat.add b2 (cond (Nat.beq k 0 || (m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ pi && 32 + m.2 ≤ queryCap)) 0 1))

private theorem mW_eq (pi : ℕ) : ∀ (l : List (ℕ × ℕ)) (k n b1 b2 : ℕ), mW pi l k n b1 b2 =
    [n + l.length, b1 + (l.map fun m => cond (32 + m.2 ≤ queryCap) 0 1).sum,
      b2 + ((l.take k).map fun m => cond (m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ pi && 32 + m.2 ≤ queryCap)
        0 1).sum]
  | [], _, _, _, _ => by simp [mW]
  | m :: l, 0, n, b1, b2 => by
    rw [mW, show Nat.sub 0 1 = 0 from rfl, mW_eq pi l]
    simp only [List.take_zero, List.map_nil, List.sum_nil, List.length_cons, List.map_cons, List.sum_cons,
      Nat.beq_refl, Bool.true_or, Bool.cond_true, Nat.add_eq, Nat.add_zero, List.cons.injEq, and_true]
    omega
  | m :: l, k + 1, n, b1, b2 => by
    rw [mW, show Nat.sub (k + 1) 1 = k from Nat.add_sub_cancel k 1, mW_eq pi l]
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_eq, List.cons.injEq, and_true]
    have : Nat.beq (k + 1) 0 = false := rfl
    rw [this, Bool.false_or]
    omega

private theorem all_of_sumP {α : Type} (p : α → Bool) : ∀ (l : List α), (l.map fun b => cond (p b) 0 1).sum = 0 →
    l.all p = true
  | [], _ => rfl
  | b :: bs, h => by
    rw [List.map_cons, List.sum_cons] at h
    cases hb : p b <;> rw [hb] at h
    · exact absurd h (by simp)
    · rw [List.all_cons, hb, Bool.true_and]; exact all_of_sumP p bs (by simpa using h)

/-- `getD` past a prefix (proof help, as `LvmMPXLayout`'s). -/
private theorem getD_drop_le' {α : Type} (l : List α) (n i : ℕ) (d : α) (h : n ≤ i) :
    l.getD i d = (l.drop n).getD (i - n) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' h]

set_option maxRecDepth 100000 in
/-- The layout, the blocks' tallies and sizes, `|π|`, and the FS messages' facts at `P20` (lvm2 roll 11, `S2GM`, R11-X:
restated at M′'s schedule; there is no `openRec` phase: `nPre`, `alphaPos 0` and `capRecOff` are `C_main`'s
`nPreM`, `foldPosM 0 0` and the end of its cap, while `nChain`, `alpha1Pos`, `capRec1Off`, `f2Off` are the schedule
functions' values on `C_rec`'s absent levels; M′'s positions are `LvmMPXLayout`'s). -/
theorem layout_all_P20 :
    (nPre pX = 1241 ∧ nChain pX = 1247 ∧ alphaPos pX 0 = 1244 ∧ capRec1Off pX = 141568 ∧
      capRecOff pX = 14176 ∧ (fsMsgs pX).length = 1338 ∧
      (fsMsgs pX).getD 1246 (0, 0) = (141664, 48) ∧ alpha1Pos pX 0 = 1247 ∧ f2Off pX = 141712 ∧
      (fsMsgs pX).getD 1243 (0, 0) = (141520, 48)) ∧
    (1 + ((blocks pX).map Blk.count).sum = qS pX ∧
      47 + ((blocks pX).map Blk.trBytes).sum = (tally pX).trace ∧
      ((blocks pX).map fun b => match b with | .opn t _ _ => t | _ => 0).sum = (tally pX).nLeaf ∧
      ((blocks pX).map fun b => match b with | .opn t _ p => t * p | _ => 0).sum = (tally pX).nNode) ∧
    (6 + ((blocks pX).map Blk.lanes).sum = streamLanes pX ∧
      8 + ((blocks pX).map Blk.pBytes).sum = piSize pX ∧
      (blocks pX).all (fun b => match b with
        | .one _ len => len % 8 == 0 && 32 ≤ len | .opn _ row _ => row % 8 == 0) = true) ∧
    piSize pX = 332336 ∧
    (fsMsgs pX).all (fun m => 32 + m.2 ≤ queryCap) = true ∧
    ((fsMsgs pX).take (nChain pX - 1)).all (fun m =>
      m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ piSize pX && 32 + m.2 ≤ queryCap) = true ∧
    ((blocks pX).all blkLensOkL = true ∧ 8 + 8 * ((blocks pX).map blkPieceLenL).sum = piSize pX) ∧
    ((blocks pX).map blkPCostL).sum = 2262005 ∧ ((blocks pX).map blkTCostL).sum = 2673559 ∧
    ((blocks pX).map blkPOutsL).sum = 41541 ∧ ((blocks pX).map blkTOutsL).sum = 75587 ∧
    ((blocks pX).map blkPSizeL).sum = 69705 ∧ ((blocks pX).map blkTSizeL).sum = 74034 := by
  -- the block sums from one walk (`bW`), the rest as before; one kernel evaluation (GOLF-DEC3)
  have h : nPre pX = 1241 ∧ nChain pX = 1247 ∧ alphaPos pX 0 = 1244 ∧ (recL pX 0).fold = 0 ∧
      capRecOff pX = 14176 ∧ alpha1Pos pX 0 = 1247 ∧
      ((fsMsgs pX).drop 1243).take 4 = [(141520, 48), (141568, 48), (141616, 48), (141664, 48)] ∧
      qS pX = 3895 ∧ (tally pX).trace = 604743 ∧ (tally pX).nLeaf = 250 ∧ (tally pX).nNode = 2306 ∧
      streamLanes pX = 75593 ∧ piSize pX = 332336 ∧
      mW 332336 (fsMsgs pX) 1246 0 0 0 = [1338, 0, 0] ∧
      bW Blk.count Blk.trBytes (fun b => match b with | .opn t _ _ => t | _ => 0)
        (fun b => match b with | .opn t _ p => t * p | _ => 0) Blk.lanes Blk.pBytes
        (fun b => cond (match b with
          | .one _ len => len % 8 == 0 && 32 ≤ len | .opn _ row _ => row % 8 == 0) 0 1)
        (fun b => cond (blkLensOkL b) 0 1) blkPieceLenL blkPCostL blkTCostL blkPOutsL blkTOutsL blkPSizeL
        blkTSizeL (blocks pX) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 =
        [3894, 604696, 250, 2306, 75587, 332328, 0, 0, 41541, 2262005, 2673559, 41541, 75587, 69705, 74034] := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6, hd, hq, htr, hl, hn, hT, hpi, hm, hw⟩ := h
  rw [mW_eq] at hm
  simp only [Nat.zero_add, List.cons.injEq, and_true] at hm
  obtain ⟨hlen, hc, hok⟩ := hm
  have hg : ∀ i < 4, (fsMsgs pX).getD (1243 + i) (0, 0) = (((fsMsgs pX).drop 1243).take 4).getD i (0, 0) := by
    intro i hi
    rw [getD_drop_le' _ 1243 _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  have g0 : (fsMsgs pX).getD 1243 (0, 0) = (141520, 48) := by have := hg 0 (by omega); rw [hd] at this; exact this
  have g3 : (fsMsgs pX).getD 1246 (0, 0) = (141664, 48) := by have := hg 3 (by omega); rw [hd] at this; exact this
  have hA : nPre pX = 1241 ∧ nChain pX = 1247 ∧ alphaPos pX 0 = 1244 ∧ capRec1Off pX = 141568 ∧
      capRecOff pX = 14176 ∧ (fsMsgs pX).length = 1338 ∧
      (fsMsgs pX).getD 1246 (0, 0) = (141664, 48) ∧ alpha1Pos pX 0 = 1247 ∧ f2Off pX = 141712 ∧
      (fsMsgs pX).getD 1243 (0, 0) = (141520, 48) := by
    refine ⟨h1, h2, h3, ?_, h5, hlen, g3, h6, ?_, g0⟩
    · rw [capRec1Off, h1, h4, show 1241 + 2 + 0 = 1243 from rfl, g0]; rfl
    · rw [f2Off, h2, show 1247 - 1 = 1246 from rfl, g3]; rfl
  have e : (1246 : ℕ) = nChain pX - 1 := by rw [h2]
  rw [← hpi, e] at hok
  rw [bW_eq] at hw
  simp only [Nat.zero_add, List.cons.injEq, and_true] at hw
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ := hw
  refine ⟨hA, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, all_of_sum _ _ w7⟩, hpi, all_of_sumP _ _ hc, all_of_sumP _ _ hok,
    ⟨all_of_sum _ _ w8, ?_⟩,
    w10, w11, w12, w13, w14, w15⟩
  · rw [w1, hq]
  · rw [w2, htr]
  · rw [w3, hl]
  · rw [w4, hn]
  · rw [w5, hT]
  · rw [w6, hpi]
  · rw [w9, hpi]

/-- **The layout numbers at `P20`** (re-decided at every freeze; lvm2 roll 11, `S2GM`: no `openRec`, so these `C_rec`
functions take their values on absent levels; `C_main`'s opening is `LvmMPXLayout.layoutM_P20`). -/
theorem layout_P20 : nPre pX = 1241 ∧ nChain pX = 1247 ∧ alphaPos pX 0 = 1244 ∧
    capRec1Off pX = 141568 ∧ capRecOff pX = 14176 ∧ (fsMsgs pX).length = 1338 ∧
    (fsMsgs pX).getD 1246 (0, 0) = (141664, 48) ∧ alpha1Pos pX 0 = 1247 ∧ f2Off pX = 141712 ∧
    (fsMsgs pX).getD 1243 (0, 0) = (141520, 48) :=
  layout_all_P20.1

/-- **The blocks are `V_S`'s queries** (`LvmSchedule.tally`): `qS − 1` entries after `q₀`, the
trace bytes, the leaf and node counts. -/
theorem blocks_tally : 1 + ((blocks pX).map Blk.count).sum = qS pX ∧
    47 + ((blocks pX).map Blk.trBytes).sum = (tally pX).trace ∧
    ((blocks pX).map fun b => match b with | .opn t _ _ => t | _ => 0).sum = (tally pX).nLeaf ∧
    ((blocks pX).map fun b => match b with | .opn t _ p => t * p | _ => 0).sum = (tally pX).nNode :=
  layout_all_P20.2.1

end Lvm.X
end BroadLvmXLayout
