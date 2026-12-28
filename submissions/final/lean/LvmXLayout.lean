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

/-- The all-zero digest. -/
def zeroDigest : Digest := Vector.replicate 32 0

/-! ## The driver -/

/-- The challenge bits of an answer: lanes 0–2 as one 192-bit number, lane 0 lowest. -/
def answerBits (a : Digest) : Nat :=
  let b := digestBytes a
  u64At b 0 + 2 ^ 64 * u64At b 8 + 2 ^ 128 * u64At b 16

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

/-- The draw value `N = c₀ + 2^64·c₁` of an answer (lanes 0–1; FORMAT6 §5 positions). -/
def drawN (a : Digest) : ℕ := u64At (digestBytes a) 0 + 2 ^ 64 * u64At (digestBytes a) 8

/-- The PoW lane of an answer (lane 2, FORMAT6 §4). -/
def powLane (a : Digest) : ℕ := u64At (digestBytes a) 16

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

/-! ## What `Q_link` asserts, what an entry carries -/

/-- The position of a node entry: `(N(a_pd) >> sh) mod 2^h`. -/
def posOf (tr : Trace) (pd sh h : ℕ) : ℕ := (drawN (aOf tr pd) >>> sh) % 2 ^ h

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

end Lvm6.Q

end ScopeLvm6QPlan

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

/-! ## Byte facts -/

theorem bl_size (b : ByteArray) : (bl b).length = b.size := (size_bl b).symm

theorem ba_of_bl {a b : ByteArray} (h : bl a = bl b) : a = b := ba_ext h

/-- The bytes `[a, a + n)` of `π`, inside the body read at `a` (season 1's `bl_extract_body`). -/
theorem bl_extract_body {π : ByteArray} {a : ℕ} {c rest : List UInt8} (h : (bl π).drop a = c ++ rest)
    {n : ℕ} (hn : c.length = n) : bl (π.extract a (a + n)) = c := by
  rw [bl_extract, h, Nat.add_sub_cancel_left, List.take_left' hn]

section
variable {P : List PE6} {c : Digest} {tr : Trace}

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

/-! Per block, the measures of its output segments (`LvmXTop.segAll`): `segCost`, `segOuts` and
`segSize` (`LvmXSeg`) of `blkPSeg 0 b` and `blkTSeg 0 b` (`LvmXOutSeg`), each `+ 1` for its `cat`
where the measure counts it. -/

/-! ## All the static numbers at `P20`, in one kernel evaluation

`layout_P20`, `blocks_tally`, `blocks_sizes` and the chain's facts (`LvmXChainL`: `piSize_eq`,
`msgs_cap`, `msgs_ok`; `LvmXOut`: `blocks_lens`; `LvmXTop`: the segments' measures) all evaluate the schedule, the blocks, the tally or the FS messages at `pX`;
one decision evaluates each of them once (separately they cost 1–3 s of kernel time each). -/

/-! Proof help (GOLF-DEC3): the fifteen block sums and checks of `layout_all_P20` in one walk of the blocks with
`Nat.add` accumulators (`bW`), instead of fifteen `map`/`sum` walks (about 0.6 M kernel heartbeats each). -/

end Lvm.X
end BroadLvmXLayout
