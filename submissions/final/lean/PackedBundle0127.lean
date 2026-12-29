import LvmKeccakSymAdj
import LvmQSigPre
import PackedBundle0090Part2
import RecursionFast.Library.Words

section ScopeLvmQLinkBridge
-- New for lvm (WP-11b-QL): from Q_link's lane conditions to the byte-level trace conditions.
-- `wordsBytes`/`ofLE` are the Library's (`RecursionFast.Library.Words`).

-- ===== merged from `LvmQLinkStream` (GOLF module merge: `LvmQLinkStream.lean` is now a stub importing `LvmQLinkBridge`) =====
section
-- New for lvm (WP-11b-QL). `entryAt`, `readEntries`, `WfAt`, `entry_bytes`, `take_readEntries` are
-- adapted from rf-k/submissions/flock-recursive/lean/FRNodeReadCore.lean and FRNodeRun4.lean@8bff272b
-- (`Read.entryAt`, `Read.readItems`, `WfAt`, `entry_bytes`, `take_readItems`): FR's `Item` replaced by
-- a plain query length. The lane-level link (`LaneLink`) and its bridge to `LinkOk` are new.

/-!
# The stream as lanes, the trace it encodes, and Q_link's conditions on lanes

The circuit sees the child's stream `Σ = tagTrace ‖ traceBytes tr` as **lanes** (`ws : List Word`,
eight little-endian bytes each; `wordsBytes ws` the bytes). The trace is read off the stream at the
plan's offsets (`decode p ws`, FR's `readItems`): entry `0` at byte `1`, entry `i + 1` at
`o_i + 40 + |q_i|`, its query the `|q_i|` bytes after the length word, its answer the next 32.
Every entry after `q₀` starts on a lane (`eLane`), its answer at lane `ansLane`.

**`LaneLink p ws`** is what Q_link asserts, lane by lane: the first two lanes are the constants
`0x54 ‖ enc64 7 ‖ q₀`, every length lane is the plan's length, every FS query's first four lanes
are its state entry's answer lanes, every node query holds the previous answer's four lanes in the
half its position bit selects, and every path ends on its cap node; the stream covers the trace.
**`linkOk_of_laneLink`**: then `decode p ws` is a trace of the schedule (`LinkOk`), and
**`stream_of_laneLink`**: the stream's first `hashedLen p` bytes are `tagTrace :: traceBytes`
of it.
-/

set_option autoImplicit false

namespace Lvm.QLink

open RecursionFast Lvm Lvm.Replay

/-! ## Reading entries off a byte stream (FR's `readItems`) -/

/-- The entry at byte `o` with a query of `len` bytes: the `len` bytes after the length word, then
the 32-byte answer. -/
def entryAt (B : List UInt8) (o len : Nat) : ByteArray × Digest :=
  (⟨((B.drop (o + 8)).take len).toArray⟩, Vector.ofFn fun i : Fin 32 => B.getD (o + 8 + len + i.val) 0)

/-- The entries of query lengths `ls` from byte `o` on. -/
def readEntries (B : List UInt8) : Nat → List Nat → Trace
  | _, [] => []
  | o, len :: ls => entryAt B o len :: readEntries B (o + 40 + len) ls

/-- The length words of the entries are their query lengths. -/
def WfAt (B : List UInt8) : Nat → List Nat → Prop
  | _, [] => True
  | o, len :: ls => (B.drop o).take 8 = enc64 len ∧ WfAt B (o + 40 + len) ls

/-- The bytes entries of query lengths `ls` take. -/
def slenS (ls : List Nat) : Nat := (ls.map (40 + ·)).sum

theorem readEntries_length (B : List UInt8) : ∀ (o : Nat) (ls : List Nat), (readEntries B o ls).length = ls.length
  | _, [] => rfl
  | o, _ :: ls => by simp [readEntries, readEntries_length B _ ls]

theorem entry_bytes {B : List UInt8} {o len : Nat} (hl : o + 40 + len ≤ B.length)
    (hw : (B.drop o).take 8 = enc64 len) :
    (B.drop o).take (40 + len) = enc64 (entryAt B o len).1.size ++ (entryAt B o len).1.data.toList ++
      (entryAt B o len).2.toList := by
  have hq : (entryAt B o len).1.size = len := by
    show ((B.drop (o + 8)).take len).toArray.size = _
    rw [List.size_toArray, List.length_take, List.length_drop]; (clear * - hl; omega)
  have h1 : (entryAt B o len).1.data.toList = ((B.drop o).drop 8).take len := by
    show ((B.drop (o + 8)).take len).toArray.toList = _
    rw [List.toList_toArray, List.drop_drop, Nat.add_comm]
  have h2 : (entryAt B o len).2.toList = ((B.drop o).drop (8 + len)).take 32 := by
    simp only [entryAt, Vector.toList_ofFn]
    refine List.ext_getElem (by simp only [List.length_ofFn, List.length_take, List.length_drop]; (clear * - hl hq; omega))
      fun i h₁ h₂ => ?_
    simp only [List.length_ofFn] at h₁
    rw [List.getElem_ofFn]
    simp only
    rw [List.getElem_take, List.getElem_drop, List.getElem_drop, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by (clear * - hl hq h₁; omega)), Option.getD_some]
    congr 1; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
  rw [hq, show 40 + len = 8 + (len + 32) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), List.take_add, List.take_add, hw, h1, h2, List.drop_drop,
    List.drop_drop]
  simp only [List.append_assoc, List.drop_drop, Nat.add_assoc]

theorem traceBytes_cons (e : ByteArray × Digest) (tr : Trace) :
    traceBytes (e :: tr) = (enc64 e.1.size ++ e.1.data.toList ++ e.2.toList) ++ traceBytes tr := by
  simp [traceBytes]

/-- **On well-formed bytes, the entries' span is the encoding of what `readEntries` reads.** -/
theorem take_readEntries (B : List UInt8) : ∀ (ls : List Nat) (o : Nat), WfAt B o ls →
    o + slenS ls ≤ B.length → (B.drop o).take (slenS ls) = traceBytes (readEntries B o ls)
  | [], _, _, _ => by simp [slenS, readEntries, traceBytes]
  | len :: ls, o, ⟨hw, hr⟩, hl => by
    have hs : slenS (len :: ls) = (40 + len) + slenS ls := by simp [slenS]
    rw [hs] at hl ⊢
    rw [List.take_add, entry_bytes (by (clear * - hl hs; omega)) hw, List.drop_drop, ← Nat.add_assoc,
      take_readEntries B ls _ hr (by (clear * - hl hs; omega)), readEntries, traceBytes_cons]

theorem readEntries_getD (B : List UInt8) : ∀ (ls : List Nat) (o i : Nat), i < ls.length →
    (readEntries B o ls).getD i dflt = entryAt B (o + slenS (ls.take i)) (ls.getD i 0)
  | [], _, _, h => absurd h (by simp)
  | len :: ls, o, 0, _ => by simp [readEntries, slenS]
  | len :: ls, o, i + 1, h => by
    simp only [readEntries, List.getD_cons_succ, List.take_succ_cons]
    rw [readEntries_getD B ls _ i (by simpa using h)]
    congr 1
    simp [slenS]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)

/-! ## The trace a stream of lanes encodes -/

/-- Lane `j` as a number. -/
def lw (ws : List Word) (j : Nat) : Nat := (ws.getD j 0).toNat

/-- Lane 0 of every stream: `0x54 ‖ enc64 7 [0..7)`. -/
def lane0C : Nat := 0x754

end Lvm.QLink
end
-- ===== end of `LvmQLinkStream` =====

/-!
# From lanes to bytes: `LaneLink` ⇒ `LinkOk`

* `u64At_eq`: the driver's little-endian word reader is `ofLE` of the eight bytes;
  `answerBits_lanes`: a decoded answer's challenge bits are its first three lanes.
* `wordsBytes_slice`: the bytes of lanes `[a, a + n)` of the stream are `wordsBytes` of the lane
  slice; `slice_eq`: equal lanes give equal slices.
* `posVal_shift`, `posVal_bit`: the driver's positions (`posVal` on the decoded trace) are the
  lanes' bits (`posL`, `ansBit`).
* **`linkOk_of_laneLink`**: with the plan's static stream facts (`StreamOk`, decided per parameter
  set), Q_link's lane conditions make the decoded trace a trace of the schedule;
  **`stream_of_laneLink`**: the stream's first `hashedLen p` bytes are `tagTrace :: traceBytes` of it.
-/

set_option autoImplicit false

namespace Lvm.QLink

open RecursionFast Lvm Lvm.Replay

/-! ## Words and bytes -/

theorem or_shift_add {acc b k : Nat} (hacc : acc < 2 ^ k) : acc ||| b <<< k = acc + b <<< k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hacc]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)

theorem or8 (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) (h0 : x0 < 256) (h1 : x1 < 256) (h2 : x2 < 256)
    (h3 : x3 < 256) (h4 : x4 < 256) (h5 : x5 < 256) (h6 : x6 < 256) (_h7 : x7 < 256) :
    (x0 * 2 ^ (8 * 0) ||| x1 * 2 ^ (8 * 1) ||| x2 * 2 ^ (8 * 2) ||| x3 * 2 ^ (8 * 3) ||| x4 * 2 ^ (8 * 4) |||
      x5 * 2 ^ (8 * 5) ||| x6 * 2 ^ (8 * 6) ||| x7 * 2 ^ (8 * 7)) =
    x0 + 256 * (x1 + 256 * (x2 + 256 * (x3 + 256 * (x4 + 256 * (x5 + 256 * (x6 + 256 * (x7 + 256 * 0))))))) := by
  simp only [← Nat.shiftLeft_eq]
  rw [or_shift_add (k := 8 * 1) (by simp; (clear * - h0; omega)), or_shift_add (k := 8 * 2) (by simp [Nat.shiftLeft_eq]; (clear * - h0 h1; omega)),
    or_shift_add (k := 8 * 3) (by simp [Nat.shiftLeft_eq]; (clear * - h0 h1 h2; omega)),
    or_shift_add (k := 8 * 4) (by simp [Nat.shiftLeft_eq]; (clear * - h0 h1 h2 h3; omega)),
    or_shift_add (k := 8 * 5) (by simp [Nat.shiftLeft_eq]; (clear * - h0 h1 h2 h3 h4; omega)),
    or_shift_add (k := 8 * 6) (by simp [Nat.shiftLeft_eq]; (clear * - h0 h1 h2 h3 h4 h5; omega)),
    or_shift_add (k := 8 * 7) (by simp [Nat.shiftLeft_eq]; (clear * - h0 h1 h2 h3 h4 h5 h6; omega))]
  simp only [Nat.shiftLeft_eq]; ring

theorem toNat_byte_shift (x : UInt8) (i : Nat) (hi : i < 8) :
    (x.toUInt64 <<< (8 * i).toUInt64).toNat = x.toNat * 2 ^ (8 * i) := by
  rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
  have hx := x.toNat_lt
  have h1 : (8 * i).toUInt64.toNat % 64 = 8 * i := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by (clear * - hi; omega) : 8 * i < 2 ^ 64),
      Nat.mod_eq_of_lt (by (clear * - hi; omega))]
  rw [h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  calc x.toNat * 2 ^ (8 * i) < 256 * 2 ^ (8 * i) := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    _ ≤ 2 ^ 64 := by
        rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) (by (clear * - hi; omega))

/-- **The driver's word reader** is the little-endian number of the eight bytes. -/
theorem u64At_eq (b : ByteArray) (o : Nat) :
    u64At b o = ofLE ((List.range 8).map fun i => b.get! (o + i)) := by
  simp only [u64At, UInt64.toNat_or]
  rw [toNat_byte_shift _ 0 (by (clear * -; omega)), toNat_byte_shift _ 1 (by (clear * -; omega)), toNat_byte_shift _ 2 (by (clear * -; omega)),
    toNat_byte_shift _ 3 (by (clear * -; omega)), toNat_byte_shift _ 4 (by (clear * -; omega)), toNat_byte_shift _ 5 (by (clear * -; omega)),
    toNat_byte_shift _ 6 (by (clear * -; omega)), toNat_byte_shift _ 7 (by (clear * -; omega))]
  rw [or8 _ _ _ _ _ _ _ _ (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)
    (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)]
  simp [List.range_succ, ofLE, Nat.add_zero]

theorem wordsBytes_cons (w : Word) (ws : List Word) : wordsBytes (w :: ws) = wordBytes w ++ wordsBytes ws := rfl

theorem wordsBytes_drop (ws : List Word) : ∀ a, (wordsBytes ws).drop (8 * a) = wordsBytes (ws.drop a)
  | 0 => rfl
  | a + 1 => by
    cases ws with
    | nil => simp [wordsBytes]
    | cons w ws =>
      rw [wordsBytes_cons, show 8 * (a + 1) = 8 + 8 * a by ring, ← List.drop_drop,
        List.drop_left' (wordBytes_length w), wordsBytes_drop ws a]
      rfl

theorem wordsBytes_take (ws : List Word) : ∀ n, (wordsBytes ws).take (8 * n) = wordsBytes (ws.take n)
  | 0 => by simp [wordsBytes]
  | n + 1 => by
    cases ws with
    | nil => simp [wordsBytes]
    | cons w ws =>
      rw [wordsBytes_cons, show 8 * (n + 1) = 8 + 8 * n by ring, List.take_add,
        List.take_left' (wordBytes_length w), List.drop_left' (wordBytes_length w), wordsBytes_take ws n]
      rfl

/-- **The bytes of lanes `[a, a + n)`.** -/
theorem wordsBytes_slice (ws : List Word) (a n : Nat) :
    ((wordsBytes ws).drop (8 * a)).take (8 * n) = wordsBytes ((ws.drop a).take n) := by
  rw [wordsBytes_drop, wordsBytes_take]

/-- Equal lanes give equal slices. -/
theorem slice_eq {ws : List Word} {a b n : Nat} (ha : a + n ≤ ws.length) (hb : b + n ≤ ws.length)
    (h : ∀ l < n, lw ws (a + l) = lw ws (b + l)) : (ws.drop a).take n = (ws.drop b).take n := by
  refine List.ext_getElem (by simp; (clear * - ha hb; omega)) fun l h1 h2 => ?_
  simp only [List.getElem_take, List.getElem_drop]
  have hl : l < n := by simp at h1; (clear * - h1; omega)
  have := h l hl
  have ea : ws.getD (a + l) 0 = ws[a + l] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by (clear * - ha hl; omega)), Option.getD_some]
  have eb : ws.getD (b + l) 0 = ws[b + l] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by (clear * - hb hl; omega)), Option.getD_some]
  simp only [lw] at this
  rw [ea, eb] at this
  exact BitVec.eq_of_toNat_eq this

theorem lw_of_slice {ws : List Word} {a n l : Nat} (hl : l < n) (h : a + n ≤ ws.length) :
    ((ws.drop a).take n).getD l 0 = ws.getD (a + l) 0 := by
  simp [List.getD_eq_getElem?_getD, hl]

/-! ## The bits of a decoded answer -/

/-- The four lanes of a digest whose bytes are `wordsBytes` of them. -/
theorem u64At_digest {a : Digest} {w : List Word} (hw : w.length = 4) (ha : a.toList = wordsBytes w)
    {k : Nat} (hk : k < 4) : u64At (digestBytes a) (8 * k) = (w.getD k 0).toNat := by
  rw [u64At_eq]
  have hb : ∀ i < 8, (digestBytes a).get! (8 * k + i) = (wordsBytes w).getD (8 * k + i) 0 := by
    intro i hi; rw [get!_bl, bl_digestBytes, ha]
  have e : (List.range 8).map (fun i => (digestBytes a).get! (8 * k + i)) = wordBytes (w.getD k 0) := by
    have hwb := wordsBytes_slice w k 1
    rw [List.take_one, show (w.drop k).head? = some (w.getD k 0) by
      simp [List.getD_eq_getElem?_getD, List.head?_drop, List.getElem?_eq_getElem (by (clear * - hw hk; omega) : k < w.length)]] at hwb
    simp only [Option.toList_some] at hwb
    rw [show wordsBytes [w.getD k 0] = wordBytes (w.getD k 0) by simp [wordsBytes]] at hwb
    rw [← hwb]
    refine List.ext_getElem (by simp [wordsBytes_length]; (clear * - hw hk; omega)) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, hb i h1, List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
    · rfl
  rw [e, ofLE_wordBytes]

section
variable {p : Params}

end

section
variable {p : Params} {ws : List Word}

end

/-! ## Positions -/

theorem lw_lt (ws : List Word) (j : Nat) : lw ws j < 2 ^ 64 := (ws.getD j 0).isLt

section
variable {p : Params} {ws : List Word}

end

/-! ## The bridge -/

section
variable {p : Params} {ws : List Word}

theorem wfAt_of (B : List UInt8) : ∀ (ls : List Nat) (o : Nat),
    (∀ i < ls.length, (B.drop (o + slenS (ls.take i))).take 8 = enc64 (ls.getD i 0)) → WfAt B o ls
  | [], _, _ => trivial
  | len :: ls, o, h => by
    refine ⟨by simpa [slenS] using h 0 (by simp), wfAt_of B ls _ fun i hi => ?_⟩
    have := h (i + 1) (by simpa using hi)
    simp only [List.take_succ_cons, slenS, List.map_cons, List.sum_cons, List.getD_cons_succ] at this
    simpa [slenS, Nat.add_assoc] using this

theorem drop_take_of_take {l : List UInt8} {a n m : Nat} (h : a + n ≤ m) :
    (l.drop a).take n = ((l.take m).drop a).take n := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by (clear * - n m a h; omega))]

end

end Lvm.QLink

end ScopeLvmQLinkBridge
