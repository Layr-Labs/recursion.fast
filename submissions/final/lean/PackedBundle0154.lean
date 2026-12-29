import PackedBundle0135
import ProjectedTapeWords

section BroadPackedBundle0137Part1
section ScopeLvm6QLinkBridge
-- New for lvm6 (WP CA, Q_link). Season 1's lane bridge (`LvmQLinkBridge`: `LaneLink`, `linkOk_of_laneLink`)
-- re-targeted from a schedule's `plan p` to any lvm6 plan `P : List PE6`: the `q₀` of lvm6, the seed
-- `a₀ ‖ c ‖ HDR`, positions from the 128-bit draw value `N` of a named draw entry.

/-!
# From lanes to the trace (Q_link, the lane bridge)

The stream words `ws` hold `Σ = 0x54 ‖ traceBytes tr`, entry `i ≥ 1` from the word `eLane6 P i`
(its length word; the query from the next word on; the answer after the query).

* **`LaneLink6 P vk c ws`**: `Q_link`'s conditions lane by lane: the stream covers the trace, the two
  constant lanes, every length lane, every chain query's state lanes, the seed's `a₀` and `c`
  lanes, every node query's selected half, every path's cap node.
* **`linkOk6_of_laneLink6`**: with the plan's static stream facts (`streamOkL6`, decided per
  `Shape`), `LaneLink6` makes the decoded trace a trace of the plan (`LinkOk6`).
-/

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay Lvm.QLink

/-! ## Offsets of the plan's entries in the stream -/

/-- The plan's query lengths. -/
def lens6 (P : List PE6) : List ℕ := P.map PE6.len

/-- The byte offset of entry `i` in the stream. -/
def bOff6 (P : List PE6) (i : ℕ) : ℕ := 1 + slenS ((lens6 P).take i)

/-- The word of entry `i`'s length (entries `i ≥ 1` start on a word). -/
def eLane6 (P : List PE6) (i : ℕ) : ℕ := bOff6 P i / 8

/-- The first word of entry `i`'s answer (`q₀`'s answer is words 2–5). -/
def ansLane6 (P : List PE6) (i : ℕ) : ℕ :=
  if i = 0 then 2 else eLane6 P i + 1 + (P.getD i default).len / 8

/-- Bit `n` of the answer words of entry `e`. -/
def ansBit6 (P : List PE6) (ws : List Word) (e n : ℕ) : Bool :=
  (lw ws (ansLane6 P e + n / 64)).testBit (n % 64)

/-- The number of `h` answer bits of entry `e` from bit `s`. -/
def posL6 (P : List PE6) (ws : List Word) (e s h : ℕ) : ℕ :=
  ((List.range h).map fun z => if ansBit6 P ws e (s + z) then 2 ^ z else 0).sum

/-- Word 1 of every stream: the last byte of `enc64 7` (zero) and `q₀`. -/
def lane1C6 : ℕ := ofLE (0 :: q06)

/-! ## The plan's static stream facts -/

/-- What the bridge needs of an entry (decided per `Shape`). -/
def entryOk6 (P : List PE6) (e : PE6) (i : ℕ) : Bool :=
  match e.k with
  | .q0 => i == 0 && e.len == 7
  | .seed => i == 1 && decide (64 ≤ e.len)
  | .fs st _ => decide (32 ≤ e.len) && decide (st < i) && decide (1 ≤ i)
  | .leaf => decide (1 ≤ i)
  | .node pd sh h lvl cap =>
    e.len == 64 && decide (2 ≤ i) && decide (lvl < h) && decide (sh + h ≤ 128) && decide (pd < i) &&
      decide (1 ≤ pd) &&
      (match cap with
       | none => true
       | some (ce, co, path) => co % 8 == 0 && decide (path ≤ h) && decide (32 ≤ co) &&
           decide (co + 32 * 2 ^ (h - path) ≤ (P.getD ce default).len) && decide (1 ≤ ce) && decide (ce < i))

/-- Every entry passes `entryOk6`, every length after `q₀` is whole words. -/
def streamOkL6 (P : List PE6) : Bool :=
  (P.tail.all fun e => e.len % 8 == 0) && P.zipIdx.all fun x => entryOk6 P x.1 x.2

section
variable {P : List PE6}

theorem lens6_length (P : List PE6) : (lens6 P).length = P.length := by simp [lens6]

theorem lens6_getD (P : List PE6) (i : ℕ) : (lens6 P).getD i 0 = (P.getD i default).len := by
  simp only [lens6, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> rfl

theorem bOff6_succ (P : List PE6) {i : ℕ} (hi : i < P.length) :
    bOff6 P (i + 1) = bOff6 P i + 40 + (P.getD i default).len := by
  simp only [bOff6, slenS]
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [lens6_length]; exact hi)]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [← lens6_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [lens6_length]; exact hi)]
  simp; omega

theorem hashedLen6_eq (P : List PE6) : hashedLen6 P = 1 + slenS (lens6 P) := by
  simp [hashedLen6, slenS, lens6, Function.comp_def]

theorem bOff6_end (P : List PE6) : bOff6 P P.length = hashedLen6 P := by
  simp only [bOff6, hashedLen6_eq]; rw [← lens6_length, List.take_length]

theorem bOff6_mono (P : List PE6) : ∀ {i j : ℕ}, i ≤ j → j ≤ P.length → bOff6 P i ≤ bOff6 P j
  | i, j, hij, hj => by
    induction j with
    | zero => have : i = 0 := by omega
              subst this; exact le_rfl
    | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · rw [bOff6_succ P (by omega)]; have := ih (by omega) (by omega); omega
      · have : i = j + 1 := by omega
        subst this; exact le_rfl

theorem entry6_end (P : List PE6) {i : ℕ} (hi : i < P.length) :
    bOff6 P i + 40 + (P.getD i default).len ≤ hashedLen6 P := by
  rw [← bOff6_succ P hi, ← bOff6_end]; exact bOff6_mono P (by omega) le_rfl

end

/-! ## The decoded entries -/

section
variable {P : List PE6} {ws : List Word}

theorem decode6_getD (P : List PE6) (ws : List Word) {i : ℕ} (hi : i < P.length) :
    (decode6 P ws).getD i dflt = entryAt (wordsBytes ws) (bOff6 P i) (P.getD i default).len := by
  rw [decode6, show P.map PE6.len = lens6 P from rfl, readEntries_getD _ _ _ _ (by rw [lens6_length]; exact hi),
    lens6_getD]; rfl

theorem decode6_length (P : List PE6) (ws : List Word) : (decode6 P ws).length = P.length := by
  rw [decode6, readEntries_length, List.length_map]

theorem bl_qOf6 (P : List PE6) (ws : List Word) {i : ℕ} (hi : i < P.length) :
    bl (qOf (decode6 P ws) i) = ((wordsBytes ws).drop (bOff6 P i + 8)).take (P.getD i default).len := by
  simp only [qOf, decode6_getD P ws hi, entryAt]; rfl

theorem aOf_toList6 (P : List PE6) (ws : List Word) {i : ℕ} (hi : i < P.length)
    (hB : bOff6 P i + 40 + (P.getD i default).len ≤ (wordsBytes ws).length) :
    (aOf (decode6 P ws) i).toList = ((wordsBytes ws).drop (bOff6 P i + 8 + (P.getD i default).len)).take 32 := by
  simp only [aOf, decode6_getD P ws hi, entryAt, Vector.toList_ofFn]
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_take, List.length_drop]; omega)
    fun x h1 h2 => ?_
  simp only [List.length_ofFn] at h1
  rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem qOf_size6 (P : List PE6) (ws : List Word) {i : ℕ} (hi : i < P.length)
    (hB : bOff6 P i + 40 + (P.getD i default).len ≤ (wordsBytes ws).length) :
    (qOf (decode6 P ws) i).size = (P.getD i default).len := by
  rw [size_bl, bl_qOf6 P ws hi, List.length_take, List.length_drop]; omega

theorem hB6 (hw : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (hi : i < P.length) :
    bOff6 P i + 40 + (P.getD i default).len ≤ (wordsBytes ws).length := by
  rw [wordsBytes_length]; have := entry6_end P hi; omega

end

/-! ## Positions -/

theorem testBit_two (u0 u1 : ℕ) (h0 : u0 < 2 ^ 64) (n : ℕ) :
    (u0 + 2 ^ 64 * u1).testBit n = (if n < 64 then u0.testBit n else u1.testBit (n - 64)) := by
  rw [show u0 + 2 ^ 64 * u1 = 2 ^ 64 * u1 + u0 by ring, Nat.testBit_two_pow_mul_add _ h0]

theorem posOf_lt (tr : Trace) (pd sh h : ℕ) : posOf tr pd sh h < 2 ^ h := Nat.mod_lt _ (Nat.two_pow_pos h)

theorem posL6_eq (P : List PE6) (ws : List Word) (A e s : ℕ) :
    ∀ k, (∀ n, s ≤ n → n < s + k → ansBit6 P ws e n = A.testBit n) → posL6 P ws e s k = (A >>> s) % 2 ^ k
  | 0, _ => by simp [posL6, Nat.mod_one]
  | k + 1, hb => by
    have ih := posL6_eq P ws A e s k (fun n h1 h2 => hb n h1 (by omega))
    simp only [posL6, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero] at ih ⊢
    rw [ih, Nat.mod_pow_succ, hb (s + k) (by omega) (by omega), Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.toNat_testBit]
    cases A.testBit (s + k) <;> simp

theorem posL6_lt (P : List PE6) (ws : List Word) (e s : ℕ) : ∀ h, posL6 P ws e s h < 2 ^ h
  | 0 => by simp [posL6]
  | h + 1 => by
    have : posL6 P ws e s (h + 1) = posL6 P ws e s h + (if ansBit6 P ws e (s + h) then 2 ^ h else 0) := by
      simp [posL6, List.range_succ]
    rw [this, Nat.pow_succ]; have := posL6_lt P ws e s h
    split <;> omega

section
variable {P : List PE6} {ws : List Word}

end

/-! ## The bridge -/

theorem first16_6 : enc64 lane0C ++ enc64 lane1C6 =
    [0x54, 7, 0, 0, 0, 0, 0, 0, 0, 0x6C, 0x76, 0x6D, 0x36, 0x2F, 0x31, 0] := by decide

section
variable {P : List PE6} {c : Digest} {ws : List Word}

end

end Lvm6.Q

end ScopeLvm6QLinkBridge

end BroadPackedBundle0137Part1

section BroadPackedBundle0154
section ScopeLvm6QLink
-- New for lvm6 (WP CA, Q_link). Season 1's `Q_link` program and its soundness (`LvmQLinkSound`:
-- `qlink`, `open_facts`, `qlinkCore_sound`) re-targeted from a schedule's `plan p`/`opens p` to an lvm6
-- plan `P : List PE6` and its openings `os` (checked against `P` by `opensOK`); the seed's statement
-- lanes checked against cells; its gadgets (`qltLoop`, `capLoop`, `nodeLoop`, `stepArr`) reused unchanged.

/-!
# `Q_link` for lvm6 (CA-2)

* **`Open6Q`**: an opening of the plan (first entry, `t` positions of `row`-byte leaves and `path`
  node queries, heights `h`, positions from draw `pd0 + j / per` at bit `(j mod per)·h`, cap at
  `(ce, co)`); **`opensOK P os`**: every opening sits in `P` at its first entry and every leaf or
  node entry of `P` lies in one (decided per `Shape`).
* **`qlink6 P os lay`**: the step array, the QLT loop (constant, length, chain and seed lanes, the
  sponge padding), per opening its cap and node loops (season 1's), and `seedChk` (no rows at FORMAT6
  v2.5: the seed is a chain entry and `Q_sig` binds the statement; v2.2's `seed` class keeps its check).
* **`qlink6_sound`**: where its rows and assertions hold, with its inputs where `Layout6` says
  (`QIn6`) and the static checks (`qOk6`), `QLinkConcl P c ws` for `c` the cells `lay.cp`.
-/

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.Loop Lvm.Loop.Build

/-! ## Openings -/

/-- An opening of the plan. -/
structure Open6Q where
  i0 : ℕ
  t : ℕ
  row : ℕ
  path : ℕ
  h : ℕ
  pd0 : ℕ
  per : ℕ
  ce : ℕ
  co : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The openings of a schedule (mirrors `walk`): one per `open` item with its cap found. -/
def opensGo (lv : ℕ → Lv) : WS6 → List It → List Open6Q
  | _, [] => []
  | w, it :: its =>
    (match it with
     | .open i =>
       let L := lv i
       match w.caps.find? (·.1 == i) with
       | none => []
       | some (_, ce, co, _) =>
         [⟨w.i, L.t, L.leaf, L.path, L.ht, w.i - 1 - L.gap - (L.d - 1), ppa L.ht, ce, co⟩]
     | _ => []) ++ opensGo lv (walkIt lv w it).2 its

/-- **The openings of a schedule's plan.** -/
def opens6 (lv : ℕ → Lv) (its : List It) : List Open6Q := opensGo lv w06 its

section
variable {P : List PE6} {os : List Open6Q}

/-- The lane offset of slot `y` from its position's leaf. -/
def slotOff6 (o : Open6Q) (y : ℕ) : ℕ := if y = 0 then 0 else 5 + o.row / 8 + 13 * (y - 1)

/-- The lanes of one position of an opening. -/
def posStride6 (o : Open6Q) : ℕ := 5 + o.row / 8 + 13 * o.path

end

/-! ## Layout, inputs, static checks -/

/-- Where `Q_link`'s cells are. -/
structure Layout6 where
  /-- Stream word `j` is the `K` cell `sb + j`. -/
  sb : ℕ
  /-- The node flag cell. -/
  fg : ℕ
  /-- The QLT table: entry `k` at cells `qt + 3k + {0, 1, 2}`. -/
  qt : ℕ
  /-- The position bits: per opening, `h` cells per (padded) position. -/
  bb : ℕ
  /-- `readd` region: the stream cells `[sb, sb + 2^m)`. -/
  m : ℕ
  /-- The step array has `2^K` flags then `2^K` zeros. -/
  K : ℕ
  /-- The QLT loop has `2^aQ` iterations. -/
  aQ : ℕ
  /-- The child's statement `c'` (4 cells). -/
  cp : ℕ
  deriving Repr, Inhabited

/-- The bit region of opening `k` (the openings before it, padded). -/
def bitBase6 (os : List Open6Q) (lay : Layout6) (k : ℕ) : ℕ :=
  lay.bb + ((os.take k).map fun o => padT o.t * o.h).sum

/-- The QLT entries `(e₁, e₂, v)`: words 0, 1; every chain entry and the seed; the padding words. -/
def qltEntries6 (P : List PE6) (lay : Layout6) : List (ℕ × ℕ × ℕ) :=
  [(lay.sb, lay.sb + 1, lane0C), (lay.sb + 1, lay.sb + 2, lane1C6)] ++
  (P.zipIdx.filterMap fun x => match x.1.k with
    | .fs st _ => some (lay.sb + eLane6 P x.2, lay.sb + ansLane6 P st, x.1.len)
    | .seed => some (lay.sb + eLane6 P x.2, lay.sb + ansLane6 P 0, x.1.len)
    | _ => none) ++
  ((List.range (17 * nBlk (hashedLen6 P) - hashedLen6 P / 8)).map fun k =>
    let q := hashedLen6 P / 8 + k
    (lay.sb + q, lay.sb + q + 1, padLane (hashedLen6 P) q))

/-- The QLT entries padded to `2^aQ` with copies of the first. -/
def qltPadded6 (P : List PE6) (lay : Layout6) : List (ℕ × ℕ × ℕ) :=
  qltEntries6 P lay ++ List.replicate (2 ^ lay.aQ - (qltEntries6 P lay).length) (lay.sb, lay.sb + 1, lane0C)

/-- **The QLT input cells**: per entry `g^e₁, g^e₂, v`. -/
def qltData6 (P : List PE6) (lay : Layout6) : List FK := tblOf (qltPadded6 P lay)

/-! ## The program -/

/-- The loops of one opening (`zo` the step array, `bo` the opening's bit region). -/
def openLoops6 (P : List PE6) (lay : Layout6) (zo bo : ℕ) (o : Open6Q) : BM Unit := do
  let ℓO := eLane6 P o.i0
  let Sj := posStride6 o
  let capL := eLane6 P o.ce + 1 + o.co / 8
  let _ ← seqAll ((pchunks o.t).map fun c => do
    let gz := zo + 2 ^ lay.K - realCount o.t c.1 c.2
    capLoop [c.2] (lay.sb + ℓO + Sj * c.1) o.row (lay.sb + ℓO + Sj * c.1 + slotOff6 o o.path + 9)
      (lay.sb + capL) lay.sb lay.m [Sj] (bo + o.h * c.1 + o.path) [o.h] (o.h - o.path) gz [1]
    let _ ← seqAll ((chunks o.path).map fun d =>
      nodeLoop [d.2, c.2] (lay.sb + ℓO + Sj * c.1 + slotOff6 o (d.1 + 1))
        (lay.sb + ℓO + Sj * c.1 + slotOff6 o (d.1 + 1) + 1) (lay.sb + ℓO + Sj * c.1 + slotOff6 o (d.1 + 1) + 5)
        (lay.sb + ℓO + Sj * c.1 + slotOff6 o (d.1 + 1) - 4) [13, Sj]
        (bo + o.h * c.1 + d.1) [1, o.h] gz [0, 1])
    pure ())
  pure ()

/-- **The seed check.** FORMAT6 v2.5's seed `a₀ ‖ HDR` is a chain entry (`fs 0 0`, CA2's `planOf`): its
`a₀` lanes are checked by the QLT loop like every chain query's state, and it carries no statement words, so
there are no rows here. The child's statement `c` is bound by `Q_sig`: `hdrCopy6` copies the seed's `HDR`
words (stream words `hdrW k = eLane6 P 1 + 5 + k`, `seedLane_hdrW`) to season 1's header cells, and
`ChildOkS` checks `c = stmtOf HDR` against the cells `I.cL`; with `I.cL = lay.cp`, `childLink6` gives
`QLinkConcl` and `ChildHdr6` for the same `c`. A plan whose entry 1 is of v2.2's `seed` class
(`a₀ ‖ c ‖ HDR`, `plan6`) keeps v2.2's check: seed words 5–8 (`c`) against the cells `lay.cp`. -/
def seedChk (P : List PE6) (lay : Layout6) : BM Unit :=
  if (P.getD 1 default).k = .seed then do
    let _ ← forN 4 fun l => assertEq (kc (lay.sb + eLane6 P 1 + 5 + l)) (kc (lay.cp + l)) (kc lay.fg)
    pure ()
  else pure ()

/-- **`Q_link`** for an lvm6 plan and its openings. -/
def qlink6 (P : List PE6) (os : List Open6Q) (lay : Layout6) : BM Unit := do
  let zo ← stepArr lay.K (kc lay.fg)
  qltLoop lay.aQ lay.qt lay.sb lay.m (kc lay.fg)
  let _ ← seqAll ((List.range os.length).map fun k => openLoops6 P lay zo (bitBase6 os lay k) (os.getD k default))
  seedChk P lay

/-! ## Soundness -/

theorem qltPadded6_length (P : List PE6) (lay : Layout6) (h : (qltEntries6 P lay).length ≤ 2 ^ lay.aQ) :
    (qltPadded6 P lay).length = 2 ^ lay.aQ := by
  simp [qltPadded6]; omega

section
variable {P : List PE6} {os : List Open6Q} {lay : Layout6} {ws : List Word} {c : Ctx} {M : Mem}

end

section
variable {P : List PE6} {os : List Open6Q} {lay : Layout6} {ws : List Word} {c : Ctx} {M : Mem}

end

section
variable {P : List PE6} {os : List Open6Q} {lay : Layout6} {ws : List Word} {c : Ctx} {M : Mem}

end

end Lvm6.Q

end ScopeLvm6QLink

section ScopeLvm6QltF
-- New for lvm6 (SU2, start-up): `qltData6`'s fast twin. `qltEntries6` reads `eLane6 P i` (a prefix sum of the plan's
-- lengths) and `P.getD st` per entry, so it is quadratic in the plan (≈ 4,350 entries: ≈ 250 ms); the padding
-- recomputed `qltEntries6` for its length. Additive: no definition or statement changes.

/-!
# `qltData6F` (SU2)

* **`offsL P a`**: the entries' byte offsets from `a` (`a`, `a + 40 + len₀`, …), one pass; **`offsL_getD`**:
  entry `min i |P|` is `a + slenS ((lens6 P).take i)`, so `eLane6`/`ansLane6` are lookups (`eLaneF_eq`, `ansLaneF_eq`).
* **`qltEntries6F P lay`** (one prefix-sum array, the plan as an array, the hashed length once);
  **`qltEntries6F_eq`**: it is `qltEntries6 P lay`, for every plan and layout.
* **`qltData6F P lay`**; **`qltData6F_eq : qltData6F P lay = qltData6 P lay`**.
-/

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.Loop Lvm.Loop.Build

/-- The byte offsets of the plan's entries from `a` (the last one past the plan). -/
def offsL : List PE6 → ℕ → List ℕ
  | [], a => [a]
  | e :: es, a => a :: offsL es (a + 40 + e.len)

theorem offsL_getD : ∀ (P : List PE6) (a i : ℕ),
    (offsL P a).getD (min i P.length) 0 = a + slenS ((lens6 P).take i)
  | [], a, i => by simp [offsL, lens6, slenS]
  | e :: es, a, 0 => by simp [offsL, slenS]
  | e :: es, a, i + 1 => by
    have h : min (i + 1) (e :: es).length = min i es.length + 1 := by simp [Nat.add_min_add_right]
    rw [h, offsL, List.getD_cons_succ, offsL_getD es]
    simp only [lens6, List.map_cons, List.take_succ_cons, slenS, List.sum_cons]
    omega

/-- `eLane6` off the offsets array `A` (`n` entries). -/
def eLaneF (A : Array ℕ) (n i : ℕ) : ℕ := A.getD (min i n) 0 / 8

/-- `ansLane6` off the offsets array and the plan as an array. -/
def ansLaneF (A : Array ℕ) (PA : Array PE6) (n i : ℕ) : ℕ :=
  if i = 0 then 2 else eLaneF A n i + 1 + (PA.getD i default).len / 8

theorem eLaneF_eq (P : List PE6) (i : ℕ) : eLaneF (offsL P 1).toArray P.length i = eLane6 P i := by
  rw [eLaneF, Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD, offsL_getD]
  rfl

theorem ansLaneF_eq (P : List PE6) (i : ℕ) : ansLaneF (offsL P 1).toArray P.toArray P.length i = ansLane6 P i := by
  rw [ansLaneF, eLaneF_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
  rfl

/-- **`qltEntries6`, fast**: the offsets once, the plan as an array, the hashed length once. -/
def qltEntries6F (P : List PE6) (lay : Layout6) : List (ℕ × ℕ × ℕ) :=
  let A := (offsL P 1).toArray
  let PA := P.toArray
  let n := P.length
  let H := hashedLen6 P
  [(lay.sb, lay.sb + 1, lane0C), (lay.sb + 1, lay.sb + 2, lane1C6)] ++
  (P.zipIdx.filterMap fun x => match x.1.k with
    | .fs st _ => some (lay.sb + eLaneF A n x.2, lay.sb + ansLaneF A PA n st, x.1.len)
    | .seed => some (lay.sb + eLaneF A n x.2, lay.sb + ansLaneF A PA n 0, x.1.len)
    | _ => none) ++
  ((List.range (17 * nBlk H - H / 8)).map fun k =>
    let q := H / 8 + k
    (lay.sb + q, lay.sb + q + 1, padLane H q))

theorem qltEntries6F_eq (P : List PE6) (lay : Layout6) : qltEntries6F P lay = qltEntries6 P lay := by
  simp only [qltEntries6F, qltEntries6, ansLaneF_eq, eLaneF_eq] <;> rfl

/-- **`qltData6`, fast** (`qltEntries6F` once). -/
def qltData6F (P : List PE6) (lay : Layout6) : List FK :=
  let E := qltEntries6F P lay
  tblOf (E ++ List.replicate (2 ^ lay.aQ - E.length) (lay.sb, lay.sb + 1, lane0C))

theorem qltData6F_eq (P : List PE6) (lay : Layout6) : qltData6F P lay = qltData6 P lay := by
  simp only [qltData6F, qltData6, qltPadded6, qltEntries6F_eq]

end Lvm6.Q

end ScopeLvm6QltF

end BroadPackedBundle0154
