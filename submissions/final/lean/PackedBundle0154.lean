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

/-- **`Q_link`'s conditions, lane by lane.** -/
structure LaneLink6 (P : List PE6) (c : Digest) (ws : List Word) : Prop where
  size : hashedLen6 P ≤ 8 * ws.length
  c0 : lw ws 0 = lane0C
  c1 : lw ws 1 = lane1C6
  len : ∀ i, 1 ≤ i → i < P.length → lw ws (eLane6 P i) = (P.getD i default).len
  fs : ∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g →
    ∀ l < 4, lw ws (eLane6 P i + 1 + l) = lw ws (ansLane6 P st + l)
  seed : ∀ i < P.length, (P.getD i default).k = .seed →
    (∀ l < 4, lw ws (eLane6 P i + 1 + l) = lw ws (ansLane6 P 0 + l)) ∧
      wordsBytes ((ws.drop (eLane6 P i + 5)).take 4) = c.toList
  node : ∀ i < P.length, ∀ pd sh h lvl cap, (P.getD i default).k = .node pd sh h lvl cap →
    ∀ l < 4, lw ws ((if ansBit6 P ws pd (sh + lvl) then eLane6 P i + 5 else eLane6 P i + 1) + l) =
      lw ws (eLane6 P i - 4 + l)
  cap : ∀ i < P.length, ∀ pd sh h lvl ce co path,
    (P.getD i default).k = .node pd sh h lvl (some (ce, co, path)) →
    ∀ l < 4, lw ws (eLane6 P i + 9 + l) =
      lw ws (eLane6 P ce + 1 + co / 8 + 4 * posL6 P ws pd (sh + path) (h - path) + l)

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

theorem streamOk6_entry (h : streamOkL6 P = true) {i : ℕ} (hi : i < P.length) :
    entryOk6 P (P.getD i default) i = true := by
  simp only [streamOkL6, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 (P[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]))
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this

theorem streamOk6_len (h : streamOkL6 P = true) {i : ℕ} (h1 : 1 ≤ i) (hi : i < P.length) :
    (P.getD i default).len % 8 = 0 := by
  simp only [streamOkL6, Bool.and_eq_true, List.all_eq_true] at h
  have hm : P.getD i default ∈ P.tail := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rcases P with _ | ⟨x, P⟩
    · simp at hi
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      simp
  simpa using h.1 _ hm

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

theorem plan0 (h : streamOkL6 P = true) (hP : 0 < P.length) : (P.getD 0 default).len = 7 ∧
    (P.getD 0 default).k = .q0 := by
  have := streamOk6_entry h hP
  rcases he : P.getD 0 default with ⟨k, len⟩
  rw [he] at this
  cases k <;> simp_all [entryOk6]

theorem bOff6_one (h : streamOkL6 P = true) (hP : 0 < P.length) : bOff6 P 1 = 48 := by
  rw [show 1 = 0 + 1 from rfl, bOff6_succ P hP, (plan0 h hP).1]; rfl

theorem bOff6_mod (h : streamOkL6 P = true) : ∀ i, 1 ≤ i → i ≤ P.length → bOff6 P i % 8 = 0
  | 0, h1, _ => absurd h1 (by omega)
  | 1, _, hi => by rw [bOff6_one h (by omega)]
  | i + 2, _, hi => by
    rw [bOff6_succ P (by omega)]
    have := bOff6_mod h (i + 1) (by omega) (by omega)
    have := streamOk6_len h (i := i + 1) (by omega) (by omega)
    omega

theorem bOff6_eq (h : streamOkL6 P = true) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ P.length) :
    bOff6 P i = 8 * eLane6 P i := by
  have := bOff6_mod h i h1 hi; simp only [eLane6]; omega

theorem eLane6_succ (h : streamOkL6 P = true) {i : ℕ} (h1 : 1 ≤ i) (hi : i < P.length) :
    eLane6 P (i + 1) = eLane6 P i + 5 + (P.getD i default).len / 8 := by
  have h8 := streamOk6_len h h1 hi
  have e1 := bOff6_eq h (i := i + 1) (by omega) (by omega)
  have e2 := bOff6_eq h h1 (by omega)
  rw [bOff6_succ P hi] at e1
  omega

theorem ansLane6_pred (h : streamOkL6 P = true) {i : ℕ} (h2 : 2 ≤ i) (hi : i < P.length) :
    ansLane6 P (i - 1) = eLane6 P i - 4 := by
  have := eLane6_succ h (i := i - 1) (by omega) (by omega)
  rw [show i - 1 + 1 = i by omega] at this
  simp only [ansLane6, show i - 1 ≠ 0 by omega, ite_false]
  omega

theorem hashedLen6_mod (h : streamOkL6 P = true) (hP : 0 < P.length) : hashedLen6 P % 8 = 0 := by
  have := bOff6_mod h P.length (by omega) le_rfl
  rwa [bOff6_end] at this

theorem hashedLen6_ge (h : streamOkL6 P = true) (hP : 0 < P.length) : 48 ≤ hashedLen6 P := by
  have := bOff6_mono P (i := 1) (j := P.length) (by omega) le_rfl
  rw [bOff6_one h hP, bOff6_end] at this; exact this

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

/-- The answer of entry `i` is the four words at `ansLane6`. -/
theorem aOf_lanes6 (hS : streamOkL6 P = true) (hw : hashedLen6 P ≤ 8 * ws.length) {i : ℕ}
    (hi : i < P.length) :
    (aOf (decode6 P ws) i).toList = wordsBytes ((ws.drop (ansLane6 P i)).take 4) := by
  rw [aOf_toList6 P ws hi (hB6 hw hi), ← wordsBytes_slice]
  congr 2
  by_cases h0 : i = 0
  · subst h0
    simp only [ansLane6, ite_true, bOff6, List.take_zero, slenS, List.map_nil, List.sum_nil,
      (plan0 hS hi).1]
    rfl
  · have := bOff6_eq hS (i := i) (by omega) (by omega)
    have h8 := streamOk6_len hS (i := i) (by omega) hi
    simp only [ansLane6, h0, ite_false]
    omega

theorem qOf_take6 (hS : streamOkL6 P = true) {i : ℕ} (h1 : 1 ≤ i) (hi : i < P.length) {n : ℕ}
    (hn : 8 * n ≤ (P.getD i default).len) :
    (bl (qOf (decode6 P ws) i)).take (8 * n) = wordsBytes ((ws.drop (eLane6 P i + 1)).take n) := by
  rw [bl_qOf6 P ws hi, List.take_take, Nat.min_eq_left hn, ← wordsBytes_slice, bOff6_eq hS h1 (by omega)]
  congr 2

theorem qOf_drop32_6 (hS : streamOkL6 P = true) (hw : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i < P.length) (h64 : (P.getD i default).len = 64) :
    (bl (qOf (decode6 P ws) i)).drop 32 = wordsBytes ((ws.drop (eLane6 P i + 5)).take 4) := by
  rw [bl_qOf6 P ws hi, h64, List.drop_take, ← wordsBytes_slice, List.drop_drop, bOff6_eq hS h1 (by omega)]
  congr 2 <;> omega

theorem qOf_get6 (hS : streamOkL6 P = true) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i < P.length) {x : ℕ} (hx : x < (P.getD i default).len) :
    (qOf (decode6 P ws) i).get! x = (wordsBytes ws).getD (8 * eLane6 P i + 8 + x) 0 := by
  rw [get!_bl, bl_qOf6 P ws hi, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hx,
    List.getElem?_drop, ← List.getD_eq_getElem?_getD, bOff6_eq hS h1 (by omega), Nat.add_assoc]

theorem ansLane6_bound (hS : streamOkL6 P = true) (hw : hashedLen6 P ≤ 8 * ws.length) {e : ℕ}
    (he : e < P.length) : ansLane6 P e + 4 ≤ ws.length := by
  by_cases h0 : e = 0
  · subst h0
    have := entry6_end P (i := 0) he
    simp only [ansLane6, ite_true]
    have : bOff6 P 0 = 1 := rfl
    rw [(plan0 hS he).1] at *; omega
  · have h8 := streamOk6_len hS (i := e) (by omega) he
    have hb := bOff6_eq hS (i := e + 1) (by omega) (by omega)
    have := entry6_end P he
    rw [← bOff6_succ P he] at this
    have := eLane6_succ hS (i := e) (by omega) he
    simp only [ansLane6, h0, ite_false]
    omega

theorem eLane6_bound (hS : streamOkL6 P = true) (hw : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i < P.length) : 8 * eLane6 P i + 40 + (P.getD i default).len ≤ 8 * ws.length := by
  have := entry6_end P hi; rw [bOff6_eq hS h1 (by omega)] at this; omega

end

/-! ## Positions -/

theorem testBit_two (u0 u1 : ℕ) (h0 : u0 < 2 ^ 64) (n : ℕ) :
    (u0 + 2 ^ 64 * u1).testBit n = (if n < 64 then u0.testBit n else u1.testBit (n - 64)) := by
  rw [show u0 + 2 ^ 64 * u1 = 2 ^ 64 * u1 + u0 by ring, Nat.testBit_two_pow_mul_add _ h0]

theorem posOf_bit (tr : Trace) (pd sh h lvl : ℕ) (hl : lvl < h) :
    (posOf tr pd sh h >>> lvl) % 2 = 0 ↔ (drawN (aOf tr pd)).testBit (sh + lvl) = false := by
  have e := Nat.toNat_testBit (posOf tr pd sh h) lvl
  rw [← Nat.shiftRight_eq_div_pow] at e
  rw [← e]
  simp only [posOf, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hl, decide_true, Bool.true_and]
  cases (drawN (aOf tr pd)).testBit (sh + lvl) <;> simp

theorem posOf_shift (tr : Trace) (pd sh h path : ℕ) (hp : path ≤ h) :
    posOf tr pd sh h >>> path = (drawN (aOf tr pd) >>> (sh + path)) % 2 ^ (h - path) := by
  apply Nat.eq_of_testBit_eq; intro t
  simp only [posOf, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.add_assoc]
  congr 1
  simp only [decide_eq_decide]; omega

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

/-- **A decoded answer's draw value is its first two words.** -/
theorem drawN_lanes (hS : streamOkL6 P = true) (hw : hashedLen6 P ≤ 8 * ws.length) {e : ℕ}
    (he : e < P.length) :
    drawN (aOf (decode6 P ws) e) = lw ws (ansLane6 P e) + 2 ^ 64 * lw ws (ansLane6 P e + 1) := by
  have hb := ansLane6_bound hS hw he
  have hlen : ((ws.drop (ansLane6 P e)).take 4).length = 4 := by simp; omega
  have ha := aOf_lanes6 hS hw he
  have u := fun k hk => u64At_digest hlen ha (k := k) hk
  simp only [drawN]
  rw [show (0 : ℕ) = 8 * 0 from rfl, u 0 (by omega), show (8 : ℕ) = 8 * 1 from rfl, u 1 (by omega)]
  simp only [lw, lw_of_slice (by omega : 0 < 4) (by omega), lw_of_slice (by omega : 1 < 4) (by omega),
    Nat.add_zero]

theorem testBit_drawN (hS : streamOkL6 P = true) (hw : hashedLen6 P ≤ 8 * ws.length) {e : ℕ}
    (he : e < P.length) {n : ℕ} (hn : n < 128) :
    (drawN (aOf (decode6 P ws) e)).testBit n = ansBit6 P ws e n := by
  rw [drawN_lanes hS hw he, testBit_two _ _ (lw_lt _ _), ansBit6]
  split_ifs with h1
  · rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, Nat.add_zero]
  · rw [show n / 64 = 1 by omega, show n % 64 = n - 64 by omega]

end

/-! ## The bridge -/

theorem first16_6 : enc64 lane0C ++ enc64 lane1C6 =
    [0x54, 7, 0, 0, 0, 0, 0, 0, 0, 0x6C, 0x76, 0x6D, 0x36, 0x2F, 0x31, 0] := by decide

theorem wordsBytes_split (ws : List Word) (a : ℕ) :
    wordsBytes ((ws.drop a).take 8) = wordsBytes ((ws.drop a).take 4) ++ wordsBytes ((ws.drop (a + 4)).take 4) := by
  rw [show 8 = 4 + 4 from rfl, List.take_add, List.drop_drop]
  simp only [wordsBytes, List.flatMap_append, Nat.add_comm a 4]

section
variable {P : List PE6} {c : Digest} {ws : List Word}

theorem take16_6 (hS : streamOkL6 P = true) (hP : 0 < P.length) (hL : LaneLink6 P c ws) :
    (wordsBytes ws).take 16 = enc64 lane0C ++ enc64 lane1C6 := by
  have h2 : 2 ≤ ws.length := by have := hL.size; have := hashedLen6_ge hS hP; omega
  have e : ws.take 2 = [ws.getD 0 0, ws.getD 1 0] := by
    rcases ws with _ | ⟨a, _ | ⟨b, ws⟩⟩ <;> simp_all
  rw [show (16 : ℕ) = 8 * 2 from rfl, wordsBytes_take, e, ← hL.c0, ← hL.c1]
  rfl

theorem byte0_6 (hS : streamOkL6 P = true) (hP : 0 < P.length) (hL : LaneLink6 P c ws) :
    (wordsBytes ws).head? = some tagTrace := by
  have h := congrArg List.head? (take16_6 hS hP hL)
  rw [first16_6, List.head?_take] at h
  simpa [tagTrace] using h

/-- **The stream is the trace it encodes**: its first `hashedLen6 P` bytes are `tagTrace ::
traceBytes (decode6 P ws)`. -/
theorem stream_of_laneLink6 (hS : streamOkL6 P = true) (hP : 0 < P.length) (hL : LaneLink6 P c ws) :
    (wordsBytes ws).take (hashedLen6 P) = tagTrace :: traceBytes (decode6 P ws) := by
  have hlen : hashedLen6 P ≤ (wordsBytes ws).length := by rw [wordsBytes_length]; exact hL.size
  have hw : WfAt (wordsBytes ws) 1 (lens6 P) := by
    refine wfAt_of _ _ _ fun i hi => ?_
    rw [lens6_length] at hi
    rw [lens6_getD]
    by_cases h0 : i = 0
    · subst h0
      rw [(plan0 hS hP).1]
      simp only [slenS, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      rw [drop_take_of_take (m := 16) (by omega), take16_6 hS hP hL, first16_6]; decide
    · have e := bOff6_eq hS (i := i) (by omega) (by omega)
      simp only [bOff6] at e
      rw [e, show (8 : ℕ) = 8 * 1 from rfl, wordsBytes_slice]
      have hb := hL.len i (by omega) hi
      have hle : eLane6 P i < ws.length := by
        have := eLane6_bound hS hL.size (i := i) (by omega) hi; omega
      rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hle, Option.toList_some]
      show wordBytes _ ++ [] = _
      rw [List.append_nil, wordBytes, ← hb, lw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hle,
        Option.getD_some]
  have ht := take_readEntries (wordsBytes ws) (lens6 P) 1 hw (by rw [← hashedLen6_eq]; exact hlen)
  rw [hashedLen6_eq, List.take_add, List.take_one, byte0_6 hS hP hL, Option.toList_some, ht]
  rfl

/-- **`Q_link`'s lane conditions make the decoded trace a trace of the plan.** -/
theorem linkOk6_of_laneLink6 (hS : streamOkL6 P = true) (hL : LaneLink6 P c ws) :
    LegacyLinkOk6 P c (decode6 P ws) := by
  refine ⟨decode6_length P ws, fun i hi => ?_⟩
  rw [decode6_length] at hi
  have hw := hL.size
  have hE := streamOk6_entry hS hi
  have hP : 0 < P.length := by omega
  refine ⟨qOf_size6 P ws hi (hB6 hw hi), ?_⟩
  rcases he : P.getD i default with ⟨k, len⟩
  rw [he] at hE
  cases k with
  | q0 =>
    simp only [entryOk6, Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    show bl (qOf (decode6 P ws) 0) = q06
    rw [bl_qOf6 P ws hi, he]
    show ((wordsBytes ws).drop 9).take 7 = q06
    rw [drop_take_of_take (m := 16) (by omega), take16_6 hS hP hL, first16_6]; decide
  | seed =>
    simp only [entryOk6, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
    obtain ⟨rfl, h64⟩ := hE
    show (bl (qOf (decode6 P ws) 1)).take 64 = (aOf (decode6 P ws) 0).toList ++ c.toList
    obtain ⟨ha, hc⟩ := hL.seed 1 hi (by rw [he])
    rw [aOf_lanes6 hS hw hP, show (64 : ℕ) = 8 * 8 from rfl, qOf_take6 hS (by omega) hi (by rw [he]; exact h64),
      wordsBytes_split, Nat.add_assoc, show 1 + 4 = 5 from rfl, hc]
    have := eLane6_bound hS hw (i := 1) le_rfl hi; rw [he] at this
    rw [slice_eq (by simp only at this; omega) (ansLane6_bound hS hw hP) ha]
  | fs st g =>
    simp only [entryOk6, Bool.and_eq_true, decide_eq_true_eq] at hE
    obtain ⟨⟨h32, hst⟩, h1⟩ := hE
    show (bl (qOf (decode6 P ws) i)).take 32 = (aOf (decode6 P ws) st).toList
    rw [aOf_lanes6 hS hw (by omega), show (32 : ℕ) = 8 * 4 from rfl, qOf_take6 hS h1 hi (by rw [he]; exact h32)]
    congr 1
    have := eLane6_bound hS hw h1 hi; rw [he] at this
    exact slice_eq (by simp only at this; omega) (ansLane6_bound hS hw (by omega)) (hL.fs i hi st g (by rw [he]))
  | leaf => trivial
  | node pd sh h lvl cap =>
    simp only [entryOk6, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
    obtain ⟨⟨⟨⟨⟨⟨h64, h2⟩, hlvl⟩, h128⟩, hpd⟩, hpd1⟩, hcap⟩ := hE
    subst h64
    have hb8 := eLane6_bound hS hw (i := i) (by omega) hi; rw [he] at hb8; simp only at hb8
    have hprev := ansLane6_pred hS h2 hi
    have hpb := ansLane6_bound hS hw (e := i - 1) (by omega)
    refine ⟨?_, ?_⟩
    · show (if (posOf (decode6 P ws) pd sh h >>> lvl) % 2 = 0 then (bl (qOf (decode6 P ws) i)).take 32
        else (bl (qOf (decode6 P ws) i)).drop 32) = (aOf (decode6 P ws) (i - 1)).toList
      have hbit := posOf_bit (decode6 P ws) pd sh h lvl hlvl
      rw [testBit_drawN hS hw (by omega) (by omega)] at hbit
      have hn := hL.node i hi pd sh h lvl cap (by rw [he])
      rw [aOf_lanes6 hS hw (by omega), hprev]
      by_cases hab : ansBit6 P ws pd (sh + lvl)
      · rw [if_neg (by rw [hbit, hab]; decide), qOf_drop32_6 hS hw (by omega) hi (by rw [he])]
        congr 1
        simp only [hab, ite_true] at hn
        exact slice_eq (by omega) (by omega) hn
      · rw [if_pos (by rw [hbit]; simpa using hab), show (32 : ℕ) = 8 * 4 from rfl,
          qOf_take6 hS (by omega) hi (by rw [he]; show 8 * 4 ≤ 64; omega)]
        congr 1
        simp only [hab, Bool.false_eq_true, ite_false] at hn
        exact slice_eq (by omega) (by omega) hn
    · rcases cap with _ | ⟨ce, co, path⟩
      · trivial
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcap
        obtain ⟨⟨⟨⟨⟨hco8, hph⟩, hco32⟩, hcob⟩, hce1⟩, hcei⟩ := hcap
        show aOf (decode6 P ws) i = digestAt (qOf (decode6 P ws) ce) (co + 32 * (posOf (decode6 P ws) pd sh h >>> path))
        have hidx : posOf (decode6 P ws) pd sh h >>> path = posL6 P ws pd (sh + path) (h - path) := by
          rw [posOf_shift _ _ _ _ _ hph]
          symm
          apply posL6_eq
          intro n h1 h2
          exact (testBit_drawN hS hw (e := pd) (by omega) (by omega)).symm
        have hidxlt : posL6 P ws pd (sh + path) (h - path) < 2 ^ (h - path) := posL6_lt _ _ _ _ _
        have hcb := eLane6_bound hS hw (i := ce) hce1 (by omega)
        have hlt : 32 * posL6 P ws pd (sh + path) (h - path) + 32 ≤ 32 * 2 ^ (h - path) := by
          have := Nat.mul_le_mul_left 32 (show posL6 P ws pd (sh + path) (h - path) + 1 ≤ 2 ^ (h - path) by omega)
          omega
        apply digest_ext
        rw [aOf_lanes6 hS hw hi, digestAt, Vector.toList_ofFn, hidx]
        have hq : (List.ofFn fun x : Fin 32 => (qOf (decode6 P ws) ce).get!
            (co + 32 * posL6 P ws pd (sh + path) (h - path) + x.val)) =
            wordsBytes ((ws.drop (eLane6 P ce + 1 + co / 8 + 4 * posL6 P ws pd (sh + path) (h - path))).take 4) := by
          rw [← wordsBytes_slice]
          refine List.ext_getElem (by simp [wordsBytes_length]; omega) fun x h1 h2 => ?_
          simp only [List.length_ofFn] at h1
          have hxb : co + 32 * posL6 P ws pd (sh + path) (h - path) + x < (P.getD ce default).len := by omega
          rw [List.getElem_ofFn, qOf_get6 hS hce1 (by omega) hxb, List.getElem_take, List.getElem_drop,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [wordsBytes_length]; omega),
            Option.getD_some]
          congr 1; omega
        rw [hq]
        congr 1
        refine slice_eq (by have := ansLane6_bound hS hw (e := i) hi; omega) (by omega) ?_
        intro l hl
        have := hL.cap i hi pd sh h lvl ce co path (by rw [he]) l hl
        simp only [ansLane6, show i ≠ 0 by omega, ite_false, he]
        exact this

end

end Lvm6.Q

end ScopeLvm6QLinkBridge

section ScopeProjectedLaneBridge



set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm Lvm.QLink

def projectNat (l a : Nat) : Nat :=
  if l = 3 then a / 2^trimShift * 2^trimShift else a

theorem projectLane_toNat (l : Nat) (a : Word) :
    (projectLane l a).toNat = projectNat l a.toNat := by
  by_cases h : l = 3 <;> simp [projectLane, projectNat, h, wordLabel_toNat]

theorem projected_digest_slice {d : Digest} {ws : List Word} {a b : Nat}
    (source : d.toList = wordsBytes ((ws.drop b).take 4))
    (ha : a+4 ≤ ws.length) (hb : b+4 ≤ ws.length)
    (eq : ∀ l < 4, lw ws (a+l) = projectNat l (lw ws (b+l))) :
    wordsBytes ((ws.drop a).take 4) = (trimDigest d).toList := by
  have sourceWords : packBytes d.toList = (ws.drop b).take 4 := by
    rw [source,packBytes_wordsBytes]
  have sliced : (ws.drop a).take 4 = packBytes (trimDigest d).toList := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop,packBytes_digest_length]
      omega
    · intro k h1 h2
      have hk : k < 4 := lt_of_lt_of_le h1 (List.length_take_le _ _)
      have p := packed_trim_lane d k hk
      have p' := congrArg BitVec.toNat p
      rw [sourceWords, projectLane_toNat, lw_of_slice hk hb] at p'
      have value := eq k hk
      unfold lw at value
      rw [← lw_of_slice hk ha] at value
      have v := value.trans p'.symm
      rw [List.getD_eq_getElem _ _ h1,List.getD_eq_getElem _ _ h2] at v
      exact BitVec.eq_of_toNat_eq v
  rw [sliced,wordsBytes_pack_digest]

end Multiproof.TruncatedMerkle

end ScopeProjectedLaneBridge

section ScopeMultiproofBridge



set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay Lvm.QLink Multiproof.TruncatedMerkle

/-! Soundness of the stream lanes for a schedule with explicit parent edges. -/

def GoodMapped (parent : Nat → Nat) (c : Digest) (tr : Trace) (i : ℕ) (e : PE6) : Prop :=
  (qOf tr i).size = e.len ∧
  match e.k with
  | .q0 => bl (qOf tr i) = q06
  | .seed => (bl (qOf tr i)).take 64 = (aOf tr 0).toList ++ c.toList
  | .fs st _ => (bl (qOf tr i)).take 32 = (aOf tr st).toList
  | .leaf => True
  | .node pd sh h lvl cap =>
    (if (posOf tr pd sh h >>> lvl) % 2 = 0 then (bl (qOf tr i)).take 32 else (bl (qOf tr i)).drop 32) =
        (trimDigest (aOf tr (parent i))).toList ∧
      match cap with
      | none => True
      | some (ce, co, path) => aOf tr i = digestAt (qOf tr ce) (co + 32 * (posOf tr pd sh h >>> path))

def LinkOkMapped (parent : Nat → Nat) (P : List PE6) (c : Digest) (tr : Trace) : Prop :=
  tr.length = P.length ∧ ∀ i < tr.length, GoodMapped parent c tr i (P.getD i default)

structure LaneLinkMapped (parent : Nat → Nat) (P : List PE6) (c : Digest) (ws : List Word) : Prop where
  size : hashedLen6 P ≤ 8 * ws.length
  c0 : lw ws 0 = lane0C
  c1 : lw ws 1 = lane1C6
  len : ∀ i, 1 ≤ i → i < P.length → lw ws (eLane6 P i) = (P.getD i default).len
  fs : ∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g →
    ∀ l < 4, lw ws (eLane6 P i + 1 + l) = lw ws (ansLane6 P st + l)
  seed : ∀ i < P.length, (P.getD i default).k = .seed →
    (∀ l < 4, lw ws (eLane6 P i + 1 + l) = lw ws (ansLane6 P 0 + l)) ∧
      wordsBytes ((ws.drop (eLane6 P i + 5)).take 4) = c.toList
  node : ∀ i < P.length, ∀ pd sh h lvl cap, (P.getD i default).k = .node pd sh h lvl cap →
    ∀ l < 4, lw ws ((if ansBit6 P ws pd (sh + lvl) then eLane6 P i + 5 else eLane6 P i + 1) + l) =
      projectNat l (lw ws (ansLane6 P (parent i) + l))
  cap : ∀ i < P.length, ∀ pd sh h lvl ce co path,
    (P.getD i default).k = .node pd sh h lvl (some (ce, co, path)) →
    ∀ l < 4, lw ws (eLane6 P i + 9 + l) =
      lw ws (eLane6 P ce + 1 + co / 8 + 4 * posL6 P ws pd (sh + path) (h - path) + l)

section
variable {P : List PE6} {c : Digest} {ws : List Word} {parent : Nat → Nat}

theorem take16_mapped (hS : streamOkL6 P = true) (hP : 0 < P.length) (hL : LaneLinkMapped parent P c ws) :
    (wordsBytes ws).take 16 = enc64 lane0C ++ enc64 lane1C6 := by
  have h2 : 2 ≤ ws.length := by have := hL.size; have := hashedLen6_ge hS hP; omega
  have e : ws.take 2 = [ws.getD 0 0, ws.getD 1 0] := by
    rcases ws with _ | ⟨a, _ | ⟨b, ws⟩⟩ <;> simp_all
  rw [show (16 : ℕ) = 8 * 2 from rfl, wordsBytes_take, e, ← hL.c0, ← hL.c1]
  rfl

theorem byte0_mapped (hS : streamOkL6 P = true) (hP : 0 < P.length) (hL : LaneLinkMapped parent P c ws) :
    (wordsBytes ws).head? = some tagTrace := by
  have h := congrArg List.head? (take16_mapped hS hP hL)
  rw [first16_6, List.head?_take] at h
  simpa [tagTrace] using h

/-- **The stream is the trace it encodes**: its first `hashedLen6 P` bytes are `tagTrace ::
traceBytes (decode6 P ws)`. -/
theorem stream_of_laneLinkMapped (hS : streamOkL6 P = true) (hP : 0 < P.length) (hL : LaneLinkMapped parent P c ws) :
    (wordsBytes ws).take (hashedLen6 P) = tagTrace :: traceBytes (decode6 P ws) := by
  have hlen : hashedLen6 P ≤ (wordsBytes ws).length := by rw [wordsBytes_length]; exact hL.size
  have hw : WfAt (wordsBytes ws) 1 (lens6 P) := by
    refine wfAt_of _ _ _ fun i hi => ?_
    rw [lens6_length] at hi
    rw [lens6_getD]
    by_cases h0 : i = 0
    · subst h0
      rw [(plan0 hS hP).1]
      simp only [slenS, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      rw [drop_take_of_take (m := 16) (by omega), take16_mapped hS hP hL, first16_6]; decide
    · have e := bOff6_eq hS (i := i) (by omega) (by omega)
      simp only [bOff6] at e
      rw [e, show (8 : ℕ) = 8 * 1 from rfl, wordsBytes_slice]
      have hb := hL.len i (by omega) hi
      have hle : eLane6 P i < ws.length := by
        have := eLane6_bound hS hL.size (i := i) (by omega) hi; omega
      rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hle, Option.toList_some]
      show wordBytes _ ++ [] = _
      rw [List.append_nil, wordBytes, ← hb, lw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hle,
        Option.getD_some]
  have ht := take_readEntries (wordsBytes ws) (lens6 P) 1 hw (by rw [← hashedLen6_eq]; exact hlen)
  rw [hashedLen6_eq, List.take_add, List.take_one, byte0_mapped hS hP hL, Option.toList_some, ht]
  rfl

/-- **`Q_link`'s lane conditions make the decoded trace a trace of the plan.** -/
theorem linkOkMapped_of_laneLinkMapped (hS : streamOkL6 P = true) (hL : LaneLinkMapped parent P c ws)
    (hP' : ∀ i < P.length, ∀ pd sh hh lvl cap, (P.getD i default).k = .node pd sh hh lvl cap → parent i < i) :
    LinkOkMapped parent P c (decode6 P ws) := by
  refine ⟨decode6_length P ws, fun i hi => ?_⟩
  rw [decode6_length] at hi
  have hw := hL.size
  have hE := streamOk6_entry hS hi
  have hP : 0 < P.length := by omega
  refine ⟨qOf_size6 P ws hi (hB6 hw hi), ?_⟩
  rcases he : P.getD i default with ⟨k, len⟩
  rw [he] at hE
  cases k with
  | q0 =>
    simp only [entryOk6, Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    show bl (qOf (decode6 P ws) 0) = q06
    rw [bl_qOf6 P ws hi, he]
    show ((wordsBytes ws).drop 9).take 7 = q06
    rw [drop_take_of_take (m := 16) (by omega), take16_mapped hS hP hL, first16_6]; decide
  | seed =>
    simp only [entryOk6, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
    obtain ⟨rfl, h64⟩ := hE
    show (bl (qOf (decode6 P ws) 1)).take 64 = (aOf (decode6 P ws) 0).toList ++ c.toList
    obtain ⟨ha, hc⟩ := hL.seed 1 hi (by rw [he])
    rw [aOf_lanes6 hS hw hP, show (64 : ℕ) = 8 * 8 from rfl, qOf_take6 hS (by omega) hi (by rw [he]; exact h64),
      wordsBytes_split, Nat.add_assoc, show 1 + 4 = 5 from rfl, hc]
    have := eLane6_bound hS hw (i := 1) le_rfl hi; rw [he] at this
    rw [slice_eq (by simp only at this; omega) (ansLane6_bound hS hw hP) ha]
  | fs st g =>
    simp only [entryOk6, Bool.and_eq_true, decide_eq_true_eq] at hE
    obtain ⟨⟨h32, hst⟩, h1⟩ := hE
    show (bl (qOf (decode6 P ws) i)).take 32 = (aOf (decode6 P ws) st).toList
    rw [aOf_lanes6 hS hw (by omega), show (32 : ℕ) = 8 * 4 from rfl, qOf_take6 hS h1 hi (by rw [he]; exact h32)]
    congr 1
    have := eLane6_bound hS hw h1 hi; rw [he] at this
    exact slice_eq (by simp only at this; omega) (ansLane6_bound hS hw (by omega)) (hL.fs i hi st g (by rw [he]))
  | leaf => trivial
  | node pd sh h lvl cap =>
    simp only [entryOk6, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
    obtain ⟨⟨⟨⟨⟨⟨h64, h2⟩, hlvl⟩, h128⟩, hpd⟩, hpd1⟩, hcap⟩ := hE
    subst h64
    have hb8 := eLane6_bound hS hw (i := i) (by omega) hi; rw [he] at hb8; simp only at hb8
    have hprior := hP' i hi pd sh h lvl cap (by rw [he])
    have hpb := ansLane6_bound hS hw (e := parent i) (by omega)
    refine ⟨?_, ?_⟩
    · show (if (posOf (decode6 P ws) pd sh h >>> lvl) % 2 = 0 then (bl (qOf (decode6 P ws) i)).take 32
        else (bl (qOf (decode6 P ws) i)).drop 32) = (trimDigest (aOf (decode6 P ws) (parent i))).toList
      have hbit := posOf_bit (decode6 P ws) pd sh h lvl hlvl
      rw [testBit_drawN hS hw (by omega) (by omega)] at hbit
      have hn := hL.node i hi pd sh h lvl cap (by rw [he])
      have source : (aOf (decode6 P ws) (parent i)).toList =
          wordsBytes ((ws.drop (ansLane6 P (parent i))).take 4) :=
        aOf_lanes6 hS hw (by omega)
      by_cases hab : ansBit6 P ws pd (sh + lvl)
      · rw [if_neg (by rw [hbit, hab]; decide), qOf_drop32_6 hS hw (by omega) hi (by rw [he])]
        simp only [hab, ite_true] at hn
        exact projected_digest_slice source (by omega) (by omega) hn
      · rw [if_pos (by rw [hbit]; simpa using hab)]
        conv_lhs => rw [show (32 : Nat) = 8*4 from rfl]
        rw [qOf_take6 hS (by omega) hi (n := 4) (by rw [he]; show 8*4 ≤ 64; omega)]
        simp only [hab, Bool.false_eq_true, ite_false] at hn
        exact projected_digest_slice source (by omega) (by omega) hn
    · rcases cap with _ | ⟨ce, co, path⟩
      · trivial
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcap
        obtain ⟨⟨⟨⟨⟨hco8, hph⟩, hco32⟩, hcob⟩, hce1⟩, hcei⟩ := hcap
        show aOf (decode6 P ws) i = digestAt (qOf (decode6 P ws) ce) (co + 32 * (posOf (decode6 P ws) pd sh h >>> path))
        have hidx : posOf (decode6 P ws) pd sh h >>> path = posL6 P ws pd (sh + path) (h - path) := by
          rw [posOf_shift _ _ _ _ _ hph]
          symm
          apply posL6_eq
          intro n h1 h2
          exact (testBit_drawN hS hw (e := pd) (by omega) (by omega)).symm
        have hidxlt : posL6 P ws pd (sh + path) (h - path) < 2 ^ (h - path) := posL6_lt _ _ _ _ _
        have hcb := eLane6_bound hS hw (i := ce) hce1 (by omega)
        have hlt : 32 * posL6 P ws pd (sh + path) (h - path) + 32 ≤ 32 * 2 ^ (h - path) := by
          have := Nat.mul_le_mul_left 32 (show posL6 P ws pd (sh + path) (h - path) + 1 ≤ 2 ^ (h - path) by omega)
          omega
        apply digest_ext
        rw [aOf_lanes6 hS hw hi, digestAt, Vector.toList_ofFn, hidx]
        have hq : (List.ofFn fun x : Fin 32 => (qOf (decode6 P ws) ce).get!
            (co + 32 * posL6 P ws pd (sh + path) (h - path) + x.val)) =
            wordsBytes ((ws.drop (eLane6 P ce + 1 + co / 8 + 4 * posL6 P ws pd (sh + path) (h - path))).take 4) := by
          rw [← wordsBytes_slice]
          refine List.ext_getElem (by simp [wordsBytes_length]; omega) fun x h1 h2 => ?_
          simp only [List.length_ofFn] at h1
          have hxb : co + 32 * posL6 P ws pd (sh + path) (h - path) + x < (P.getD ce default).len := by omega
          rw [List.getElem_ofFn, qOf_get6 hS hce1 (by omega) hxb, List.getElem_take, List.getElem_drop,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [wordsBytes_length]; omega),
            Option.getD_some]
          congr 1; omega
        rw [hq]
        congr 1
        refine slice_eq (by have := ansLane6_bound hS hw (e := i) hi; omega) (by omega) ?_
        intro l hl
        have := hL.cap i hi pd sh h lvl ce co path (by rw [he]) l hl
        simp only [ansLane6, show i ≠ 0 by omega, ite_false, he]
        exact this


end
end Lvm6.Q

end ScopeMultiproofBridge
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

/-- The entries of an opening. -/
def Open6Q.plan (o : Open6Q) : List PE6 :=
  (List.range o.t).flatMap fun j => ⟨.leaf, o.row⟩ :: (List.range o.path).map fun lvl =>
    ⟨.node (o.pd0 + j / o.per) (j % o.per * o.h) o.h lvl
      (if lvl + 1 = o.path then some (o.ce, o.co, o.path) else none), 64⟩

/-- A leaf or a node entry. -/
def EK6.isOpen : EK6 → Bool
  | .leaf => true
  | .node .. => true
  | _ => false

/-- **The openings match the plan** (decided per `Shape`). -/
def opensOK (P : List PE6) (os : List Open6Q) : Bool :=
  (os.all fun o => decide (2 ≤ o.i0) && decide (o.i0 + o.t * (1 + o.path) ≤ P.length) &&
    decide ((P.drop o.i0).take (o.t * (1 + o.path)) = o.plan)) &&
  P.zipIdx.all fun x => !x.1.k.isOpen ||
    os.any fun o => decide (o.i0 ≤ x.2) && decide (x.2 < o.i0 + o.t * (1 + o.path))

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

theorem Open6Q.plan_length (o : Open6Q) : o.plan.length = o.t * (1 + o.path) := by
  simp [Open6Q.plan, List.length_flatMap]; left; ring

/-- The entry at position `j`, slot `y` (`0` the leaf, `1 + lvl` the nodes) of an opening. -/
theorem Open6Q.plan_getD (o : Open6Q) {j y : ℕ} (hj : j < o.t) (hy : y < 1 + o.path) :
    o.plan.getD (j * (1 + o.path) + y) default =
      if y = 0 then ⟨.leaf, o.row⟩
      else ⟨.node (o.pd0 + j / o.per) (j % o.per * o.h) o.h (y - 1)
        (if y = o.path then some (o.ce, o.co, o.path) else none), 64⟩ := by
  suffices h : ∀ (n k : ℕ) (j : ℕ), j < n →
      ((List.range' k n).flatMap fun j => (⟨.leaf, o.row⟩ : PE6) :: (List.range o.path).map fun lvl =>
        ⟨.node (o.pd0 + j / o.per) (j % o.per * o.h) o.h lvl
          (if lvl + 1 = o.path then some (o.ce, o.co, o.path) else none), 64⟩).getD
          (j * (1 + o.path) + y) default =
      if y = 0 then ⟨.leaf, o.row⟩
      else ⟨.node (o.pd0 + (k + j) / o.per) ((k + j) % o.per * o.h) o.h (y - 1)
        (if y = o.path then some (o.ce, o.co, o.path) else none), 64⟩ by
    simpa [Open6Q.plan, List.range_eq_range'] using h o.t 0 j hj
  intro n
  induction n with
  | zero => intro k j hj; omega
  | succ n ih =>
    intro k j hj
    rw [List.range'_succ, List.flatMap_cons]
    rcases j with _ | j
    · simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [List.getD_append _ _ _ _ (by simp; omega)]
      rcases y with _ | y
      · simp
      · simp only [List.getD_cons_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
        simp [Nat.add_one_inj]
    · rw [List.getD_append_right _ _ _ _ (by simp; nlinarith)]
      have := ih (k + 1) j (by omega)
      rw [show k + (j + 1) = k + 1 + j by omega]
      rw [← this]
      congr 1
      simp only [Nat.succ_mul, List.length_cons, List.length_map, List.length_range]
      ring_nf; omega

section
variable {P : List PE6} {os : List Open6Q}

theorem opensOK_mem (h : opensOK P os = true) {o : Open6Q} (ho : o ∈ os) :
    2 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path) ≤ P.length ∧ (P.drop o.i0).take (o.t * (1 + o.path)) = o.plan := by
  simp only [opensOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨(h.1 o ho).1.1, (h.1 o ho).1.2, (h.1 o ho).2⟩

theorem opensOK_at (h : opensOK P os = true) {o : Open6Q} (ho : o ∈ os) {x : ℕ} (hx : x < o.t * (1 + o.path)) :
    P.getD (o.i0 + x) default = o.plan.getD x default := by
  obtain ⟨-, hlen, he⟩ := opensOK_mem h ho
  rw [← he, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hx,
    List.getElem?_drop]

/-- **An opening entry: its opening, position and slot.** -/
theorem open_pos6 (h : opensOK P os = true) {i : ℕ} (hi : i < P.length)
    (he : (P.getD i default).k.isOpen = true) :
    ∃ k, k < os.length ∧ ∃ o, os.getD k default = o ∧ ∃ jj y, jj < o.t ∧ y < 1 + o.path ∧
      i = o.i0 + jj * (1 + o.path) + y ∧
      P.getD i default = if y = 0 then ⟨.leaf, o.row⟩
        else ⟨.node (o.pd0 + jj / o.per) (jj % o.per * o.h) o.h (y - 1)
          (if y = o.path then some (o.ce, o.co, o.path) else none), 64⟩ := by
  have h2 := h
  simp only [opensOK, Bool.and_eq_true, List.all_eq_true] at h2
  have hx := h2.2 (P[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]))
  have hgi : P.getD i default = P[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hgi] at he
  simp only [he, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨o, ho, h1, h2'⟩ := hx
  obtain ⟨k, hk, hko⟩ := List.mem_iff_getElem.mp ho
  have hP : 0 < 1 + o.path := by omega
  have hxd : (i - o.i0) / (1 + o.path) * (1 + o.path) + (i - o.i0) % (1 + o.path) = i - o.i0 :=
    Nat.div_add_mod' _ _
  have hjt : (i - o.i0) / (1 + o.path) < o.t := by
    rw [Nat.div_lt_iff_lt_mul hP]; omega
  have e := o.plan_getD hjt (Nat.mod_lt (i - o.i0) hP)
  rw [hxd] at e
  refine ⟨k, hk, o, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hko],
    (i - o.i0) / (1 + o.path), (i - o.i0) % (1 + o.path), hjt, Nat.mod_lt _ hP, by omega, ?_⟩
  rw [← e, ← opensOK_at h ho (by omega), show o.i0 + (i - o.i0) = i by omega]

/-- The lane offset of slot `y` from its position's leaf. -/
def slotOff6 (o : Open6Q) (y : ℕ) : ℕ := if y = 0 then 0 else 5 + o.row / 8 + 13 * (y - 1)

/-- The lanes of one position of an opening. -/
def posStride6 (o : Open6Q) : ℕ := 5 + o.row / 8 + 13 * o.path

/-- **The lanes inside an opening are affine.** -/
theorem eLane_open6 (hS : streamOkL6 P = true) (hO : opensOK P os = true) {o : Open6Q} (ho : o ∈ os) {j y : ℕ}
    (hj : j < o.t) (hy : y ≤ o.path) :
    eLane6 P (o.i0 + j * (1 + o.path) + y) = eLane6 P o.i0 + j * posStride6 o + slotOff6 o y := by
  obtain ⟨h2, hlen, -⟩ := opensOK_mem hO ho
  have entry : ∀ j' < o.t, ∀ y' < 1 + o.path, (P.getD (o.i0 + j' * (1 + o.path) + y') default).len =
      if y' = 0 then o.row else 64 := by
    intro j' hj' y' hy'
    rw [Nat.add_assoc, opensOK_at hO ho (by nlinarith), o.plan_getD hj' hy']
    split <;> rfl
  have hrow8 : o.row % 8 = 0 := by
    have := streamOk6_len hS (i := o.i0) (by omega) (by nlinarith)
    have e := entry 0 (by omega) 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, ite_true] at e
    rw [e] at this; exact this
  have within : ∀ j' < o.t, ∀ y' ≤ o.path, eLane6 P (o.i0 + j' * (1 + o.path) + y') =
      eLane6 P (o.i0 + j' * (1 + o.path)) + slotOff6 o y' := by
    intro j' hj' y'
    induction y' with
    | zero => intro _; simp [slotOff6]
    | succ y' ih =>
      intro hy'
      have hlt : o.i0 + j' * (1 + o.path) + y' < P.length := by
        have : (j' + 1) * (1 + o.path) ≤ o.t * (1 + o.path) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at this; omega
      rw [← Nat.add_assoc, eLane6_succ hS (by omega) hlt, ih (by omega), entry j' hj' y' (by omega)]
      simp only [slotOff6, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      split
      · next h => subst h; simp; omega
      · next h => omega
  have leaf : ∀ j' < o.t, eLane6 P (o.i0 + j' * (1 + o.path)) = eLane6 P o.i0 + j' * posStride6 o := by
    intro j'
    induction j' with
    | zero => intro _; simp
    | succ j' ih =>
      intro hj'
      have hstep : o.i0 + (j' + 1) * (1 + o.path) = o.i0 + j' * (1 + o.path) + o.path + 1 := by ring
      have hlt : o.i0 + j' * (1 + o.path) + o.path < P.length := by
        have : (j' + 1) * (1 + o.path) ≤ o.t * (1 + o.path) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at this; omega
      rw [hstep, eLane6_succ hS (by omega) hlt, within j' (by omega) o.path le_rfl,
        ih (by omega), entry j' (by omega) o.path (by omega)]
      simp only [slotOff6, posStride6]
      split
      · next h => rw [h]; ring_nf
      · next h =>
        have : 13 * o.path = 13 * (o.path - 1) + 13 := by omega
        rw [Nat.add_mul, this]; ring_nf
  rw [within j hj y hy, leaf j hj]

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

/-- **Where `Q_link`'s inputs are**, and the flag. -/
structure QIn6 (P : List PE6) (os : List Open6Q) (lay : Layout6) (ws : List Word) (M : Mem) : Prop where
  flag : M.k lay.fg = 1
  stream : ∀ j < 2 ^ lay.m, M.k (lay.sb + j) = laneK ws j
  table : ∀ x < (qltData6 P lay).length, M.k (lay.qt + x) = (qltData6 P lay).getD x 0
  /-- The position bits (BITS): bit `z` of position `j` of opening `k`. -/
  bits : ∀ k < os.length, ∀ j < (os.getD k default).t, ∀ z < (os.getD k default).h,
    M.k (bitBase6 os lay k + (os.getD k default).h * j + z) =
      if ansBit6 P ws ((os.getD k default).pd0 + j / (os.getD k default).per)
        (j % (os.getD k default).per * (os.getD k default).h + z) then 1 else 0

/-- **`Q_link`'s static conditions.** -/
structure QOk6 (P : List PE6) (os : List Open6Q) (lay : Layout6) : Prop where
  qlen : (qltEntries6 P lay).length ≤ 2 ^ lay.aQ
  qbound : ∀ e ∈ qltEntries6 P lay, lay.sb ≤ e.1 ∧ lay.sb ≤ e.2.1 ∧ e.1 + 5 ≤ lay.sb + 2 ^ lay.m ∧
    e.2.1 + 4 ≤ lay.sb + 2 ^ lay.m ∧ e.2.2 < 2 ^ 64
  hT : hashedLen6 P / 8 + 17 ≤ 2 ^ lay.m
  opens : ∀ o ∈ os, 1 ≤ o.path ∧ o.path < o.h ∧ (∀ c ∈ pchunks o.t, c.2 ≤ lay.K) ∧
    eLane6 P o.ce + 1 + o.co / 8 + 4 * 2 ^ (o.h - o.path) ≤ 2 ^ lay.m ∧ o.row < 2 ^ 64

/-- **`Q_link`'s static conditions as one Boolean** (decided per `Shape` and layout). -/
def qOk6 (P : List PE6) (os : List Open6Q) (lay : Layout6) : Bool :=
  decide ((qltEntries6 P lay).length ≤ 2 ^ lay.aQ) &&
    (qltEntries6 P lay).all (fun e => decide (lay.sb ≤ e.1) && decide (lay.sb ≤ e.2.1) &&
      decide (e.1 + 5 ≤ lay.sb + 2 ^ lay.m) && decide (e.2.1 + 4 ≤ lay.sb + 2 ^ lay.m) && decide (e.2.2 < 2 ^ 64)) &&
    decide (hashedLen6 P / 8 + 17 ≤ 2 ^ lay.m) &&
    os.all (fun o => decide (1 ≤ o.path) && decide (o.path < o.h) && (pchunks o.t).all (fun c => decide (c.2 ≤ lay.K)) &&
      decide (eLane6 P o.ce + 1 + o.co / 8 + 4 * 2 ^ (o.h - o.path) ≤ 2 ^ lay.m) && decide (o.row < 2 ^ 64))

theorem qOk6_sound {P : List PE6} {os : List Open6Q} {lay : Layout6} (h : qOk6 P os lay = true) : QOk6 P os lay := by
  simp only [qOk6, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, fun e he => by obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩ := h2 e he; exact ⟨a, b, c, d, f⟩, h3,
    fun o ho => by obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩ := h4 o ho; exact ⟨a, b, c, d, f⟩⟩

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

/-- **Every QLT entry's checks hold.** -/
theorem qlt_entry6 (hQ : QOk6 P os lay) (hin : QIn6 P os lay ws M) {N : ℕ} (hinj : GInj N) (hN : c.cells .K ≤ N)
    (hNs : lay.sb + 2 ^ lay.m ≤ N) {pt : Ptr}
    (h : SegsHold c M pt (qltLoop lay.aQ lay.qt lay.sb lay.m (kc lay.fg) pt).2)
    (hA : SegsAssert M pt (qltLoop lay.aQ lay.qt lay.sb lay.m (kc lay.fg) pt).2)
    {e : ℕ × ℕ × ℕ} (he : e ∈ qltEntries6 P lay) :
    M.k e.1 = kOf e.2.2 ∧ ∀ l < 4, M.k (e.1 + 1 + l) = M.k (e.2.1 + l) := by
  have hmem : e ∈ qltPadded6 P lay := List.mem_append_left _ he
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hmem
  rw [qltPadded6_length P lay hQ.qlen] at hk
  have hkd : (qltPadded6 P lay).getD k (0, 0, 0) = e := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [qltPadded6_length P lay hQ.qlen]; exact hk)]
    simpa using hke
  have hd := tblOf_getD (qltPadded6 P lay) (k := k) (by rw [qltPadded6_length P lay hQ.qlen]; exact hk)
  rw [hkd] at hd
  have hlenD : (qltData6 P lay).length = 3 * 2 ^ lay.aQ := by
    rw [qltData6, tblOf_length, qltPadded6_length P lay hQ.qlen]
  have t0 := hin.table (3 * k) (by omega)
  have t1 := hin.table (3 * k + 1) (by omega)
  have t2 := hin.table (3 * k + 2) (by omega)
  simp only [qltData6] at t0 t1 t2
  rw [hd.1] at t0; rw [hd.2.1] at t1; rw [hd.2.2] at t2
  obtain ⟨b1, b2, b3, b4, -⟩ := hQ.qbound e he
  have := qltLoop_spec h hA hin.flag hinj hN (jf := k) (e₁ := e.1) (e₂ := e.2.1) hk (by omega) (by omega)
    t0 (by rw [show lay.qt + 1 + 3 * k = lay.qt + (3 * k + 1) by ring]; exact t1)
  rw [show lay.qt + 2 + 3 * k = lay.qt + (3 * k + 2) by ring, t2] at this
  exact this

end

theorem bitSum_posL6 {P : List PE6} {ws : List Word} {M : Mem} {bt e s n : ℕ}
    (hb : ∀ y < n, M.k (bt + y) = if ansBit6 P ws e (s + y) then 1 else 0) :
    bitSum M bt [] [] n = posL6 P ws e s n := by
  simp only [bitSum, posL6]
  congr 1
  apply List.map_congr_left
  intro y hy
  rw [show bt + y + Loop.dot [] [] = bt + y from rfl, hb y (List.mem_range.mp hy)]
  split <;> simp [fk01]

theorem lanes_in6 {P : List PE6} (hS : streamOkL6 P = true) {i : ℕ} (h1 : 1 ≤ i) (hi : i < P.length) :
    eLane6 P i + 5 + (P.getD i default).len / 8 ≤ hashedLen6 P / 8 := by
  have e := entry6_end P hi
  rw [bOff6_eq hS h1 (by omega)] at e
  have := streamOk6_len hS h1 hi
  omega

/-- Four stream words as the digest `digAt` reads from cells holding them. -/
theorem wordsBytes_digAt {ws : List Word} {M : Mem} {a b : ℕ} (hlen : a + 4 ≤ ws.length)
    (h : ∀ l < 4, M.k (b + l) = laneK ws (a + l)) :
    wordsBytes ((ws.drop a).take 4) = (Lvm.QSig.digAt M.k b).toList := by
  refine List.ext_getElem (by simp [wordsBytes_length]; omega) fun k h1 h2 => ?_
  simp only [List.length_ofFn, Vector.length_toList] at h2
  rw [← List.getD_eq_getElem _ 0 h1, ← wordByte_eq_getD]
  simp only [Lvm.QSig.digAt, Lvm.Wots.digOfW, Vector.toList_ofFn, List.getElem_ofFn]
  rw [Lvm.Wots.byteW_toNat _ (by omega), h (k / 8) (by omega), wordByte, lw_of_slice (by omega) hlen]
  rfl


section
variable {P : List PE6} {os : List Open6Q} {lay : Layout6} {ws : List Word} {c : Ctx} {M : Mem}

/-- **An opening's checks hold at every position.** -/
theorem open_facts6 (hQ : QOk6 P os lay) (hin : QIn6 P os lay ws M) {N : Nat} (hinj : GInj N) (hN : c.cells .K ≤ N)
    (hNs : lay.sb + 2 ^ lay.m ≤ N) {zo : Nat} (hz : ∀ x < 2 ^ lay.K, M.k (zo + x) = 1)
    {k : Nat} (hk : k < os.length) {o : Open6Q} (hko : os.getD k default = o) {q : Ptr}
    (h : SegsHold c M q (openLoops6 P lay zo (bitBase6 os lay k) o q).2)
    (hA : SegsAssert M q (openLoops6 P lay zo (bitBase6 os lay k) o q).2)
    {j : Nat} (hj : j < o.t) :
    M.k (lay.sb + eLane6 P o.i0 + posStride6 o * j) = kOf o.row ∧
    (∀ l < 4, M.k ((lay.sb + eLane6 P o.i0 + posStride6 o * j) + slotOff6 o o.path + 9 + l) =
      M.k (lay.sb + (eLane6 P o.ce + 1 + o.co / 8) +
        4 * bitSum M (bitBase6 os lay k + o.h * j + o.path) [] [] (o.h - o.path) + l)) ∧
    (∀ lvl < o.path, M.k ((lay.sb + eLane6 P o.i0 + posStride6 o * j) + slotOff6 o (lvl + 1)) = kOf 64 ∧ ∀ l < 4,
      M.k ((lay.sb + eLane6 P o.i0 + posStride6 o * j) + slotOff6 o (lvl + 1) - 4 + l) =
        if M.k (bitBase6 os lay k + o.h * j + lvl) = 1 then M.k ((lay.sb + eLane6 P o.i0 + posStride6 o * j) + slotOff6 o (lvl + 1) + 5 + l)
        else M.k ((lay.sb + eLane6 P o.i0 + posStride6 o * j) + slotOff6 o (lvl + 1) + 1 + l)) := by
  have ho : o ∈ os := by
    rw [← hko, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
  obtain ⟨hp1, hph, hK, hcap, hrow⟩ := hQ.opens o ho
  have hbit : ∀ j' < o.t, ∀ z < o.h, M.k (bitBase6 os lay k + o.h * j' + z) = 0 ∨
      M.k (bitBase6 os lay k + o.h * j' + z) = 1 := by
    intro j' hj' z hz'
    have := hin.bits k hk j' (by rw [hko]; exact hj') z (by rw [hko]; exact hz')
    rw [hko] at this
    rw [this]; split <;> simp
  simp only [openLoops6] at h hA
  rw [hold_bind] at h; rw [assert_bind] at hA
  obtain ⟨cc, hcc, hc1, hc2, hc3⟩ := pchunks_cover hj
  obtain ⟨q1, h1, hA1⟩ := seqAll_both _ _ h.1 hA.1 _ (List.mem_map_of_mem hcc)
  rw [hold_bind] at h1; rw [assert_bind] at hA1
  have hgate : ∀ jj, jj < realCount o.t cc.1 cc.2 →
      M.k (zo + 2 ^ lay.K - realCount o.t cc.1 cc.2 + jj) = 1 := by
    intro jj hjj
    have hr := realCount_le o.t cc.1 cc.2
    have hKc : 2 ^ cc.2 ≤ 2 ^ lay.K := Nat.pow_le_pow_right (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) (hK cc hcc)
    rw [show zo + 2 ^ lay.K - realCount o.t cc.1 cc.2 + jj = zo + (2 ^ lay.K - realCount o.t cc.1 cc.2 + jj) by (clear * - hr hKc; omega)]
    exact hz _ (by (clear * - hjj hr hKc; omega))
  have hjs : j = cc.1 + (j - cc.1) := by (clear * - hc1; omega)
  have hHj : o.h * j = o.h * cc.1 + o.h * (j - cc.1) := by
    rw [← Nat.mul_add, ← hjs]
  have hSj : posStride6 o * j = posStride6 o * cc.1 + posStride6 o * (j - cc.1) := by
    rw [← Nat.mul_add, ← hjs]
  -- the cap loop
  have hc' := capLoop_spec h1.1 hA1.1 (jf := j - cc.1) (by simpa using hc3) (by (clear * - hph; omega))
    (by simp only [unflat_one' (show j - cc.1 < 2 ^ [cc.2].sum by simpa using hc3), Loop.dot, Nat.add_zero, Nat.one_mul]
        exact hgate _ hc2)
    (fun y hy => by
      simp only [unflat_one' (show j - cc.1 < 2 ^ [cc.2].sum by simpa using hc3), Loop.dot, Nat.add_zero]
      have := hbit j hj (o.path + y) (by (clear * - hph hy; omega))
      rwa [show bitBase6 os lay k + o.h * cc.1 + o.path + y + o.h * (j - cc.1) =
        bitBase6 os lay k + o.h * j + (o.path + y) by (clear * - hHj; omega)])
    hinj hN (by (clear * - hNs hcap; omega))
  simp only [unflat_one' (show j - cc.1 < 2 ^ [cc.2].sum by simpa using hc3), Loop.dot, Nat.add_zero] at hc'
  have hbase : lay.sb + eLane6 P o.i0 + posStride6 o * cc.1 + posStride6 o * (j - cc.1) = (lay.sb + eLane6 P o.i0 + posStride6 o * j) := by
    (clear * - hSj; omega)
  refine ⟨?_, fun l hl => ?_, fun lvl hlvl => ?_⟩
  · rw [← hbase]; exact hc'.1
  · have := hc'.2 l hl
    rw [show lay.sb + eLane6 P o.i0 + posStride6 o * cc.1 + slotOff6 o o.path + 9 + l +
        posStride6 o * (j - cc.1) = (lay.sb + eLane6 P o.i0 + posStride6 o * j) + slotOff6 o o.path + 9 + l by (clear * - hSj; omega)] at this
    rw [this, bitSum_congr M _ (bitBase6 os lay k + o.h * j + o.path) [o.h] [] [j - cc.1] []
      (o.h - o.path) (fun y _ => by simp only [Loop.dot]; (clear * - hHj; omega))]
  · -- the node loop of the level chunk holding lvl
    obtain ⟨dd, hdd, hd1, hd2⟩ := chunks_cover hlvl
    have h1s := h1.2; have hA1s := hA1.2
    rw [hold_bind] at h1s; rw [assert_bind] at hA1s
    obtain ⟨q2, h2, hA2⟩ := seqAll_both _ _ h1s.1 hA1s.1 _ (List.mem_map_of_mem hdd)
    have hjf : lvl - dd.1 + 2 ^ dd.2 * (j - cc.1) < 2 ^ [dd.2, cc.2].sum := by
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.pow_add]
      have := Nat.mul_le_mul_left (2 ^ dd.2) (show j - cc.1 + 1 ≤ 2 ^ cc.2 by (clear * - hc3; omega))
      rw [Nat.mul_add, Nat.mul_one] at this; (clear * - hd1 hd2 this; omega)
    have hu := unflat_two' (dc := dd.2) (dx := cc.2) (c := lvl - dd.1) (y := j - cc.1) (by (clear * - hd1 hd2; omega)) hc3
    have hn := nodeLoop_spec h2 hA2 hjf
      (by rw [hu]; simp only [Loop.dot, Nat.add_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul]; exact hgate _ hc2)
      (by rw [hu]; simp only [Loop.dot, Nat.add_zero, Nat.one_mul]
          have := hbit j hj lvl (by (clear * - hph hlvl; omega))
          rwa [show bitBase6 os lay k + o.h * cc.1 + dd.1 + (lvl - dd.1 + o.h * (j - cc.1)) =
            bitBase6 os lay k + o.h * j + lvl by (clear * - hHj hd1; omega)])
    rw [hu] at hn
    simp only [Loop.dot, Nat.add_zero] at hn
    have hsl : slotOff6 o (dd.1 + 1) + 13 * (lvl - dd.1) = slotOff6 o (lvl + 1) := by
      simp only [slotOff6, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]; (clear * - hd1; omega)
    have hb2 : lay.sb + eLane6 P o.i0 + posStride6 o * cc.1 + slotOff6 o (dd.1 + 1) +
        (13 * (lvl - dd.1) + posStride6 o * (j - cc.1)) = (lay.sb + eLane6 P o.i0 + posStride6 o * j) + slotOff6 o (lvl + 1) := by
      (clear * - hSj hsl; omega)
    have hbit' : bitBase6 os lay k + o.h * cc.1 + dd.1 + (1 * (lvl - dd.1) + o.h * (j - cc.1)) =
        bitBase6 os lay k + o.h * j + lvl := by (clear * - hHj hd1; omega)
    refine ⟨by rw [← hb2]; exact hn.1, fun l hl => ?_⟩
    have := hn.2 l hl
    have e1 : lay.sb + eLane6 P o.i0 + posStride6 o * cc.1 + slotOff6 o (dd.1 + 1) - 4 + l +
        (13 * (lvl - dd.1) + posStride6 o * (j - cc.1)) = (lay.sb + eLane6 P o.i0 + posStride6 o * j) + slotOff6 o (lvl + 1) - 4 + l := by
      have : 4 ≤ lay.sb + eLane6 P o.i0 + posStride6 o * cc.1 + slotOff6 o (dd.1 + 1) := by
        simp only [slotOff6, Nat.add_one_ne_zero, ite_false]; (clear * - hrow; omega)
      (clear * - hSj hsl this; omega)
    have e2 : lay.sb + eLane6 P o.i0 + posStride6 o * cc.1 + slotOff6 o (dd.1 + 1) + 5 + l +
        (13 * (lvl - dd.1) + posStride6 o * (j - cc.1)) = (lay.sb + eLane6 P o.i0 + posStride6 o * j) + slotOff6 o (lvl + 1) + 5 + l := by (clear * - hSj hsl; omega)
    have e3 : lay.sb + eLane6 P o.i0 + posStride6 o * cc.1 + slotOff6 o (dd.1 + 1) + 1 + l +
        (13 * (lvl - dd.1) + posStride6 o * (j - cc.1)) = (lay.sb + eLane6 P o.i0 + posStride6 o * j) + slotOff6 o (lvl + 1) + 1 + l := by (clear * - hSj hsl; omega)
    simp only [hbit', e1, e2, e3] at this
    exact this

end

section
variable {P : List PE6} {os : List Open6Q} {lay : Layout6} {ws : List Word} {c : Ctx} {M : Mem}

/-- **`Q_link`'s lane conditions and the padding**, from its rows. -/
theorem qlink6_lanes (hS : streamOkL6 P = true) (hP2 : 2 ≤ P.length) (hO : opensOK P os = true)
    (hQ : QOk6 P os lay) (hin : QIn6 P os lay ws M) (hws : 2 ^ lay.m ≤ ws.length)
    {N : Nat} (hinj : GInj N) (hN : c.cells .K ≤ N) (hNs : lay.sb + 2 ^ lay.m ≤ N) {pt : Ptr}
    (h : SegsHold c M pt (qlink6 P os lay pt).2) (hA : SegsAssert M pt (qlink6 P os lay pt).2) :
    LaneLink6 P (Lvm.QSig.digAt M.k lay.cp) ws ∧ PadOkB (wordsBytes ws) (hashedLen6 P) := by
  simp only [qlink6] at h hA
  rw [hold_bind] at h; rw [assert_bind] at hA
  obtain ⟨hz1, -⟩ := stepArr_spec h.1
  have hz : ∀ x < 2 ^ lay.K, M.k (pt.k + x) = 1 := fun x hx => by rw [hz1 x hx, hin.flag]
  have h2 := h.2; have hA2 := hA.2
  rw [stepArr_apply] at h2 hA2
  rw [hold_bind] at h2; rw [assert_bind] at hA2
  have QE : ∀ a b v, (a, b, v) ∈ qltEntries6 P lay → M.k a = kOf v ∧ ∀ l < 4, M.k (a + 1 + l) = M.k (b + l) :=
    fun a b v he => qlt_entry6 hQ hin hinj hN hNs h2.1 hA2.1 he
  have QB : ∀ a b v, (a, b, v) ∈ qltEntries6 P lay → lay.sb ≤ a ∧ lay.sb ≤ b ∧ a + 5 ≤ lay.sb + 2 ^ lay.m ∧
      b + 4 ≤ lay.sb + 2 ^ lay.m ∧ v < 2 ^ 64 := fun a b v he => hQ.qbound _ he
  have h3 := h2.2; have hA3 := hA2.2
  rw [hold_bind] at h3; rw [assert_bind] at hA3
  have h4 := h3.2; have hA4 := hA3.2
  have hopk : ∀ k, k < os.length → ∀ o, os.getD k default = o →
      ∃ q, SegsHold c M q (openLoops6 P lay pt.k (bitBase6 os lay k) o q).2 ∧
        SegsAssert M q (openLoops6 P lay pt.k (bitBase6 os lay k) o q).2 := by
    intro k hk o hko
    obtain ⟨q, hq1, hq2⟩ := seqAll_both _ _ h3.1 hA3.1 _ (List.mem_map_of_mem (List.mem_range.mpr hk))
    subst hko
    exact ⟨q, hq1, hq2⟩
  -- stream lanes
  have hT := hQ.hT
  have hL8 : hashedLen6 P % 8 = 0 := hashedLen6_mod hS (by omega)
  have LE : ∀ a b, a < 2 ^ lay.m → b < 2 ^ lay.m → M.k (lay.sb + a) = M.k (lay.sb + b) → lw ws a = lw ws b :=
    fun a b ha hb e => lw_of_laneK (by rw [← hin.stream a ha, ← hin.stream b hb, e])
  have LV : ∀ a v, a < 2 ^ lay.m → v < 2 ^ 64 → M.k (lay.sb + a) = kOf v → lw ws a = v :=
    fun a v ha hv e => lw_of_kOf hv (by rw [← hin.stream a ha, e])
  -- FS entries are QLT entries
  have FSM : ∀ i, i < P.length → ∀ st g, (P.getD i default).k = .fs st g →
      (lay.sb + eLane6 P i, lay.sb + ansLane6 P st, (P.getD i default).len) ∈ qltEntries6 P lay := by
    intro i hi st g hk
    have hgi : P.getD i default = P[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hgi] at hk ⊢
    apply List.mem_append_left; apply List.mem_append_right
    rw [List.mem_filterMap]
    exact ⟨(P[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]),
      by simp only [hk]⟩
  have SDM : ∀ i, i < P.length → (P.getD i default).k = .seed →
      (lay.sb + eLane6 P i, lay.sb + ansLane6 P 0, (P.getD i default).len) ∈ qltEntries6 P lay := by
    intro i hi hk
    have hgi : P.getD i default = P[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hgi] at hk ⊢
    apply List.mem_append_left; apply List.mem_append_right
    rw [List.mem_filterMap]
    exact ⟨(P[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]),
      by simp only [hk]⟩
  -- opening entries
  have OE : ∀ i, i < P.length → (P.getD i default).k.isOpen = true →
      ∃ k o jj y, k < os.length ∧ os.getD k default = o ∧ jj < o.t ∧ y < 1 + o.path ∧
        P.getD i default = (if y = 0 then ⟨.leaf, o.row⟩ else ⟨.node (o.pd0 + jj / o.per) (jj % o.per * o.h) o.h (y - 1)
          (if y = o.path then some (o.ce, o.co, o.path) else none), 64⟩) ∧
        lw ws (eLane6 P i) = (P.getD i default).len ∧
        (y ≠ 0 → ∀ l < 4, lw ws ((if ansBit6 P ws (o.pd0 + jj / o.per) (jj % o.per * o.h + (y - 1))
          then eLane6 P i + 5 else eLane6 P i + 1) + l) = lw ws (eLane6 P i - 4 + l)) ∧
        (y = o.path → ∀ l < 4, lw ws (eLane6 P i + 9 + l) = lw ws (eLane6 P o.ce + 1 + o.co / 8 +
          4 * posL6 P ws (o.pd0 + jj / o.per) (jj % o.per * o.h + o.path) (o.h - o.path) + l)) := by
    intro i hi he
    obtain ⟨k, hk, o, hko, jj, y, hjj, hy, hieq, hpe⟩ := open_pos6 hO hi he
    have ho : o ∈ os := by
      rw [← hko, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
    obtain ⟨q, hq1, hq2⟩ := hopk k hk o hko
    obtain ⟨f1, f2, f3⟩ := open_facts6 hQ hin hinj hN hNs hz hk hko hq1 hq2 hjj
    have hEL : eLane6 P i = eLane6 P o.i0 + posStride6 o * jj + slotOff6 o y := by
      rw [hieq, eLane_open6 hS hO ho hjj (by (clear * - hy; omega)), Nat.mul_comm]
    have hi1 : 1 ≤ i := by have := (opensOK_mem hO ho).1; (clear * - hieq this; omega)
    have hin_ := lanes_in6 hS hi1 hi
    have hbits : ∀ z < o.h, M.k (bitBase6 os lay k + o.h * jj + z) =
        if ansBit6 P ws (o.pd0 + jj / o.per) (jj % o.per * o.h + z) then 1 else 0 := by
      intro z hz
      have := hin.bits k hk jj (by rw [hko]; exact hjj) z (by rw [hko]; exact hz)
      rw [hko] at this; exact this
    obtain ⟨hp1, hph, -, hcapb, hrow⟩ := hQ.opens o ho
    refine ⟨k, o, jj, y, hk, hko, hjj, hy, hpe, ?_, ?_, ?_⟩
    · by_cases hy0 : y = 0
      · subst hy0
        rw [hpe, if_pos rfl]
        rw [hpe, if_pos rfl] at hin_
        refine LV _ _ (by (clear * - hT hin_ hEL; omega)) hrow ?_
        rw [hEL, show lay.sb + (eLane6 P o.i0 + posStride6 o * jj + slotOff6 o 0) =
          lay.sb + eLane6 P o.i0 + posStride6 o * jj by simp [slotOff6]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
        exact f1
      · rw [hpe, if_neg hy0]
        rw [hpe, if_neg hy0] at hin_
        have := (f3 (y - 1) (by (clear * - hy hp1; omega))).1
        rw [show y - 1 + 1 = y by (clear * - hy0; omega)] at this
        refine LV _ _ (by (clear * - hT hEL hin_; omega)) (by norm_num) ?_
        rw [hEL, show lay.sb + (eLane6 P o.i0 + posStride6 o * jj + slotOff6 o y) =
          lay.sb + eLane6 P o.i0 + posStride6 o * jj + slotOff6 o y by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
        exact this
    · intro hy0 l hl
      have e := (f3 (y - 1) (by (clear * - hy hp1; omega))).2 l hl
      rw [show y - 1 + 1 = y by (clear * - hy0; omega)] at e
      have hs5 : 5 ≤ slotOff6 o y := by simp only [slotOff6, if_neg hy0]; (clear * - hrow; omega)
      have hb := hbits (y - 1) (by (clear * - hy hp1 hph; omega))
      rw [hpe, if_neg hy0] at hin_
      have h13 : eLane6 P i + 13 ≤ hashedLen6 P / 8 := by simp only at hin_; (clear * - hin_; omega)
      by_cases hab : ansBit6 P ws (o.pd0 + jj / o.per) (jj % o.per * o.h + (y - 1)) = true
      · rw [if_pos hab] at hb ⊢; rw [if_pos hb] at e
        refine (LE _ _ (by (clear * - hT hL8 hEL hl h13; omega)) (by (clear * - hT hEL hin_ hl; omega)) ?_).symm
        rw [show lay.sb + (eLane6 P i - 4 + l) = lay.sb + eLane6 P o.i0 + posStride6 o * jj + slotOff6 o y - 4 + l
            by (clear * - hEL hs5; omega),
          show lay.sb + (eLane6 P i + 5 + l) = lay.sb + eLane6 P o.i0 + posStride6 o * jj + slotOff6 o y + 5 + l
            by (clear * - hEL; omega)]
        exact e
      · rw [if_neg hab] at hb ⊢; rw [hb, if_neg fk01] at e
        refine (LE _ _ (by (clear * - hT hL8 hEL hl h13; omega)) (by (clear * - hT hEL hin_ hl; omega)) ?_).symm
        rw [show lay.sb + (eLane6 P i - 4 + l) = lay.sb + eLane6 P o.i0 + posStride6 o * jj + slotOff6 o y - 4 + l
            by (clear * - hEL hs5; omega),
          show lay.sb + (eLane6 P i + 1 + l) = lay.sb + eLane6 P o.i0 + posStride6 o * jj + slotOff6 o y + 1 + l
            by (clear * - hEL; omega)]
        exact e
    · intro hyp l hl
      subst hyp
      have e := f2 l hl
      have hbs : bitSum M (bitBase6 os lay k + o.h * jj + o.path) [] [] (o.h - o.path) =
          posL6 P ws (o.pd0 + jj / o.per) (jj % o.per * o.h + o.path) (o.h - o.path) :=
        bitSum_posL6 fun z hz => by
          have := hbits (o.path + z) (by (clear * - hph hz; omega))
          simpa only [Nat.add_assoc] using this
      rw [hbs] at e
      have hpl := posL6_lt P ws (o.pd0 + jj / o.per) (jj % o.per * o.h + o.path) (o.h - o.path)
      have hy0 : o.path ≠ 0 := by (clear * - hp1; omega)
      rw [hpe, if_neg hy0] at hin_
      have h13 : eLane6 P i + 13 ≤ hashedLen6 P / 8 := by simp only at hin_; (clear * - hin_; omega)
      refine LE _ _ (by (clear * - hT hl hEL h13; omega)) (by (clear * - hcapb hl hpl; omega)) ?_
      rw [show lay.sb + (eLane6 P i + 9 + l) = lay.sb + eLane6 P o.i0 + posStride6 o * jj + slotOff6 o o.path + 9 + l
          by (clear * - hEL; omega),
        show lay.sb + (eLane6 P o.ce + 1 + o.co / 8 + 4 * posL6 P ws (o.pd0 + jj / o.per) (jj % o.per * o.h + o.path)
          (o.h - o.path) + l) = lay.sb + (eLane6 P o.ce + 1 + o.co / 8) +
          4 * posL6 P ws (o.pd0 + jj / o.per) (jj % o.per * o.h + o.path) (o.h - o.path) + l by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
      exact e
  -- the constant lanes
  have m0 : (lay.sb, lay.sb + 1, lane0C) ∈ qltEntries6 P lay :=
    List.mem_append_left _ (List.mem_append_left _ (by simp))
  have m1 : (lay.sb + 1, lay.sb + 2, lane1C6) ∈ qltEntries6 P lay :=
    List.mem_append_left _ (List.mem_append_left _ (by simp))
  -- the seed's statement words
  have SC : (P.getD 1 default).k = .seed → ∀ l < 4, M.k (lay.sb + eLane6 P 1 + 5 + l) = M.k (lay.cp + l) := by
    intro hk1 l hl
    have hs := h4; have hsA := hA4
    simp only [seedChk, if_pos hk1] at hs hsA
    rw [hold_bind] at hs; rw [assert_bind] at hsA
    obtain ⟨q, hq1, hq2⟩ := seqAll_both _ _ hs.1 hsA.1 _ (List.mem_map_of_mem (List.mem_range.mpr hl))
    exact assertEqKK_spec hq1 hq2 hin.flag
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ m0
    exact LV 0 _ (by omega) b5 (by simpa using (QE _ _ _ m0).1)
  · obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ m1
    exact LV 1 _ (by omega) b5 (QE _ _ _ m1).1
  · intro i h1 hi
    cases hk : (P.getD i default).k with
    | q0 =>
      have := streamOk6_entry hS hi
      simp only [entryOk6, hk] at this
      simp at this; omega
    | seed =>
      have hm := SDM i hi hk
      obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ hm
      exact LV _ _ (by omega) b5 (QE _ _ _ hm).1
    | fs st g =>
      have hm := FSM i hi st g hk
      obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ hm
      exact LV _ _ (by omega) b5 (QE _ _ _ hm).1
    | leaf =>
      obtain ⟨-, -, -, -, -, -, -, -, -, he, -⟩ := OE i hi (by rw [hk]; rfl); exact he
    | node pe h j lvl cap =>
      obtain ⟨-, -, -, -, -, -, -, -, -, he, -⟩ := OE i hi (by rw [hk]; rfl); exact he
  · intro i hi st g hk l hl
    have hm := FSM i hi st g hk
    obtain ⟨-, -, b3, b4, -⟩ := QB _ _ _ hm
    have e := (QE _ _ _ hm).2 l hl
    refine LE _ _ (by omega) (by omega) ?_
    rw [show lay.sb + (eLane6 P i + 1 + l) = lay.sb + eLane6 P i + 1 + l by omega,
      show lay.sb + (ansLane6 P st + l) = lay.sb + ansLane6 P st + l by omega]
    exact e
  · intro i hi hk
    have hm := SDM i hi hk
    obtain ⟨-, -, b3, b4, -⟩ := QB _ _ _ hm
    have hE := streamOk6_entry hS hi
    simp only [entryOk6, hk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
    obtain ⟨rfl, h64⟩ := hE
    refine ⟨fun l hl => ?_, ?_⟩
    · have e := (QE _ _ _ hm).2 l hl
      refine LE _ _ (by omega) (by omega) ?_
      rw [show lay.sb + (eLane6 P 1 + 1 + l) = lay.sb + eLane6 P 1 + 1 + l by omega,
        show lay.sb + (ansLane6 P 0 + l) = lay.sb + ansLane6 P 0 + l by omega]
      exact e
    · have hin1 := lanes_in6 hS le_rfl hi
      refine wordsBytes_digAt (by omega) fun l hl => ?_
      rw [← SC hk l hl, show lay.sb + eLane6 P 1 + 5 + l = lay.sb + (eLane6 P 1 + 5 + l) by omega]
      exact hin.stream _ (by omega)
  · intro i hi pe sh h lvl cap hk l hl
    obtain ⟨k, o, jj, y, -, -, -, -, hpe, -, hnode, -⟩ := OE i hi (by rw [hk]; rfl)
    rw [hpe] at hk
    by_cases hy0 : y = 0
    · rw [if_pos hy0] at hk; cases hk
    · rw [if_neg hy0] at hk
      simp only [EK6.node.injEq] at hk
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hk
      exact hnode hy0 l hl
  · intro i hi pe sh h lvl ce co path hk l hl
    obtain ⟨k, o, jj, y, -, -, -, -, hpe, -, -, hcap⟩ := OE i hi (by rw [hk]; rfl)
    rw [hpe] at hk
    by_cases hy0 : y = 0
    · rw [if_pos hy0] at hk; cases hk
    · rw [if_neg hy0] at hk
      simp only [EK6.node.injEq] at hk
      obtain ⟨rfl, rfl, rfl, rfl, hc⟩ := hk
      by_cases hyp : y = o.path
      · rw [if_pos hyp] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        exact hcap hyp l hl
      · rw [if_neg hyp] at hc; cases hc
  · -- the padding
    intro q hq1 hq2
    have hk : q / 8 - hashedLen6 P / 8 < 17 * nBlk (hashedLen6 P) - hashedLen6 P / 8 := by (clear * - hL8 hq1 hq2; omega)
    have hm : (lay.sb + q / 8, lay.sb + q / 8 + 1, padLane (hashedLen6 P) (q / 8)) ∈ qltEntries6 P lay := by
      apply List.mem_append_right
      rw [List.mem_map]
      exact ⟨q / 8 - hashedLen6 P / 8, List.mem_range.mpr hk, by
        simp only [show hashedLen6 P / 8 + (q / 8 - hashedLen6 P / 8) = q / 8 by (clear * - hL8 hq1; omega)]⟩
    obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ hm
    have hv := LV _ _ (by (clear * - b3; omega)) b5 (QE _ _ _ hm).1
    have hb := byte_of_lane ws (q / 8) (q % 8) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q; omega)))
    rw [show 8 * (q / 8) + q % 8 = q by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q; omega)), hv, padLane_byte _ _ _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q; omega))),
      show 8 * (q / 8) + q % 8 = q by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q; omega))] at hb
    exact hb

/-- **`Q_link` is sound** (CA-2): its rows and assertions, with its inputs where `Layout6` says and
the static checks, make the stream's trace a trace of the plan for the statement in the cells
`lay.cp`, with the trace sponge's padding in place. -/
theorem qlink6_sound (hS : streamOkL6 P = true) (hP2 : 2 ≤ P.length) (hO : opensOK P os = true)
    (hQ : qOk6 P os lay = true) (hin : QIn6 P os lay ws M) (hws : 2 ^ lay.m ≤ ws.length)
    {N : Nat} (hinj : GInj N) (hN : c.cells .K ≤ N) (hNs : lay.sb + 2 ^ lay.m ≤ N) {pt : Ptr}
    (h : SegsHold c M pt (qlink6 P os lay pt).2) (hA : SegsAssert M pt (qlink6 P os lay pt).2) :
    QLinkConcl P (Lvm.QSig.digAt M.k lay.cp) ws := by
  obtain ⟨hL, hpad⟩ := qlink6_lanes hS hP2 hO (qOk6_sound hQ) hin hws hinj hN hNs h hA
  exact ⟨linkOk6_of_laneLink6 hS hL, hpad⟩

end

/-! ## `qOk6` without lane sums (WP CA3) -/

/-- **`Q_link`'s static conditions without the per-entry lane sums** (WP CA3): the bounds of the chain
QLT entries follow from `streamOkL6` and the stream bound (`lanes_in6`), so only their count, the
lengths, the padding entries and the openings are checked. It reads no cell of the layout (`m`, `K`,
`aQ` only), and it is linear in the plan's length (`qOk6`'s direct decision is quadratic). -/
def qOkS6 (P : List PE6) (os : List Open6Q) (m K aQ : ℕ) : Bool :=
  decide ((qltEntries6 P default).length ≤ 2 ^ aQ) &&
    decide (hashedLen6 P / 8 + 17 ≤ 2 ^ m) && decide (17 * nBlk (hashedLen6 P) + 4 ≤ 2 ^ m) &&
    P.all (fun e => decide (e.len < 2 ^ 64)) &&
    (List.range (17 * nBlk (hashedLen6 P) - hashedLen6 P / 8)).all
      (fun k => decide (padLane (hashedLen6 P) (hashedLen6 P / 8 + k) < 2 ^ 64)) &&
    os.all (fun o => decide (1 ≤ o.path) && decide (o.path < o.h) && (pchunks o.t).all (fun c => decide (c.2 ≤ K)) &&
      decide (eLane6 P o.ce + 1 + o.co / 8 + 4 * 2 ^ (o.h - o.path) ≤ 2 ^ m) && decide (o.row < 2 ^ 64))

theorem qltEntries6_length (P : List PE6) (lay lay' : Layout6) :
    (qltEntries6 P lay).length = (qltEntries6 P lay').length := by
  simp only [qltEntries6, List.length_append, List.length_map, List.length_range, List.length_filterMap_eq_countP]
  congr 2
  apply List.countP_congr
  rintro ⟨⟨k, len⟩, i⟩ -
  cases k <;> simp

theorem getD_of_zipIdx {P : List PE6} {x : PE6 × ℕ} (hx : x ∈ P.zipIdx) :
    x.2 < P.length ∧ P.getD x.2 default = x.1 := by
  have h := List.mem_zipIdx_iff_getElem?.mp hx
  have hl : x.2 < P.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  refine ⟨hl, ?_⟩
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some]

/-- **`qOkS6` gives `qOk6`** at every layout with its `m`, `K`, `aQ`. -/
theorem qOk6_of_S {P : List PE6} {os : List Open6Q} {lay : Layout6} (hS : streamOkL6 P = true)
    (h : qOkS6 P os lay.m lay.K lay.aQ = true) : qOk6 P os lay = true := by
  simp only [qOkS6, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hlen, hT⟩, hT2⟩, hL64⟩, hpad⟩, hos⟩ := h
  simp only [qOk6, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨by rwa [qltEntries6_length P lay default], fun e he => ?_⟩, hT⟩, hos⟩
  have h6 : 6 ≤ 2 ^ lay.m := by omega
  simp only [qltEntries6, List.mem_append, List.mem_cons, List.mem_filterMap, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at he
  rcases he with ((rfl | rfl) | ⟨x, hx, hf⟩) | ⟨k, hk, rfl⟩
  · refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> dsimp only <;> first | omega | decide
  · refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> dsimp only <;> first | omega | decide
  · obtain ⟨hi, hg⟩ := getD_of_zipIdx hx
    obtain ⟨⟨k, len⟩, i⟩ := x
    simp only at hi hg
    have hE := streamOk6_entry hS hi
    have hlt := hL64 _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx))
    rw [hg] at hE
    cases k with
    | fs st g =>
      simp only [Option.some.injEq] at hf; subst hf
      simp only [entryOk6, Bool.and_eq_true, decide_eq_true_eq] at hE
      obtain ⟨⟨h32, hst⟩, h1⟩ := hE
      have hin := lanes_in6 hS h1 hi
      have hA : ansLane6 P st + 4 ≤ hashedLen6 P / 8 + 17 := by
        unfold ansLane6
        split
        · omega
        · have := lanes_in6 hS (by omega) (show st < P.length by omega); omega
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp only at hlt ⊢ <;> omega
    | seed =>
      simp only [Option.some.injEq] at hf; subst hf
      simp only [entryOk6, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hE
      obtain ⟨rfl, -⟩ := hE
      have hin := lanes_in6 hS le_rfl hi
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp only [ansLane6, if_pos] at hlt ⊢ <;> omega
    | q0 => simp at hf
    | leaf => simp at hf
    | node => simp at hf
  · have := hpad k hk
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> dsimp only <;> omega

/-- `qOkS6` is monotone in `m`, `K`, `aQ`. -/
theorem qOkS6_mono {P : List PE6} {os : List Open6Q} {m K aQ m' K' aQ' : ℕ} (h : qOkS6 P os m K aQ = true)
    (hm : m ≤ m') (hK : K ≤ K') (haQ : aQ ≤ aQ') : qOkS6 P os m' K' aQ' = true := by
  have pm := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hm
  have pa := Nat.pow_le_pow_right (show 0 < 2 by norm_num) haQ
  simp only [qOkS6, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, h4⟩, h5⟩, fun o ho => ?_⟩
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩ := h6 o ho
  exact ⟨⟨⟨⟨a, b⟩, fun x hx => le_trans (c x hx) hK⟩, by omega⟩, f⟩

/-- **`Q_link` is sound, with its lane conditions** (WP CA3, for CB's trace digest `traceDigest6`, which
reads `LaneLink6`): `qlink6_sound`'s conclusion together with `LaneLink6` (not implied by `QLinkConcl`:
the length words and the constant lanes are not in `LinkOk6`), from one set of hypotheses. -/
theorem qlink6_sound_lanes {P : List PE6} {os : List Open6Q} {lay : Layout6} {ws : List Word} {c : Ctx}
    {M : Mem} (hS : streamOkL6 P = true) (hP2 : 2 ≤ P.length) (hO : opensOK P os = true)
    (hQ : qOk6 P os lay = true) (hin : QIn6 P os lay ws M) (hws : 2 ^ lay.m ≤ ws.length)
    {N : Nat} (hinj : GInj N) (hN : c.cells .K ≤ N) (hNs : lay.sb + 2 ^ lay.m ≤ N) {pt : Ptr}
    (h : SegsHold c M pt (qlink6 P os lay pt).2) (hA : SegsAssert M pt (qlink6 P os lay pt).2) :
    QLinkConcl P (Lvm.QSig.digAt M.k lay.cp) ws ∧ LaneLink6 P (Lvm.QSig.digAt M.k lay.cp) ws :=
  ⟨qlink6_sound hS hP2 hO hQ hin hws hinj hN hNs h hA,
    (qlink6_lanes hS hP2 hO (qOk6_sound hQ) hin hws hinj hN hNs h hA).1⟩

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

section ScopeMultiproofGeometry


namespace Multiproof.Geometry

/-- Index of a path slot in a trace that finishes one path at a time. -/
def rowIndex (width row slot : Nat) : Nat := row * width + slot

/-- Index of the same path slot in a trace that finishes one layer at a time. -/
def layerIndex (count row slot : Nat) : Nat := slot * count + row

def toLayers (count width index : Nat) : Nat :=
  layerIndex count (index / width) (index % width)

def toRows (count width index : Nat) : Nat :=
  rowIndex width (index % count) (index / count)

theorem toLayers_at (count : Nat) {width row slot : Nat} (h : slot < width) :
    toLayers count width (rowIndex width row slot) = layerIndex count row slot := by
  have hw : 0 < width := by omega
  simp [toLayers, rowIndex, layerIndex, Nat.mul_comm row width, Nat.mul_add_div hw,
    Nat.add_mod, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

theorem toRows_at (width : Nat) {count row slot : Nat} (h : row < count) :
    toRows count width (layerIndex count row slot) = rowIndex width row slot := by
  have hc : 0 < count := by omega
  simp [toRows, rowIndex, layerIndex, Nat.mul_comm slot count, Nat.mul_add_div hc,
    Nat.add_mod, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

theorem toRows_toLayers {count width index : Nat} (h : index < count * width) :
    toRows count width (toLayers count width index) = index := by
  have hw : 0 < width := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at h
  unfold toLayers
  rw [toRows_at width ((Nat.div_lt_iff_lt_mul hw).2 h), rowIndex, Nat.div_add_mod']

theorem toLayers_toRows {count width index : Nat} (h : index < width * count) :
    toLayers count width (toRows count width index) = index := by
  have hc : 0 < count := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at h
  unfold toRows
  rw [toLayers_at count ((Nat.div_lt_iff_lt_mul hc).2 h), layerIndex, Nat.div_add_mod']

/-- The start of a trace record in 64-bit stream words. Each record has five
words of framing. A row query uses `rowWords` words and a node query uses eight. -/
def layerWord (count rowWords row slot : Nat) : Nat :=
  if slot = 0 then row * (5 + rowWords)
  else count * (5 + rowWords) + ((slot - 1) * count + row) * 13

theorem layerWord_leaf (count rowWords row : Nat) :
    layerWord count rowWords row 0 = row * (5 + rowWords) := rfl

theorem layerWord_node (count rowWords row depth : Nat) :
    layerWord count rowWords row (depth + 1) =
      count * (5 + rowWords) + depth * count * 13 + row * 13 := by
  simp [layerWord]; ring

theorem blocks_words_eq (count rowWords depth : Nat) :
    count * (5 + rowWords) + count * depth * 13 = count * (5 + rowWords + depth * 13) := by
  ring

end Multiproof.Geometry

end ScopeMultiproofGeometry

section ScopeMultiproofPlan



namespace Multiproof.Plan

open Lvm6.Q

/-- Replace the ordering inside each opening group while keeping all other
entries and their indices. The caller supplies the disjoint opening groups in
trace order. -/
def layerOrder (ordered : List Open6Q) (size : Nat) : List Nat :=
  (List.range size).map fun i =>
    match ordered.find? (fun o => o.i0 ≤ i && i < o.i0 + o.t * (1 + o.path)) with
    | none => i
    | some o => o.i0 + Geometry.toRows o.t (1 + o.path) (i - o.i0)

/-- The entry kinds keep their draw and cap references. Those references are
outside their opening groups. -/
def layerPlan (plan : List PE6) (ordered : List Open6Q) : List PE6 :=
  let entries := plan.toArray
  (layerOrder ordered entries.size).map fun old => entries.getD old default

@[simp] theorem layerOrder_length (openings : List Open6Q) (n : Nat) :
    (layerOrder openings n).length = n := by
  simp [layerOrder]

@[simp] theorem layerPlan_length (plan : List PE6) (openings : List Open6Q) :
    (layerPlan plan openings).length = plan.length := by
  simp [layerPlan]

/-- Plan entries for an opening after transposition. -/
def openingLayerEntries (o : Open6Q) : List PE6 :=
  List.ofFn fun i : Fin ((1 + o.path) * o.t) =>
    let slot := i.val / o.t
    let row := i.val % o.t
    if slot = 0 then ⟨.leaf, o.row⟩
    else ⟨.node (o.pd0 + row / o.per) (row % o.per * o.h) o.h (slot - 1)
      (if slot = o.path then some (o.ce, o.co, o.path) else none), 64⟩

@[simp] theorem openingLayerEntries_length (o : Open6Q) :
    (openingLayerEntries o).length = (1 + o.path) * o.t := by
  simp [openingLayerEntries]

theorem openingLayerEntries_getD (o : Open6Q) {row slot : Nat}
    (hr : row < o.t) (hs : slot < 1 + o.path) :
    (openingLayerEntries o).getD (Geometry.layerIndex o.t row slot) default =
      if slot = 0 then ⟨.leaf, o.row⟩
      else ⟨.node (o.pd0 + row / o.per) (row % o.per * o.h) o.h (slot - 1)
        (if slot = o.path then some (o.ce, o.co, o.path) else none), 64⟩ := by
  have hpos : 0 < o.t := by omega
  have hindex : Geometry.layerIndex o.t row slot < (1 + o.path) * o.t := by
    unfold Geometry.layerIndex
    have hmul := Nat.mul_le_mul_right o.t (show slot + 1 ≤ 1 + o.path by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  rw [List.getD_eq_getElem _ _ (by simpa using hindex)]
  have hv : (o.t = 0 ∨ o.t * slot + row < o.t) ↔ slot = 0 := by
    by_cases hz : slot = 0
    · simp [hz, hr]
    · have hm := Nat.mul_le_mul_left o.t (show 1 ≤ slot by omega)
      simp at hm
      simp [hz, show o.t ≠ 0 by omega, show ¬ o.t * slot + row < o.t by omega]
  simp [openingLayerEntries, Geometry.layerIndex, Nat.mul_comm slot o.t, Nat.mul_add_div hpos,
    Nat.add_mod, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, hv]

/-- Earlier query that supplies the digest used by a node query in the
layer-major trace. -/
def parentEntry (ordered : List Open6Q) (i : Nat) : Nat :=
  match ordered.find? (fun o => o.i0 + o.t ≤ i && i < o.i0 + o.t * (1 + o.path)) with
  | none => i - 1
  | some o => i - o.t

theorem previous_slot (base count row slot : Nat) :
    base + Geometry.layerIndex count row (slot + 1) - count =
      base + Geometry.layerIndex count row slot := by
  unfold Geometry.layerIndex
  rw [Nat.add_mul]; omega

def entryStart (base : Nat) (opening : Open6Q) (row slot : Nat) : Nat :=
  base + Geometry.layerWord opening.t (opening.row / 8) row slot

def entryAnswer (base : Nat) (opening : Open6Q) (row slot : Nat) : Nat :=
  entryStart base opening row slot + 1 + (if slot = 0 then opening.row / 8 else 8)

theorem prevAnswer_first (base : Nat) (opening : Open6Q) (row : Nat) :
    entryAnswer base opening row 0 = base + row * (5 + opening.row / 8) + 1 + opening.row / 8 := by
  simp [entryAnswer, entryStart, Geometry.layerWord]

theorem prevAnswer_later (base : Nat) (opening : Open6Q) (row layer : Nat) :
    entryAnswer base opening row (layer + 1) =
      base + (opening.t * (5 + opening.row / 8) + layer * opening.t * 13 + row * 13) + 9 := by
  rw [entryAnswer, entryStart, Geometry.layerWord_node]
  simp

end Multiproof.Plan

end ScopeMultiproofPlan

section ScopeMultiproofReplace


set_option autoImplicit false

namespace Multiproof.Plan

open Lvm6.Q

def width (o : Open6Q) : Nat := (1 + o.path) * o.t

def replaceGroup (P : List PE6) (o : Open6Q) : List PE6 :=
  P.take o.i0 ++ openingLayerEntries o ++ P.drop (o.i0 + width o)

theorem replace_length (P : List PE6) (o : Open6Q) (fit : o.i0 + width o ≤ P.length) :
    (replaceGroup P o).length = P.length := by
  simp [replaceGroup, Nat.min_eq_left (show o.i0 ≤ P.length by omega), width]
  unfold width at fit
  omega

theorem replace_earlier (P : List PE6) (o : Open6Q) {i : Nat} (h : i < o.i0)
    (fit : o.i0 ≤ P.length) :
    (replaceGroup P o).getD i default = P.getD i default := by
  unfold replaceGroup
  rw [List.getD_append _ _ _ _ (by simp [Nat.min_eq_left fit]; omega)]
  rw [List.getD_append _ _ _ _ (by simp [Nat.min_eq_left fit, h])]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

theorem replace_later (P : List PE6) (o : Open6Q) {i : Nat} (h : o.i0 + width o ≤ i)
    (fit : o.i0 ≤ P.length) :
    (replaceGroup P o).getD i default = P.getD i default := by
  have leftLen : (P.take o.i0 ++ openingLayerEntries o).length = o.i0 + width o := by
    simp [Nat.min_eq_left fit, width]
  unfold replaceGroup
  rw [List.getD_append_right _ _ _ _ (by rwa [leftLen]), leftLen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    Nat.add_sub_of_le h]

theorem replace_inside (P : List PE6) (o : Open6Q) {i : Nat} (h₁ : o.i0 ≤ i)
    (h₂ : i < o.i0 + width o) (fit : o.i0 ≤ P.length) :
    (replaceGroup P o).getD i default = (openingLayerEntries o).getD (i - o.i0) default := by
  have leftLen : (P.take o.i0 ++ openingLayerEntries o).length = o.i0 + width o := by
    simp [Nat.min_eq_left fit, width]
  unfold replaceGroup
  rw [List.getD_append _ _ _ _ (by rwa [leftLen]),
    List.getD_append_right _ _ _ _ (by simpa [Nat.min_eq_left fit] using h₁),
    List.length_take, Nat.min_eq_left fit]

end Multiproof.Plan

end ScopeMultiproofReplace
end BroadPackedBundle0154
