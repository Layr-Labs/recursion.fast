-- Short-nonce wire format for Shape B (`CompactN`), on top of the compact format (`CompactB`).
-- The compact front carries every grind nonce as an 8-byte word. Here the nonce of a ground group `G(g)`, `g ≤ 18`,
-- is cut to 1, 2 or 3 bytes and moved to a packed area `NA` after the front's other words `W`:
--   short proof = W ‖ NA ‖ payload            (`pzBN = wBytes + naBytes + payloadBytes`)
-- `expandFront` rebuilds the compact front (each short nonce zero-extended to its word); `VSBshort`
-- (`CompactNVerify`) runs the compact verifier on it. Nothing the verifier hashes changes.
-- Defines the layout from the schedule (`rows`), `expandFront`, and proves `expandFront_size`, `expand_row`.
import CompactBVerify

set_option autoImplicit false

namespace Lvm6.CompactN

open RecursionFast Lvm Lvm6 Lvm6.V Lvm6.CompactB

/-! ## The layout, from the schedule -/

/-- Bytes of a `G(g)` nonce in the short format; `8`: its word stays in place. -/
def nwidth (g : Nat) : Nat := if g ≤ 3 then 1 else if g ≤ 10 then 2 else if g ≤ 18 then 3 else 8

/-- The `.G` groups' nonces of a schedule from raw offset `o`: `(raw offset, g)`, in transcript order. A level's
position grind (`.pos`) is not listed: its word stays in place (the final step's prover retries it). -/
def gNonces (L : List V.Lev) : List V.Item → Nat → List (Nat × Nat)
  | [], _ => []
  | .E k :: r, o => gNonces L r (o + 16 * k)
  | .K k :: r, o => gNonces L r (o + 8 * k)
  | .cap i :: r, o => gNonces L r (o + 32 * 2 ^ (L.getD i default).lv)
  | .G g :: r, o => (o, g) :: gNonces L r (o + 8)
  | .D _ :: r, o => gNonces L r o
  | .B :: r, o => gNonces L r o
  | .pos _ _ :: r, o => gNonces L r (o + 8)
  | .open i :: r, o =>
    gNonces L r (o + (L.getD i default).t * ((L.getD i default).lb + 32 * (L.getD i default).path))

/-- The short nonces of shape B: `(raw offset, width)`, in transcript order. -/
def shortsRaw : List (Nat × Nat) :=
  ((gNonces (levsB P17B) (sched6B P17B) (V.hdrLen (toVB P17B)) ).filter fun n => decide (nwidth n.2 < 8)).map
    fun n => (n.1, nwidth n.2)

/-- Next-fit byte offsets of the widths `ws` in 8-byte words, from byte `cur`: no nonce straddles a word. -/
def place : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, cur =>
    (if cur % 8 + w > 8 then cur + (8 - cur % 8) else cur) ::
      place ws ((if cur % 8 + w > 8 then cur + (8 - cur % 8) else cur) + w)

/-- The short nonces in `NA` order: by decreasing width, then transcript order. -/
def naOrder : List (Nat × Nat) :=
  (shortsRaw.filter fun n => n.2 == 3) ++ (shortsRaw.filter fun n => n.2 == 2) ++
    shortsRaw.filter fun n => n.2 == 1

/-- `(raw offset, byte offset in NA)` of every short nonce, in `NA` order. -/
def naTab : List (Nat × Nat) := (naOrder.map (·.1)).zip (place (naOrder.map (·.2)) 0)

/-- The byte offset in `NA` of the short nonce at raw offset `o`. -/
def naOf (o : Nat) : Nat := ((naTab.find? fun x => x.1 == o).map (·.2)).getD 0

/-- `|W|`: the compact front without its 518 short nonce words. -/
def wBytes : Nat := 34136

/-- `|NA|`: 6 nonces of three bytes, 31 of two, 481 of one, in 71 words. -/
def naBytes : Nat := 568

/-- The short front `W ‖ NA`. -/
def frontN : Nat := wBytes + naBytes

/-- The short proof's size `|π| = 113,176`. -/
def pzBN : Nat := frontN + payloadBytes

/-- A piece of the compact front, with where its bytes are in the short front. -/
inductive Piece
  /-- `len` bytes copied from short offset `src`. -/
  | plain (src len : Nat)
  /-- A nonce word: `w` bytes at short offset `src`, zero-extended to 8. -/
  | nonce (src w : Nat)
deriving DecidableEq, Repr, Inhabited

/-- Bytes of a piece in the compact front. -/
def Piece.size : Piece → Nat
  | .plain _ n => n
  | .nonce _ _ => 8

/-- A piece with its raw offset and its offset in the compact front. -/
structure Row where
  raw : Nat
  front : Nat
  pc : Piece
deriving DecidableEq, Repr, Inhabited

/-- Cut the raw range `[a, b)`, at front offset `f`, at the short nonces `ns` (ascending): its pieces in order, the
plain ones' short offsets running from `d`. Returns the rows and the next plain offset. -/
def cut : List (Nat × Nat) → Nat → Nat → Nat → Nat → List Row × Nat
  | [], a, b, f, d => if a < b then ([⟨a, f, .plain d (b - a)⟩], d + (b - a)) else ([], d)
  | (n, w) :: ns, a, b, f, d =>
    if a ≤ n ∧ n < b then
      ((if a < n then [(⟨a, f, .plain d (n - a)⟩ : Row)] else []) ++
        ⟨n, f + (n - a), .nonce (wBytes + naOf n) w⟩ :: (cut ns (n + 8) b (f + (n - a) + 8) (d + (n - a))).1,
       (cut ns (n + 8) b (f + (n - a) + 8) (d + (n - a))).2)
    else cut ns a b f d

/-- The rows of the regions `rs` (the compact front's raw segments, with their front offsets). -/
def rowsAux : List (Nat × Nat × Nat) → Nat → List Row
  | [], _ => []
  | (s, e, f) :: rs, d => (cut shortsRaw s e f d).1 ++ rowsAux rs (cut shortsRaw s e f d).2

/-- **Every piece of the compact front, in order.** -/
def rows : List Row := rowsAux regions 0

/-- The pieces alone. -/
def pieces : List Piece := rows.map (·.pc)

/-! ## Expansion -/

/-- `n` zero bytes. -/
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- The bytes of a piece, read from the short front `s`. -/
def chunk (s : ByteArray) : Piece → ByteArray
  | .plain a n => s.extract a (a + n)
  | .nonce a w => s.extract a (a + w) ++ zeros (8 - w)

/-- Append the pieces `ps` to `acc`. -/
def appendPieces (s : ByteArray) (ps : List Piece) (acc : ByteArray) : ByteArray :=
  ps.foldl (fun acc p => acc ++ chunk s p) acc

/-- **The compact front of a short front**: every piece in order. -/
def expandFront (s : ByteArray) : ByteArray := appendPieces s pieces ByteArray.empty

/-- **The compact proof of a short proof**: the rebuilt front, then the payload unchanged. -/
def expandProof (π : ByteArray) : ByteArray := expandFront (π.extract 0 frontN) ++ π.extract frontN pzBN

/-! ## Static facts of the layout (decided) -/

/-- A piece reads inside the short front: a plain run inside `W`, a nonce of 1 to 8 bytes inside `NA`. -/
def Piece.ok : Piece → Bool
  | .plain a n => decide (a + n ≤ wBytes)
  | .nonce a w => decide (wBytes ≤ a) && decide (a + w ≤ frontN) && decide (1 ≤ w) && decide (w ≤ 8)

/-- The rows' front offsets are the running sums of the sizes before them, from `f`. -/
def chained : List Row → Nat → Bool
  | [], _ => true
  | r :: rs, f => decide (r.front = f) && chained rs (f + r.pc.size)

/-- A row lies in one raw segment of the compact front, at that segment's front offset. -/
def Row.inRegion (r : Row) : Bool :=
  regions.any fun c => decide (c.1 ≤ r.raw) && decide (r.raw + r.pc.size ≤ c.2.1) &&
    decide (r.front = c.2.2 + (r.raw - c.1))

theorem rows_facts :
    rows.length = 980 ∧ chained rows 0 = true ∧ (rows.map (·.pc.size)).sum = frontBytes ∧
    rows.all (·.pc.ok) = true ∧ rows.all Row.inRegion = true := by
  decide +kernel

/-! ## `expandFront` piece by piece -/

theorem zeros_size (n : Nat) : (zeros n).size = n := by
  simp [zeros, ByteArray.size]

theorem chunk_size {s : ByteArray} (hs : s.size = frontN) {p : Piece} (hp : p.ok = true) :
    (chunk s p).size = p.size := by
  cases p with
  | plain a n =>
    simp only [Piece.ok, decide_eq_true_eq] at hp
    simp only [chunk, Piece.size, ByteArray.size_extract, hs, frontN]
    omega
  | nonce a w =>
    simp only [Piece.ok, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [chunk, Piece.size, ByteArray.size_append, ByteArray.size_extract, zeros_size, hs]
    omega

theorem appendPieces_size (s : ByteArray) (hs : s.size = frontN) :
    ∀ (ps : List Piece) (acc : ByteArray), ps.all (·.ok) = true →
      (appendPieces s ps acc).size = acc.size + (ps.map Piece.size).sum
  | [], acc, _ => by simp [appendPieces]
  | p :: ps, acc, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := appendPieces_size s hs ps (acc ++ chunk s p) h.2
    simp only [appendPieces, List.foldl_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ByteArray.size_append, chunk_size hs h.1]
    omega

/-- What is already written stays. -/
theorem appendPieces_keep (s : ByteArray) :
    ∀ (ps : List Piece) (acc : ByteArray) (b e : Nat), e ≤ acc.size →
      (appendPieces s ps acc).extract b e = acc.extract b e
  | [], _, _, _, _ => rfl
  | p :: ps, acc, b, e, he => by
    have ih := appendPieces_keep s ps (acc ++ chunk s p) b e (by rw [ByteArray.size_append]; omega)
    simp only [appendPieces, List.foldl_cons] at ih ⊢
    rw [ih, ByteArray.extract_append_left_exact acc _ b e he]

/-- **Every row's piece sits at the row's front offset.** -/
theorem appendPieces_row (s : ByteArray) (hs : s.size = frontN) :
    ∀ (rs : List Row) (acc : ByteArray), chained rs acc.size = true → rs.all (·.pc.ok) = true →
      ∀ r ∈ rs, (appendPieces s (rs.map (·.pc)) acc).extract r.front (r.front + r.pc.size) = chunk s r.pc
  | [], _, _, _, r, hr => by simp at hr
  | r₀ :: rs, acc, hc, hok, r, hr => by
    simp only [chained, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [List.all_cons, Bool.and_eq_true] at hok
    have hsz : (acc ++ chunk s r₀.pc).size = acc.size + r₀.pc.size := by
      rw [ByteArray.size_append, chunk_size hs hok.1]
    simp only [List.map_cons, appendPieces, List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hmem
    · have hk := appendPieces_keep s (rs.map (·.pc)) (acc ++ chunk s r.pc) r.front (r.front + r.pc.size)
        (by rw [hsz, hc.1])
      simp only [appendPieces] at hk
      rw [hk, hc.1]
      have := ByteArray.extract_suffix acc (chunk s r.pc)
      rw [chunk_size hs hok.1] at this
      exact this
    · have ih := appendPieces_row s hs rs (acc ++ chunk s r₀.pc) (by rw [hsz]; exact hc.2) hok.2 r hmem
      simp only [appendPieces] at ih
      exact ih

theorem expandFront_size {s : ByteArray} (hs : s.size = frontN) : (expandFront s).size = frontBytes := by
  have h := appendPieces_size s hs pieces ByteArray.empty (by
    have := rows_facts.2.2.2.1
    simpa [pieces, List.all_map] using this)
  rw [expandFront, h, pieces, List.map_map]
  exact (ByteArray.size_empty ▸ (Nat.zero_add _)).trans rows_facts.2.2.1

/-- **`expandFront` row by row.** -/
theorem expand_row {s : ByteArray} (hs : s.size = frontN) {r : Row} (hr : r ∈ rows) :
    (expandFront s).extract r.front (r.front + r.pc.size) = chunk s r.pc :=
  appendPieces_row s hs rows ByteArray.empty rows_facts.2.1 rows_facts.2.2.2.1 r hr

end Lvm6.CompactN
