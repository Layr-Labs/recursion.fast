-- CompactE (`320,000 B` fixed-size deduplicated wire codec for unified `3L-766` `P17S` proofs).
-- Pure deterministic byte expansion matching Rust `fs6::compact_e::{pack, unpack}` byte-for-byte.
import R15Front

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

namespace Lvm6.CompactE

open RecursionFast Lvm Lvm.X

abbrev rawLenE : ℕ := 324408
abbrev compactLenE : ℕ := 320000
abbrev frontLenE : ℕ := 94552

abbrev f0Start : ℕ := 0
abbrev f0Len : ℕ := 89256
abbrev o0Len : ℕ := 134208

abbrev f1Start : ℕ := 223464
abbrev f1Len : ℕ := 2520
abbrev o1Len : ℕ := 64000

abbrev f2Start : ℕ := 289984
abbrev f2Len : ℕ := 2496
abbrev o2Len : ℕ := 31648

abbrev f3Start : ℕ := 324128
abbrev f3Len : ℕ := 280

/-- Map a raw front byte offset (inside one of `F0, F1, F2, F3`) to its contiguous compact front offset. -/
def rawToCompactFront (off : ℕ) : ℕ :=
  if off < f0Len then off
  else if off < f1Start + f1Len then off - o0Len
  else if off < f2Start + f2Len then off - (o0Len + o1Len)
  else off - (o0Len + o1Len + o2Len)

/-- Check that a slice `[off, off + len)` lies inside one of the 4 non-opening front regions. -/
def inFront (off len : ℕ) : Bool :=
  decide (off + len ≤ f0Len) ||
  decide (f1Start ≤ off ∧ off + len ≤ f1Start + f1Len) ||
  decide (f2Start ≤ off ∧ off + len ≤ f2Start + f2Len) ||
  decide (f3Start ≤ off ∧ off + len ≤ f3Start + f3Len)

theorem get!_eq_data_getElem (b : ByteArray) (i : ℕ) (hi : i < b.size) :
    b.get! i = b.data[i]'hi := by
  cases b with
  | mk bs =>
    simp only [ByteArray.get!, getElem!_pos bs i hi]

theorem get!_eq_data_getD (b : ByteArray) (i : ℕ) (hi : i < b.size) :
    b.get! i = b.data.getD i 0 := by
  rw [get!_eq_data_getElem b i hi, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hi, Option.getD_some]

/-- Append `src[sOff..sOff+len)` onto `dst` (compiles to in-place `copySlice` when `dst` is unique). -/
@[inline] def appendSlice (dst src : ByteArray) (sOff len : ℕ) : ByteArray :=
  dst ++ src.extract sOff (sOff + len)

theorem appendSlice_size (dst src : ByteArray) (sOff len : ℕ) (h : sOff + len ≤ src.size) :
    (appendSlice dst src sOff len).size = dst.size + len := by
  simp only [appendSlice, ByteArray.size_append, ByteArray.size_extract]
  omega

theorem appendSlice_get_left (dst src : ByteArray) (sOff len i : ℕ)
    (hi : i < dst.size) (h : sOff + len ≤ src.size) :
    (appendSlice dst src sOff len).get! i = dst.get! i := by
  have hsz : (appendSlice dst src sOff len).size = dst.size + len := appendSlice_size dst src sOff len h
  have hi' : i < (appendSlice dst src sOff len).size := by omega
  have hid : i < dst.data.size := hi
  rw [get!_eq_data_getElem _ i hi', get!_eq_data_getElem dst i hi]
  simp only [appendSlice, ByteArray.data_append, Array.getElem_append, hid, ↓reduceDIte]

theorem appendSlice_get_right (dst src : ByteArray) (sOff len i : ℕ)
    (hi : i < len) (h : sOff + len ≤ src.size) :
    (appendSlice dst src sOff len).get! (dst.size + i) = src.get! (sOff + i) := by
  have hsz : (appendSlice dst src sOff len).size = dst.size + len := appendSlice_size dst src sOff len h
  have hi' : dst.size + i < (appendSlice dst src sOff len).size := by omega
  have his : sOff + i < src.size := by omega
  rw [get!_eq_data_getElem _ (dst.size + i) hi', get!_eq_data_getElem src (sOff + i) his]
  have hnot : ¬ (dst.size + i < dst.data.size) := by
    change ¬ (dst.size + i < dst.size); omega
  have hex : i < (src.extract sOff (sOff + len)).size := by
    rw [ByteArray.size_extract]; omega
  simp only [appendSlice, ByteArray.data_append, Array.getElem_append, hnot, ↓reduceDIte]
  have hsub : dst.size + i - dst.data.size = i := by
    change dst.size + i - dst.size = i; omega
  have hg := ByteArray.getElem_extract (b := src) (start := sOff) (stop := sOff + len) (i := i) hex
  simp [hsub]

/-- Check that every byte in `b[off..b.size)` is zero. -/
def allZeroFrom (b : ByteArray) (off : ℕ) : Bool :=
  go (b.size - off) off
where
  go : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, i => if b.get! i == 0 then go n (i + 1) else false

/-- Read a flag bit `bitIdx` from the LSB-first flag buffer starting at `flagOff`. -/
@[inline] def flagBit (inp : ByteArray) (flagOff bitIdx : ℕ) : Bool :=
  ((inp.get! (flagOff + (bitIdx >>> 3))) >>> (UInt8.ofNat (bitIdx &&& 7))) &&& 1 != 0

/-- Decode `path` sibling digests for one opening, appending `32 * path` bytes to `out`. -/
def unpackHashes (inp : ByteArray) (flagOff : ℕ) :
    ℕ → ℕ → ℕ → Array ℕ → ByteArray → Option (ℕ × ℕ × Array ℕ × ByteArray)
  | 0, bitIdx, cursor, hashes, out => some (bitIdx, cursor, hashes, out)
  | rem + 1, bitIdx, cursor, hashes, out =>
    if flagBit inp flagOff bitIdx then
      if cursor + 32 ≤ inp.size then
        let out' := appendSlice out inp cursor 32
        unpackHashes inp flagOff rem (bitIdx + 1) (cursor + 32) (hashes.push cursor) out'
      else none
    else
      if cursor + 2 ≤ inp.size then
        let idx := (inp.get! cursor).toNat + 256 * (inp.get! (cursor + 1)).toNat
        if h : idx < hashes.size then
          let src := hashes[idx]
          if src + 32 ≤ inp.size then
            let out' := appendSlice out inp src 32
            unpackHashes inp flagOff rem (bitIdx + 1) (cursor + 2) hashes out'
          else none
        else none
      else none

theorem unpackHashes_spec (inp : ByteArray) (flagOff : ℕ) :
    ∀ rem bitIdx cursor hashes out bitIdx' cursor' hashes' out',
    unpackHashes inp flagOff rem bitIdx cursor hashes out = some (bitIdx', cursor', hashes', out') →
    out'.size = out.size + 32 * rem ∧ ∀ i < out.size, out'.get! i = out.get! i := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ _ _ _ h
    simp only [unpackHashes, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, rfl⟩ := h
    exact ⟨by omega, fun _ _ => rfl⟩
  | succ r ih =>
    intro bitIdx cursor hashes out bitIdx' cursor' hashes' out' h
    unfold unpackHashes at h
    by_cases hf : flagBit inp flagOff bitIdx = true
    · rw [ite_eq_left hf] at h
      by_cases hle : cursor + 32 ≤ inp.size
      · rw [ite_eq_left hle] at h
        obtain ⟨hsz, hget⟩ := ih _ _ _ _ _ _ _ _ h
        have ha := appendSlice_size out inp cursor 32 hle
        refine ⟨by omega, fun i hi => ?_⟩
        rw [hget i (by omega), appendSlice_get_left out inp cursor 32 i hi hle]
      · rw [ite_eq_right hle] at h; cases h
    · rw [ite_eq_right hf] at h
      by_cases h2 : cursor + 2 ≤ inp.size
      · rw [ite_eq_left h2] at h
        dsimp only at h
        set idx := (inp.get! cursor).toNat + 256 * (inp.get! (cursor + 1)).toNat
        by_cases hi : idx < hashes.size
        · rw [dite_eq_left hi] at h
          set src := hashes[idx]
          by_cases hle : src + 32 ≤ inp.size
          · rw [ite_eq_left hle] at h
            obtain ⟨hsz, hget⟩ := ih _ _ _ _ _ _ _ _ h
            have ha := appendSlice_size out inp src 32 hle
            refine ⟨by omega, fun i hio => ?_⟩
            rw [hget i (by omega), appendSlice_get_left out inp src 32 i hio hle]
          · rw [ite_eq_right hle] at h; cases h
        · rw [dite_eq_right hi] at h; cases h
      · rw [ite_eq_right h2] at h; cases h

/-- Decode `t` openings of `(leafBytes, path)` into `out`, appending `t * (leafBytes + 32 * path)` bytes. -/
def unpackOpenings (inp : ByteArray) (flagOff leafBytes path : ℕ) :
    ℕ → ℕ → ℕ → Array ℕ → Array ℕ → ByteArray → Option (ℕ × ByteArray)
  | 0, _, cursor, _, _, out => some (cursor, out)
  | rem + 1, bitIdx, cursor, leaves, hashes, out =>
    if flagBit inp flagOff bitIdx then
      if cursor + leafBytes ≤ inp.size then
        let out1 := appendSlice out inp cursor leafBytes
        match unpackHashes inp flagOff path (bitIdx + 1) (cursor + leafBytes) hashes out1 with
        | some (bitIdx2, cursor2, hashes2, out2) =>
          unpackOpenings inp flagOff leafBytes path rem bitIdx2 cursor2 (leaves.push cursor) hashes2 out2
        | none => none
      else none
    else
      if cursor + 1 ≤ inp.size then
        let idx := (inp.get! cursor).toNat
        if h : idx < leaves.size then
          let src := leaves[idx]
          if src + leafBytes ≤ inp.size then
            let out1 := appendSlice out inp src leafBytes
            match unpackHashes inp flagOff path (bitIdx + 1) (cursor + 1) hashes out1 with
            | some (bitIdx2, cursor2, hashes2, out2) =>
              unpackOpenings inp flagOff leafBytes path rem bitIdx2 cursor2 leaves hashes2 out2
            | none => none
          else none
        else none
      else none

theorem unpackOpenings_spec (inp : ByteArray) (flagOff leafBytes path : ℕ) :
    ∀ rem bitIdx cursor leaves hashes out cursor' out',
    unpackOpenings inp flagOff leafBytes path rem bitIdx cursor leaves hashes out = some (cursor', out') →
    out'.size = out.size + rem * (leafBytes + 32 * path) ∧ ∀ i < out.size, out'.get! i = out.get! i := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ _ _ h
    simp only [unpackOpenings, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨by omega, fun _ _ => rfl⟩
  | succ r ih =>
    intro bitIdx cursor leaves hashes out cursor' out' h
    unfold unpackOpenings at h
    by_cases hf : flagBit inp flagOff bitIdx = true
    · rw [ite_eq_left hf] at h
      by_cases hle : cursor + leafBytes ≤ inp.size
      · rw [ite_eq_left hle] at h
        dsimp only at h
        cases hu : unpackHashes inp flagOff path (bitIdx + 1) (cursor + leafBytes) hashes
            (appendSlice out inp cursor leafBytes) with
        | none => rw [hu] at h; cases h
        | some v =>
          rw [hu] at h
          rcases v with ⟨b2, c2, h2, o2⟩
          obtain ⟨hsz1, hget1⟩ := unpackHashes_spec inp flagOff path _ _ _ _ _ _ _ _ hu
          obtain ⟨hsz2, hget2⟩ := ih _ _ _ _ _ _ _ h
          have ha := appendSlice_size out inp cursor leafBytes hle
          refine ⟨by rw [hsz2, hsz1, ha]; ring, fun i hi => ?_⟩
          rw [hget2 i (by omega), hget1 i (by omega), appendSlice_get_left out inp cursor leafBytes i hi hle]
      · rw [ite_eq_right hle] at h; cases h
    · rw [ite_eq_right hf] at h
      by_cases h1 : cursor + 1 ≤ inp.size
      · rw [ite_eq_left h1] at h
        dsimp only at h
        set idx := (inp.get! cursor).toNat
        by_cases hi : idx < leaves.size
        · rw [dite_eq_left hi] at h
          set src := leaves[idx]
          by_cases hle : src + leafBytes ≤ inp.size
          · rw [ite_eq_left hle] at h
            cases hu : unpackHashes inp flagOff path (bitIdx + 1) (cursor + 1) hashes
                (appendSlice out inp src leafBytes) with
            | none => rw [hu] at h; cases h
            | some v =>
              rw [hu] at h
              rcases v with ⟨b2, c2, h2, o2⟩
              obtain ⟨hsz1, hget1⟩ := unpackHashes_spec inp flagOff path _ _ _ _ _ _ _ _ hu
              obtain ⟨hsz2, hget2⟩ := ih _ _ _ _ _ _ _ h
              have ha := appendSlice_size out inp src leafBytes hle
              refine ⟨by rw [hsz2, hsz1, ha]; ring, fun i hio => ?_⟩
              rw [hget2 i (by omega), hget1 i (by omega), appendSlice_get_left out inp src leafBytes i hio hle]
          · rw [ite_eq_right hle] at h; cases h
        · rw [dite_eq_right hi] at h; cases h
      · rw [ite_eq_right h1] at h; cases h

/-- Decode one WHIR level `(t, leafBytes, path)` starting at `cursor`. -/
def unpackLevel (inp : ByteArray) (cursor t leafBytes path : ℕ) (out : ByteArray) :
    Option (ℕ × ByteArray) :=
  let nBits := t * (1 + path)
  let flagBytes := (nBits + 7) / 8
  if cursor + flagBytes ≤ inp.size then
    let remBits := nBits % 8
    let highOk := remBits == 0 || ((inp.get! (cursor + flagBytes - 1)) >>> (UInt8.ofNat remBits)) == 0
    if highOk then
      unpackOpenings inp cursor leafBytes path t 0 (cursor + flagBytes)
        (Array.mkEmpty t) (Array.mkEmpty (t * path)) out
    else none
  else none

theorem unpackLevel_spec (inp : ByteArray) (cursor t leafBytes path : ℕ) (out : ByteArray)
    (cursor' : ℕ) (out' : ByteArray)
    (h : unpackLevel inp cursor t leafBytes path out = some (cursor', out')) :
    out'.size = out.size + t * (leafBytes + 32 * path) ∧ ∀ i < out.size, out'.get! i = out.get! i := by
  unfold unpackLevel at h
  dsimp only at h
  by_cases h1 : cursor + (t * (1 + path) + 7) / 8 ≤ inp.size
  · rw [ite_eq_left h1] at h
    by_cases h2 : ((t * (1 + path) % 8 == 0) ||
        (inp.get! (cursor + (t * (1 + path) + 7) / 8 - 1) >>> UInt8.ofNat (t * (1 + path) % 8) == 0)) = true
    · rw [ite_eq_left h2] at h
      exact unpackOpenings_spec inp cursor leafBytes path t 0 _ _ _ out cursor' out' h
    · rw [ite_eq_right h2] at h; cases h
  · rw [ite_eq_right h1] at h; cases h

/-- **CompactE decoder**: expands a `320,000`-byte CompactE proof into the exact `324,408`-byte raw `3L-766` proof. -/
def expandE (compact : ByteArray) : Option ByteArray :=
  if compact.size == compactLenE && compact.get! 0 == 0x53 then
    let out0 := ByteArray.emptyWithCapacity rawLenE
    let out1 := appendSlice out0 compact 0 f0Len
    match unpackLevel compact frontLenE 233 224 11 out1 with
    | none => none
    | some (c1, out2) =>
      let out3 := appendSlice out2 compact f0Len f1Len
      match unpackLevel compact c1 80 512 9 out3 with
      | none => none
      | some (c2, out4) =>
        let out5 := appendSlice out4 compact (f0Len + f1Len) f2Len
        match unpackLevel compact c2 43 512 7 out5 with
        | none => none
        | some (c3, out6) =>
          let out7 := appendSlice out6 compact (f0Len + f1Len + f2Len) f3Len
          if allZeroFrom compact c3 then some out7 else none
  else none

theorem expandE_spec {π π' : ByteArray} (h : expandE π = some π') :
    π.size = compactLenE ∧
    π.get! 0 = 0x53 ∧
    π'.size = rawLenE ∧
    (∀ i < f0Len, π'.get! i = π.get! i) ∧
    (∀ i < f1Len, π'.get! (f1Start + i) = π.get! (f0Len + i)) ∧
    (∀ i < f2Len, π'.get! (f2Start + i) = π.get! (f0Len + f1Len + i)) ∧
    (∀ i < f3Len, π'.get! (f3Start + i) = π.get! (f0Len + f1Len + f2Len + i)) := by
  unfold expandE at h
  by_cases hcond : (π.size == compactLenE && π.get! 0 == 0x53) = true
  · rw [ite_eq_left hcond] at h
    dsimp only at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨hsz, hb0⟩ := hcond
    have h0le : 0 + f0Len ≤ π.size := by rw [hsz]; decide
    have h1le : f0Len + f1Len ≤ π.size := by rw [hsz]; decide
    have h2le : f0Len + f1Len + f2Len ≤ π.size := by rw [hsz]; decide
    have h3le : f0Len + f1Len + f2Len + f3Len ≤ π.size := by rw [hsz]; decide
    set out0 := ByteArray.emptyWithCapacity rawLenE
    have hs0 : out0.size = 0 := rfl
    set out1 := appendSlice out0 π 0 f0Len
    have hs1 : out1.size = f0Len := by rw [appendSlice_size _ _ _ _ h0le, hs0, Nat.zero_add]
    cases hu0 : unpackLevel π frontLenE 233 224 11 out1 with
    | none => rw [hu0] at h; cases h
    | some v0 =>
      rw [hu0] at h
      rcases v0 with ⟨c1, out2⟩
      dsimp only at h
      obtain ⟨hs2, hg2⟩ := unpackLevel_spec π frontLenE 233 224 11 out1 c1 out2 hu0
      have hs2' : out2.size = f1Start := by rw [hs2, hs1]
      set out3 := appendSlice out2 π f0Len f1Len
      have hs3 : out3.size = f1Start + f1Len := by rw [appendSlice_size _ _ _ _ h1le, hs2']
      cases hu1 : unpackLevel π c1 80 512 9 out3 with
      | none => rw [hu1] at h; cases h
      | some v1 =>
        rw [hu1] at h
        rcases v1 with ⟨c2, out4⟩
        dsimp only at h
        obtain ⟨hs4, hg4⟩ := unpackLevel_spec π c1 80 512 9 out3 c2 out4 hu1
        have hs4' : out4.size = f2Start := by rw [hs4, hs3]; rfl
        set out5 := appendSlice out4 π (f0Len + f1Len) f2Len
        have hs5 : out5.size = f2Start + f2Len := by rw [appendSlice_size _ _ _ _ h2le, hs4']
        cases hu2 : unpackLevel π c2 43 512 7 out5 with
        | none => rw [hu2] at h; cases h
        | some v2 =>
          rw [hu2] at h
          rcases v2 with ⟨c3, out6⟩
          dsimp only at h
          obtain ⟨hs6, hg6⟩ := unpackLevel_spec π c2 43 512 7 out5 c3 out6 hu2
          have hs6' : out6.size = f3Start := by rw [hs6, hs5]; rfl
          set out7 := appendSlice out6 π (f0Len + f1Len + f2Len) f3Len
          have hs7 : out7.size = rawLenE := by rw [appendSlice_size _ _ _ _ h3le, hs6']; rfl
          by_cases hz : allZeroFrom π c3 = true
          · rw [ite_eq_left hz] at h
            simp only [Option.some.injEq] at h
            subst h
            refine ⟨hsz, hb0, hs7, ?_, ?_, ?_, ?_⟩
            · intro i hi
              rw [appendSlice_get_left out6 _ _ _ i (by rw [hs6']; simp only [f0Len, f3Start] at hi ⊢; omega) h3le,
                  hg6 i (by rw [hs5]; simp only [f0Len, f2Start, f2Len] at hi ⊢; omega),
                  appendSlice_get_left out4 _ _ _ i (by rw [hs4']; simp only [f0Len, f2Start] at hi ⊢; omega) h2le,
                  hg4 i (by rw [hs3]; simp only [f0Len, f1Start, f1Len] at hi ⊢; omega),
                  appendSlice_get_left out2 _ _ _ i (by rw [hs2']; simp only [f0Len, f1Start] at hi ⊢; omega) h1le,
                  hg2 i (by rw [hs1]; exact hi)]
              have := appendSlice_get_right out0 π 0 f0Len i hi h0le
              simpa [hs0, Nat.zero_add] using this
            · intro i hi
              rw [appendSlice_get_left out6 _ _ _ (f1Start + i)
                    (by rw [hs6']; simp only [f1Start, f1Len, f3Start] at hi ⊢; omega) h3le,
                  hg6 (f1Start + i) (by rw [hs5]; simp only [f1Start, f1Len, f2Start, f2Len] at hi ⊢; omega),
                  appendSlice_get_left out4 _ _ _ (f1Start + i)
                    (by rw [hs4']; simp only [f1Start, f1Len, f2Start] at hi ⊢; omega) h2le,
                  hg4 (f1Start + i) (by rw [hs3]; omega)]
              have := appendSlice_get_right out2 π f0Len f1Len i hi h1le
              simpa [hs2'] using this
            · intro i hi
              rw [appendSlice_get_left out6 _ _ _ (f2Start + i)
                    (by rw [hs6']; simp only [f2Start, f2Len, f3Start] at hi ⊢; omega) h3le,
                  hg6 (f2Start + i) (by rw [hs5]; omega)]
              have := appendSlice_get_right out4 π (f0Len + f1Len) f2Len i hi h2le
              simpa [hs4'] using this
            · intro i hi
              have := appendSlice_get_right out6 π (f0Len + f1Len + f2Len) f3Len i hi h3le
              simpa [hs6'] using this
          · rw [ite_eq_right hz] at h; cases h
  · rw [ite_eq_right hcond] at h; cases h

theorem expandE_extract_front {π π' : ByteArray} (h : expandE π = some π')
    {off len : ℕ} (hf : inFront off len = true) :
    π'.extract off (off + len) = π.extract (rawToCompactFront off) (rawToCompactFront off + len) := by
  by_cases hlen0 : len = 0
  · subst hlen0
    apply ByteArray.ext; apply Array.ext
    · change (π'.extract off (off + 0)).size =
        (π.extract (rawToCompactFront off) (rawToCompactFront off + 0)).size
      simp
    · intro i hi1 _
      have : (π'.extract off (off + 0)).size = 0 := by simp
      exact absurd hi1 (by change ¬ i < (π'.extract off (off + 0)).size; omega)
  obtain ⟨hsz, -, hsz', h0, h1, h2, h3⟩ := expandE_spec h
  simp only [inFront, Bool.or_eq_true, decide_eq_true_eq] at hf
  have hrc : rawToCompactFront off + len ≤ π.size ∧ off + len ≤ π'.size ∧
      ∀ i < len, π'.get! (off + i) = π.get! (rawToCompactFront off + i) := by
    rcases hf with ((hf0 | hf1) | hf2) | hf3
    · have hlt : off < f0Len := by simp only [f0Len] at hf0 ⊢; omega
      have hr : rawToCompactFront off = off := by rw [rawToCompactFront, ite_eq_left hlt]
      rw [hr]
      refine ⟨by rw [hsz]; simp only [f0Len, compactLenE] at hf0 ⊢; omega,
        by rw [hsz']; simp only [f0Len, rawLenE] at hf0 ⊢; omega,
        fun i hi => h0 (off + i) (by omega)⟩
    · have hnot0 : ¬ off < f0Len := by simp only [f0Len, f1Start] at hf1 ⊢; omega
      have hlt1 : off < f1Start + f1Len := by simp only [f1Start, f1Len] at hf1 ⊢; omega
      have hr : rawToCompactFront off = off - o0Len := by
        rw [rawToCompactFront, ite_eq_right hnot0, ite_eq_left hlt1]
      rw [hr]
      refine ⟨by rw [hsz]; simp only [f1Start, f1Len, o0Len, compactLenE] at hf1 ⊢; omega,
        by rw [hsz']; simp only [f1Start, f1Len, rawLenE] at hf1 ⊢; omega, fun i hi => ?_⟩
      have e1 : off + i = f1Start + (off - f1Start + i) := by omega
      have e2 : off - o0Len + i = f0Len + (off - f1Start + i) := by
        simp only [f0Len, f1Start, o0Len] at hf1 ⊢; omega
      rw [e1, e2]; exact h1 _ (by omega)
    · have hnot0 : ¬ off < f0Len := by simp only [f0Len, f2Start] at hf2 ⊢; omega
      have hnot1 : ¬ off < f1Start + f1Len := by simp only [f1Start, f1Len, f2Start] at hf2 ⊢; omega
      have hlt2 : off < f2Start + f2Len := by simp only [f2Start, f2Len] at hf2 ⊢; omega
      have hr : rawToCompactFront off = off - (o0Len + o1Len) := by
        rw [rawToCompactFront, ite_eq_right hnot0, ite_eq_right hnot1, ite_eq_left hlt2]
      rw [hr]
      refine ⟨by rw [hsz]; simp only [f2Start, f2Len, o0Len, o1Len, compactLenE] at hf2 ⊢; omega,
        by rw [hsz']; simp only [f2Start, f2Len, rawLenE] at hf2 ⊢; omega, fun i hi => ?_⟩
      have e1 : off + i = f2Start + (off - f2Start + i) := by omega
      have e2 : off - (o0Len + o1Len) + i = f0Len + f1Len + (off - f2Start + i) := by
        simp only [f0Len, f1Len, f2Start, o0Len, o1Len] at hf2 ⊢; omega
      rw [e1, e2]; exact h2 _ (by omega)
    · have hnot0 : ¬ off < f0Len := by simp only [f0Len, f3Start] at hf3 ⊢; omega
      have hnot1 : ¬ off < f1Start + f1Len := by simp only [f1Start, f1Len, f3Start] at hf3 ⊢; omega
      have hnot2 : ¬ off < f2Start + f2Len := by simp only [f2Start, f2Len, f3Start] at hf3 ⊢; omega
      have hr : rawToCompactFront off = off - (o0Len + o1Len + o2Len) := by
        rw [rawToCompactFront, ite_eq_right hnot0, ite_eq_right hnot1, ite_eq_right hnot2]
      rw [hr]
      refine ⟨by rw [hsz]; simp only [f3Start, f3Len, o0Len, o1Len, o2Len, compactLenE] at hf3 ⊢; omega,
        by rw [hsz']; simp only [f3Start, f3Len, rawLenE] at hf3 ⊢; omega, fun i hi => ?_⟩
      have e1 : off + i = f3Start + (off - f3Start + i) := by omega
      have e2 : off - (o0Len + o1Len + o2Len) + i = f0Len + f1Len + f2Len + (off - f3Start + i) := by
        simp only [f0Len, f1Len, f2Len, f3Start, o0Len, o1Len, o2Len] at hf3 ⊢; omega
      rw [e1, e2]; exact h3 _ (by omega)
  obtain ⟨hbound1, hbound2, hbytes⟩ := hrc
  have hszA : (π'.extract off (off + len)).size = len := by
    rw [ByteArray.size_extract]; omega
  have hszB : (π.extract (rawToCompactFront off) (rawToCompactFront off + len)).size = len := by
    rw [ByteArray.size_extract]; omega
  apply ByteArray.ext
  apply Array.ext
  · change (π'.extract off (off + len)).size =
      (π.extract (rawToCompactFront off) (rawToCompactFront off + len)).size
    rw [hszA, hszB]
  · intro i hi1 hi2
    have hil : i < len := by
      change i < (π'.extract off (off + len)).size at hi1
      omega
    have he1 : (π'.extract off (off + len)).data[i]'hi1 = π'.get! (off + i) := by
      have hg := ByteArray.getElem_extract (b := π') (start := off) (stop := off + len) (i := i) hi1
      rw [get!_eq_data_getElem π' (off + i) (by omega)]
      exact hg
    have he2 : (π.extract (rawToCompactFront off) (rawToCompactFront off + len)).data[i]'hi2 =
        π.get! (rawToCompactFront off + i) := by
      have hg := ByteArray.getElem_extract (b := π) (start := rawToCompactFront off)
        (stop := rawToCompactFront off + len) (i := i) hi2
      rw [get!_eq_data_getElem π (rawToCompactFront off + i) (by omega)]
      exact hg
    rw [he1, he2, hbytes i hil]

theorem expandE_take_f0 {π π' : ByteArray} (h : expandE π = some π') {n : ℕ} (hn : n ≤ f0Len) :
    π'.data.toList.take n = π.data.toList.take n := by
  obtain ⟨hsz, -, hsz', h0, -, -, -⟩ := expandE_spec h
  have h1 : n ≤ π'.data.toList.length := by
    rw [Array.length_toList]
    have : π'.data.size = rawLenE := hsz'
    rw [this]; simp only [f0Len, rawLenE] at hn ⊢; omega
  have h2 : n ≤ π.data.toList.length := by
    rw [Array.length_toList]
    have : π.data.size = compactLenE := hsz
    rw [this]; simp only [f0Len, compactLenE] at hn ⊢; omega
  apply List.ext_getElem
  · rw [List.length_take, List.length_take, Nat.min_eq_left h1, Nat.min_eq_left h2]
  · intro i hi1 hi2
    have hin : i < n := by rw [List.length_take, Nat.min_eq_left h1] at hi1; exact hi1
    rw [List.getElem_take, List.getElem_take]
    have hi' : i < π'.size := by rw [hsz']; simp only [f0Len, rawLenE] at hn ⊢; omega
    have hi : i < π.size := by rw [hsz]; simp only [f0Len, compactLenE] at hn ⊢; omega
    have g1 : π'.data.toList[i] = π'.get! i := by
      rw [get!_eq_data_getElem π' i hi']; rfl
    have g2 : π.data.toList[i] = π.get! i := by
      rw [get!_eq_data_getElem π i hi]; rfl
    rw [g1, g2, h0 i (by omega)]

#print axioms expandE_spec
#print axioms expandE_extract_front
#print axioms expandE_take_f0

end Lvm6.CompactE
