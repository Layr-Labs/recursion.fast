-- Two-stage CompactE: fixed-width grinding nonces and shared Merkle suffixes.
-- Pure deterministic byte expansion matching the suffix codec byte-for-byte.
import R15Front
import ShortFrontAligned

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

namespace Lvm6.CompactE

open RecursionFast Lvm Lvm.X

abbrev rawLenE : ℕ := 324408
abbrev bodyLenE : ℕ := 314504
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

/-- One nibble per opening. Zero stores the full row and all siblings. Values 1 through
    path copy that many trailing digests from an earlier opening in the same level.
    Value path + 1 reuses an entire opening, including its leaf. -/
@[inline] def suffixCode (b : ByteArray) (off k : ℕ) : ℕ :=
  let pair := (b.get! (off + k / 2)).toNat
  if k % 2 = 0 then pair % 16 else pair / 16

/-- The source is a slice of already reconstructed output. Only read a row index
    for nonempty suffixes. Reject forward references and truncated literals. -/
def restoreRows (inp : ByteArray) (flags base stride path : ℕ) :
    ℕ → ℕ → ℕ → ByteArray → Option (ℕ × ByteArray)
  | 0, _, cursor, out => some (cursor, out)
  | rem + 1, k, cursor, out =>
    let code := suffixCode inp flags k
    let copied := if code = path + 1 then stride else 32 * code
    let literal := stride - copied
    let after := cursor + literal
    if code ≤ path + 1 ∧ copied ≤ stride ∧ after ≤ inp.size then
      if code = 0 then
        restoreRows inp flags base stride path rem (k + 1) after
          (appendSlice out inp cursor stride)
      else if after < inp.size then
        let ref := (inp.get! after).toNat
        let src := base + ref * stride + literal
        if ref < k ∧ src + copied ≤ out.size then
          let tail := out.extract src (src + copied)
          restoreRows inp flags base stride path rem (k + 1) (after + 1)
            (appendSlice (appendSlice out inp cursor literal) tail 0 copied)
        else none
      else none
    else none

theorem restoreRows_spec (inp : ByteArray) (flags base stride path : ℕ) :
    ∀ rem k cursor out cursor' out',
    restoreRows inp flags base stride path rem k cursor out = some (cursor', out') →
    out'.size = out.size + rem * stride ∧ ∀ i < out.size, out'.get! i = out.get! i := by
  intro rem
  induction rem with
  | zero =>
    intro k cursor out cursor' out' h
    simp only [restoreRows, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp
  | succ rem ih =>
    intro k cursor out cursor' out' h
    rw [restoreRows] at h
    dsimp only at h
    generalize suffixCode inp flags k = c at h
    generalize hcopy : (if c = path + 1 then stride else 32 * c) = copied at h
    split at h
    next bounds =>
      have hle := bounds.2.1
      have hl := bounds.2.2
      rw [Nat.succ_mul]
      split at h
      next hz =>
        have hc : copied = 0 := by subst copied; simp [hz]
        have hs : cursor + stride ≤ inp.size := by omega
        obtain ⟨hsz, hget⟩ := ih _ _ _ _ _ h
        have ha := appendSlice_size out inp cursor stride hs
        refine ⟨by omega, fun i hi => ?_⟩
        rw [hget i (by omega), appendSlice_get_left out inp cursor stride i hi hs]
      next =>
        split at h
        next =>
          split at h
          next hr =>
            let src := base + (inp.get! (cursor + (stride - copied))).toNat * stride + (stride - copied)
            let tail := out.extract src (src + copied)
            have ht : 0 + copied ≤ tail.size := by
              have hb : src + copied ≤ out.size := hr.2
              simp only [tail, ByteArray.size_extract]
              omega
            let head := appendSlice out inp cursor (stride - copied)
            have ha : head.size = out.size + (stride - copied) :=
              appendSlice_size out inp cursor _ hl
            have hb := appendSlice_size head tail 0 copied ht
            change restoreRows _ _ _ _ _ _ _ _ (appendSlice head tail 0 copied) = _ at h
            obtain ⟨hsz, hget⟩ := ih _ _ _ _ _ h
            refine ⟨by omega, fun i hi => ?_⟩
            rw [hget i (by omega), appendSlice_get_left head tail 0 copied i (by omega) ht]
            exact appendSlice_get_left out inp cursor _ i hi hl
          next => cases h
        next => cases h
    next => cases h

def unpackLevel (inp : ByteArray) (cursor t leafBytes path : ℕ) (out : ByteArray) :
    Option (ℕ × ByteArray) :=
  let next := cursor + (t + 1) / 2
  if next ≤ inp.size ∧ (t % 2 = 0 ∨ suffixCode inp cursor t = 0) then
    restoreRows inp cursor out.size (leafBytes + 32 * path) path t 0 next out
  else none

theorem unpackLevel_spec (inp : ByteArray) (cursor t leafBytes path : ℕ) (out : ByteArray)
    (cursor' : ℕ) (out' : ByteArray)
    (h : unpackLevel inp cursor t leafBytes path out = some (cursor', out')) :
    out'.size = out.size + t * (leafBytes + 32 * path) ∧ ∀ i < out.size, out'.get! i = out.get! i := by
  unfold unpackLevel at h
  dsimp only at h
  split at h
  · exact restoreRows_spec _ _ _ _ _ _ _ _ _ _ _ h
  · cases h

/-- **CompactE decoder**: expands a `316,504`-byte CompactE proof into the exact `324,408`-byte raw `3L-766` proof. -/
def expandBody (compact : ByteArray) : Option ByteArray :=
  if compact.size == bodyLenE && compact.get! 0 == 0x53 then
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

theorem expandBody_spec {π π' : ByteArray} (h : expandBody π = some π') :
    π.size = bodyLenE ∧
    π.get! 0 = 0x53 ∧
    π'.size = rawLenE ∧
    (∀ i < f0Len, π'.get! i = π.get! i) ∧
    (∀ i < f1Len, π'.get! (f1Start + i) = π.get! (f0Len + i)) ∧
    (∀ i < f2Len, π'.get! (f2Start + i) = π.get! (f0Len + f1Len + i)) ∧
    (∀ i < f3Len, π'.get! (f3Start + i) = π.get! (f0Len + f1Len + f2Len + i)) := by
  unfold expandBody at h
  by_cases hcond : (π.size == bodyLenE && π.get! 0 == 0x53) = true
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

theorem expandBody_extract_front {π π' : ByteArray} (h : expandBody π = some π')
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
  obtain ⟨hsz, -, hsz', h0, h1, h2, h3⟩ := expandBody_spec h
  simp only [inFront, Bool.or_eq_true, decide_eq_true_eq] at hf
  have hrc : rawToCompactFront off + len ≤ π.size ∧ off + len ≤ π'.size ∧
      ∀ i < len, π'.get! (off + i) = π.get! (rawToCompactFront off + i) := by
    rcases hf with ((hf0 | hf1) | hf2) | hf3
    · have hlt : off < f0Len := by simp only [f0Len] at hf0 ⊢; omega
      have hr : rawToCompactFront off = off := by rw [rawToCompactFront, ite_eq_left hlt]
      rw [hr]
      refine ⟨by rw [hsz]; simp only [f0Len, bodyLenE] at hf0 ⊢; omega,
        by rw [hsz']; simp only [f0Len, rawLenE] at hf0 ⊢; omega,
        fun i hi => h0 (off + i) (by omega)⟩
    · have hnot0 : ¬ off < f0Len := by simp only [f0Len, f1Start] at hf1 ⊢; omega
      have hlt1 : off < f1Start + f1Len := by simp only [f1Start, f1Len] at hf1 ⊢; omega
      have hr : rawToCompactFront off = off - o0Len := by
        rw [rawToCompactFront, ite_eq_right hnot0, ite_eq_left hlt1]
      rw [hr]
      refine ⟨by rw [hsz]; simp only [f1Start, f1Len, o0Len, bodyLenE] at hf1 ⊢; omega,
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
      refine ⟨by rw [hsz]; simp only [f2Start, f2Len, o0Len, o1Len, bodyLenE] at hf2 ⊢; omega,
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
      refine ⟨by rw [hsz]; simp only [f3Start, f3Len, o0Len, o1Len, o2Len, bodyLenE] at hf3 ⊢; omega,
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

theorem expandBody_take_f0 {π π' : ByteArray} (h : expandBody π = some π') {n : ℕ} (hn : n ≤ f0Len) :
    π'.data.toList.take n = π.data.toList.take n := by
  obtain ⟨hsz, -, hsz', h0, -, -, -⟩ := expandBody_spec h
  have h1 : n ≤ π'.data.toList.length := by
    rw [Array.length_toList]
    have : π'.data.size = rawLenE := hsz'
    rw [this]; simp only [f0Len, rawLenE] at hn ⊢; omega
  have h2 : n ≤ π.data.toList.length := by
    rw [Array.length_toList]
    have : π.data.size = bodyLenE := hsz
    rw [this]; simp only [f0Len, bodyLenE] at hn ⊢; omega
  apply List.ext_getElem
  · rw [List.length_take, List.length_take, Nat.min_eq_left h1, Nat.min_eq_left h2]
  · intro i hi1 hi2
    have hin : i < n := by rw [List.length_take, Nat.min_eq_left h1] at hi1; exact hi1
    rw [List.getElem_take, List.getElem_take]
    have hi' : i < π'.size := by rw [hsz']; simp only [f0Len, rawLenE] at hn ⊢; omega
    have hi : i < π.size := by rw [hsz]; simp only [f0Len, bodyLenE] at hn ⊢; omega
    have g1 : π'.data.toList[i] = π'.get! i := by
      rw [get!_eq_data_getElem π' i hi']; rfl
    have g2 : π.data.toList[i] = π.get! i := by
      rw [get!_eq_data_getElem π i hi]; rfl
    rw [g1, g2, h0 i (by omega)]

/-! The only shortened words lie inside front bytes [4976,83104).
The header, all commitment caps and the descent's literal reads remain
directly addressable. Check the two literal spans when accepting a wire. -/

abbrev compactLenE : ℕ := 306968
abbrev spared : ℕ := 7536
abbrev directEnd : ℕ := 4976
abbrev directStart : ℕ := 83104

open ShortFrontAligned
attribute [local irreducible] expandFront

def packedBody (p : ByteArray) : ByteArray :=
  expandFront p ++ p.extract physicalFront p.size

def expandE (p : ByteArray) : Option ByteArray :=
  if p.size = compactLenE ∧ p.get! 0 = 0x53 then
    let b := packedBody p
    if b.extract 0 directEnd = p.extract 0 directEnd ∧
       b.extract directStart frontLenE = p.extract (directStart - spared) physicalFront then
      expandBody b
    else none
  else none

theorem expandE_spec {p q : ByteArray} (h : expandE p = some q) :
    p.size = compactLenE ∧ p.get! 0 = 0x53 ∧ q.size = rawLenE ∧
    expandBody (packedBody p) = some q ∧
    (packedBody p).extract 0 directEnd = p.extract 0 directEnd ∧
    (packedBody p).extract directStart frontLenE = p.extract (directStart - spared) physicalFront := by
  unfold expandE at h
  split at h
  · rename_i size
    dsimp only at h
    split at h
    · rename_i spans
      exact ⟨size.1, size.2, (expandBody_spec h).2.2.1, h, spans⟩
    · cases h
  · cases h

theorem prefix_slice (p tail : ByteArray) (hs : p.size = compactLenE)
    {i j : ℕ} (hj : j ≤ frontLenE) (hi : i ≤ j) :
    (expandFront p ++ tail).extract i j = (expandFront p).extract i j := by
  have he := expandFront_size p (by rw [hs]; decide)
  change (expandFront p).size = frontLenE at he
  rw [ByteArray.extract_append, he, Nat.sub_eq_zero_of_le (hi.trans hj),
      Nat.sub_eq_zero_of_le hj, ByteArray.extract_same, ByteArray.append_empty]

theorem front_end {off len : ℕ} (hf : inFront off len = true) (hl : 0 < len) :
    rawToCompactFront off + len ≤ frontLenE := by
  simp only [inFront, Bool.or_eq_true, decide_eq_true_eq] at hf
  unfold rawToCompactFront
  simp only [frontLenE, f0Len, f1Start, f1Len, f2Start, f2Len, f3Start, f3Len,
    o0Len, o1Len, o2Len] at hf ⊢
  split_ifs <;> omega

theorem expandE_extract_view {p q : ByteArray} (h : expandE p = some q)
    {off len : ℕ} (hf : inFront off len = true) (tail : ByteArray) :
    q.extract off (off + len) =
      (expandFront p ++ tail).extract (rawToCompactFront off) (rawToCompactFront off + len) := by
  by_cases zero : len = 0
  · subst len; simp
  obtain ⟨hs, _, _, hb, _⟩ := expandE_spec h
  have hle := front_end hf (by omega)
  rw [expandBody_extract_front hb hf, packedBody, prefix_slice p _ hs hle (by omega),
    prefix_slice p tail hs hle (by omega)]

def tailOffset (off : ℕ) := rawToCompactFront off - spared

theorem expandE_extract_tail {p q : ByteArray} (h : expandE p = some q)
    {off : ℕ} (hf : inFront off 16 = true) (ho : directStart ≤ rawToCompactFront off) :
    q.extract off (off + 16) = p.extract (tailOffset off) (tailOffset off + 16) := by
  obtain ⟨_, _, _, hb, _, he⟩ := expandE_spec h
  rw [expandBody_extract_front hb hf]
  let k := rawToCompactFront off - directStart
  have x := congrArg (fun b : ByteArray => b.extract k (k + 16)) he
  rw [ByteArray.extract_extract, ByteArray.extract_extract] at x
  have bound := front_end hf (by decide)
  have h0 : directStart + k = rawToCompactFront off := by unfold k; omega
  have h1 : min (directStart + (k + 16)) frontLenE = rawToCompactFront off + 16 := by omega
  have h2 : directStart - spared + k = tailOffset off := by
    clear * - h0 ho
    rw [show directStart - spared = 75568 by rfl]
    change (83104 : ℕ) + k = _ at h0
    change (83104 : ℕ) ≤ _ at ho
    unfold tailOffset spared
    omega
  have h3 : min (directStart - spared + (k + 16)) physicalFront = tailOffset off + 16 := by
    clear * - h0 ho h2 bound
    rw [show directStart - spared = 75568 by rfl] at h2 ⊢
    change (83104 : ℕ) + k = _ at h0
    change _ ≤ (94552 : ℕ) at bound
    unfold physicalFront
    omega
  rw [h0, h1, h2, h3] at x
  exact x

theorem expandE_take_f0 {p q : ByteArray} (h : expandE p = some q) {n : ℕ}
    (hn : n ≤ directEnd) : q.data.toList.take n = p.data.toList.take n := by
  obtain ⟨_, _, _, hb, he, _⟩ := expandE_spec h
  rw [expandBody_take_f0 hb (hn.trans (by decide))]
  have hx := congrArg (fun b : ByteArray => b.data.toList.take n) he
  simpa [ByteArray.data_extract, List.take_take, Nat.min_eq_left hn] using hx

end Lvm6.CompactE
