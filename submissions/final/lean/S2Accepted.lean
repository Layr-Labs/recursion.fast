import S2Outside
import PrivateOpened
import S2Plans
import S2Unified
import S2Terminal

/-! ## S2Accepted: 2-layer `S2-ZeroJ-H25/23-C31` verifier acceptance decomposition (`accepted_opening2L`),
`layout2L_replay` (`replayPrefix2L = logicalPrefix2L`), `unpackHeader` physical/logical slice lemmas,
`eval354_spec` + `restore32_eq`, `source_tail2L` (`PolyLog2L.Source 1`), and BitLabels `ascend` ->
`Linked2L` / `Evidence2L` / `trial_sampled2L`. -/

namespace Packed674.S2.Accepted2L
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.Replay Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Lvm6.Subfield32.Fast Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial
open Packed674 Packed674.Wire Packed674.BEEP Packed674.Machine Packed674.Machine.Chain
open Packed674.Columns14.Internal Packed674.S2 Packed674.S2.Layer2L
open Packed674.S2.Recover10 Packed674.S2.TrialReader2L Packed674.S2.TrialDraw2L
open Packed674.S2.Projection2L Packed674.S2.Verifier2L Packed674.S2.Prefix2L
open Packed674.S2.Replay2L Packed674.S2.JointInput2L Packed674.S2.PolyLog2L
open Packed674.S2.RowFold2L Packed674.S2.DensePruning2L Packed674.S2.Terminal2L
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

/-! ### 1. Prefix equality (`fastReplayPrefix2L = replayPrefix2L`) & `unpackHeader` slices -/

private theorem append_slots2L (pi : Proof) (xs : List Slot) (acc : ByteArray) :
    xs.foldl (fun a slot => a ++ plan2L.read pi slot) acc =
      acc ++ concatBytes (xs.map (plan2L.read pi)) := by
  induction xs generalizing acc with
  | nil => simp [concatBytes]
  | cons h t ih =>
    rw [List.foldl_cons, ih, ByteArray.append_assoc]
    rfl

theorem fastTape2L_eq_tape2L (pi : Proof) : fastTape2L pi = tape2L pi := by
  rw [fastTape2L, appendSlot2L_eq, append_slots2L, ByteArray.empty_append, tape2L]

theorem fastReplayPrefix2L_eq (c : Digest) (pi : Proof) :
    fastReplayPrefix2L c pi = replayPrefix2L c pi := by
  simp only [fastReplayPrefix2L, replayPrefix2L, fastTape2L_eq_tape2L]

theorem layout2L_replay {vk c : Digest} {pi front : Proof}
    (ok : layout2L vk c pi = true) (he : expand (unpackHeader vk c pi) = some front) :
    minPhysicalSize ≤ pi.size ∧ pi.size ≤ 8 * outCap ∧
    (unpackHeader vk c pi)[packedSize - 1]! = 0 ∧
    replayPrefix2L c pi = logicalPrefix2L (unpackHeader vk c pi) front := by
  obtain ⟨hlo, hhi, hflag, hpre⟩ := layout2L_spec ok he
  exact ⟨hlo, hhi, hflag, (fastReplayPrefix2L_eq c pi).symm.trans hpre⟩

theorem digest_size2L (d : Digest) : (digestBytes d).size = 32 := d.size_toArray

theorem pieces2L (vk stmt : Digest) (pi : Proof) (h : 8 ≤ pi.size) :
    let q := unpackHeader vk stmt pi
    q.size = pi.size + 96 ∧ q.extract 0 8 = pi.extract 0 8 ∧
    q.extract 8 104 = digestBytes stmt ++ digestBytes zeroDigest ++ digestBytes vk ∧
    q.extract 104 q.size = pi.extract 8 pi.size := by
  let a := pi.extract 0 8
  let b := digestBytes stmt ++ digestBytes zeroDigest ++ digestBytes vk
  let c := pi.extract 8 pi.size
  have ha : a.size = 8 := by simp [a, ByteArray.size_extract, Nat.min_eq_left h]
  have hb : b.size = 96 := by simp [b, ByteArray.size_append, digest_size2L]
  have hc : c.size = pi.size - 8 := by simp [c, ByteArray.size_extract]
  have hq : unpackHeader vk stmt pi = a ++ b ++ c := by
    simp only [unpackHeader, a, b, c, ByteArray.append_assoc]
  have hsz : (a ++ b ++ c).size = pi.size + 96 := by
    simp only [ByteArray.size_append, ha, hb, hc]; omega
  rw [hq]
  refine ⟨hsz, ?_, ?_, ?_⟩
  · rw [ByteArray.extract_append_left_exact _ _ _ _ (by simp [ByteArray.size_append, ha, hb]),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega), ← ha, ByteArray.extract_zero_size]
    simp [a, ha]
  · rw [ByteArray.extract_append_left_exact _ _ _ _ (by simp [ByteArray.size_append, ha, hb]),
      ByteArray.extract_append_right_exact _ _ _ _ (by omega), ha]
    simp only [Nat.sub_self, show 104 - 8 = b.size by omega, ByteArray.extract_zero_size]
    rfl
  · rw [hsz, ByteArray.extract_append_right_exact _ _ _ _ (by simp [ByteArray.size_append, ha, hb]),
      ByteArray.size_append, ha, hb]
    simp only [Nat.sub_self, show pi.size + 96 - (8 + 96) = c.size by omega,
      ByteArray.extract_zero_size]
    rfl

theorem unpack_slice2L {vk stmt : Digest} {pi : Proof} {off n : Nat}
    (h8 : 8 ≤ off) (hsz : off + n ≤ pi.size) :
    (unpackHeader vk stmt pi).extract (off + 96) (off + 96 + n) = pi.extract off (off + n) := by
  have hp := pieces2L vk stmt pi (by omega)
  have eq := congrArg (fun a : Proof => a.extract (off - 8) (off - 8 + n)) hp.2.2.2
  rw [ByteArray.extract_extract, ByteArray.extract_extract] at eq
  have h1 : 104 + (off - 8) = off + 96 := by omega
  have h2 : min (104 + (off - 8 + n)) (unpackHeader vk stmt pi).size = off + 96 + n := by
    rw [hp.1]; omega
  have h3 : 8 + (off - 8) = off := by omega
  have h4 : min (8 + (off - 8 + n)) pi.size = off + n := by omega
  rw [h1, h2, h3, h4] at eq
  exact eq

theorem physical_tag2L {vk stmt : Digest} {pi : Proof} (h : minPhysicalSize ≤ pi.size) :
    PolyLog2L.tokenAt + 32 ≤ pi.size ∧
    (unpackHeader vk stmt pi).extract tagOffset (tagOffset + 32) =
      pi.extract PolyLog2L.tokenAt (PolyLog2L.tokenAt + 32) := by
  have hlo : 8 ≤ PolyLog2L.tokenAt := by decide
  have hfit : PolyLog2L.tokenAt + 32 ≤ pi.size := by
    unfold minPhysicalSize pathStart2L at h; unfold PolyLog2L.tokenAt; omega
  have hoff : tagOffset = PolyLog2L.tokenAt + 96 := by decide
  refine ⟨hfit, ?_⟩
  rw [hoff]
  exact unpack_slice2L hlo hfit

/-! ### 2. `expand` header properties (`expand_size2L`, `seed_version2L`, `header_key2L`, `restore_header2L`) -/

def frontHeader2L (pi : Proof) : Proof :=
  pushU64LE (pushU64LE (ByteArray.mk Cert.magicB.toArray) 1) 131072 ++ pi.extract 8 104

theorem expand_size2L {pi front : ByteArray} (h : Columns14.Internal.expand pi = some front) :
    front.size = logicalSize := by
  simp only [Columns14.Internal.expand, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, v, _, _, guarded, he⟩ := h
  change some v.1 = some front at he
  cases he
  unfold guard at guarded
  split at guarded
  · split at guarded
    next _ ok => exact ok.2.2
    next => cases guarded
  · split at guarded <;> split at guarded
    next _ ok => exact ok.2.2
    next => cases guarded
    next _ ok => exact ok.2.2
    next => cases guarded

theorem expand_prefix2L {pi front : Proof} (h : Columns14.Internal.expand pi = some front) :
    ∃ b, front = frontHeader2L pi ++ b := by
  simp only [Columns14.Internal.expand, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, v, loop, _, _, he⟩ := h
  change some v.1 = some front at he
  cases he
  rw [← show (slotsFor pi).toArray.toList = slotsFor pi from List.toList_toArray, Array.forIn_toList] at loop
  refine Front.loop_prefix (xs := (slotsFor pi).toArray) (last := v) (init := (frontHeader2L pi, 104, 0)) loop ?_
  rintro ⟨n, w⟩ ⟨out, off, bit⟩ z hz
  dsimp only at hz
  split at hz <;> split at hz <;> cases hz
  · refine ⟨_, ?_, rfl, ?_⟩; swap; dsimp only; rw [pushU64LE_eq, ByteArray.append_assoc]
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, pushU64LE_eq _ _⟩
  · exact ⟨_, .empty, rfl, by simp⟩

theorem seed_version2L {pi front : Proof} (h : Columns14.Internal.expand pi = some front) :
    ((front.extract 0 120).extract 0 56).data.getD 7 0 = 3 := by
  obtain ⟨b, hb⟩ := expand_prefix2L h
  let a := pushU64LE (pushU64LE (ByteArray.mk Cert.magicB.toArray) 1) 131072
  have n : a.size = 24 := by decide
  rw [hb, frontHeader2L, ByteArray.extract_extract]
  change ((a ++ pi.extract 8 104 ++ b).extract 0 56).data.getD 7 0 = 3
  rw [ByteArray.data_extract, Array.getD_eq_getD_getElem?, Array.getElem?_extract,
    ite_eq_left (by simp only [ByteArray.data_append, Array.size_append]; change _ < min 56 (a.size + _ + _) - 0; omega),
    ByteArray.data_append, ByteArray.data_append,
    Array.getElem?_append_left (by rw [Array.size_append]; change 0 + 7 < a.size + _; omega),
    Array.getElem?_append_left (by change 0 + 7 < a.size; omega)]
  decide

def matchesHeader2L (vk c : Digest) (front : Proof) : Bool :=
  let hdr := front.extract 0 120
  Lvm.digestAt hdr 24 == c && Lvm.digestAt hdr 56 == Lvm.zeroDigest && Lvm.digestAt hdr 88 == vk

private theorem read_bytes2L (a : ByteArray) (k : Nat) (room : k + 32 ≤ a.size) :
    a.extract k (k + 32) = digestBytes (Lvm.digestAt a k) := by
  apply ByteArray.ext
  apply Array.ext
  · change (a.extract k (k + 32)).size = (digestBytes _).size
    rw [digest_size2L, ByteArray.size_extract]; omega
  · intro i hi hj
    change i < (Lvm.digestAt a k).toArray.size at hj
    rw [Vector.size_toArray] at hj
    simp only [ByteArray.data_extract, Array.getElem_extract, digestBytes, Vector.getElem_toArray,
      Lvm.digestAt, Vector.getElem_ofFn, get!_bl, List.getD_eq_getElem?_getD, bl, Array.getElem?_toList,
      Array.getElem?_eq_getElem (show k + i < a.data.size from (show k + i < a.size by omega)),
      Option.getD_some]

def restoredHeader2L (vk : Digest) (pref : ByteArray) : ByteArray :=
  pref ++ digestBytes zeroDigest ++ digestBytes vk

theorem restore_header2L {vk c : Digest} {front : Proof} (sz : front.size = logicalSize)
    (h : matchesHeader2L vk c front = true) :
    front.extract 0 120 = restoredHeader2L vk ((front.extract 0 120).extract 0 56) := by
  let a := front.extract 0 120
  have n : a.size = 120 := by simp [a, ByteArray.size_extract, sz, logicalSize]
  simp only [matchesHeader2L, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨_, hz⟩, hk⟩ := h
  change a = a.extract 0 56 ++ digestBytes zeroDigest ++ digestBytes vk
  rw [← hz, ← hk, ← read_bytes2L a 56 (by omega), ← read_bytes2L a 88 (by omega),
    ByteArray.extract_append_extract]
  change a = a.extract 0 88 ++ a.extract 88 120
  rw [ByteArray.extract_append_extract]
  change a = a.extract 0 120
  rw [← n, ByteArray.extract_zero_size]

theorem header_key2L {vk c : Digest} {front : Proof} (sz : front.size = logicalSize)
    (h : matchesHeader2L vk c front = true) : (headerView front).vk = vk := by
  let a := front.extract 0 120
  have n : (bl a).length = 120 := by change a.size = 120; simp [a, ByteArray.size_extract, sz, logicalSize]
  simp only [matchesHeader2L, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2, headerView, hdrBytesB_eq]
  change rdD ((bl (a ++ ByteArray.mk (Array.replicate 720 0))).take 840) 88 = Lvm.digestAt a 88
  rw [rdD_eq]
  apply Vector.ext
  intro i hi
  simp only [Lvm.digestAt, Vector.getElem_ofFn, get!_bl, bl_mk, bl_append, List.getD_eq_getElem?_getD,
    List.getElem?_take, ite_eq_left (show 88 + i < 840 by omega),
    List.getElem?_append_left (show 88 + i < (bl a).length by omega)]

/-! ### 3. `eval354_spec`, `restore32_eq`, and row reader specs -/

private def kStep354 (st : Array FK × FK) (r : FK) : Array FK × FK :=
  (BEEP.stretch st.1 (st.2 * r⁻¹) (min st.1.size (354 - st.1.size)), st.2 * st.2 + r * st.2)

private def kBasis354 (rs : List FK) (x : FK) : Array FK :=
  (rs.foldl kStep354 (#[1], x)).1

private def kRun354 (rs : Array FK) (x : FK) (poly : Array FE2) : FE2 := Id.run do
  let mut basis : Array FK := #[1]
  let mut w := x
  for (r, ir) in rs.map (fun r => (r, r⁻¹)) do
    let f := w * ir
    for j in [:min basis.size (354 - basis.size)] do
      basis := basis.push (basis[j]! * f)
    w := w * w + r * w
  let mut y : FE2 := 0
  for a in poly, v in basis do
    y := y + a.mulK v
  return y

private def zipFK354 (x : FE2) (st : FE2 × Subarray FK) : Id (ForInStep (FE2 × Subarray FK)) :=
  match Std.Stream.next? st.2 with
  | none => pure (.done st)
  | some (c, s') => pure (.yield (st.1 + x.mulK c, s'))

private theorem zipFK354_eq : zipFK354 = BEEP.zipStep FE2.mulK := by
  funext x st
  unfold zipFK354 BEEP.zipStep
  cases h : Std.Stream.next? st.2 with
  | none => rfl
  | some a => cases a; rfl

private theorem kRun354_eq (rs : Array FK) (x : FK) (poly : Array FE2) :
    kRun354 rs x poly = (Id.run (forIn poly.toList
      ((0 : FE2), BEEP.stream (kBasis354 rs.toList x) 0 (Nat.zero_le _))
      (BEEP.zipStep FE2.mulK))).1 := by
  have initialFact (v : Array FK) :
      (Std.toStream v : Subarray FK) = BEEP.stream v 0 (Nat.zero_le _) := by
    change v.toSubarray 0 v.size = _
    simp [Array.toSubarray, BEEP.stream]
  rw [← zipFK354_eq]
  simp only [kRun354, initialFact, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, pure_bind, ← Array.forIn_toList, ← List.range_eq_range',
    Array.toList_map, List.foldl_map, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  rfl

private theorem k_spec354 (x : FK) (rs : List FK) (hb : rs.length ≤ 9)
    (h : ∀ i, i < rs.length → rs[i]!.toBF64 = vanishingAt i (basisVec i)) :
    let st := rs.foldl kStep354 (#[1], x)
    st.1.size = min 354 (2 ^ rs.length) ∧ st.2.toBF64 = vanishingAt rs.length x.toBF64 ∧
      ∀ i, i < st.1.size → Quad.C st.1[i]!.toBF64 = BEEP.atom (Quad.C x.toBF64) i := by
  induction rs using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, by simp [vanishingAt], ?_⟩
    intro i hi
    have : i = 0 := by simpa using hi
    subst i
    simp [BEEP.atom_zero, BEEP.quad_cast]
  | append_singleton rs r ih =>
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hb
    have prev (i : Nat) (hi : i < rs.length) : rs[i]!.toBF64 = vanishingAt i (basisVec i) := by
      have hh := h i (by simp; omega)
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left hi] at hh
      rw [getElem!_pos rs i hi]
      exact hh
    have hr : r.toBF64 = vanishingAt rs.length (basisVec rs.length) := by
      have hh := h rs.length (by simp)
      rw [getElem!_pos _ _ (by simp), List.getElem_append_right le_rfl] at hh
      simpa using hh
    let st := rs.foldl kStep354 (#[1], x)
    obtain ⟨len, ev, read⟩ := ih (by omega) prev
    have small : 2 ^ rs.length ≤ 256 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show rs.length ≤ 8 by omega)
    change st.1.size = _ at len
    rw [min_eq_right (by omega)] at len
    change st.2.toBF64 = _ at ev
    let n := min st.1.size (354 - st.1.size)
    let f := st.2 * r⁻¹
    obtain ⟨size, lo, hi⟩ := BEEP.stretch_read st.1 f n (min_le_left _ _)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add]
    change (BEEP.stretch st.1 f n).size = _ ∧ (st.2 * st.2 + r * st.2).toBF64 = _ ∧ _
    refine ⟨by rw [size, pow_succ]; unfold n; omega, ?_, ?_⟩
    · simp only [FK.toBF64_add, FK.toBF64_mul, hr, ev, vanishingAt_succ, pow_two]
    · intro i hit
      change i < (BEEP.stretch st.1 f n).size at hit
      change Quad.C (BEEP.stretch st.1 f n)[i]!.toBF64 = _
      rw [size] at hit
      by_cases lt : i < st.1.size
      · rw [lo i lt]
        exact read i lt
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show st.1.size ≤ i by omega)
      have jn : j < n := by omega
      have js : j < st.1.size := jn.trans_le (min_le_left _ _)
      have fj : Quad.C f.toBF64 = BEEP.factorVal (Quad.C x.toBF64) rs.length := by
        simp only [f, FK.toBF64_mul, FK.toBF64_inv, ev, hr, BEEP.factorVal, normVanishing,
          Polynomial.map_mul, map_C, eval_mul, eval_C, BEEP.quad_cast, map_mul, map_inv₀]
        rw [mul_comm]
        simp only [eval_map_apply, eval_vanishing]
      have rj : Quad.C st.1[j]!.toBF64 = BEEP.atom (Quad.C x.toBF64) j := read j js
      rw [hi j jn, FK.toBF64_mul, show ∀ a b : K, Quad.C (a * b) = Quad.C a * Quad.C b by
        intro a b; simp only [BEEP.quad_cast, map_mul], rj, fj, len,
        BEEP.atom_add _ (by omega) (by omega)]

theorem prefix_spec354 (x : FK) :
    let b := kBasis354 (roots16.extract 0 9).toList x
    b.size = 354 ∧ ∀ i < 354, Quad.C b[i]!.toBF64 = BEEP.atom (Quad.C x.toBF64) i := by
  obtain ⟨len, read, _⟩ := BEEP.root_spec 16
  have size : roots16.size = 16 := by rw [BEEP.roots_eq]; exact len
  let rs := (roots16.extract 0 9).toList
  have sl : rs.length = 9 := by simp [rs, size]
  have h (j : Nat) (hj : j < rs.length) : rs[j]!.toBF64 = vanishingAt j (basisVec j) := by
    have hj' : j < roots16.size := by omega
    rw [getElem!_pos rs j hj]
    unfold rs
    rw [Array.getElem_toList, Array.getElem_extract]
    simp only [Nat.zero_add]
    rw [← getElem!_pos roots16 j hj', BEEP.roots_eq]
    exact read j (by omega)
  obtain ⟨length, _, values⟩ := k_spec354 x _ sl.le h
  rw [sl] at length
  have hl : (kBasis354 rs x).size = 354 := length
  exact ⟨hl, fun i hi => values i (by rw [show (rs.foldl kStep354 (#[1], x)).1.size = 354 from hl]; exact hi)⟩

theorem eval354_spec (x : FK) (poly : Array FE2) (hp : poly.size = terminalSize) :
    (eval354 x poly).toE2 = (Basis.message terminalSize (highE poly)).eval (Quad.C x.toBF64) := by
  obtain ⟨len, read⟩ := prefix_spec354 x
  change (kRun354 (roots16.extract 0 9) x poly).toE2 = _
  rw [kRun354_eq, BEEP.zip_sum FE2.mulK (fun r => Quad.C r.toBF64) FE2.toE2_mulK _ _ 0
    (by rw [Array.length_toList, hp, terminalSize, len]),
    FE2.toE2_zero, zero_add, Array.length_toList, hp, BEEP.message_at]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Array.getElem!_toList, Nat.zero_add, read i (Finset.mem_range.mp hi)]
  rfl

attribute [local irreducible] eval354 trialFolds2L trialRows2L trialSeed2L TrialDraw2L.trialDraw
  trialOpenRows Recover10.checked

private theorem restore32_row (wire : ByteArray) (hw : wire.size = 496) (missing : FE2) :
    (Array.ofFn fun i : Fin 32 => readE (wire ++ bytesE missing) (16 * i.val)) =
      ((Array.ofFn fun i : Fin 31 => readE wire (16 * i.val)).push 0).set! 31 missing := by
  let f : Fin 31 → FE2 := fun i => readE wire (16 * i.val)
  generalize ha_eq : (Array.ofFn f).push 0 = a
  have hasz : a.size = 32 := by rw [← ha_eq, Array.size_push, Array.size_ofFn]
  have hget : ∀ (i : Nat) (hi : i < 31), a[i]'(by omega) = readE wire (16 * i) := by
    intro i hi
    have h1 : ((Array.ofFn f).push 0)[i]'(by rw [Array.size_push, Array.size_ofFn]; omega) =
        (Array.ofFn f)[i]'(by rw [Array.size_ofFn]; exact hi) := by
      rw [Array.getElem_push_lt (by rw [Array.size_ofFn]; exact hi)]
    have h2 : a[i]'(by omega) = ((Array.ofFn f).push 0)[i]'(by rw [Array.size_push, Array.size_ofFn]; omega) := by
      subst ha_eq; rfl
    rw [h2, h1, Array.getElem_ofFn]
  apply Array.ext
  · rw [Array.size_ofFn, Array.set!, Array.size_setIfInBounds, hasz]
  · intro i hi1 hi2
    have hi32 : i < 32 := by simpa only [Array.size_ofFn] using hi1
    rw [Array.getElem_ofFn]
    by_cases h31 : i = 31
    · subst h31
      rw [show 16 * 31 = wire.size by omega, BEEP.read_suffix]
      exact (Array.getElem_setIfInBounds_self (xs := a) (i := 31) (a := missing) (by rw [Array.size_setIfInBounds, hasz]; decide)).symm
    · have hlt : i < 31 := by omega
      have hread : readE (wire ++ bytesE missing) (16 * i) = readE wire (16 * i) := by
        simp only [readE, BEEP.little_append wire _ (16 * i) (by omega),
          BEEP.little_append wire _ (16 * i + 8) (by omega)]
      rw [hread, ← hget i hlt]
      exact (Array.getElem_setIfInBounds_ne (xs := a) (a := missing) (j := i) (by rw [hasz]; exact hi32) (Ne.symm h31)).symm

theorem restore32_eq {x : FK} {cs : Array (FE2 × FE2)} {poly : Array FE2} {wire row : ByteArray}
    (h : restore32 x cs poly wire = some row) :
    (foldRow x cs (Array.ofFn fun i : Fin 32 => readE row (16 * i.val))).toE2 =
      (eval354 x poly).toE2 := by
  by_cases ok : wire.size = 496 ∧ cs.size = 5 ∧ poly.size = terminalSize
  case neg => simp [restore32, guard, ok] at h
  generalize ha_eq : (Array.ofFn fun i : Fin 31 => readE wire (16 * i.val)).push 0 = a
  generalize hm_eq : eval354 x poly + foldRow x cs a = missing
  have he : wire ++ bytesE missing = row := by
    rw [← hm_eq, ← ha_eq]
    unfold restore32 at h
    simp only [guard, ok, and_self, ↓reduceIte, bind, pure, Option.bind, Option.some.injEq] at h
    exact h
  have hasz : a.size = 32 := by rw [← ha_eq, Array.size_push, Array.size_ofFn]
  have halast : a[31]! = 0 := by
    rw [getElem!_pos a 31 (by omega)]
    let w31 : Array FE2 := Array.ofFn fun i : Fin 31 => readE wire (16 * i.val)
    have hw31 : w31.size = 31 := Array.size_ofFn
    have h1 : a[31]'(by omega) = (w31.push 0)[w31.size]'(by rw [Array.size_push]; omega) := by
      subst ha_eq; simp only [w31, hw31]
    rw [h1, Array.getElem_push_eq]
  rw [← he, restore32_row wire ok.1 missing, ha_eq,
    foldRow_unit_last_xor x cs a missing ok.2.1 hasz halast, ← hm_eq]
  simp only [FE2.toE2_add]
  rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]

/-! ### 4. `verify2L` trace decomposition (`EarlyTrace2L`, `LastTrace2L`, `OpeningTrace2L`, `accepted_opening2L`) -/

private theorem guard_ok2L {L : Log} {p : Prop} [Decidable p] {c t : Cursor} {v : Unit}
    (h : Success L (guard p) c v t) : p ∧ t = c := by
  by_cases hp : p
  · have h' : Success L (pure () : Read Unit) c v t := by
      simpa only [guard, hp, ↓reduceIte] using h
    exact ⟨hp, (pure_ok h').2⟩
  · have h' : Success L (failure : Read Unit) c v t := by
      simpa only [guard, hp, ↓reduceIte] using h
    change some (none, c) = some (some v, t) at h'
    cases h'

private theorem cursor_ok2L {L : Log} {c t v : Cursor}
    (h : Success L get c v t) : v = c ∧ t = c := by
  change some (some c, c) = some (some v, t) at h
  cases h
  exact ⟨rfl, rfl⟩

def EarlyTrace2L (L : Log) (s : PartialOpening2L) (c : Cursor)
    (a : PartialOpening2L) (t : Cursor) : Prop :=
  ∃ cs ss y u high v next w d wd out z r,
    Success L (trialFolds2L .first s.next.2 s.target) c (cs, ss, y) u ∧
    Success L (takeBytes 80) u high v ∧
    highBlock5 high 0 = true ∧
    Success L (trialSeed2L .last) v next w ∧
    Success L advance w d wd ∧
    Success L (trialRows2L .first s.next.1 cs #[]) wd out z ∧
    Success L (group (10 + Layer2L.first.draws)) z r t ∧
    advanceClaim2L s cs ss y high next out.2 r = a

theorem early_trace2L {L : Log} {s a : PartialOpening2L} {c t : Cursor}
    (h : Success L (trialEarly2L s) c a t) : EarlyTrace2L L s c a t := by
  unfold trialEarly2L at h
  obtain ⟨⟨cs, ss, y⟩, u, fold, h⟩ := success_bind h
  obtain ⟨high, v, read, h⟩ := success_bind h
  obtain ⟨_, vg, test, h⟩ := success_bind h
  obtain ⟨nz, hvg⟩ := guard_ok2L test
  subst vg
  obtain ⟨next, w, seed, h⟩ := success_bind h
  obtain ⟨d, wd, adv, h⟩ := success_bind h
  obtain ⟨out, z, rows, h⟩ := success_bind h
  obtain ⟨r, tr, grp, h⟩ := success_bind h
  obtain ⟨eq, ht⟩ := pure_ok h
  subst t
  exact ⟨cs, ss, y, u, high, v, next, w, d, wd, out, z, r, fold, read, nz, seed, adv, rows, grp, eq.symm⟩

def LastTrace2L (L : Log) (lambda : FE2) (s : PartialOpening2L) (c : Cursor)
    (eq : Equation) (t : Cursor) : Prop :=
  ∃ cs ss y u tag u1 raw0 u2 raw1 v rPoly dTag out w,
    Success L (trialFolds2L .last s.next.2 s.target) c (cs, ss, y) u ∧
    u.k = tagOffset ∧ u.pending.isEmpty = true ∧ ss.size = omittedCount ∧
    Success L (takeBytes 32 false) u tag u1 ∧
    Success L (takeBytes 1024 false) u1 raw0 u2 ∧
    Success L (takeBytes 4480 false) u2 raw1 v ∧
    let p := Array.ofFn fun i : Fin terminalSize =>
      if i.val < omittedOffset then readE raw0 (16 * i.val)
      else if i.val < omittedOffset + omittedCount then 0
      else readE raw1 (16 * (i.val - omittedOffset - omittedCount))
    let block := (List.range omittedCount).foldl
      (fun b i => b ++ bytesE rPoly[omittedOffset + i]!) ByteArray.empty
    let high := raw0 ++ block ++ raw1
    Recover10.checked ss p = some rPoly ∧
    highBlock5 high (numBands * 16) = true ∧
    (Recover10.taggedQuery354 (digestBytes u.st ++ high) tag).runLog L = some (some dTag) ∧
    Success L (trialRows2L .last s.next.1 cs rPoly) { v with st := dTag, pending := .empty } out w ∧
    w.k = pathStart2L ∧ w.path = w.pi.size ∧
    equation2L s lambda cs y rPoly = eq ∧ t = w

theorem last_trace2L {L : Log} {lambda : FE2} {s : PartialOpening2L} {c t : Cursor} {eq : Equation}
    (h : Success L (trialLast2L lambda s) c eq t) : LastTrace2L L lambda s c eq t := by
  unfold trialLast2L at h
  obtain ⟨⟨cs, ss, y⟩, u, fold, h⟩ := success_bind h
  obtain ⟨cur0, u0, got0, h⟩ := success_bind h
  obtain ⟨hcur0, hu0⟩ := cursor_ok2L got0
  subst cur0 u0
  obtain ⟨_, u0g, chk0, h⟩ := success_bind h
  obtain ⟨⟨huk, hup, hss⟩, hu0g⟩ := guard_ok2L chk0
  subst u0g
  obtain ⟨tag, u1, htag, h⟩ := success_bind h
  obtain ⟨raw0, u2, hraw0, h⟩ := success_bind h
  obtain ⟨raw1, v, hraw1, h⟩ := success_bind h
  set p : Array FE2 := Array.ofFn fun i : Fin terminalSize =>
    if i.val < omittedOffset then readE raw0 (16 * i.val)
    else if i.val < omittedOffset + omittedCount then 0
    else readE raw1 (16 * (i.val - omittedOffset - omittedCount))
  cases hchk : Recover10.checked ss p with
  | none =>
    simp only [hchk] at h
    change some (none, v) = some (some eq, t) at h
    cases h
  | some rPoly =>
    simp only [hchk] at h
    obtain ⟨_, vg, test, h⟩ := success_bind h
    obtain ⟨nz, hvg⟩ := guard_ok2L test
    subst vg
    obtain ⟨dOpt, v2, ask, h⟩ := success_bind h
    obtain ⟨logged, hv2⟩ := success_oracle ask
    subst v2
    cases dOpt with
    | none =>
      change some (none, v) = some (some eq, t) at h
      cases h
    | some dTag =>
      obtain ⟨_, v3, upd, h⟩ := success_bind h
      change some (some (), { v with st := dTag, pending := .empty }) = some (_, v3) at upd
      cases upd
      obtain ⟨out, w, auth, h⟩ := success_bind h
      obtain ⟨cur, wg, got, h⟩ := success_bind h
      obtain ⟨hc, hwg⟩ := cursor_ok2L got
      subst cur wg
      obtain ⟨_, we, endCheck, h⟩ := success_bind h
      obtain ⟨⟨hk, hp⟩, hwe⟩ := guard_ok2L endCheck
      subst we
      obtain ⟨result, ht⟩ := pure_ok h
      exact ⟨cs, ss, y, u, tag, u1, raw0, u2, raw1, v, rPoly, dTag, out, w,
        fold, huk, hup, hss, htag, hraw0, hraw1, hchk, nz, logged, auth, hk, hp, result.symm, ht⟩

def OpeningTrace2L (L : Log) (target : FE2) (initial : Digest × Array Sample)
    (c : Cursor) (eq : Equation) (t : Cursor) : Prop :=
  ∃ answers u lambda v a w,
    Success L (takeBytes 48) c answers u ∧
    Success L (group 4) u lambda v ∧
    EarlyTrace2L L (start2L initial target answers lambda) v a w ∧
    LastTrace2L L lambda a w eq t

theorem opening_trace2L {L : Log} {target : FE2} {initial : Digest × Array Sample}
    {c t : Cursor} {eq : Equation}
    (h : Success L (trialOpening2L target initial) c eq t) :
    OpeningTrace2L L target initial c eq t := by
  unfold trialOpening2L at h
  obtain ⟨answers, u, read, h⟩ := success_bind h
  obtain ⟨lambda, v, grp, h⟩ := success_bind h
  obtain ⟨a, w, first, last⟩ := success_bind h
  exact ⟨answers, u, lambda, v, a, w, read, grp, early_trace2L first, last_trace2L last⟩

attribute [local irreducible] Compact.eval Unified.Terminal.liveOk checkedData
  Columns14.Internal.expand trialOpening2L Columns14.Internal.capture Columns14.Internal.schedule
  P17B driveN fastProject2L extraProject2L flagB verify2L afterSeed2L trialVerify2L unpackHeader OpeningTrace2L

private theorem simple_schedule2L : Columns14.Internal.schedule.all Front.simple = true := by
  decide +kernel

theorem after_with2L {L : Log} {active : Bool} {cap : VF (Packed674.Compact.Result × Extra)}
    {targetOf : Packed674.Compact.Result → Extra → FE2}
    {check : Packed674.Compact.Result → Extra → Equation → Bool}
    {front : ByteArray} {u : Cursor} {initial : Digest × Array Sample}
    (h : (afterWith2L active cap targetOf check front u initial).runLog L = some true) :
    ∃ last : NS, ∃ r : Packed674.Compact.Result × Extra, ∃ eq t,
      (Anchored L u.st → Anchored L last.st) ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (BEEP.Grid.privateStart u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧ active = true ∧
      cap front last.acc.reverse = some (r, []) ∧
      Success L (trialOpening2L (targetOf r.1 r.2) initial)
        { u with st := last.st, pending := last.buf } eq t ∧
      check r.1 r.2 eq = true := by
  unfold afterWith2L at h
  obtain ⟨last, hk, ha, hr⟩ :=
    Front.walk_tracks front schedule simple_schedule2L (BEEP.Grid.privateStart u) _ h
  dsimp only at hk
  split at hk
  · cases hk
  next ok =>
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, not_not,
      Bool.not_eq_false] at ok
    split at hk
    next r e claim =>
      have live : active = true := Front.live_guard claim
      rw [live] at claim
      obtain ⟨⟨result, t⟩, success, accept⟩ := bind_inv hk
      cases result with
      | none => cases accept
      | some eq =>
        exact ⟨last, (r, e), eq, t, ha, hr, ok.1, ok.2, live, claim, success, Option.some.inj accept⟩
    next => cases hk

theorem after_seed2L {stmt : Digest} {L : Log} {front : ByteArray}
    {u : Cursor} {initial : Digest × Array Sample}
    (h : (afterSeed2L stmt front u initial).runLog L = some true) :
    ∃ last : NS, ∃ r : Packed674.Compact.Result × Extra, ∃ eq t,
      (Anchored L u.st → Anchored L last.st) ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (BEEP.Grid.privateStart u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      (Unified.Terminal.liveOk && checkedData.1 && flagB) = true ∧
      capture stmt front last.acc.reverse = some (r, []) ∧
      Success L (trialOpening2L (r.2.combined (r.1.claim (headerView front))).v initial)
        { u with st := last.st, pending := last.buf } eq t ∧
      eq.alphas.toList.length = 10 ∧ numBands ≤ eq.poly.size ∧
      project2LSpec (r.2.combined (r.1.claim (headerView front))) eq = eq.required.toE2 := by
  unfold afterSeed2L at h
  obtain ⟨last, r, eq, t, ha, hr, off, buf, live, claim, success, ok⟩ := after_with2L h
  rw [Extra.target_eq] at success
  exact ⟨last, r, eq, t, ha, hr, off, buf, live, claim, success,
    Projection2L.check2L (x := headerView front) (r := r.1) (e := r.2) ok⟩

theorem start_ok2L {L : Log} {vk c : Digest} {packed : Proof}
    (h : (trialVerify2L vk c packed).runLog L = some true) :
    pathStart2L ≤ packed.size ∧ packed[packedSize - 1]! = 0 ∧
    ∃ front a st u initial,
      expand packed = some front ∧ front.size = logicalSize ∧
      matchesHeader2L vk c front = true ∧
      (q0Q, a) ∈ L ∧ (digestBytes a ++ (front.extract 0 120).extract 0 56, st) ∈ L ∧
      Anchored L st ∧
      Success L (trialSeed2L .first)
        { pi := packed, st := st, k := frontPackedSize, path := pathStart2L } initial u ∧
      (afterSeed2L c front u initial).runLog L = some true := by
  unfold trialVerify2L at h
  split at h
  · cases h
  next hsz =>
    split at h
    · cases h
    next hflag =>
      simp only [bne_iff_ne, ne_eq, not_not] at hflag
      split at h
      next front hf =>
        dsimp only at h
        split at h
        next hhdr =>
          obtain ⟨a, ha, h⟩ := Layer.query_inv h
          obtain ⟨st, hst, h⟩ := Layer.query_inv h
          obtain ⟨⟨rOpt, u⟩, hseed, hrest⟩ := bind_inv h
          cases rOpt with
          | none => cases hrest
          | some initial =>
            obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
            have hanch : Anchored L st := ⟨_, Machine.Chain.start hi (seed_version2L hf), hst⟩
            exact ⟨Nat.le_of_not_lt hsz, hflag, front, a, st, u, initial, hf, expand_size2L hf,
              hhdr, ha, hst, hanch, hseed, hrest⟩
        next => cases h
      next => cases h

theorem accepted_opening2L {L : Log} {vk c : Digest} {pi : Proof}
    (h : (verify2L vk c pi).runLog L = some true) :
    let packed := unpackHeader vk c pi
    pathStart2L ≤ packed.size ∧ packed[packedSize - 1]! = 0 ∧
    ∃ front a st u initial last r eq t,
      expand packed = some front ∧ front.size = logicalSize ∧
      matchesHeader2L vk c front = true ∧
      (q0Q, a) ∈ L ∧ (digestBytes a ++ (front.extract 0 120).extract 0 56, st) ∈ L ∧
      Anchored L st ∧
      Success L (trialSeed2L .first)
        { pi := packed, st := st, k := frontPackedSize, path := pathStart2L } initial u ∧
      (Anchored L u.st → Anchored L last.st) ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (BEEP.Grid.privateStart u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      (Unified.Terminal.liveOk && checkedData.1 && flagB) = true ∧
      capture c front last.acc.reverse = some (r, []) ∧
      OpeningTrace2L L (r.2.combined (r.1.claim (headerView front))).v initial
        { u with st := last.st, pending := last.buf } eq t ∧
      eq.alphas.toList.length = 10 ∧ numBands ≤ eq.poly.size ∧
      project2LSpec (r.2.combined (r.1.claim (headerView front))) eq = eq.required.toE2 := by
  unfold verify2L at h
  dsimp only at h
  split at h
  · cases h
  next =>
    have hrun := limit_accept _ _ _ h
    obtain ⟨hsz, hflag, front, a, st, u, initial, hf, hfsz, hhdr, ha, hst, hanch, hseed, hrest⟩ :=
      start_ok2L hrun
    obtain ⟨last, r, eq, t, hanchL, hdrive, hoff, hbuf, hlive, hcap, hopen, hchk⟩ :=
      after_seed2L hrest
    exact ⟨hsz, hflag, front, a, st, u, initial, last, r, eq, t, hf, hfsz, hhdr, ha, hst, hanch,
      hseed, hanchL, hdrive, hoff, hbuf, hlive, hcap, opening_trace2L hopen, hchk⟩

/-! ### 5. `source_tail2L`: `Recover10.taggedQuery354` -> `PolyLog2L.Source 1 pi L rPoly` -/

private theorem little_after2L (a b : ByteArray) (i : Nat) (h : i + 8 ≤ b.size) :
    Layer.little (a ++ b) (a.size + i) 8 = Layer.little b i 8 := by
  let v : Vector UInt8 8 := Vector.ofFn fun j => b[i + j.val]!
  have hv (j : Nat) (hj : j < 8) : b[i + j]! = v[j] := by simp [v]
  rw [BEEP.little_vec_nat b i v hv]
  refine BEEP.little_vec_nat _ _ v ?_
  intro j hj
  rw [← hv j hj, getElem!_pos _ _ (by rw [ByteArray.size_append]; omega),
    ByteArray.getElem_append_right (by omega), getElem!_pos b _ (by omega)]
  congr 1; omega

private theorem read_after2L (d : Digest) (b : ByteArray) (i : Nat) (h : i + 16 ≤ b.size) :
    readE (digestBytes d ++ b) (32 + i) = readE b i := by
  have n : (digestBytes d).size = 32 := d.size_toArray
  unfold readE
  rw [← n, Nat.add_assoc, little_after2L _ _ i (by omega), little_after2L _ _ (i + 8) (by omega)]

private theorem foldl_bytesE_spec (f : Nat → FE2) (n : Nat) :
    let b := (List.range n).foldl (fun acc i => acc ++ bytesE (f i)) ByteArray.empty
    b.size = 16 * n ∧ ∀ i < n, readE b (16 * i) = f i := by
  induction n with
  | zero => exact ⟨rfl, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨hsz, hread⟩ := ih
    let prev := (List.range n).foldl (fun acc i => acc ++ bytesE (f i)) ByteArray.empty
    have hstep : (List.range (n + 1)).foldl (fun acc i => acc ++ bytesE (f i)) ByteArray.empty =
        prev ++ bytesE (f n) := by
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, prev]
    have hbytes : (bytesE (f n)).size = 16 := by
      unfold bytesE
      rw [ByteArray.size_append]
      change (f n).re.toBytes.toArray.size + (f n).im.toBytes.toArray.size = 16
      simp only [Vector.size_toArray]
    have hprev : prev.size = 16 * n := hsz
    rw [hstep]
    refine ⟨by rw [ByteArray.size_append, hprev, hbytes]; omega, fun i hi => ?_⟩
    by_cases hlt : i < n
    · have ha : readE (prev ++ bytesE (f n)) (16 * i) = readE prev (16 * i) := by
        simp only [readE, BEEP.little_append prev _ (16 * i) (by omega),
          BEEP.little_append prev _ (16 * i + 8) (by omega)]
      rw [ha, hread i hlt]
    · have heq : i = n := by omega
      subst heq
      rw [← hprev, BEEP.read_suffix]

private theorem readE_append_left (a b : ByteArray) (i : Nat) (h : i + 16 ≤ a.size) :
    readE (a ++ b) i = readE a i := by
  simp only [readE, BEEP.little_append a b i (by omega), BEEP.little_append a b (i + 8) (by omega)]

private theorem readE_append_right (a b : ByteArray) (i : Nat) (h : i + 16 ≤ b.size) :
    readE (a ++ b) (a.size + i) = readE b i := by
  simp only [readE, Nat.add_assoc, little_after2L a b i (by omega),
    little_after2L a b (i + 8) (by omega)]

theorem source_tail2L {pi raw0 raw1 : Proof} {L : Log} {st tag : Digest} {rPoly : Array FE2}
    (fits : PolyLog2L.tokenAt + 32 ≤ pi.size) (clean : ¬ FullBad L)
    (hraw0 : raw0.size = 1024) (hraw1 : raw1.size = 4480)
    (_hrsz : rPoly.size = terminalSize)
    (hlow : ∀ i < omittedOffset, rPoly[i]! = readE raw0 (16 * i))
    (hhigh : ∀ i, omittedOffset + omittedCount ≤ i → i < terminalSize →
      rPoly[i]! = readE raw1 (16 * (i - omittedOffset - omittedCount)))
    (logged : (Recover10.taggedQuery354
      (digestBytes st ++ (raw0 ++ ((List.range omittedCount).foldl
        (fun b i => b ++ bytesE rPoly[omittedOffset + i]!) ByteArray.empty) ++ raw1))
      (pi.extract PolyLog2L.tokenAt (PolyLog2L.tokenAt + 32))).runLog L = some (some tag)) :
    PolyLog2L.Source 1 pi L rPoly := by
  let block := (List.range omittedCount).foldl
    (fun b i => b ++ bytesE rPoly[omittedOffset + i]!) ByteArray.empty
  let high := raw0 ++ block ++ raw1
  obtain ⟨hblk_sz, hblk_rd⟩ := foldl_bytesE_spec (fun i => rPoly[omittedOffset + i]!) omittedCount
  have hsrc := PolyLog2L.source_of_taggedQuery fits (Bip.nodup_snd_of_not_fullBad clean) logged
  rw [PolyLog2L.Source, ite_eq_left rfl] at hsrc ⊢
  obtain ⟨len, nd, j, sz, tok, read⟩ := hsrc
  refine ⟨len, nd, j, sz, tok, fun i hi => (read i hi).trans ?_⟩
  have hhi_sz : high.size = 354 * 16 := by
    have hlog := (Recover10.taggedQuery354_log logged).2.1
    rw [ByteArray.size_append, digest_size2L] at hlog
    unfold tagQuerySize terminalSize at hlog
    change 32 + high.size = 32 + 354 * 16 at hlog; omega
  unfold highE
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi), Array.getElem_ofFn,
    read_after2L st high (16 * i) (by omega)]
  apply congrArg FE2.toE2
  unfold high
  by_cases h1 : i < omittedOffset
  · rw [ByteArray.append_assoc, readE_append_left raw0 _ (16 * i) (by unfold omittedOffset at h1; omega)]
    exact (hlow i h1).symm
  · by_cases h2 : i < omittedOffset + omittedCount
    · have hrb : (raw0 ++ block).size = 1024 + 160 := by
        rw [ByteArray.size_append, hraw0, hblk_sz]; rfl
      rw [readE_append_left (raw0 ++ block) raw1 (16 * i) (by unfold omittedOffset omittedCount at *; omega),
        show 16 * i = raw0.size + 16 * (i - omittedOffset) by unfold omittedOffset at *; omega,
        readE_append_right raw0 block _ (by rw [hblk_sz]; unfold omittedOffset omittedCount at *; omega),
        hblk_rd (i - omittedOffset) (by unfold omittedOffset omittedCount at *; omega),
        show omittedOffset + (i - omittedOffset) = i by omega]
    · have hrb : (raw0 ++ block).size = 1024 + 160 := by
        rw [ByteArray.size_append, hraw0, hblk_sz]; rfl
      rw [show 16 * i = (raw0 ++ block).size + 16 * (i - omittedOffset - omittedCount) by
          unfold omittedOffset omittedCount at *; omega,
        readE_append_right (raw0 ++ block) raw1 _ (by unfold omittedOffset omittedCount terminalSize at *; omega)]
      exact (hhigh i (by omega) hi).symm

/-! ### 6. BitLabels `ascend` -> `Linked2L`, `trialOpenRows` -> `Evidence2L`, `Drawn2L`, `trial_sampled2L` -/

def Valid2L (l : Layer2L) (root : Digest) (L : Log) (xs : Packed674.Layer.Live) : Prop :=
  ∀ x ∈ xs, Linked2L l root L x.1 x.2

theorem insert_valid2L {l : Layer2L} {root : Digest} {L : Log} {i : Nat} {d : Digest}
    {xs ys : Packed674.Layer.Live}
    (e : Packed674.Layer.insert i d xs = some ys) (v : Valid2L l root L ys) :
    Linked2L l root L i d ∧ Valid2L l root L xs := by
  induction xs generalizing ys with
  | nil =>
    simp [Packed674.Layer.insert] at e; subst ys
    exact ⟨v (i, d) (.head _), by simp [Valid2L]⟩
  | cons x xs ih =>
    obtain ⟨j, a⟩ := x
    rw [Packed674.Layer.insert] at e
    split at e
    · cases e; exact ⟨v _ (.head _), fun x hx => v x (.tail _ hx)⟩
    split at e
    · next eq =>
        split at e
        · next h =>
          cases e; subst j; rw [beq_iff_eq.mp h]
          exact ⟨v _ (.head _), v⟩
        · contradiction
    cases he : Packed674.Layer.insert i d xs with
    | none => simp [he] at e
    | some zs =>
      simp [he] at e; subst ys
      obtain ⟨hd, hxs⟩ := ih he (fun x hx => v x (.tail _ hx))
      refine ⟨hd, ?_⟩
      intro x hx
      cases hx with
      | head => exact v _ (.head _)
      | tail _ h => exact hxs _ h

attribute [local irreducible] TrialReader2L.wordAt

theorem sibling_valid2L {l : Layer2L} {root : Digest} {L : Log} {w j k k' : Nat}
    {d : Digest} {buf : ByteArray} {xs ys : Packed674.Layer.Live}
    (e : TrialReader2L.sibling w j xs buf k = some (d, ys, k'))
    (v : Valid2L l root L ys) (h : Linked2L l root L j d) : Valid2L l root L xs := by
  match xs with
  | [] => simp [Valid2L]
  | (u, a) :: rest =>
    by_cases hj : u = j
    · subst u
      simp [TrialReader2L.sibling] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      simp [Valid2L, h] at v ⊢
      exact v
    · by_cases hcond : 229 ≤ w ∧ w ≤ 248 ∧ k + w ≤ buf.size * 8
      · unfold TrialReader2L.sibling at e
        simp only [hj, ↓reduceIte, guard, hcond, and_self, ↓reduceIte, bind, pure, Option.bind,
          Option.some.injEq, Prod.mk.injEq] at e
        rcases e with ⟨_, rfl, _⟩
        exact v
      · unfold TrialReader2L.sibling at e
        simp only [hj, ↓reduceIte, guard, hcond, ↓reduceIte, failure, Alternative.failure,
          bind, Option.bind] at e
        cases e

theorem ascend_valid2L {l : Layer2L} {root : Digest} {L : Log} {buf : ByteArray}
    {n k stop : Nat} {xs : Packed674.Layer.Live}
    (e : (TrialReader2L.ascend l root buf n xs k).runLog L = some (some stop)) :
    Valid2L l root L xs := by
  induction n generalizing xs k with
  | zero => cases xs <;> simp [TrialReader2L.ascend, OProg.runLog] at e
  | succ n ih =>
    cases xs with
    | nil => simp [TrialReader2L.ascend, OProg.runLog] at e
    | cons hd tl =>
      obtain ⟨i, d⟩ := hd
      unfold TrialReader2L.ascend at e
      split at e
      · next hi =>
        subst i
        simp only [OProg.runLog, Option.some.injEq] at e
        split at e
        · rename_i hcond
          simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, rfl⟩
          intro x hx
          simp only [List.mem_singleton] at hx
          subst hx; exact .top
        · cases e
      · next hi =>
        dsimp only at e
        split at e
        · simp [OProg.runLog] at e
        · rename_i s rest k' hsib
          obtain ⟨h, hmem, hnext⟩ := Layer.query_inv e
          split at hnext
          · simp [OProg.runLog] at hnext
          · rename_i ys hins
            have v_ys := ih hnext
            obtain ⟨hlink, v_rest⟩ := insert_valid2L hins v_ys
            by_cases heven : (i % 2 == 0) = true
            · have hm : i % 2 = 0 := beq_iff_eq.mp heven
              simp only [heven, ↓reduceIte] at hsib hmem
              have h2 : 2 * (i / 2) = i := by omega
              have h2p : 2 * (i / 2) + 1 = i + 1 := by omega
              have hi_link : Linked2L l root L i d := h2 ▸ Linked2L.left hmem hlink
              have hs_link : Linked2L l root L (i + 1) s := h2p ▸ Linked2L.right hmem hlink
              have v_tl := sibling_valid2L hsib v_rest hs_link
              intro x hx
              cases hx with
              | head => exact hi_link
              | tail _ ht => exact v_tl x ht
            · have hf : (i % 2 == 0) = false := Bool.eq_false_iff.mpr heven
              have hm : i % 2 = 1 := by simp only [beq_iff_eq] at heven; omega
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hsib hmem
              have h2 : 2 * (i / 2) = i - 1 := by omega
              have h2p : 2 * (i / 2) + 1 = i := by omega
              have hs_link : Linked2L l root L (i - 1) s := h2 ▸ Linked2L.left hmem hlink
              have hi_link : Linked2L l root L i d := h2p ▸ Linked2L.right hmem hlink
              have v_tl := sibling_valid2L hsib v_rest hs_link
              intro x hx
              cases hx with
              | head => exact hi_link
              | tail _ ht => exact v_tl x ht

def readRow2L (l : Layer2L) (cs : Array (FE2 × FE2)) (poly : Array FE2) (x : FK) (c : Cursor) :
    Option (ByteArray × Cursor) :=
  match l with
  | .first => readRowL0 c
  | .last => readRowL1 cs poly x c

theorem readRow2L_valid {l : Layer2L} {cs : Array (FE2 × FE2)} {poly : Array FE2} {x : FK}
    {c c' : Cursor} {row : ByteArray}
    (h : readRow2L l cs poly x c = some (row, c')) : l.ValidRow row := by
  cases l with
  | first =>
    by_cases hsz : c.k + 496 ≤ c.pi.size
    · simp only [readRow2L, readRowL0, guard, hsz, ↓reduceIte, bind, pure, Option.bind,
        Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      let wire := c.pi.extract c.k (c.k + 496)
      have hw : wire.size = 496 := by simp [wire, ByteArray.size_extract]; omega
      have hsz512 : (Layer2L.first.expandPayload wire).size = 512 := by
        unfold Layer2L.expandPayload Layer2L.payloadSize
        rw [ByteArray.size_append, hw]
        change 496 + (Array.replicate (512 - 496) (0 : UInt8)).size = 512
        rw [Array.size_replicate]
      refine ⟨hsz512, ?_⟩
      have hp : Layer2L.first.payload (Layer2L.first.expandPayload wire) = wire := by
        simp only [Layer2L.payload, Layer2L.expandPayload, Layer2L.payloadSize]
        rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega), ← hw, ByteArray.extract_zero_size]
      rw [hp]
    · simp only [readRow2L, readRowL0, guard, hsz, ↓reduceIte, failure, Alternative.failure,
        bind, Option.bind] at h
      cases h
  | last =>
    by_cases hsz : c.k + 496 ≤ c.pi.size
    · simp only [readRow2L, readRowL1, guard, hsz, ↓reduceIte, bind, pure, Option.bind] at h
      cases hr : restore32 x cs poly (c.pi.extract c.k (c.k + 496)) with
      | none => simp [hr] at h
      | some out =>
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        have hout := restore32_size hr
        refine ⟨hout, ?_⟩
        simp only [Layer2L.expandPayload, Layer2L.payload, Layer2L.payloadSize]
        rw [← hout, ByteArray.extract_zero_size]
        apply ByteArray.ext
        simp [ByteArray.data_append, Array.replicate_zero]
    · simp only [readRow2L, readRowL1, guard, hsz, ↓reduceIte, failure, Alternative.failure,
        bind, Option.bind] at h
      cases h

inductive Evidence2L (l : Layer2L) (root : Digest) (L : Log) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : List Nat → Cursor → Array Sample → Array Sample → Prop
  | done {u rows} : Evidence2L l root L cs poly [] u rows rows
  | step {p ps u u' x row rows out} :
      (domainPoint l p).runLog L = some x →
      readRow2L l cs poly x u = some (row, u') →
      Opened2L l root L p row →
      Evidence2L l root L cs poly ps u' (collectRow cs x row rows) out →
      Evidence2L l root L cs poly (p :: ps) u rows out

theorem trialOpenRows_evidence2L {l : Layer2L} {root : Digest} {L : Log}
    {cs : Array (FE2 × FE2)} {poly : Array FE2} {start : Nat}
    {ps : List Nat} {live : Packed674.Layer.Live} {rows : Array Sample}
    {c t : Cursor} {v : Nat × Array Sample}
    (h : (trialOpenRows l root cs poly start ps live rows c).runLog L = some (some v, t)) :
    Valid2L l root L live ∧ Evidence2L l root L cs poly ps c rows v.2 := by
  induction ps generalizing live rows c with
  | nil =>
    unfold trialOpenRows at h
    obtain ⟨res, ha, hret⟩ := bind_inv h
    cases res with
    | none => simp [OProg.runLog] at hret
    | some stop =>
      simp only [OProg.runLog, Option.some.injEq, Prod.mk.injEq] at hret
      obtain ⟨rfl, rfl⟩ := hret
      exact ⟨ascend_valid2L ha, .done⟩
  | cons p ps ih =>
    unfold trialOpenRows at h
    split at h
    · rename_i hp
      obtain ⟨x, hpt, h⟩ := bind_inv h
      change (match readRow2L l cs poly x c with
        | none => OProg.ret (none, c)
        | some (row, c') => OProg.query (l.leafQuery p row) fun d =>
          match Packed674.Layer.insert (l.leaf p) d live with
          | none => OProg.ret (none, c')
          | some xs => trialOpenRows l root cs poly start ps xs (collectRow cs x row rows) c').runLog L =
        some (some v, t) at h
      cases hrr : readRow2L l cs poly x c with
      | none =>
        rw [hrr] at h; simp [OProg.runLog] at h
      | some rc =>
        obtain ⟨row, c'⟩ := rc
        rw [hrr] at h
        obtain ⟨d, hleaf, h⟩ := Layer.query_inv h
        cases hins : Packed674.Layer.insert (l.leaf p) d live with
        | none => rw [hins] at h; simp [OProg.runLog] at h
        | some xs =>
          rw [hins] at h
          obtain ⟨v_xs, ev⟩ := ih h
          obtain ⟨hlink, v_live⟩ := insert_valid2L hins v_xs
          have hop : Opened2L l root L p row := ⟨hp, readRow2L_valid hrr, d, hleaf, hlink⟩
          exact ⟨v_live, .step hpt hrr hop ev⟩
    · simp [OProg.runLog] at h

def Drawn2L (L : Log) (l : Layer2L) (root : Digest) (cs : Array (FE2 × FE2))
    (poly : Array FE2) (c : Cursor) (v : Nat × Array Sample) (t : Cursor) : Prop :=
  ∃ nonce u ps d,
    Success L (takeBytes 8 false) c nonce u ∧
    (trialDraw l u.st nonce).runLog L = some (some (ps, d)) ∧
    ps.length = l.draws ∧
    (trialOpenRows l root cs poly u.k ps [] #[] { u with st := d }).runLog L = some (some v, t)

theorem rows_trace2L {L : Log} {l : Layer2L} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {c t : Cursor} {v : Nat × Array Sample}
    (h : Success L (trialRows2L l root cs poly) c v t) :
    Drawn2L L l root cs poly c v t := by
  unfold trialRows2L at h
  obtain ⟨nonce, u, read, h⟩ := success_bind h
  obtain ⟨cur, w, got, h⟩ := success_bind h
  obtain ⟨hc, hw⟩ := cursor_ok2L got
  subst cur w
  obtain ⟨a, w, ask, h⟩ := success_bind h
  obtain ⟨draw, hw⟩ := success_oracle ask
  subst w
  cases a with
  | none => cases h
  | some a =>
    obtain ⟨ps, d⟩ := a
    obtain ⟨_, w, test, h⟩ := success_bind h
    obtain ⟨count, hw⟩ := guard_ok2L test
    subst w
    obtain ⟨_, w, upd, h⟩ := success_bind h
    change some (some (), { u with st := d }) = some (_, w) at upd
    cases upd
    obtain ⟨cur, w, got, h⟩ := success_bind h
    obtain ⟨hc, hw⟩ := cursor_ok2L got
    subst cur w
    exact ⟨nonce, u, ps, d, read, draw, count, h⟩

theorem evidence_in2L {l : Layer2L} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {ps : List Nat} {u : Cursor} {rows out : Array Sample}
    (ev : Evidence2L l root L cs poly ps u rows out) :
    ∀ s ∈ rows.toList, s ∈ out.toList := by
  induction ev with
  | done => exact fun _ h => h
  | step _ _ _ _ ih =>
    intro s hs
    apply ih
    simp only [collectRow, Array.toList_push, List.mem_append, List.mem_singleton]
    exact Or.inl hs

theorem evidence_at2L {l : Layer2L} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {ps : List Nat} {u : Cursor} {rows out : Array Sample}
    (ev : Evidence2L l root L cs poly ps u rows out) (p : Nat) (hp : p ∈ ps) :
    ∃ x row c c', (domainPoint l p).runLog L = some x ∧ readRow2L l cs poly x c = some (row, c') ∧
      Opened2L l root L p row ∧
      ⟨⟨x, 0⟩, [], foldRow x cs (Array.ofFn fun i : Fin 32 => readE row (16 * i.val))⟩ ∈ out.toList := by
  induction ev with
  | done => simp at hp
  | step pt read opened rest ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨_, _, _, _, pt, read, opened, evidence_in2L rest _ ?_⟩
      simp [collectRow]
    · exact ih hp

theorem trial_positions_bound2L {k : Fin 2} {root : Digest} {L : Log}
    {cs : Array (FE2 × FE2)} {poly : Array FE2} {ps : List Nat} {u : Cursor}
    {rows out : Array Sample}
    (ev : Evidence2L (Replay2L.tree2L k) root L cs poly ps u rows out) :
    ∀ i ∈ ps, i < domainSize2L k := by
  induction ev with
  | done => simp
  | step _ _ op _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hm
    · exact lt_of_lt_of_eq op.1 (tree2L_sites k)
    · exact ih _ hm

theorem trial_sampled2L {k : Fin 2} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {ps : List Nat} {u : Cursor} {rows out : Array Sample}
    (x : Fin (domainSize2L k) → Word) (P : E2[X])
    (consistent : ∀ j : Fin (domainSize2L k), ∀ z : Nat,
      ((Replay2L.tree2L k).point2L j.val).runLog L = some z → z = (x j).toNat)
    (ev : Evidence2L (Replay2L.tree2L k) root L cs poly ps u rows out)
    (early : Replay2L.tree2L k ≠ .last → ∀ s ∈ out.toList, s.target.toE2 = P.eval s.z.toE2)
    (last : Replay2L.tree2L k = .last → ∀ z : FK, (eval354 z poly).toE2 = P.eval (Quad.C z.toBF64)) :
    ∀ j : Fin (domainSize2L k), j.val ∈ ps → ∃ row,
      Opened2L (Replay2L.tree2L k) root L j.val row ∧
        Pipeline2L.result2L (x j) cs row = P.eval (Adaptive.DensePruning.embed (x j)) := by
  intro j hj
  obtain ⟨zK, row, c, c', pt, read, opened, mem⟩ := evidence_at2L ev _ hj
  refine ⟨row, opened, ?_⟩
  have hzK : zK = RowFold.pointK (x j) := by
    unfold domainPoint at pt
    rw [OProg.runLog] at pt
    cases hf : L.find? (fun e => decide (e.1 = DomainLog.request (Replay2L.tree2L k).idx (j.val / 4))) with
    | none => simp [hf] at pt
    | some e =>
      simp only [hf, OProg.runLog, Option.bind_some, Option.some.injEq] at pt
      have hpt_nat : ((Replay2L.tree2L k).point2L j.val).runLog L =
          some (Layer.little ⟨e.2.toArray⟩ (8 * (j.val % 4)) 8) := by
        unfold Layer2L.point2L
        rw [OProg.runLog]
        simp only [hf, OProg.runLog, Option.bind_some]
      have hzx := consistent j _ hpt_nat
      rw [← pt, hzx]
      simp [RowFold.pointK, Nat.toUInt64]
  by_cases h : Replay2L.tree2L k = .last
  · rw [h] at read
    by_cases hsz : c.k + 496 ≤ c.pi.size
    · simp only [readRow2L, readRowL1, guard, hsz, ↓reduceIte, bind, pure, Option.bind] at read
      cases hres : restore32 zK cs poly (c.pi.extract c.k (c.k + 496)) with
      | none => simp [hres] at read
      | some outRow =>
        simp only [hres, Option.some.injEq, Prod.mk.injEq] at read
        rw [← read.1]
        have hfe := restore32_eq hres
        rw [hzK] at hfe
        exact hfe.trans (last h (RowFold.pointK (x j)))
    · simp only [readRow2L, readRowL1, guard, hsz, ↓reduceIte, failure, Alternative.failure,
        bind, Option.bind] at read
      cases read
  · have eq := early h _ mem
    rw [hzK] at eq
    change Pipeline2L.result2L (x j) cs row = P.eval (FE2.ofK (RowFold.pointK (x j))).toE2 at eq
    rw [FE2.toE2_ofK] at eq
    exact eq

end Packed674.S2.Accepted2L
