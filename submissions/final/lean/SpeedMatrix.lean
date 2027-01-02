import PrivateFront

namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm Lvm.E2V Lvm.E2T Lvm6 Lvm6.V Lvm6.KBB Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Unified.Terminal
open Lvm6.Subfield32.Fast Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
attribute [local irreducible] liveCache liveLay program liveOk checkedData Grid.localCache Grid.productBank

namespace MatrixSpeed

/-! ### Packed `ByteArray` `UInt16` helpers (zero `lean_usize_of_big_nat`, zero XMM spills!) -/

private theorem numBits_pow_ge : 4294967296 ≤ 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with hnb | hnb <;> rw [hnb] <;> decide

private theorem usize_toNat_four_sm : (4 : USize).toNat = 4 := usize_toNat_ofNat_lt 4 (by decide)
private theorem usize_toNat_256_sm : (256 : USize).toNat = 256 := usize_toNat_ofNat_lt 256 (by decide)

private theorem usize_toNat_add_self (k : USize) (hk : 2 * k.toNat < 4294967296) :
    (k + k).toNat = 2 * k.toNat := by
  have hsz := numBits_pow_ge
  rw [USize.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem u8_pair_toUSize_toNat (b0 b1 : UInt8) :
    (b0.toUSize + b1.toUSize * (256 : USize)).toNat = b0.toNat + 256 * b1.toNat := by
  have hsz := numBits_pow_ge
  have hb0 : b0.toNat < 256 := b0.toNat_lt
  have hb1 : b1.toNat < 256 := b1.toNat_lt
  have hm1 : (b1.toNat * 256) % 2 ^ System.Platform.numBits = b1.toNat * 256 :=
    Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, USize.toNat_mul, UInt8.toNat_toUSize, UInt8.toNat_toUSize,
    usize_toNat_256_sm, hm1, Nat.mod_eq_of_lt (by omega)]
  omega

@[inline] private def readU16 (bs : @& ByteArray) (k : USize)
    (h0 : (k + k).toNat < bs.size) (h1 : (k + k + 1).toNat < bs.size) : USize :=
  (bs.uget (k + k) h0).toUSize + (bs.uget (k + k + 1) h1).toUSize * (256 : USize)

private theorem readU16_toNat (bs : ByteArray) (k : USize)
    (h0 : (k + k).toNat < bs.size) (h1 : (k + k + 1).toNat < bs.size)
    (hk2 : (k + k).toNat = 2 * k.toNat) (hk21 : (k + k + 1).toNat = 2 * k.toNat + 1) :
    (readU16 bs k h0 h1).toNat =
      (bs.data.getD (2 * k.toNat) 0).toNat + 256 * (bs.data.getD (2 * k.toNat + 1) 0).toNat := by
  unfold readU16
  rw [u8_pair_toUSize_toNat]
  have g0 : bs.uget (k + k) h0 = bs.data.getD (2 * k.toNat) 0 := by
    have hlt : 2 * k.toNat < bs.data.size := by rw [← hk2]; exact h0
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    change bs.data[(k + k).toNat] = bs.data[2 * k.toNat]
    simp only [hk2]
  have g1 : bs.uget (k + k + 1) h1 = bs.data.getD (2 * k.toNat + 1) 0 := by
    have hlt : 2 * k.toNat + 1 < bs.data.size := by rw [← hk21]; exact h1
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    change bs.data[(k + k + 1).toNat] = bs.data[2 * k.toNat + 1]
    simp only [hk21]
  rw [g0, g1]

private theorem ba_data_push_lt (a : ByteArray) (b : UInt8) (j : Nat) (hj : j < a.size) :
    (a.push b).data.getD j 0 = a.data.getD j 0 := by
  cases a with | mk d =>
  simp only [ByteArray.push, ByteArray.size] at hj ⊢
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]

private theorem ba_data_push_eq (a : ByteArray) (b : UInt8) :
    (a.push b).data.getD a.size 0 = b := by
  cases a with | mk d =>
  simp only [ByteArray.push, ByteArray.size, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    ↓reduceIte, Option.getD_some]

private def packU16Go (is : Array Nat) (i : Nat) (acc : ByteArray) : ByteArray :=
  if h : i < is.size then
    let v := is[i]
    let acc' := (acc.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat (v / 256))
    packU16Go is (i + 1) acc'
  else acc
termination_by is.size - i

private def packU16 (is : Array Nat) : ByteArray :=
  packU16Go is 0 ByteArray.empty

private theorem packU16Go_size (is : Array Nat) :
    ∀ (d i : Nat) (acc : ByteArray), is.size - i = d → i ≤ is.size → acc.size = 2 * i →
      (packU16Go is i acc).size = 2 * is.size := by
  intro d
  induction d with
  | zero =>
    intro i acc hd hi hsz
    rw [packU16Go, dite_eq_right (by omega)]; omega
  | succ d ih =>
    intro i acc hd hi hsz
    rw [packU16Go, dite_eq_left (by omega)]
    exact ih (i + 1) _ (by omega) (by omega) (by simp [ByteArray.size_push, hsz]; omega)

private theorem packU16_size (is : Array Nat) : (packU16 is).size = 2 * is.size :=
  packU16Go_size is is.size 0 ByteArray.empty (Nat.sub_zero _) (Nat.zero_le _) rfl

private theorem packU16Go_get (is : Array Nat) (hok : ∀ k (hk : k < is.size), is[k] < 65536) :
    ∀ (d i : Nat) (acc : ByteArray), is.size - i = d → (hi : i ≤ is.size) → acc.size = 2 * i →
      (∀ k (hk : k < i),
        (acc.data.getD (2 * k) 0).toNat + 256 * (acc.data.getD (2 * k + 1) 0).toNat = is[k]'(by omega)) →
      ∀ k (hk : k < is.size),
        ((packU16Go is i acc).data.getD (2 * k) 0).toNat +
          256 * ((packU16Go is i acc).data.getD (2 * k + 1) 0).toNat = is[k]'hk := by
  intro d
  induction d with
  | zero =>
    intro i acc hd hi hsz hinv k hk
    rw [packU16Go, dite_eq_right (by omega)]
    exact hinv k (by omega)
  | succ d ih =>
    intro i acc hd hi hsz hinv
    have hlt : i < is.size := by omega
    rw [packU16Go, dite_eq_left hlt]
    set v := is[i]'hlt
    have hv : v < 65536 := hok i hlt
    set b0 := UInt8.ofNat (v % 256)
    set b1 := UInt8.ofNat (v / 256)
    set acc1 := acc.push b0
    set acc2 := acc1.push b1
    have hsz1 : acc1.size = 2 * i + 1 := by simp [acc1, ByteArray.size_push, hsz]
    have hsz2 : acc2.size = 2 * (i + 1) := by simp [acc2, ByteArray.size_push, hsz1]; omega
    apply ih (i + 1) acc2 (by omega) (by omega) hsz2
    intro k hk
    by_cases hki : k < i
    · have h0 : acc2.data.getD (2 * k) 0 = acc.data.getD (2 * k) 0 := by
        rw [show acc2 = acc1.push b1 from rfl, ba_data_push_lt acc1 b1 (2 * k) (by omega),
          show acc1 = acc.push b0 from rfl, ba_data_push_lt acc b0 (2 * k) (by omega)]
      have h1 : acc2.data.getD (2 * k + 1) 0 = acc.data.getD (2 * k + 1) 0 := by
        rw [show acc2 = acc1.push b1 from rfl, ba_data_push_lt acc1 b1 (2 * k + 1) (by omega),
          show acc1 = acc.push b0 from rfl, ba_data_push_lt acc b0 (2 * k + 1) (by omega)]
      rw [h0, h1]; exact hinv k hki
    · have hke : k = i := by omega
      subst hke
      have h0 : acc2.data.getD (2 * k) 0 = b0 := by
        rw [show acc2 = acc1.push b1 from rfl, ba_data_push_lt acc1 b1 (2 * k) (by omega),
          show 2 * k = acc.size by omega, show acc1 = acc.push b0 from rfl, ba_data_push_eq acc b0]
      have h1 : acc2.data.getD (2 * k + 1) 0 = b1 := by
        rw [show 2 * k + 1 = acc1.size by omega, show acc2 = acc1.push b1 from rfl, ba_data_push_eq acc1 b1]
      rw [h0, h1]
      have hb0 : b0.toNat = v % 256 := by simp [b0, Nat.mod_eq_of_lt (Nat.mod_lt v (show 0 < 256 by decide))]
      have hb1 : b1.toNat = v / 256 := by simp [b1, Nat.mod_eq_of_lt (show v / 256 < 256 by omega)]
      rw [hb0, hb1]; omega

private theorem packU16_get (is : Array Nat) (hok : ∀ k (hk : k < is.size), is[k] < 65536) :
    ∀ k (hk : k < is.size),
      ((packU16 is).data.getD (2 * k) 0).toNat + 256 * ((packU16 is).data.getD (2 * k + 1) 0).toNat = is[k]'hk :=
  packU16Go_get is hok is.size 0 ByteArray.empty (Nat.sub_zero _) (Nat.zero_le _)
    rfl (fun _ h => by omega)

/-- Many low patterns combine a unit tap at i with an X tap at i+1.
Build that pair once per point and reuse it across all matching patterns. -/
def pairs (w : Array FE2) := Array.ofFn fun i : Fin 8192 =>
  w.getD i.val 0 + KT.mX (w.getD (i.val+1) 0)

/-- Cancel a matching unit tap against the extra term in each pair.
Without a match we keep the extra unit tap to cancel it at evaluation. -/
private def combine (xs : List Nat) : List Nat → List Nat
  | [] => xs.map (· + 8192)
  | j :: js =>
    let k := j-1
    if k ∈ xs then k :: combine (xs.erase k) js
    else k :: (k+8192) :: combine xs js

private def flatten (p : LoPat2L) : LoPat2L :=
  let ys := (p.coeffGrps.getD 0 (0,#[])).2
  if p.coeffGrps.size == 1 && decide (p.coeffGrps = #[(⟨0,1⟩,ys)]) &&
      ys.all (fun j => 0 < j && j ≤ 8192) then
    ⟨(combine p.unitIdx.toList ys.toList).toArray,#[]⟩
  else ⟨p.unitIdx.map (· + 8192),p.coeffGrps.map fun g => (g.1,g.2.map (· + 8192))⟩

open private Lvm6.V.sumMulGrpsGF Lvm6.V.sumMulGrpsGFU Lvm6.V.sumMulGrpsGFU_eq
  Lvm6.V.sumPow2GrpsGF Lvm6.V.sumPow2GrpsGF_go Lvm6.V.ctz64 Lvm6.V.prepGF2
  Lvm6.V.evalGroup2LFast_eq Lvm6.V.mulGF_default_right from Lvm6VPhi2L

private abbrev Groups := Array (FE2 × Array Nat)

/-- The original checked general loop at the first non-shift coefficient. -/
private def suffix (w : @& Array FE2) (gs : @& Groups) (i : Nat) (a b : UInt64) :=
  if h : i ≤ gs.size ∧ gs.size < 1073741824 ∧ w.size < 1073741824 then
    have bounds : (USize.ofNat i).toNat + (USize.ofNat (gs.size-i)).toNat ≤ gs.size := by
      rw [usize_toNat_ofNat_lt _ (by omega),usize_toNat_ofNat_lt _ (by omega)]
      omega
    Lvm6.V.sumMulGrpsGFU w gs (USize.ofNat i) (USize.ofNat (gs.size-i)) bounds h.2.1 h.2.2 a b 0 0 0 0 0 0
  else Lvm6.V.sumMulGrpsGF w gs i a b 0 0 0 0 0 0

private theorem suffix_eq (w : Array FE2) (gs : Groups) (i : Nat) (a b : UInt64) :
    suffix w gs i a b = Lvm6.V.sumMulGrpsGF w gs i a b 0 0 0 0 0 0 := by
  unfold suffix
  split
  · rename_i h
    have hi : (USize.ofNat i).toNat = i := usize_toNat_ofNat_lt _ (by omega)
    have hs : (USize.ofNat i).toNat + (USize.ofNat (gs.size-i)).toNat = gs.size := by
      rw [hi,usize_toNat_ofNat_lt _ (by omega)]
      omega
    rw [Lvm6.V.sumMulGrpsGFU_eq w gs h.2.1 h.2.2 _ _ _ hs a b 0 0 0 0 0 0 rfl,hi]
  · rfl

/-- Compact the constant coefficient prefix at plan construction. All coefficient-group
reads, XORs, word shifts and final reductions retain their original order. -/
private inductive Taps where
  | done
  | unit (j : Nat) (next : Taps)
  | shifted (j : Nat) (k : UInt64) (next : Taps)
  | units (js : Array Nat) (next : Taps)
  | shifts (js : Array Nat) (k : UInt64) (next : Taps)
  | rest (gs : Groups) (i : Nat)

private def taps (gs : Groups) (i : Nat) : Taps :=
  if h : i < gs.size then
    let cg := gs[i]
    let c := cg.1
    if (c.im.val == 0) && (c.re.val != 0) && ((c.re.val &&& (c.re.val - 1)) == 0) then
      let next := taps gs (i+1)
      if h1 : cg.2.size = 1 then
        let j := cg.2[0]'(by omega)
        if c.re.val == 1 then .unit j next else .shifted j (Lvm6.V.ctz64 c.re.val) next
      else if c.re.val == 1 then .units cg.2 next else .shifts cg.2 (Lvm6.V.ctz64 c.re.val) next
    else .rest gs i
  else .done
termination_by gs.size - i

private def consume (w : @& Array FE2) (code : @& Taps) (a b x y : UInt64) : GatherFactor :=
  match code with
  | .done => Lvm6.V.prepGF2 (FK.reduce a x) (FK.reduce b y)
  | .unit j next =>
    if h : j < w.size then
      let s := w[j]
      consume w next (a ^^^ s.re.val) (b ^^^ s.im.val) x y
    else consume w next a b x y
  | .shifted j k next =>
    if h : j < w.size then
      let s := w[j]
      consume w next (a ^^^ (s.re.val <<< k)) (b ^^^ (s.im.val <<< k))
        (x ^^^ (s.re.val >>> (64-k))) (y ^^^ (s.im.val >>> (64-k)))
    else consume w next a b x y
  | .units js next =>
    let s := sumXorIdx w js 0 0 0
    consume w next (a ^^^ s.re.val) (b ^^^ s.im.val) x y
  | .shifts js k next =>
    let s := sumXorIdx w js 0 0 0
    consume w next (a ^^^ (s.re.val <<< k)) (b ^^^ (s.im.val <<< k))
      (x ^^^ (s.re.val >>> (64-k))) (y ^^^ (s.im.val >>> (64-k)))
  | .rest gs i => suffix w gs i (FK.reduce a x) (FK.reduce b y)

private theorem consume_eq (w : Array FE2) (gs : Groups) (i : Nat) (a b x y : UInt64) :
    consume w (taps gs i) a b x y = Lvm6.V.sumPow2GrpsGF w gs i a b x y := by
  rw [taps,Lvm6.V.sumPow2GrpsGF]
  split
  · rename_i hi
    have step : ∀ a b x y, consume w (taps gs (i+1)) a b x y =
        Lvm6.V.sumPow2GrpsGF w gs (i+1) a b x y :=
      fun a b x y => consume_eq w gs (i+1) a b x y
    dsimp only
    split
    · split
      · rename_i h1
        by_cases hc : (gs[i].1.re.val == 1) = true <;>
          simp only [hc,Bool.false_eq_true,↓reduceIte,consume,step]
      · by_cases hc : (gs[i].1.re.val == 1) = true <;>
          simp only [hc,Bool.false_eq_true,↓reduceIte,consume,step]
    · exact suffix_eq w gs i _ _
  · rfl
termination_by gs.size - i

/-- Static `ByteArray` packed `UInt16` unit index patterns (2 bytes/index, zero `lean_usize_of_big_nat`!). -/
private structure PackedIdx where
  len : Nat
  bs : ByteArray
  hsz : bs.size = 2 * len
  hlen : len < 536870912
  hok : ∀ k < len, (bs.data.getD (2 * k) 0).toNat + 256 * (bs.data.getD (2 * k + 1) 0).toNat < 16384

private inductive Pattern where
  | unit (pk : PackedIdx)
  | planned (pk : PackedIdx) (code : Taps)
  | full (p : LoPat2L)

private def compilePattern (p : LoPat2L) : Pattern :=
  if h : p.coeffGrps.size = 0 ∧ p.unitIdx.size < 536870912 ∧ p.unitIdx.all (· < 16384) = true then
    have hall : ∀ k (hk : k < p.unitIdx.size), p.unitIdx[k] < 16384 :=
      fun k hk => of_decide_eq_true (Array.all_eq_true.mp h.2.2 k hk)
    .unit ⟨p.unitIdx.size, packU16 p.unitIdx, packU16_size p.unitIdx, h.2.1, fun k hk => by
      rw [packU16_get p.unitIdx (fun m hm => by have := hall m hm; omega) k hk]; exact hall k hk⟩
  else if b : p.coeffGrps.size ≠ 0 ∧ p.unitIdx.size < 536870912 ∧ p.unitIdx.all (· < 16384) = true then
    have hall : ∀ k (hk : k < p.unitIdx.size), p.unitIdx[k] < 16384 :=
      fun k hk => of_decide_eq_true (Array.all_eq_true.mp b.2.2 k hk)
    .planned ⟨p.unitIdx.size, packU16 p.unitIdx, packU16_size p.unitIdx, b.2.1, fun k hk => by
      rw [packU16_get p.unitIdx (fun m hm => by have := hall m hm; omega) k hk]; exact hall k hk⟩
      (taps p.coeffGrps 0)
  else .full p

/-- 4-way unrolled `ByteArray` `UInt16` XOR loop: ZERO calls, ZERO branches, ZERO XMM stack spills! -/
private def xorLoop (w : @& Array FE2) (hw : 16384 ≤ w.size)
    (bs : @& ByteArray) (len : Nat) (hsz : bs.size = 2 * len) (hlen : len < 536870912)
    (hok : ∀ k < len, (bs.data.getD (2 * k) 0).toNat + 256 * (bs.data.getD (2 * k + 1) 0).toNat < 16384)
    (i : USize) (hi : i.toNat ≤ len) (r im : UInt64) : GatherFactor :=
  if h4 : (4 : USize) ≤ i then
    have hi4 : 4 ≤ i.toNat := by
      have := USize.le_iff_toNat_le.mp h4; rw [usize_toNat_four_sm] at this; exact this
    have e1 := usize_toNat_sub_one i (by omega)
    have e2 := usize_toNat_sub_one (i - 1) (by omega)
    have e3 := usize_toNat_sub_one (i - 1 - 1) (by omega)
    have e4 := usize_toNat_sub_one (i - 1 - 1 - 1) (by omega)
    have a1 := usize_toNat_add_self (i - 1) (by omega)
    have a1b := usize_toNat_add_one ((i - 1) + (i - 1)) (by omega)
    have a2 := usize_toNat_add_self (i - 1 - 1) (by omega)
    have a2b := usize_toNat_add_one ((i - 1 - 1) + (i - 1 - 1)) (by omega)
    have a3 := usize_toNat_add_self (i - 1 - 1 - 1) (by omega)
    have a3b := usize_toNat_add_one ((i - 1 - 1 - 1) + (i - 1 - 1 - 1)) (by omega)
    have a4 := usize_toNat_add_self (i - 1 - 1 - 1 - 1) (by omega)
    have a4b := usize_toNat_add_one ((i - 1 - 1 - 1 - 1) + (i - 1 - 1 - 1 - 1)) (by omega)
    let j1 := readU16 bs (i - 1) (by omega) (by omega)
    let j2 := readU16 bs (i - 1 - 1) (by omega) (by omega)
    let j3 := readU16 bs (i - 1 - 1 - 1) (by omega) (by omega)
    let j4 := readU16 bs (i - 1 - 1 - 1 - 1) (by omega) (by omega)
    have hj1 : j1.toNat < w.size := by rw [readU16_toNat bs (i - 1) _ _ a1 (by omega)]; have := hok (i - 1).toNat (by omega); omega
    have hj2 : j2.toNat < w.size := by rw [readU16_toNat bs (i - 1 - 1) _ _ a2 (by omega)]; have := hok (i - 1 - 1).toNat (by omega); omega
    have hj3 : j3.toNat < w.size := by rw [readU16_toNat bs (i - 1 - 1 - 1) _ _ a3 (by omega)]; have := hok (i - 1 - 1 - 1).toNat (by omega); omega
    have hj4 : j4.toNat < w.size := by rw [readU16_toNat bs (i - 1 - 1 - 1 - 1) _ _ a4 (by omega)]; have := hok (i - 1 - 1 - 1 - 1).toNat (by omega); omega
    let x1 := w.uget j1 hj1
    let x2 := w.uget j2 hj2
    let x3 := w.uget j3 hj3
    let x4 := w.uget j4 hj4
    xorLoop w hw bs len hsz hlen hok (i - 1 - 1 - 1 - 1) (by omega)
      (r ^^^ x1.re.val ^^^ x2.re.val ^^^ x3.re.val ^^^ x4.re.val)
      (im ^^^ x1.im.val ^^^ x2.im.val ^^^ x3.im.val ^^^ x4.im.val)
  else if h : i = 0 then prepareGatherFactor ⟨⟨r⟩,⟨im⟩⟩
  else
    have pos : 1 ≤ i.toNat := Nat.pos_of_ne_zero (by
      intro hx; exact h (USize.toNat_inj.mp (by simpa using hx)))
    have eq := usize_toNat_sub_one i pos
    have a1 := usize_toNat_add_self (i - 1) (by omega)
    have a1b := usize_toNat_add_one ((i - 1) + (i - 1)) (by omega)
    let j := readU16 bs (i - 1) (by omega) (by omega)
    have hj : j.toNat < w.size := by rw [readU16_toNat bs (i - 1) _ _ a1 (by omega)]; have := hok (i - 1).toNat (by omega); omega
    let x := w.uget j hj
    xorLoop w hw bs len hsz hlen hok (i - 1) (by omega) (r ^^^ x.re.val) (im ^^^ x.im.val)
termination_by i.toNat

private theorem loop_eq (w : Array FE2) (hw : 16384 ≤ w.size)
    (is : Array Nat) (bs : ByteArray) (hsz : bs.size = 2 * is.size) (hlen : is.size < 536870912)
    (hmatch : ∀ k (hk : k < is.size), (bs.data.getD (2 * k) 0).toNat + 256 * (bs.data.getD (2 * k + 1) 0).toNat = is[k]'hk)
    (hok : ∀ k < is.size, (bs.data.getD (2 * k) 0).toNat + 256 * (bs.data.getD (2 * k + 1) 0).toNat < 16384)
    (i : USize) (hi : i.toNat ≤ is.size) (r im : UInt64) :
    xorLoop w hw bs is.size hsz hlen hok i hi r im = prepareGatherFactor
      (⟨⟨r⟩,⟨im⟩⟩ + ((is.toList.take i.toNat).map fun j => w.getD j 0).sum) := by
  rw [xorLoop]
  split
  · rename_i h4
    have hi4 : 4 ≤ i.toNat := by
      have := USize.le_iff_toNat_le.mp h4; rw [usize_toNat_four_sm] at this; exact this
    have e1 := usize_toNat_sub_one i (by omega)
    have e2 := usize_toNat_sub_one (i - 1) (by omega)
    have e3 := usize_toNat_sub_one (i - 1 - 1) (by omega)
    have e4 := usize_toNat_sub_one (i - 1 - 1 - 1) (by omega)
    dsimp only [Array.uget]
    rw [loop_eq w hw is bs hsz hlen hmatch hok]
    have hstep (k : Nat) (hk : k + 1 ≤ is.size) :
        is.toList.take (k + 1) = is.toList.take k ++ [is[k]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega), Array.getElem_toList]
    have hget (k : USize) (hk : k.toNat < is.size)
        (h0 : (k + k).toNat < bs.size) (h1 : (k + k + 1).toNat < bs.size)
        (hrd : (readU16 bs k h0 h1).toNat < w.size) :
        w[(readU16 bs k h0 h1).toNat]'hrd = w.getD (is[k.toNat]'hk) 0 := by
      have a := usize_toNat_add_self k (by omega)
      have ab := usize_toNat_add_one (k + k) (by omega)
      have hv : (readU16 bs k h0 h1).toNat = is[k.toNat]'hk := by
        rw [readU16_toNat bs k h0 h1 a (by omega), hmatch k.toNat hk]
      simp only [Array.getD_eq_getD_getElem?, hv, Array.getElem?_eq_getElem (by omega : is[k.toNat]'hk < w.size), Option.getD_some]
    have ht : is.toList.take i.toNat =
        is.toList.take (i - 1 - 1 - 1 - 1).toNat ++
        [is[(i - 1 - 1 - 1 - 1).toNat]'(by omega), is[(i - 1 - 1 - 1).toNat]'(by omega),
         is[(i - 1 - 1).toNat]'(by omega), is[(i - 1).toNat]'(by omega)] := by
      have t1 := hstep (i - 1).toNat (by omega)
      have t2 := hstep (i - 1 - 1).toNat (by omega)
      have t3 := hstep (i - 1 - 1 - 1).toNat (by omega)
      have t4 := hstep (i - 1 - 1 - 1 - 1).toNat (by omega)
      conv_lhs => rw [show i.toNat = (i - 1).toNat + 1 by omega]
      rw [t1]
      conv_lhs => arg 1; rw [show (i - 1).toNat = (i - 1 - 1).toNat + 1 by omega]
      rw [t2]
      conv_lhs => arg 1; arg 1; rw [show (i - 1 - 1).toNat = (i - 1 - 1 - 1).toNat + 1 by omega]
      rw [t3]
      conv_lhs => arg 1; arg 1; arg 1; rw [show (i - 1 - 1 - 1).toNat = (i - 1 - 1 - 1 - 1).toNat + 1 by omega]
      rw [t4]; simp [List.append_assoc]
    refine congrArg prepareGatherFactor ?_
    rw [ht, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hget (i - 1) (by omega), hget (i - 1 - 1) (by omega),
      hget (i - 1 - 1 - 1) (by omega), hget (i - 1 - 1 - 1 - 1) (by omega)]
    have hadd (a b c d e : FE2) :
        (⟨⟨a.re.val ^^^ b.re.val ^^^ c.re.val ^^^ d.re.val ^^^ e.re.val⟩,
          ⟨a.im.val ^^^ b.im.val ^^^ c.im.val ^^^ d.im.val ^^^ e.im.val⟩⟩ : FE2) =
        a + b + c + d + e := rfl
    rw [hadd ⟨⟨r⟩, ⟨im⟩⟩]; abel
  · split
    · subst i; simp
    · rename_i h
      have pos : 1 ≤ i.toNat := Nat.pos_of_ne_zero (by
        intro hx; exact h (USize.toNat_inj.mp (by simpa using hx)))
      have eq := usize_toNat_sub_one i pos
      dsimp only [Array.uget]
      rw [loop_eq w hw is bs hsz hlen hmatch hok]
      have ht : is.toList.take i.toNat =
          is.toList.take (i - 1).toNat ++ [is[(i - 1).toNat]] := by
        conv_lhs => rw [show i.toNat = (i - 1).toNat + 1 by omega]
        rw [List.take_succ_eq_append_getElem (by simp; omega), Array.getElem_toList]
      rw [ht, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hget1 (h0 : (i - 1 + (i - 1)).toNat < bs.size) (h1 : (i - 1 + (i - 1) + 1).toNat < bs.size)
          (hrd : (readU16 bs (i - 1) h0 h1).toNat < w.size) :
          w[(readU16 bs (i - 1) h0 h1).toNat]'hrd = w.getD (is[(i - 1).toNat]'(by omega)) 0 := by
        have a1 := usize_toNat_add_self (i - 1) (by omega)
        have a1b := usize_toNat_add_one ((i - 1) + (i - 1)) (by omega)
        have hv : (readU16 bs (i - 1) h0 h1).toNat = is[(i - 1).toNat]'(by omega) := by
          rw [readU16_toNat bs (i - 1) h0 h1 a1 (by omega), hmatch (i - 1).toNat (by omega)]
        simp only [Array.getD_eq_getD_getElem?, hv, Array.getElem?_eq_getElem (by omega : is[(i - 1).toNat]'(by omega) < w.size), Option.getD_some]
      rw [hget1, add_comm _ (w.getD (is[(i - 1).toNat]'(by omega)) 0), ← add_assoc]
      rfl
termination_by i.toNat

private def readUnits (code : @& Taps) (w : @& Array FE2) (hw : 16384 ≤ w.size)
    (bs : @& ByteArray) (len : Nat) (hsz : bs.size = 2 * len) (hlen : len < 536870912)
    (hok : ∀ k < len, (bs.data.getD (2 * k) 0).toNat + 256 * (bs.data.getD (2 * k + 1) 0).toNat < 16384)
    (i : USize) (hi : i.toNat ≤ len) (r im : UInt64) : GatherFactor :=
  if h4 : (4 : USize) ≤ i then
    have hi4 : 4 ≤ i.toNat := by
      have := USize.le_iff_toNat_le.mp h4; rw [usize_toNat_four_sm] at this; exact this
    have e1 := usize_toNat_sub_one i (by omega)
    have e2 := usize_toNat_sub_one (i - 1) (by omega)
    have e3 := usize_toNat_sub_one (i - 1 - 1) (by omega)
    have e4 := usize_toNat_sub_one (i - 1 - 1 - 1) (by omega)
    have a1 := usize_toNat_add_self (i - 1) (by omega)
    have a1b := usize_toNat_add_one ((i - 1) + (i - 1)) (by omega)
    have a2 := usize_toNat_add_self (i - 1 - 1) (by omega)
    have a2b := usize_toNat_add_one ((i - 1 - 1) + (i - 1 - 1)) (by omega)
    have a3 := usize_toNat_add_self (i - 1 - 1 - 1) (by omega)
    have a3b := usize_toNat_add_one ((i - 1 - 1 - 1) + (i - 1 - 1 - 1)) (by omega)
    have a4 := usize_toNat_add_self (i - 1 - 1 - 1 - 1) (by omega)
    have a4b := usize_toNat_add_one ((i - 1 - 1 - 1 - 1) + (i - 1 - 1 - 1 - 1)) (by omega)
    let j1 := readU16 bs (i - 1) (by omega) (by omega)
    let j2 := readU16 bs (i - 1 - 1) (by omega) (by omega)
    let j3 := readU16 bs (i - 1 - 1 - 1) (by omega) (by omega)
    let j4 := readU16 bs (i - 1 - 1 - 1 - 1) (by omega) (by omega)
    have hj1 : j1.toNat < w.size := by rw [readU16_toNat bs (i - 1) _ _ a1 (by omega)]; have := hok (i - 1).toNat (by omega); omega
    have hj2 : j2.toNat < w.size := by rw [readU16_toNat bs (i - 1 - 1) _ _ a2 (by omega)]; have := hok (i - 1 - 1).toNat (by omega); omega
    have hj3 : j3.toNat < w.size := by rw [readU16_toNat bs (i - 1 - 1 - 1) _ _ a3 (by omega)]; have := hok (i - 1 - 1 - 1).toNat (by omega); omega
    have hj4 : j4.toNat < w.size := by rw [readU16_toNat bs (i - 1 - 1 - 1 - 1) _ _ a4 (by omega)]; have := hok (i - 1 - 1 - 1 - 1).toNat (by omega); omega
    let x1 := w.uget j1 hj1
    let x2 := w.uget j2 hj2
    let x3 := w.uget j3 hj3
    let x4 := w.uget j4 hj4
    readUnits code w hw bs len hsz hlen hok (i - 1 - 1 - 1 - 1) (by omega)
      (r ^^^ x1.re.val ^^^ x2.re.val ^^^ x3.re.val ^^^ x4.re.val)
      (im ^^^ x1.im.val ^^^ x2.im.val ^^^ x3.im.val ^^^ x4.im.val)
  else if h : i = 0 then consume w code r im 0 0
  else
    have pos : 1 ≤ i.toNat := Nat.pos_of_ne_zero (by
      intro hx; exact h (USize.toNat_inj.mp (by simpa using hx)))
    have eq := usize_toNat_sub_one i pos
    have a1 := usize_toNat_add_self (i - 1) (by omega)
    have a1b := usize_toNat_add_one ((i - 1) + (i - 1)) (by omega)
    let j := readU16 bs (i - 1) (by omega) (by omega)
    have hj : j.toNat < w.size := by rw [readU16_toNat bs (i - 1) _ _ a1 (by omega)]; have := hok (i - 1).toNat (by omega); omega
    let x := w.uget j hj
    readUnits code w hw bs len hsz hlen hok (i - 1) (by omega) (r ^^^ x.re.val) (im ^^^ x.im.val)
termination_by i.toNat

private theorem readUnits_eq (code : Taps) (w : Array FE2) (hw : 16384 ≤ w.size)
    (is : Array Nat) (bs : ByteArray) (hsz : bs.size = 2 * is.size) (hlen : is.size < 536870912)
    (hmatch : ∀ k (hk : k < is.size), (bs.data.getD (2 * k) 0).toNat + 256 * (bs.data.getD (2 * k + 1) 0).toNat = is[k]'hk)
    (hok : ∀ k < is.size, (bs.data.getD (2 * k) 0).toNat + 256 * (bs.data.getD (2 * k + 1) 0).toNat < 16384)
    (i : USize) (hi : i.toNat ≤ is.size) (r im : UInt64) :
    readUnits code w hw bs is.size hsz hlen hok i hi r im =
      let v : FE2 := ⟨⟨r⟩,⟨im⟩⟩ + ((is.toList.take i.toNat).map fun j => w.getD j 0).sum
      consume w code v.re.val v.im.val 0 0 := by
  rw [readUnits]
  split
  · rename_i h4
    have hi4 : 4 ≤ i.toNat := by
      have := USize.le_iff_toNat_le.mp h4; rw [usize_toNat_four_sm] at this; exact this
    have e1 := usize_toNat_sub_one i (by omega)
    have e2 := usize_toNat_sub_one (i - 1) (by omega)
    have e3 := usize_toNat_sub_one (i - 1 - 1) (by omega)
    have e4 := usize_toNat_sub_one (i - 1 - 1 - 1) (by omega)
    dsimp only [Array.uget]
    rw [readUnits_eq code w hw is bs hsz hlen hmatch hok]
    have hstep (k : Nat) (hk : k + 1 ≤ is.size) :
        is.toList.take (k + 1) = is.toList.take k ++ [is[k]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega), Array.getElem_toList]
    have hget (k : USize) (hk : k.toNat < is.size)
        (h0 : (k + k).toNat < bs.size) (h1 : (k + k + 1).toNat < bs.size)
        (hrd : (readU16 bs k h0 h1).toNat < w.size) :
        w[(readU16 bs k h0 h1).toNat]'hrd = w.getD (is[k.toNat]'hk) 0 := by
      have a := usize_toNat_add_self k (by omega)
      have ab := usize_toNat_add_one (k + k) (by omega)
      have hv : (readU16 bs k h0 h1).toNat = is[k.toNat]'hk := by
        rw [readU16_toNat bs k h0 h1 a (by omega), hmatch k.toNat hk]
      simp only [Array.getD_eq_getD_getElem?, hv, Array.getElem?_eq_getElem (by omega : is[k.toNat]'hk < w.size), Option.getD_some]
    have ht : is.toList.take i.toNat =
        is.toList.take (i - 1 - 1 - 1 - 1).toNat ++
        [is[(i - 1 - 1 - 1 - 1).toNat]'(by omega), is[(i - 1 - 1 - 1).toNat]'(by omega),
         is[(i - 1 - 1).toNat]'(by omega), is[(i - 1).toNat]'(by omega)] := by
      have t1 := hstep (i - 1).toNat (by omega)
      have t2 := hstep (i - 1 - 1).toNat (by omega)
      have t3 := hstep (i - 1 - 1 - 1).toNat (by omega)
      have t4 := hstep (i - 1 - 1 - 1 - 1).toNat (by omega)
      conv_lhs => rw [show i.toNat = (i - 1).toNat + 1 by omega]
      rw [t1]
      conv_lhs => arg 1; rw [show (i - 1).toNat = (i - 1 - 1).toNat + 1 by omega]
      rw [t2]
      conv_lhs => arg 1; arg 1; rw [show (i - 1 - 1).toNat = (i - 1 - 1 - 1).toNat + 1 by omega]
      rw [t3]
      conv_lhs => arg 1; arg 1; arg 1; rw [show (i - 1 - 1 - 1).toNat = (i - 1 - 1 - 1 - 1).toNat + 1 by omega]
      rw [t4]; simp [List.append_assoc]
    dsimp only
    refine congrArg (fun v : FE2 => consume w code v.re.val v.im.val 0 0) ?_
    rw [ht, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hget (i - 1) (by omega), hget (i - 1 - 1) (by omega),
      hget (i - 1 - 1 - 1) (by omega), hget (i - 1 - 1 - 1 - 1) (by omega)]
    have hadd (a b c d e : FE2) :
        (⟨⟨a.re.val ^^^ b.re.val ^^^ c.re.val ^^^ d.re.val ^^^ e.re.val⟩,
          ⟨a.im.val ^^^ b.im.val ^^^ c.im.val ^^^ d.im.val ^^^ e.im.val⟩⟩ : FE2) =
        a + b + c + d + e := rfl
    rw [hadd ⟨⟨r⟩, ⟨im⟩⟩]; abel
  · split
    · subst i; simp
    · rename_i h
      have pos : 1 ≤ i.toNat := Nat.pos_of_ne_zero (by
        intro hx; exact h (USize.toNat_inj.mp (by simpa using hx)))
      have eq := usize_toNat_sub_one i pos
      dsimp only [Array.uget]
      rw [readUnits_eq code w hw is bs hsz hlen hmatch hok]
      have ht : is.toList.take i.toNat =
          is.toList.take (i - 1).toNat ++ [is[(i - 1).toNat]] := by
        conv_lhs => rw [show i.toNat = (i - 1).toNat + 1 by omega]
        rw [List.take_succ_eq_append_getElem (by simp; omega), Array.getElem_toList]
      rw [ht, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hget1 (h0 : (i - 1 + (i - 1)).toNat < bs.size) (h1 : (i - 1 + (i - 1) + 1).toNat < bs.size)
          (hrd : (readU16 bs (i - 1) h0 h1).toNat < w.size) :
          w[(readU16 bs (i - 1) h0 h1).toNat]'hrd = w.getD (is[(i - 1).toNat]'(by omega)) 0 := by
        have a1 := usize_toNat_add_self (i - 1) (by omega)
        have a1b := usize_toNat_add_one ((i - 1) + (i - 1)) (by omega)
        have hv : (readU16 bs (i - 1) h0 h1).toNat = is[(i - 1).toNat]'(by omega) := by
          rw [readU16_toNat bs (i - 1) h0 h1 a1 (by omega), hmatch (i - 1).toNat (by omega)]
        simp only [Array.getD_eq_getD_getElem?, hv, Array.getElem?_eq_getElem (by omega : is[(i - 1).toNat]'(by omega) < w.size), Option.getD_some]
      rw [hget1, add_comm _ (w.getD (is[(i - 1).toNat]'(by omega)) 0), ← add_assoc]
      rfl
termination_by i.toNat

private def execute (w : @& Array FE2) (hw : 16384 ≤ w.size) (p : @& Pattern) : GatherFactor :=
  match p with
  | .unit pk =>
    xorLoop w hw pk.bs pk.len pk.hsz pk.hlen pk.hok
      (USize.ofNat pk.len) (by rw [usize_toNat_ofNat_lt _ (by have := pk.hlen; omega)]) 0 0
  | .planned pk code =>
    readUnits code w hw pk.bs pk.len pk.hsz pk.hlen pk.hok
      (USize.ofNat pk.len) (by rw [usize_toNat_ofNat_lt _ (by have := pk.hlen; omega)]) 0 0
  | .full a => evalLoPatGF w a

private theorem consumePattern (w : Array FE2) (p : LoPat2L) (hn : p.coeffGrps.size ≠ 0) :
    let v := sumXorIdx w p.unitIdx 0 0 0
    consume w (taps p.coeffGrps 0) v.re.val v.im.val 0 0 = prepareGatherFactor (evalLoPat w p) := by
  have heval : sumXorIdx w p.unitIdx 0 0 0 +
      (if p.coeffGrps.size = 0 then (0 : FE2)
       else (p.coeffGrps.toList.map fun cg => cg.1 * sumXorIdx w cg.2 0 0 0).sum) =
      evalLoPat w p := by
    unfold evalLoPat; dsimp only
    by_cases hg : p.coeffGrps.size = 0
    · simp [hg]
    · rw [ite_eq_right hg, ite_eq_right hg, sumArrU_eq]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun cg _ => ?_)
      obtain ⟨⟨r, im⟩, idxs⟩ := cg
      obtain ⟨rv⟩ := r; obtain ⟨iv⟩ := im
      dsimp only
      split
      · rename_i hi; subst hi
        split
        · rename_i hr; subst hr; rw [fin_ofE]; exact one_mul _
        · exact (fin_m2UK_eq rv _).symm
      · split
        · rename_i hx; obtain ⟨rfl, rfl⟩ := hx; rw [fin_ofE]; exact (KT.mX_eq _).symm
        · exact (fin_m2U_eq _ _).symm
  rw [ite_eq_right hn] at heval
  dsimp only
  rw [consume_eq, Lvm6.V.sumPow2GrpsGF_go w p.coeffGrps _ 0 _ _ _ _ rfl, List.drop_zero, reduce_lo, reduce_lo]
  exact congrArg prepareGatherFactor heval

private theorem execute_eq (w : Array FE2) (hw : 16384 ≤ w.size) (p : LoPat2L) :
    execute w hw (compilePattern p) = prepareGatherFactor (evalLoPat w p) := by
  unfold compilePattern
  split
  · rename_i h
    have hall : ∀ k (hk : k < p.unitIdx.size), p.unitIdx[k] < 16384 :=
      fun k hk => of_decide_eq_true (Array.all_eq_true.mp h.2.2 k hk)
    have hget := packU16_get p.unitIdx (fun k hk => by have := hall k hk; omega)
    dsimp only [execute]
    rw [loop_eq w hw p.unitIdx (packU16 p.unitIdx) (packU16_size p.unitIdx) h.2.1 hget,
      usize_toNat_ofNat_lt _ (by have := h.2.1; omega : p.unitIdx.size < 4294967296)]
    simp only [evalLoPat, h.1, ↓reduceIte, sumXorIdx_eq]
    simp [show (⟨⟨0⟩,⟨0⟩⟩ : FE2) = 0 from rfl]
    rw [List.take_of_length_le (by simp)]
  · split
    · rename_i b
      have hall : ∀ k (hk : k < p.unitIdx.size), p.unitIdx[k] < 16384 :=
        fun k hk => of_decide_eq_true (Array.all_eq_true.mp b.2.2 k hk)
      have hget := packU16_get p.unitIdx (fun k hk => by have := hall k hk; omega)
      have he := consumePattern w p b.1
      dsimp only [execute]
      rw [readUnits_eq _ w hw p.unitIdx (packU16 p.unitIdx) (packU16_size p.unitIdx) b.2.1 hget,
        usize_toNat_ofNat_lt _ (by have := b.2.1; omega : p.unitIdx.size < 4294967296)]
      rw [List.take_of_length_le (by simp), show (⟨⟨0⟩,⟨0⟩⟩ : FE2) = 0 from rfl, zero_add]
      rw [sumXorIdx_eq] at he
      exact he
    · exact evalLoPatGF_eq _ _

private def flags (ps : Array LoPat2L) := ps.map (compilePattern ∘ flatten)
private def fastLow (w : Array FE2) (ps : Array Pattern) (orig : Array LoPat2L) :=
  let t := pairs w ++ w
  if h : 16384 ≤ t.size then ps.map (execute t h)
  else buildLoVals w orig

private theorem shifted (w : Array FE2) (i : Nat) :
    (pairs w ++ w).getD (i+8192) 0 = w.getD i 0 := by
  have sz : (pairs w).size = 8192 := by simp [pairs]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by omega),sz]
  simp [Array.getD_eq_getD_getElem?]

private theorem combine_eq (w : Array FE2) (xs ys : List Nat)
    (hy : ∀ j ∈ ys, 0 < j ∧ j ≤ 8192) :
    ((combine xs ys).map fun i => (pairs w ++ w).getD i 0).sum =
      (xs.map fun i => w.getD i 0).sum +
      (ys.map fun i => (⟨0,1⟩ : FE2) * w.getD i 0).sum := by
  induction ys generalizing xs with
  | nil => simp only [combine,List.map_map,Function.comp_def,shifted,List.map_nil,List.sum_nil,add_zero]
  | cons j js ih =>
    have hj := hy j (by simp)
    have hjs := fun i (h : i ∈ js) => hy i (by simp [h])
    have hp : (pairs w ++ w).getD (j-1) 0 =
        w.getD (j-1) 0 + (⟨0,1⟩ : FE2) * w.getD j 0 := by
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_append_left (by simp [pairs]; omega)]
      simp [pairs,Array.getD_eq_getD_getElem?,show j-1 < 8192 by omega,
        show j-1+1=j by omega,KT.mX_eq]
    rw [combine]
    split
    · rename_i h
      have es := ((List.perm_cons_erase h).map (fun i => w.getD i 0)).sum_eq
      simp only [List.map_cons,List.sum_cons,ih _ hjs,hp,es]
      rw [add_assoc,add_assoc,add_left_comm ((⟨0,1⟩ : FE2) * w.getD j 0)]
    · simp only [List.map_cons,List.sum_cons,ih _ hjs,hp,shifted]
      rw [add_comm (w.getD (j-1) 0),add_assoc,← add_assoc (w.getD (j-1) 0),
        CharTwo.add_self_eq_zero,zero_add]
      ac_rfl

private theorem flatten_eq (w : Array FE2) (p : LoPat2L) :
    evalLoPat (pairs w ++ w) (flatten p) = evalLoPat w p := by
  unfold flatten
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq,Array.all_eq_true] at h
    rw [evalLoPat_eq,evalLoPat_eq]
    unfold LoPat2L.ents
    rw [h.1.2]
    simp only [List.flatMap_nil,
      List.append_nil,List.flatMap_cons,List.map_append,List.map_map,
      List.sum_append,Function.comp_def,one_mul]
    apply combine_eq
    intro j hj
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hj
    rw [← e,Array.getElem_toList]
    exact h.2 i (by simpa using hi)
  · simp only [evalLoPat_eq,LoPat2L.ents,Array.toList_map,List.map_append,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,shifted]

private theorem fastLow_eq (w : Array FE2) (ps : Array LoPat2L) :
    fastLow w (flags ps) ps = buildLoVals w ps := by
  unfold fastLow flags
  dsimp only
  split
  · rw [Array.map_map,buildLoVals_eq]
    apply Array.ext (by simp)
    intro i hi hj
    rw [Array.getElem_map,Array.getElem_ofFn]
    simp only [Function.comp_apply,execute_eq,flatten_eq]
  · rfl

/-! ### `ByteArray` packed `UInt16` pair arrays for BOTH `evalGroup` AND `changesFast`! -/

private def packPairsU16Go (ps : Array (Nat × Nat)) (i : Nat) (acc : ByteArray) : ByteArray :=
  if h : i < ps.size then
    let p := ps[i]
    let acc' := (((acc.push (UInt8.ofNat (p.1 % 256))).push (UInt8.ofNat (p.1 / 256))).push
                  (UInt8.ofNat (p.2 % 256))).push (UInt8.ofNat (p.2 / 256))
    packPairsU16Go ps (i + 1) acc'
  else acc
termination_by ps.size - i

private def packPairsU16 (ps : Array (Nat × Nat)) : ByteArray :=
  packPairsU16Go ps 0 ByteArray.empty

private theorem packPairsU16Go_size (ps : Array (Nat × Nat)) :
    ∀ (d i : Nat) (acc : ByteArray), ps.size - i = d → i ≤ ps.size → acc.size = 4 * i →
      (packPairsU16Go ps i acc).size = 4 * ps.size := by
  intro d
  induction d with
  | zero =>
    intro i acc hd hi hsz
    rw [packPairsU16Go, dite_eq_right (by omega)]; omega
  | succ d ih =>
    intro i acc hd hi hsz
    rw [packPairsU16Go, dite_eq_left (by omega)]
    exact ih (i + 1) _ (by omega) (by omega) (by simp [ByteArray.size_push, hsz]; omega)

private theorem packPairsU16_size (ps : Array (Nat × Nat)) : (packPairsU16 ps).size = 4 * ps.size :=
  packPairsU16Go_size ps ps.size 0 ByteArray.empty (Nat.sub_zero _) (Nat.zero_le _) rfl

private theorem packPairsU16Go_get (ps : Array (Nat × Nat))
    (hok : ∀ k (hk : k < ps.size), ps[k].1 < 65536 ∧ ps[k].2 < 65536) :
    ∀ (d i : Nat) (acc : ByteArray), ps.size - i = d → (hi : i ≤ ps.size) → acc.size = 4 * i →
      (∀ k (hk : k < i),
        (acc.data.getD (4 * k) 0).toNat + 256 * (acc.data.getD (4 * k + 1) 0).toNat = (ps[k]'(by omega)).1 ∧
        (acc.data.getD (4 * k + 2) 0).toNat + 256 * (acc.data.getD (4 * k + 3) 0).toNat = (ps[k]'(by omega)).2) →
      ∀ k (hk : k < ps.size),
        ((packPairsU16Go ps i acc).data.getD (4 * k) 0).toNat +
          256 * ((packPairsU16Go ps i acc).data.getD (4 * k + 1) 0).toNat = (ps[k]'hk).1 ∧
        ((packPairsU16Go ps i acc).data.getD (4 * k + 2) 0).toNat +
          256 * ((packPairsU16Go ps i acc).data.getD (4 * k + 3) 0).toNat = (ps[k]'hk).2 := by
  intro d
  induction d with
  | zero =>
    intro i acc hd hi hsz hinv k hk
    rw [packPairsU16Go, dite_eq_right (by omega)]
    exact hinv k (by omega)
  | succ d ih =>
    intro i acc hd hi hsz hinv
    have hlt : i < ps.size := by omega
    rw [packPairsU16Go, dite_eq_left hlt]
    set v1 := (ps[i]'hlt).1
    set v2 := (ps[i]'hlt).2
    have hv := hok i hlt
    set b0 := UInt8.ofNat (v1 % 256)
    set b1 := UInt8.ofNat (v1 / 256)
    set b2 := UInt8.ofNat (v2 % 256)
    set b3 := UInt8.ofNat (v2 / 256)
    set a1 := acc.push b0
    set a2 := a1.push b1
    set a3 := a2.push b2
    set a4 := a3.push b3
    have hs1 : a1.size = 4 * i + 1 := by simp [a1, ByteArray.size_push, hsz]
    have hs2 : a2.size = 4 * i + 2 := by simp [a2, ByteArray.size_push, hs1]
    have hs3 : a3.size = 4 * i + 3 := by simp [a3, ByteArray.size_push, hs2]
    have hs4 : a4.size = 4 * (i + 1) := by simp [a4, ByteArray.size_push, hs3]; omega
    apply ih (i + 1) a4 (by omega) (by omega) hs4
    intro k hk
    by_cases hki : k < i
    · have g (off : Nat) (ho : off < 4) : a4.data.getD (4 * k + off) 0 = acc.data.getD (4 * k + off) 0 := by
        rw [show a4 = a3.push b3 from rfl, ba_data_push_lt a3 b3 _ (by omega),
          show a3 = a2.push b2 from rfl, ba_data_push_lt a2 b2 _ (by omega),
          show a2 = a1.push b1 from rfl, ba_data_push_lt a1 b1 _ (by omega),
          show a1 = acc.push b0 from rfl, ba_data_push_lt acc b0 _ (by omega)]
      have h0 := g 0 (by decide); have h1 := g 1 (by decide)
      have h2 := g 2 (by decide); have h3 := g 3 (by decide)
      simp only [Nat.add_zero] at h0
      rw [h0, h1, h2, h3]; exact hinv k hki
    · have hke : k = i := by omega
      subst hke
      have h0 : a4.data.getD (4 * k) 0 = b0 := by
        rw [show a4 = a3.push b3 from rfl, ba_data_push_lt a3 b3 _ (by omega),
          show a3 = a2.push b2 from rfl, ba_data_push_lt a2 b2 _ (by omega),
          show a2 = a1.push b1 from rfl, ba_data_push_lt a1 b1 _ (by omega),
          show 4 * k = acc.size by omega, show a1 = acc.push b0 from rfl, ba_data_push_eq acc b0]
      have h1 : a4.data.getD (4 * k + 1) 0 = b1 := by
        rw [show a4 = a3.push b3 from rfl, ba_data_push_lt a3 b3 _ (by omega),
          show a3 = a2.push b2 from rfl, ba_data_push_lt a2 b2 _ (by omega),
          show 4 * k + 1 = a1.size by omega, show a2 = a1.push b1 from rfl, ba_data_push_eq a1 b1]
      have h2 : a4.data.getD (4 * k + 2) 0 = b2 := by
        rw [show a4 = a3.push b3 from rfl, ba_data_push_lt a3 b3 _ (by omega),
          show 4 * k + 2 = a2.size by omega, show a3 = a2.push b2 from rfl, ba_data_push_eq a2 b2]
      have h3 : a4.data.getD (4 * k + 3) 0 = b3 := by
        rw [show 4 * k + 3 = a3.size by omega, show a4 = a3.push b3 from rfl, ba_data_push_eq a3 b3]
      rw [h0, h1, h2, h3]
      have hb0 : b0.toNat = v1 % 256 := by simp [b0, Nat.mod_eq_of_lt (Nat.mod_lt v1 (show 0 < 256 by decide))]
      have hb1 : b1.toNat = v1 / 256 := by simp [b1, Nat.mod_eq_of_lt (show v1 / 256 < 256 by omega)]
      have hb2 : b2.toNat = v2 % 256 := by simp [b2, Nat.mod_eq_of_lt (Nat.mod_lt v2 (show 0 < 256 by decide))]
      have hb3 : b3.toNat = v2 / 256 := by simp [b3, Nat.mod_eq_of_lt (show v2 / 256 < 256 by omega)]
      rw [hb0, hb1, hb2, hb3]; exact ⟨by omega, by omega⟩

private theorem packPairsU16_get (ps : Array (Nat × Nat))
    (hok : ∀ k (hk : k < ps.size), ps[k].1 < 65536 ∧ ps[k].2 < 65536) :
    ∀ k (hk : k < ps.size),
      ((packPairsU16 ps).data.getD (4 * k) 0).toNat + 256 * ((packPairsU16 ps).data.getD (4 * k + 1) 0).toNat = (ps[k]'hk).1 ∧
      ((packPairsU16 ps).data.getD (4 * k + 2) 0).toNat + 256 * ((packPairsU16 ps).data.getD (4 * k + 3) 0).toNat = (ps[k]'hk).2 :=
  packPairsU16Go_get ps hok ps.size 0 ByteArray.empty (Nat.sub_zero _) (Nat.zero_le _)
    rfl (fun _ h => by omega)

private theorem arr_getD_of_lt {α : Type} (a : Array α) (d : α) (j k : Nat) (heq : j = k) (hk : k < a.size) :
    a[j]'(by omega) = a.getD k d := by
  subst heq; simp [Array.getD_eq_getD_getElem?, hk]

private theorem arr_getD_of_ge {α : Type} (a : Array α) (d : α) (k : Nat) (hk : ¬ k < a.size) :
    a.getD k d = d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hk)]; rfl

private theorem and511_lt_sm (n : Nat) : n &&& 511 < 512 := by
  have h : n &&& 511 = n % 512 := by
    change n &&& (2 ^ 9 - 1) = n % 2 ^ 9; exact Nat.and_two_pow_sub_one_eq_mod n 9
  rw [h]; exact Nat.mod_lt n (by decide)

/-- Zero-call, zero-branch `ByteArray` `UInt16`-pair dot product loop for `evalGroup`! -/
private def evalGroupPairsGo (wMidP loVals : @& Array GatherFactor)
    (hw : 512 ≤ wMidP.size) (loSz : USize) (hloSz : loSz = USize.ofNat loVals.size)
    (hLS : loVals.size < 1073741824)
    (bs : @& ByteArray) (len : Nat) (hsz : bs.size = 4 * len) (hlen : len < 268435456)
    (hlo : ∀ k < len, (bs.data.getD (4 * k) 0).toNat + 256 * (bs.data.getD (4 * k + 1) 0).toNat < 512)
    (i rem : USize) (hrem : i.toNat + rem.toNat ≤ len)
    (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if h0r : rem == 0 then
    U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    have hk0 : (i + i).toNat = 2 * i.toNat := usize_toNat_add_self i (by omega)
    have hk1 : (i + i + 1).toNat = 2 * i.toNat + 1 := by
      have := usize_toNat_add_one (i + i) (by omega); omega
    have a0 := usize_toNat_add_self (i + i) (by omega)
    have a0b := usize_toNat_add_one ((i + i) + (i + i)) (by omega)
    have a1 := usize_toNat_add_self (i + i + 1) (by omega)
    have a1b := usize_toNat_add_one ((i + i + 1) + (i + i + 1)) (by omega)
    let loU := readU16 bs (i + i) (by omega) (by omega)
    let hiU := readU16 bs (i + i + 1) (by omega) (by omega)
    if hhi : hiU < loSz then
      have haU : loU.toNat < wMidP.size := by
        rw [readU16_toNat bs (i + i) _ _ a0 (by omega)]
        have := hlo i.toNat (by omega)
        simp only [hk0, show 2 * (2 * i.toNat) = 4 * i.toNat by omega] at *
        omega
      have hbU : hiU.toNat < loVals.size := by
        have h1 := USize.lt_iff_toNat_lt.mp hhi
        rw [hloSz, usize_toNat_ofNat_lt loVals.size (by omega)] at h1; exact h1
      let a := wMidP.uget loU haU
      let b := loVals.uget hiU hbU
      evalGroupPairsGo wMidP loVals hw loSz hloSz hLS bs len hsz hlen hlo (i + 1) (rem - 1) (by omega)
        (l0 ^^^ bmul64 a.re b.re) (l1 ^^^ bmul64 a.im b.im) (lm ^^^ bmul64 a.mix b.mix)
        (h0 ^^^ bmul64 a.reversedRe b.reversedRe) (h1 ^^^ bmul64 a.reversedIm b.reversedIm)
        (hm ^^^ bmul64 a.reversedMix b.reversedMix)
    else
      evalGroupPairsGo wMidP loVals hw loSz hloSz hLS bs len hsz hlen hlo (i + 1) (rem - 1) (by omega)
        l0 l1 lm h0 h1 hm
termination_by rem.toNat

private theorem evalGroupPairsGo_eq (wMidP loVals : Array GatherFactor)
    (hw : 512 ≤ wMidP.size) (loSz : USize) (hloSz : loSz = USize.ofNat loVals.size)
    (hLS : loVals.size < 1073741824) (ms : Array Nat)
    (bs : ByteArray) (hsz : bs.size = 4 * ms.size) (hlen : ms.size < 268435456)
    (hmatch : ∀ k (hk : k < ms.size),
      (bs.data.getD (4 * k) 0).toNat + 256 * (bs.data.getD (4 * k + 1) 0).toNat = ms[k]'hk &&& 511 ∧
      (bs.data.getD (4 * k + 2) 0).toNat + 256 * (bs.data.getD (4 * k + 3) 0).toNat = ms[k]'hk >>> 9)
    (hlo : ∀ k < ms.size, (bs.data.getD (4 * k) 0).toNat + 256 * (bs.data.getD (4 * k + 1) 0).toNat < 512) :
    ∀ (d : Nat) (i rem : USize) (hrem : i.toNat + rem.toNat ≤ ms.size)
      (l0 l1 lm h0 h1 hm : UInt64), rem.toNat = d →
      evalGroupPairsGo wMidP loVals hw loSz hloSz hLS bs ms.size hsz hlen hlo i rem hrem l0 l1 lm h0 h1 hm =
        (U6.mk l0 l1 lm h0 h1 hm).fin +
          ((List.range' i.toNat rem.toNat).map fun idx =>
            let pk := ms.getD idx 0
            (multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)).fin).sum := by
  intro d
  induction d with
  | zero =>
    intro i rem hrem l0 l1 lm h0 h1 hm hd
    have hz : (rem == 0) = true := beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; exact hd))
    rw [evalGroupPairsGo, dite_eq_left hz, hd, List.range'_zero, List.map_nil, List.sum_nil, add_zero]
  | succ d ih =>
    intro i rem hrem l0 l1 lm h0 h1 hm hd
    have hz : ¬ (rem == 0) = true := by
      intro h; have := congrArg USize.toNat (beq_iff_eq.mp h); rw [USize.toNat_zero] at this; omega
    have hrem1 : 1 ≤ rem.toNat := by omega
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = d := by rw [usize_toNat_sub_one rem hrem1]; omega
    rw [evalGroupPairsGo, dite_eq_right hz]
    dsimp only [Array.uget]
    have hms : ms[i.toNat]'(by omega) = ms.getD i.toNat 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show i.toNat < ms.size by omega)]
    have hrange : (List.range' i.toNat rem.toNat).map (fun idx =>
        let pk := ms.getD idx 0
        (multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)).fin) =
      (multiplyGatherFactors (wMidP.getD (ms.getD i.toNat 0 &&& 511) defaultGF)
        (loVals.getD (ms.getD i.toNat 0 >>> 9) defaultGF)).fin ::
      ((List.range' (i + 1).toNat (rem - 1).toNat).map fun idx =>
        let pk := ms.getD idx 0
        (multiplyGatherFactors (wMidP.getD (pk &&& 511) defaultGF) (loVals.getD (pk >>> 9) defaultGF)).fin) := by
      rw [hd, List.range'_succ, List.map_cons, hi1, hrm1]
    rw [hrange, List.sum_cons]
    have hk0 : (i + i).toNat = 2 * i.toNat := usize_toNat_add_self i (by omega)
    have hk1 : (i + i + 1).toNat = 2 * i.toNat + 1 := by
      have := usize_toNat_add_one (i + i) (by omega); omega
    have a0 := usize_toNat_add_self (i + i) (by omega)
    have a0b := usize_toNat_add_one ((i + i) + (i + i)) (by omega)
    have a1 := usize_toNat_add_self (i + i + 1) (by omega)
    have a1b := usize_toNat_add_one ((i + i + 1) + (i + i + 1)) (by omega)
    have hloU_eq : (readU16 bs (i + i) (by omega) (by omega)).toNat = ms.getD i.toNat 0 &&& 511 := by
      rw [readU16_toNat bs (i + i) _ _ a0 (by omega), ← hms]
      simpa [hk0, show 2 * (2 * i.toNat) = 4 * i.toNat by omega] using (hmatch i.toNat (by omega)).1
    have hhiU_eq : (readU16 bs (i + i + 1) (by omega) (by omega)).toNat = ms.getD i.toNat 0 >>> 9 := by
      rw [readU16_toNat bs (i + i + 1) _ _ a1 (by omega), ← hms]
      simpa [hk1, show 2 * (2 * i.toNat + 1) = 4 * i.toNat + 2 by omega,
        show 2 * (2 * i.toNat + 1) + 1 = 4 * i.toNat + 3 by omega] using (hmatch i.toNat (by omega)).2
    have hcmp : (readU16 bs (i + i + 1) (by omega) (by omega) < loSz) ↔ (ms.getD i.toNat 0 >>> 9 < loVals.size) := by
      rw [USize.lt_iff_toNat_lt, hhiU_eq, hloSz, usize_toNat_ofNat_lt loVals.size (by omega)]
    by_cases hhi : ms.getD i.toNat 0 >>> 9 < loVals.size
    · rw [dite_eq_left (hcmp.mpr hhi), ih (i + 1) (rem - 1) (by omega) _ _ _ _ _ _ hrm1]
      have ha : wMidP[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by
          rw [hloU_eq]; exact Nat.lt_of_lt_of_le (and511_lt_sm _) hw) = wMidP.getD (ms.getD i.toNat 0 &&& 511) defaultGF :=
        arr_getD_of_lt wMidP defaultGF _ _ hloU_eq (Nat.lt_of_lt_of_le (and511_lt_sm _) hw)
      have hb : loVals[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by rw [hhiU_eq]; exact hhi) =
          loVals.getD (ms.getD i.toNat 0 >>> 9) defaultGF :=
        arr_getD_of_lt loVals defaultGF _ _ hhiU_eq hhi
      have hstep : (U6.mk (l0 ^^^ bmul64 (wMidP[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by rw [hloU_eq]; exact Nat.lt_of_lt_of_le (and511_lt_sm _) hw)).re (loVals[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by rw [hhiU_eq]; exact hhi)).re)
                          (l1 ^^^ bmul64 (wMidP[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by rw [hloU_eq]; exact Nat.lt_of_lt_of_le (and511_lt_sm _) hw)).im (loVals[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by rw [hhiU_eq]; exact hhi)).im)
                          (lm ^^^ bmul64 (wMidP[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by rw [hloU_eq]; exact Nat.lt_of_lt_of_le (and511_lt_sm _) hw)).mix (loVals[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by rw [hhiU_eq]; exact hhi)).mix)
                          (h0 ^^^ bmul64 (wMidP[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by rw [hloU_eq]; exact Nat.lt_of_lt_of_le (and511_lt_sm _) hw)).reversedRe (loVals[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by rw [hhiU_eq]; exact hhi)).reversedRe)
                          (h1 ^^^ bmul64 (wMidP[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by rw [hloU_eq]; exact Nat.lt_of_lt_of_le (and511_lt_sm _) hw)).reversedIm (loVals[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by rw [hhiU_eq]; exact hhi)).reversedIm)
                          (hm ^^^ bmul64 (wMidP[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by rw [hloU_eq]; exact Nat.lt_of_lt_of_le (and511_lt_sm _) hw)).reversedMix (loVals[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by rw [hhiU_eq]; exact hhi)).reversedMix)).fin =
          (U6.mk l0 l1 lm h0 h1 hm).fin +
            (multiplyGatherFactors (wMidP.getD (ms.getD i.toNat 0 &&& 511) defaultGF)
              (loVals.getD (ms.getD i.toNat 0 >>> 9) defaultGF)).fin := by
        rw [← ha, ← hb, ← fin_add]; rfl
      rw [hstep, add_assoc]
    · rw [dite_eq_right (fun hn => hhi (hcmp.mp hn)), ih (i + 1) (rem - 1) (by omega) _ _ _ _ _ _ hrm1]
      have hb : loVals.getD (ms.getD i.toNat 0 >>> 9) defaultGF = defaultGF :=
        arr_getD_of_ge loVals defaultGF _ hhi
      rw [hb, Lvm6.V.mulGF_default_right, fin_zero, zero_add]

private inductive PackedGrp where
  | pairs (bs : ByteArray) (len : Nat) (hsz : bs.size = 4 * len) (hlen : len < 268435456)
      (hlo : ∀ k < len, (bs.data.getD (4 * k) 0).toNat + 256 * (bs.data.getD (4 * k + 1) 0).toNat < 512)
  | raw (ms : Array Nat)

private def compileGrp (ms : Array Nat) : PackedGrp :=
  if h : ms.size < 268435456 ∧ ms.all (fun pk => (pk >>> 9) < 65536) = true then
    let ps := ms.map fun pk => (pk &&& 511, pk >>> 9)
    have hps_sz : ps.size = ms.size := Array.size_map ..
    have hok : ∀ k (hk : k < ps.size), ps[k].1 < 65536 ∧ ps[k].2 < 65536 := by
      intro k hk
      have hkm : k < ms.size := by omega
      simp only [ps, Array.getElem_map]
      exact ⟨Nat.lt_trans (and511_lt_sm _) (by decide), of_decide_eq_true (Array.all_eq_true.mp h.2 k hkm)⟩
    .pairs (packPairsU16 ps) ms.size (by rw [packPairsU16_size, hps_sz]) h.1 fun k hk => by
      have h1 := (packPairsU16_get ps hok k (by omega)).1
      simp only [ps, Array.getElem_map] at h1
      rw [h1]; exact and511_lt_sm _
  else .raw ms

private def evalPackedGrp (wMidP loVals : @& Array GatherFactor) (hw : 512 ≤ wMidP.size)
    (loSz : USize) (hloSz : loSz = USize.ofNat loVals.size) (hLS : loVals.size < 1073741824)
    (g : @& PackedGrp) : FE2 :=
  match g with
  | .pairs bs len hsz hlen hlo =>
    have hrem : (0 : USize).toNat + (USize.ofNat len).toNat ≤ len := by
      rw [USize.toNat_zero, usize_toNat_ofNat_lt len (by omega), Nat.zero_add]
    evalGroupPairsGo wMidP loVals hw loSz hloSz hLS bs len hsz hlen hlo 0 (USize.ofNat len) hrem 0 0 0 0 0 0
  | .raw ms => evalGroup2LFast wMidP loVals hw ms

private theorem evalPackedGrp_eq (wMidP loVals : Array GatherFactor) (hw : 512 ≤ wMidP.size)
    (loSz : USize) (hloSz : loSz = USize.ofNat loVals.size) (hLS : loVals.size < 1073741824)
    (ms : Array Nat) :
    evalPackedGrp wMidP loVals hw loSz hloSz hLS (compileGrp ms) = evalGroup2LFast wMidP loVals hw ms := by
  unfold compileGrp
  split
  · rename_i h
    set ps := ms.map fun pk => (pk &&& 511, pk >>> 9)
    have hps_sz : ps.size = ms.size := Array.size_map ..
    have hok : ∀ k (hk : k < ps.size), ps[k].1 < 65536 ∧ ps[k].2 < 65536 := by
      intro k hk
      have hkm : k < ms.size := by omega
      simp only [ps, Array.getElem_map]
      exact ⟨Nat.lt_trans (and511_lt_sm _) (by decide), of_decide_eq_true (Array.all_eq_true.mp h.2 k hkm)⟩
    have hget := packPairsU16_get ps hok
    have hmatch : ∀ k (hk : k < ms.size),
        ((packPairsU16 ps).data.getD (4 * k) 0).toNat +
          256 * ((packPairsU16 ps).data.getD (4 * k + 1) 0).toNat = ms[k]'hk &&& 511 ∧
        ((packPairsU16 ps).data.getD (4 * k + 2) 0).toNat +
          256 * ((packPairsU16 ps).data.getD (4 * k + 3) 0).toNat = ms[k]'hk >>> 9 := by
      intro k hk
      have h2 := hget k (by omega)
      simpa only [ps, Array.getElem_map] using h2
    have hsz_u : (USize.ofNat ms.size).toNat = ms.size := usize_toNat_ofNat_lt ms.size (by omega)
    dsimp only [evalPackedGrp]
    rw [evalGroupPairsGo_eq wMidP loVals hw loSz hloSz hLS ms (packPairsU16 ps) (by rw [packPairsU16_size, hps_sz]) h.1 hmatch _
        ms.size 0 (USize.ofNat ms.size) _ 0 0 0 0 0 0 hsz_u,
      hsz_u, USize.toNat_zero, show U6.mk 0 0 0 0 0 0 = U6.zero from rfl, fin_zero, zero_add,
      Lvm6.V.evalGroup2LFast_eq, evalGroup2L, sumArrU_eq]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    have hj : j < ms.size := by simpa using hj2
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some, Array.getElem_toList]
  · rfl

private def packedPool : Array PackedGrp := Grid.productBank.pool.map compileGrp
private theorem packedPool_eq : packedPool = Grid.productBank.pool.map compileGrp := rfl

private def packedGrpMid : Array PackedGrp := Grid.localCache.plan.grpMid.map compileGrp
private theorem packedGrpMid_eq : packedGrpMid = Grid.localCache.plan.grpMid.map compileGrp := rfl

@[inline] private def atGroupFast {groups : Array Products.Group} (bank : Products.Bank groups)
    (grpP : @& Array PackedGrp) (evalP : PackedGrp → FE2) (vals : @& Array FE2) (i : Nat) : FE2 :=
  let j := bank.slots.getD i bank.pool.size
  if h : j < vals.size then vals[j] else evalP (grpP.getD i (.raw #[]))

private theorem atGroupFast_eq {groups : Array Products.Group} (bank : Products.Bank groups)
    (grpP : Array PackedGrp) (hgrp : grpP = groups.map compileGrp)
    (evalP : PackedGrp → FE2) (f : Products.Group → FE2)
    (heval : ∀ ms, evalP (compileGrp ms) = f ms) (hraw : evalP (.raw #[]) = f #[])
    (vals : Array FE2) (i : Nat) :
    atGroupFast bank grpP evalP vals i = Products.atGroup bank f vals i := by
  unfold atGroupFast Products.atGroup
  dsimp only
  split
  · rfl
  · by_cases hi : i < groups.size
    · have h1 : grpP.getD i (.raw #[]) = compileGrp (groups[i]'hi) := by
        rw [hgrp, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi]; rfl
      have h2 : groups.getD i #[] = groups[i]'hi := by simp [Array.getD_eq_getD_getElem?, hi]
      rw [h1, h2, heval]
    · have h1 : grpP.getD i (.raw #[]) = .raw #[] := by
        rw [hgrp, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp; omega)]; rfl
      have h2 : groups.getD i #[] = #[] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
      rw [h1, h2, hraw]

@[specialize] private def evaluateFast (g : GK) (plan : GK2L) (bank : Products.Bank plan.grpMid)
    (poolP : Array PackedGrp) (_hp : poolP = bank.pool.map compileGrp)
    (grpP : Array PackedGrp) (_hgrp : grpP = plan.grpMid.map compileGrp)
    (fa xhi yhi : Nat → FE2) (wMidP loVals : Array GatherFactor) : FE2 :=
  if h : 512 ≤ wMidP.size ∧ loVals.size < 1073741824 then
    let loSz := USize.ofNat loVals.size
    let evalP := evalPackedGrp wMidP loVals h.1 loSz rfl h.2
    let vals := poolP.map evalP
    sumArrU g.rows fun r => m2U (mulE (fa r.2.1) (xhi (r.1 / 2 ^ g.l)))
      (sumU (fun h => m2U (yhi (g.gh.getD h 0)) (atGroupFast bank grpP evalP vals h)) r.2.2.1 r.2.2.2)
  else evalGK2LWithLoVals g plan fa xhi yhi wMidP loVals

private theorem evaluateFast_eq (g : GK) (plan : GK2L) (bank : Products.Bank plan.grpMid)
    (poolP : Array PackedGrp) (hp : poolP = bank.pool.map compileGrp)
    (grpP : Array PackedGrp) (hgrp : grpP = plan.grpMid.map compileGrp)
    (fa xhi yhi : Nat → FE2) (wMidP loVals : Array GatherFactor) :
    evaluateFast g plan bank poolP hp grpP hgrp fa xhi yhi wMidP loVals =
      Products.evaluate g plan bank fa xhi yhi wMidP loVals := by
  unfold evaluateFast Products.evaluate
  by_cases h1 : 512 ≤ wMidP.size
  · by_cases h2 : loVals.size < 1073741824
    · rw [dite_eq_left ⟨h1, h2⟩, dite_eq_left h1]
      dsimp only
      have hvals : poolP.map (evalPackedGrp wMidP loVals h1 (USize.ofNat loVals.size) rfl h2) =
          bank.pool.map (evalGroup2LFast wMidP loVals h1) := by
        rw [hp, Array.map_map]
        congr 1; funext ms; exact evalPackedGrp_eq wMidP loVals h1 (USize.ofNat loVals.size) rfl h2 ms
      rw [hvals]
      congr 1; funext r; congr 1
      congr 1; funext h; congr 1
      exact atGroupFast_eq bank grpP hgrp
        (evalPackedGrp wMidP loVals h1 (USize.ofNat loVals.size) rfl h2)
        (evalGroup2LFast wMidP loVals h1)
        (evalPackedGrp_eq wMidP loVals h1 (USize.ofNat loVals.size) rfl h2)
        rfl _ h
    · rw [dite_eq_right (fun h => h2 h.2), dite_eq_left h1]
      exact (Products.evaluate_eq g plan bank fa xhi yhi wMidP loVals).symm.trans (by
        unfold Products.evaluate; rw [dite_eq_left h1])
  · rw [dite_eq_right (fun h => h1 h.1), dite_eq_right h1]

private def high (r : List FE2) :=
  let p := r.drop 11
  (p, eqKernelAFB p)

private def lowFlags := flags Grid.localCache.plan.loPats

def direct (f : Nat → FE2) (m b : List FE2) :=
  let x := m.take 11
  let y := b.take 11
  let x7 := eqKernelAFB (x.take 7)
  let lo := mkWLo (prepareGather 128 (fun i => x7.getD i 0)) (eqKernelAFB (y.take 6))
  let mid := mkWMidP (eqKernelAFB (x.drop 7)) (eqKernelAFB (y.drop 6))
  let mx := high m
  let bys := high b
  let cache := Grid.localCache
  evaluateFast (cache.plain.gk.getD 0 default) cache.plan Grid.productBank packedPool packedPool_eq
    packedGrpMid packedGrpMid_eq f
    (cubeAt mx.1 mx.2) (cubeAt bys.1 bys.2) mid (fastLow lo lowFlags Grid.localCache.plan.loPats)

def base (g : FE2) (p : List FE2) :=
  if p.length = 41 ∧ Grid.localCache.plainOnly = true then
    let at4 : Array FE2 := #[1, g, g*g, g*g]
    direct (fun i => at4.getD (i%4) 0) (p.take 20) (p.drop 20)
  else Grid.localCache.oneLookup g p

theorem base_eq (g : FE2) (p : List FE2) : base g p = Packed674.Compact.eval g p := by
  unfold base direct Packed674.Compact.eval Matrix.Cache.direct Matrix.directGK
  split_ifs
  · dsimp only
    rw [evaluateFast_eq, lowFlags, fastLow_eq]
    rfl
  · rfl

structure Cell where
  o : Nat
  c : FE2
  i : Nat
  j : Nat
  k : Nat
  l : Nat

def cell (e : EntT) : Cell :=
  let n := e.x + 2^xVars * e.y
  ⟨e.o, e.c, n%1024, n/1024%1024, n/1024/1024%1024, n/1024/1024/1024%2048⟩

abbrev Key := Nat × FE2 × Nat × Nat
abbrev Low := Nat × Nat
abbrev Bucket := Key × List Low

def key (e : Cell) : Key := (e.o,e.c,e.j,e.l)

/-- Entries sharing the selector, coefficient and both high indices have
the same multiplier. Only the two low indices vary inside a bucket. -/
def insertCell (e : Cell) : List Bucket → List Bucket
  | [] => [(key e,[(e.i,e.k)])]
  | (u,us)::bs =>
    if key e = u then (u,(e.i,e.k)::us)::bs else (u,us)::insertCell e bs

def buckets (es : List EntT) := es.foldr (fun e => insertCell (cell e)) []

def packed := ((buckets checkedData.2).map fun b => (b.1,b.2.toArray)).toArray

def lowTerm (a c : Array FE2) (u : Low) := m2U (a.getD u.1 0) (c.getD u.2 0)

/-- Zero-call `ByteArray` `UInt16`-pair loop for `changesFast` buckets! -/
private def lowBucketLoop (aGF cGF : @& Array GatherFactor)
    (ha : 1024 ≤ aGF.size) (hc : 1024 ≤ cGF.size)
    (bs : @& ByteArray) (len : Nat) (hsz : bs.size = 4 * len) (hlen : len < 268435456)
    (hok : ∀ k < len,
      (bs.data.getD (4 * k) 0).toNat + 256 * (bs.data.getD (4 * k + 1) 0).toNat < 1024 ∧
      (bs.data.getD (4 * k + 2) 0).toNat + 256 * (bs.data.getD (4 * k + 3) 0).toNat < 1024)
    (i rem : USize) (hrem : i.toNat + rem.toNat ≤ len)
    (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if h0r : rem == 0 then
    U6.fin ⟨l0, l1, lm, h0, h1, hm⟩
  else
    have hrem1 : 1 ≤ rem.toNat := by
      by_contra hn; exact h0r (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = rem.toNat - 1 := usize_toNat_sub_one rem hrem1
    have hk0 : (i + i).toNat = 2 * i.toNat := usize_toNat_add_self i (by omega)
    have hk1 : (i + i + 1).toNat = 2 * i.toNat + 1 := by
      have := usize_toNat_add_one (i + i) (by omega); omega
    have a0 := usize_toNat_add_self (i + i) (by omega)
    have a0b := usize_toNat_add_one ((i + i) + (i + i)) (by omega)
    have a1 := usize_toNat_add_self (i + i + 1) (by omega)
    have a1b := usize_toNat_add_one ((i + i + 1) + (i + i + 1)) (by omega)
    let u1 := readU16 bs (i + i) (by omega) (by omega)
    let u2 := readU16 bs (i + i + 1) (by omega) (by omega)
    have hu1 : u1.toNat < aGF.size := by
      rw [readU16_toNat bs (i + i) _ _ a0 (by omega)]
      have := (hok i.toNat (by omega)).1
      simp only [hk0, show 2 * (2 * i.toNat) = 4 * i.toNat by omega] at *; omega
    have hu2 : u2.toNat < cGF.size := by
      rw [readU16_toNat bs (i + i + 1) _ _ a1 (by omega)]
      have := (hok i.toNat (by omega)).2
      rw [hk1, show 2 * (2 * i.toNat + 1) = 4 * i.toNat + 2 by omega,
        show 4 * i.toNat + 2 + 1 = 4 * i.toNat + 3 by omega]
      omega
    let a := aGF.uget u1 hu1
    let b := cGF.uget u2 hu2
    lowBucketLoop aGF cGF ha hc bs len hsz hlen hok (i + 1) (rem - 1) (by omega)
      (l0 ^^^ bmul64 a.re b.re) (l1 ^^^ bmul64 a.im b.im) (lm ^^^ bmul64 a.mix b.mix)
      (h0 ^^^ bmul64 a.reversedRe b.reversedRe) (h1 ^^^ bmul64 a.reversedIm b.reversedIm)
      (hm ^^^ bmul64 a.reversedMix b.reversedMix)
termination_by rem.toNat

private theorem lowBucketLoop_eq (a c : Array FE2) (aGF cGF : Array GatherFactor)
    (haGF : aGF = prepareGather 1024 fun i => a.getD i 0)
    (hcGF : cGF = prepareGather 1024 fun i => c.getD i 0)
    (ha : 1024 ≤ aGF.size) (hc : 1024 ≤ cGF.size)
    (us : Array Low) (bs : ByteArray) (hsz : bs.size = 4 * us.size) (hlen : us.size < 268435456)
    (hmatch : ∀ k (hk : k < us.size),
      (bs.data.getD (4 * k) 0).toNat + 256 * (bs.data.getD (4 * k + 1) 0).toNat = (us[k]'hk).1 ∧
      (bs.data.getD (4 * k + 2) 0).toNat + 256 * (bs.data.getD (4 * k + 3) 0).toNat = (us[k]'hk).2)
    (hok : ∀ k < us.size,
      (bs.data.getD (4 * k) 0).toNat + 256 * (bs.data.getD (4 * k + 1) 0).toNat < 1024 ∧
      (bs.data.getD (4 * k + 2) 0).toNat + 256 * (bs.data.getD (4 * k + 3) 0).toNat < 1024) :
    ∀ (d : Nat) (i rem : USize) (hrem : i.toNat + rem.toNat ≤ us.size)
      (l0 l1 lm h0 h1 hm : UInt64), rem.toNat = d →
      lowBucketLoop aGF cGF ha hc bs us.size hsz hlen hok i rem hrem l0 l1 lm h0 h1 hm =
        (U6.mk l0 l1 lm h0 h1 hm).fin +
          ((List.range' i.toNat rem.toNat).map fun idx => (lowTerm a c (us.getD idx (0, 0))).fin).sum := by
  intro d
  induction d with
  | zero =>
    intro i rem hrem l0 l1 lm h0 h1 hm hd
    have hz : (rem == 0) = true := beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; exact hd))
    rw [lowBucketLoop, dite_eq_left hz, hd, List.range'_zero, List.map_nil, List.sum_nil, add_zero]
  | succ d ih =>
    intro i rem hrem l0 l1 lm h0 h1 hm hd
    have hz : ¬ (rem == 0) = true := by
      intro h; have := congrArg USize.toNat (beq_iff_eq.mp h); rw [USize.toNat_zero] at this; omega
    have hrem1 : 1 ≤ rem.toNat := by omega
    have hi1 : (i + 1).toNat = i.toNat + 1 := usize_toNat_add_one i (by omega)
    have hrm1 : (rem - 1).toNat = d := by rw [usize_toNat_sub_one rem hrem1]; omega
    rw [lowBucketLoop, dite_eq_right hz]
    dsimp only [Array.uget]
    have hus : us[i.toNat]'(by omega) = us.getD i.toNat (0, 0) := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show i.toNat < us.size by omega)]
    have hrange : (List.range' i.toNat rem.toNat).map (fun idx => (lowTerm a c (us.getD idx (0, 0))).fin) =
      (lowTerm a c (us.getD i.toNat (0, 0))).fin ::
      ((List.range' (i + 1).toNat (rem - 1).toNat).map fun idx => (lowTerm a c (us.getD idx (0, 0))).fin) := by
      rw [hd, List.range'_succ, List.map_cons, hi1, hrm1]
    rw [hrange, List.sum_cons, ih (i + 1) (rem - 1) (by omega) _ _ _ _ _ _ hrm1]
    have hk0 : (i + i).toNat = 2 * i.toNat := usize_toNat_add_self i (by omega)
    have hk1 : (i + i + 1).toNat = 2 * i.toNat + 1 := by
      have := usize_toNat_add_one (i + i) (by omega); omega
    have a0 := usize_toNat_add_self (i + i) (by omega)
    have a0b := usize_toNat_add_one ((i + i) + (i + i)) (by omega)
    have a1 := usize_toNat_add_self (i + i + 1) (by omega)
    have a1b := usize_toNat_add_one ((i + i + 1) + (i + i + 1)) (by omega)
    have hu1_eq : (readU16 bs (i + i) (by omega) (by omega)).toNat = (us.getD i.toNat (0, 0)).1 := by
      rw [readU16_toNat bs (i + i) _ _ a0 (by omega), ← hus]
      simpa [hk0, show 2 * (2 * i.toNat) = 4 * i.toNat by omega] using (hmatch i.toNat (by omega)).1
    have hu2_eq : (readU16 bs (i + i + 1) (by omega) (by omega)).toNat = (us.getD i.toNat (0, 0)).2 := by
      rw [readU16_toNat bs (i + i + 1) _ _ a1 (by omega), ← hus, hk1,
        show 2 * (2 * i.toNat + 1) = 4 * i.toNat + 2 by omega,
        show 4 * i.toNat + 2 + 1 = 4 * i.toNat + 3 by omega]
      exact (hmatch i.toNat (by omega)).2
    have hlt1 : (us.getD i.toNat (0, 0)).1 < 1024 := by
      rw [← hu1_eq, readU16_toNat bs (i + i) _ _ a0 (by omega), hk0,
        show 2 * (2 * i.toNat) = 4 * i.toNat by omega]
      exact (hok i.toNat (by omega)).1
    have hlt2 : (us.getD i.toNat (0, 0)).2 < 1024 := by
      rw [← hu2_eq, readU16_toNat bs (i + i + 1) _ _ a1 (by omega), hk1,
        show 2 * (2 * i.toNat + 1) = 4 * i.toNat + 2 by omega,
        show 4 * i.toNat + 2 + 1 = 4 * i.toNat + 3 by omega]
      exact (hok i.toNat (by omega)).2
    have ha_get : aGF[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by omega) =
        prepareGatherFactor (a.getD (us.getD i.toNat (0, 0)).1 0) := by
      subst haGF; simp only [hu1_eq, prepareGather_eq_ofFn, Array.getElem_ofFn]
    have hc_get : cGF[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by omega) =
        prepareGatherFactor (c.getD (us.getD i.toNat (0, 0)).2 0) := by
      subst hcGF; simp only [hu2_eq, prepareGather_eq_ofFn, Array.getElem_ofFn]
    have hstep : (U6.mk (l0 ^^^ bmul64 (aGF[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by omega)).re (cGF[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by omega)).re)
                        (l1 ^^^ bmul64 (aGF[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by omega)).im (cGF[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by omega)).im)
                        (lm ^^^ bmul64 (aGF[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by omega)).mix (cGF[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by omega)).mix)
                        (h0 ^^^ bmul64 (aGF[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by omega)).reversedRe (cGF[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by omega)).reversedRe)
                        (h1 ^^^ bmul64 (aGF[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by omega)).reversedIm (cGF[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by omega)).reversedIm)
                        (hm ^^^ bmul64 (aGF[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by omega)).reversedMix (cGF[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by omega)).reversedMix)).fin =
        (U6.mk l0 l1 lm h0 h1 hm).fin + (lowTerm a c (us.getD i.toNat (0, 0))).fin := by
      have h1 : (multiplyGatherFactors (aGF[(readU16 bs (i + i) (by omega) (by omega)).toNat]'(by omega))
          (cGF[(readU16 bs (i + i + 1) (by omega) (by omega)).toNat]'(by omega))).fin =
          (lowTerm a c (us.getD i.toNat (0, 0))).fin := by
        rw [ha_get, hc_get, multiplyGatherFactors_eq]; rfl
      rw [← h1, ← fin_add]; rfl
    rw [hstep, add_assoc]

private structure PackedBucket where
  key : Key
  us : Array Low
  bs : ByteArray
  hsz : bs.size = 4 * us.size
  hlen : us.size < 268435456
  hmatch : ∀ k (hk : k < us.size),
    (bs.data.getD (4 * k) 0).toNat + 256 * (bs.data.getD (4 * k + 1) 0).toNat = (us[k]'hk).1 ∧
    (bs.data.getD (4 * k + 2) 0).toNat + 256 * (bs.data.getD (4 * k + 3) 0).toNat = (us[k]'hk).2
  hok : ∀ k < us.size,
    (bs.data.getD (4 * k) 0).toNat + 256 * (bs.data.getD (4 * k + 1) 0).toNat < 1024 ∧
    (bs.data.getD (4 * k + 2) 0).toNat + 256 * (bs.data.getD (4 * k + 3) 0).toNat < 1024

private def compileBucket (b : Bucket) : Option PackedBucket :=
  let us := b.2.toArray
  if h : us.size < 268435456 ∧ us.all (fun u => u.1 < 1024 && u.2 < 1024) = true then
    have hall : ∀ k (hk : k < us.size), (us[k]'hk).1 < 1024 ∧ (us[k]'hk).2 < 1024 := by
      intro k hk
      have := Array.all_eq_true.mp h.2 k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
    have hget := packPairsU16_get us (fun k hk => by have := hall k hk; exact ⟨by omega, by omega⟩)
    some ⟨b.1, us, packPairsU16 us, packPairsU16_size us, h.1, hget, fun k hk => by
      rw [(hget k hk).1, (hget k hk).2]; exact hall k hk⟩
  else none

private def packedBuckets : Array (Key × Array Low × Option PackedBucket) :=
  ((buckets checkedData.2).map fun b => (b.1, b.2.toArray, compileBucket b)).toArray

def multiplier (b d : Array FE2) (g gg : FE2) (u : Key) :=
  let w := if u.1 = 0 then 1 else if u.1 = 1 then g else gg
  mulE (mulE w u.2.1) (mulE (b.getD u.2.2.1 0) (d.getD u.2.2.2 0))

/-- On 41 coordinates the chunk lengths are 10/10/10/11. Accumulate
each bucket of low products with a single reduction using `ByteArray`-packed `UInt16` indices. -/
def changesFast (g : FE2) (p : List FE2) :=
  if p.length = 41 then
    let a := eqKernelAFB (p.take 10)
    let q := p.drop 10
    let b := eqKernelAFB (q.take 10)
    let r := q.drop 10
    let c := eqKernelAFB (r.take 10)
    let d := eqKernelAFB (r.drop 10)
    let aGF := prepareGather 1024 fun i => a.getD i 0
    let cGF := prepareGather 1024 fun i => c.getD i 0
    have ha : 1024 ≤ aGF.size := by dsimp only [aGF]; rw [prepareGather_eq_ofFn, Array.size_ofFn]
    have hc : 1024 ≤ cGF.size := by dsimp only [cGF]; rw [prepareGather_eq_ofFn, Array.size_ofFn]
    let gg := mulE g g
    sumArrU packedBuckets fun item =>
      let inner := match item.2.2 with
        | some pb =>
          have hrem : (0 : USize).toNat + (USize.ofNat pb.us.size).toNat ≤ pb.us.size := by
            rw [USize.toNat_zero, usize_toNat_ofNat_lt pb.us.size (by have := pb.hlen; omega), Nat.zero_add]
          lowBucketLoop aGF cGF ha hc pb.bs pb.us.size pb.hsz pb.hlen pb.hok 0 (USize.ofNat pb.us.size) hrem 0 0 0 0 0 0
        | none => sumArrU item.2.1 (lowTerm a c)
      m2U (multiplier b d g gg item.1) inner
  else changeEval checkedData.2 g p

def total (x : Key → FE2) (y : Low → FE2) (bs : List Bucket) :=
  (bs.map fun u => x u.1 * (u.2.map y).sum).sum

theorem insertCell_eq (e : Cell) (x : Key → FE2) (y : Low → FE2) (bs : List Bucket) :
    total x y (insertCell e bs) = x (key e) * y (e.i,e.k) + total x y bs := by
  induction bs with
  | nil => simp [total,insertCell]
  | cons u us ih =>
    obtain ⟨k,vs⟩ := u
    rw [insertCell]
    split
    · rename_i h; simp [total,h,mul_add,add_assoc]
    · simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih,add_left_comm]

theorem changesFast_eq (g : FE2) (p : List FE2) :
    changesFast g p = changeEval checkedData.2 g p := by
  unfold changesFast
  split
  · rename_i h
    let a := eqKernelAFB (p.take 10)
    let b := eqKernelAFB ((p.drop 10).take 10)
    let c := eqKernelAFB (((p.drop 10).drop 10).take 10)
    let d := eqKernelAFB (((p.drop 10).drop 10).drop 10)
    let x := multiplier b d g (mulE g g)
    let y := fun u => (lowTerm a c u).fin
    rw [changeEval_eq,sumArrU_eq]
    simp only [packedBuckets,List.toList_toArray,List.map_map,Function.comp_def,fin_m2U_eq]
    have hinner (bk : Bucket) :
        (match compileBucket bk with
         | some pb =>
           lowBucketLoop (prepareGather 1024 fun i => a.getD i 0) (prepareGather 1024 fun i => c.getD i 0)
             (by rw [prepareGather_eq_ofFn, Array.size_ofFn]) (by rw [prepareGather_eq_ofFn, Array.size_ofFn])
             pb.bs pb.us.size pb.hsz pb.hlen pb.hok 0 (USize.ofNat pb.us.size)
             (by rw [USize.toNat_zero, usize_toNat_ofNat_lt pb.us.size (by have := pb.hlen; omega), Nat.zero_add]) 0 0 0 0 0 0
         | none => sumArrU bk.2.toArray (lowTerm a c)) = (bk.2.map y).sum := by
      cases hcb : compileBucket bk with
      | none => dsimp only; rw [sumArrU_eq]
      | some pb =>
        dsimp only
        have hpu : pb.us = bk.2.toArray := by
          unfold compileBucket at hcb; dsimp only at hcb
          split at hcb
          · cases hcb; rfl
          · cases hcb
        have hsz_u : (USize.ofNat pb.us.size).toNat = pb.us.size :=
          usize_toNat_ofNat_lt pb.us.size (by have := pb.hlen; omega)
        rw [lowBucketLoop_eq a c _ _ rfl rfl _ _ pb.us pb.bs pb.hsz pb.hlen pb.hmatch pb.hok
            pb.us.size 0 (USize.ofNat pb.us.size) _ 0 0 0 0 0 0 hsz_u,
          hsz_u, USize.toNat_zero, show U6.mk 0 0 0 0 0 0 = U6.zero from rfl, fin_zero, zero_add]
        congr 1
        apply List.ext_getElem (by simp [hpu])
        intro j hj1 hj2
        have hj : j < pb.us.size := by simpa using hj1
        simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some, y]
        rw [show pb.us[j] = bk.2[j]'(by simpa [hpu] using hj) by simp [hpu]]
    have hmap : ((buckets checkedData.2).map fun bk => x bk.1 *
        (match compileBucket bk with
         | some pb =>
           lowBucketLoop (prepareGather 1024 fun i => a.getD i 0) (prepareGather 1024 fun i => c.getD i 0)
             (by rw [prepareGather_eq_ofFn, Array.size_ofFn]) (by rw [prepareGather_eq_ofFn, Array.size_ofFn])
             pb.bs pb.us.size pb.hsz pb.hlen pb.hok 0 (USize.ofNat pb.us.size)
             (by rw [USize.toNat_zero, usize_toNat_ofNat_lt pb.us.size (by have := pb.hlen; omega), Nat.zero_add]) 0 0 0 0 0 0
         | none => sumArrU bk.2.toArray (lowTerm a c))) =
        (buckets checkedData.2).map fun bk => x bk.1 * (bk.2.map y).sum :=
      List.map_congr_left fun bk _ => congrArg (x bk.1 * ·) (hinner bk)
    rw [hmap]
    change total x y (buckets checkedData.2) = _
    generalize checkedData.2 = es
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [show buckets (e::es) = insertCell (cell e) (buckets es) from rfl,insertCell_eq,ih]
      simp only [Grid.Compact.coefficient,List.foldr_cons]
      apply congrArg (· + _)
      rw [← prepare_ok 3 p]
      simp only [x,y,a,b,c,d,cell,key,multiplier,lowTerm,fin_m2U_eq,mulE_eq,
        prepare,applyChunks,chunk,List.length_take,List.length_drop,h,mul_one]
      ac_rfl
  · rfl

end MatrixSpeed

def fastMatrix (g : FE2) (p : List FE2) :=
  MatrixSpeed.base g p + MatrixSpeed.changesFast g p

theorem fastMatrix_eq (g : FE2) (p : List FE2) :
    fastMatrix g p = checkedMatrix g p := by rw [fastMatrix,MatrixSpeed.base_eq,MatrixSpeed.changesFast_eq,checkedMatrix]

end Packed674.Columns14.Internal
