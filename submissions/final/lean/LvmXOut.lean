import LvmXLayout
import RecursionFast.Library.WitnessSending
import PackedBundle0037
import PackedBundle0043
import LvmXLookup
import PackedBundle0172Part1
import Lvm6LeafTree
import Lvm6LeafBlock
import LvmMPXNtt
section
namespace Lvm.X
open RecursionFast Lvm
def wsAt (W : ℕ → Word) (u n : ℕ) : List Word := (List.range n).map fun j => W (u + j)
@[simp] theorem length_wsAt (W : ℕ → Word) (u n : ℕ) : (wsAt W u n).length = n := by simp [wsAt]
theorem wsAt_add (W : ℕ → Word) (u a b : ℕ) : wsAt W u (a + b) = wsAt W u a ++ wsAt W (u + a) b := by
  simp only [wsAt, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun j _ => by simp [Function.comp, Nat.add_assoc]
theorem wsAt_drop (W : ℕ → Word) (u a n : ℕ) : (wsAt W u n).drop a = wsAt W (u + a) (n - a) := by
  by_cases h : a ≤ n
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [wsAt_add, List.drop_left' (length_wsAt _ _ _), Nat.add_sub_cancel_left]
  · rw [List.drop_eq_nil_of_le (by simp; omega), show n - a = 0 by omega]; rfl
theorem wsAt_take (W : ℕ → Word) (u a n : ℕ) (h : a ≤ n) : (wsAt W u n).take a = wsAt W u a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wsAt_add, List.take_left' (length_wsAt _ _ _)]
theorem wordsBytes_append (a b : List Word) : wordsBytes (a ++ b) = wordsBytes a ++ wordsBytes b :=
  List.flatMap_append
theorem wordsBytes_drop (ws : List Word) (a : ℕ) : (wordsBytes ws).drop (8 * a) = wordsBytes (ws.drop a) := by
  induction ws generalizing a with
  | nil => simp [wordsBytes]
  | cons w ws ih =>
    cases a with
    | zero => rfl
    | succ a =>
      rw [show wordsBytes (w :: ws) = wordBytes w ++ wordsBytes ws from rfl,
        show 8 * (a + 1) = 8 + 8 * a by ring, ← List.drop_drop,
        List.drop_left' (wordBytes_length w), ih, List.drop_succ_cons]
theorem wordsBytes_take (ws : List Word) (a : ℕ) : (wordsBytes ws).take (8 * a) = wordsBytes (ws.take a) := by
  induction ws generalizing a with
  | nil => simp [wordsBytes]
  | cons w ws ih =>
    cases a with
    | zero => simp [wordsBytes]
    | succ a =>
      rw [show wordsBytes (w :: ws) = wordBytes w ++ wordsBytes ws from rfl,
        show 8 * (a + 1) = 8 + 8 * a by ring, List.take_append, List.take_of_length_le
          (by rw [wordBytes_length]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)), wordBytes_length, Nat.add_sub_cancel_left, ih,
        List.take_succ_cons]
      rfl
def bArr (l : List UInt8) : ByteArray := ⟨l.toArray⟩
@[simp] theorem bArr_data (l : List UInt8) : (bArr l).data.toList = l := rfl
@[simp] theorem bArr_size (l : List UInt8) : (bArr l).size = l.length := by simp [bArr, ByteArray.size]
def digW (ws : List Word) : Digest := Vector.ofFn fun i => (wordsBytes ws).getD i 0
theorem digW_toList {ws : List Word} (h : ws.length = 4) : (digW ws).toList = wordsBytes ws := by
  have hl : (wordsBytes ws).length = 32 := by rw [wordsBytes_length, h]
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  simp [digW, List.getElem?_eq_getElem h2]
theorem packBytes_digW {ws : List Word} (h : ws.length = 4) : packBytes (digW ws).toList = ws := by
  rw [digW_toList h, packBytes_wordsBytes]
def entAt (W : ℕ → Word) (u len : ℕ) : ByteArray × Digest :=
  (bArr (wordsBytes (wsAt W (u + 1) (len / 8))), digW (wsAt W (u + 1 + len / 8) 4))
def q0Ent (W : ℕ → Word) : ByteArray × Digest := (bArr ((wordBytes (W 1)).drop 1), digW (wsAt W 2 4))
def walk : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | u, len :: r => (u, len) :: walk (u + 5 + len / 8) r
theorem length_walk : ∀ (u : ℕ) (l : List ℕ), (walk u l).length = l.length
  | _, [] => rfl
  | u, _ :: r => by simp [walk, length_walk _ r]
def entW (W : ℕ → Word) (u len : ℕ) : List Word := toWord len :: wsAt W (u + 1) (len / 8 + 4)
theorem enc64_drop1 (n : ℕ) : (enc64 n).drop 1 = List.ofFn fun i : Fin 7 => (n / 256 / 256 ^ i.val).toUInt8 := by
  refine List.ext_getElem (by simp [enc64]) fun i h1 h2 => ?_
  simp only [enc64, List.getElem_drop, List.getElem_ofFn, Nat.div_div_eq_div_mul, ← pow_succ']
  congr 3; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
theorem sh8_bytes (x : Word) : toWord (ofLE ((wordBytes x).drop 1)) = x >>> 8 := by
  have hx := x.isLt
  rw [wordBytes, enc64_drop1, ofLE_ofFn]
  apply BitVec.eq_of_toNat_eq
  simp only [toWord, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega) : x.toNat / 256 % 256 ^ 7 < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat / 256 < 256 ^ 7)]
theorem entryWords_entAt (W : ℕ → Word) (u len : ℕ) (h : len % 8 = 0) :
    bytesWords (entAt W u len).1.data.toList ++ packBytes (entAt W u len).2.toList = entW W u len := by
  simp only [entAt, bytesWords, bArr_data, wordsBytes_length, length_wsAt, packBytes_wordsBytes,
    packBytes_digW (length_wsAt _ _ _), entW, List.cons_append]
  rw [wsAt_add, show 8 * (len / 8) = len by omega]
theorem entryWords_q0 (W : ℕ → Word) :
    bytesWords (q0Ent W).1.data.toList ++ packBytes (q0Ent W).2.toList =
      toWord 7 :: (W 1 >>> 8) :: wsAt W 2 4 := by
  have hl : ((wordBytes (W 1)).drop 1).length = 7 := by simp [wordBytes_length]
  simp only [q0Ent, bytesWords, bArr_data, hl, packBytes_digW (length_wsAt _ _ _), List.cons_append]
  congr 1
  rw [packBytes, hl]
  simp only [show (7 + 7) / 8 = 1 from rfl, List.range_one, List.map_cons, List.map_nil,
    Nat.mul_zero, List.drop_zero, List.take_of_length_le (by rw [hl]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega) : _ ≤ 8),
    sh8_bytes, List.singleton_append]
end Lvm.X
namespace Lvm.X
open RecursionFast Lvm
end Lvm.X
end
section
section
namespace Lvm.X
open RecursionFast
inductive Seg where
  | nil
  | cat (a b : Seg)
  | wd (x : Word)
  | cp (o n : ℕ)
  | rep (c s : ℕ) (body : Seg)
  | shw (o : ℕ)
  | sh8 (o : ℕ)
  | kite (a b : Seg)
  | sibc (o : ℕ)
def projectSiblingWord (j : Nat) (w : Word) : Word :=
  if j = 3 then Multiproof.TruncatedMerkle.wordLabel w else w
def segOut (W : ℕ → Word) (κ : Bool) : ℕ → Seg → List Word
  | _, .nil => []
  | b, .cat x y => segOut W κ b x ++ segOut W κ b y
  | _, .wd x => [x]
  | b, .cp o n => (List.range n).map fun j => W (b + o + j)
  | b, .rep c s x => (List.range c).flatMap fun j => segOut W κ (b + s * j) x
  | b, .shw o => [(W (b + o) >>> 8) + (W (b + o + 1) <<< 56)]
  | b, .sh8 o => [W (b + o) >>> 8]
  | b, .kite x y => if κ then segOut W κ b x else segOut W κ b y
  | b, .sibc o =>
    if (List.range 4).map (fun j => W (b + o + 1 + j)) = (List.range 4).map (fun j => projectSiblingWord j (W (b + o - 4 + j)))
    then (List.range 4).map (fun j => W (b + o + 5 + j))
    else (List.range 4).map (fun j => W (b + o + 1 + j))
def segLen (κ : Bool) : Seg → ℕ
  | .nil => 0
  | .cat x y => segLen κ x + segLen κ y
  | .wd _ | .shw _ | .sh8 _ => 1
  | .cp _ n => n
  | .rep c _ x => c * segLen κ x
  | .kite x y => if κ then segLen κ x else segLen κ y
  | .sibc _ => 4
theorem segOut_length (W : ℕ → Word) (κ : Bool) : ∀ (s : Seg) (b : ℕ),
    (segOut W κ b s).length = segLen κ s
  | .nil, _ => rfl
  | .cat x y, b => by simp [segOut, segLen, segOut_length W κ x, segOut_length W κ y]
  | .wd _, _ => rfl
  | .cp _ _, _ => by simp [segOut, segLen]
  | .rep c s x, b => by
    simp [segOut, segLen, List.length_flatMap, segOut_length W κ x]
  | .shw _, _ => rfl
  | .sh8 _, _ => rfl
  | .kite x y, b => by cases κ <;> simp [segOut, segLen, segOut_length W _ x, segOut_length W _ y]
  | .sibc o, b => by simp only [segOut, segLen]; split <;> simp
theorem flatMap_single {α β : Type} (l : List α) (f : α → β) : l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]
attribute [local irreducible] entryK storeM runPrims
  def oU : ℕ := 200
  def oR : ℕ := 201
  def oX : ℕ := 202
  def oAd : ℕ := 203
  def oT1 : ℕ := 204
  def oT2 : ℕ := 205
  def oT3 : ℕ := 206
  def oK : ℕ := 207
  def oY : ℕ := 208
  def oKF : ℕ := 209
  def oCp : ℕ := 210
  def oNp : ℕ := 211
  def oB2 : ℕ := 223
  def oFl : ℕ := 224
  def oCd (d : ℕ) : ℕ := 226 + 3 * d
  def oNd (d : ℕ) : ℕ := 227 + 3 * d
  def oBd (d : ℕ) : ℕ := 228 + 3 * d
structure AP where
  m1 : ℕ
  s3 : ℕ
  s4 : ℕ
  st : ℕ
def addrW (ap : AP) (R x : Word) : Word :=
  XOp.add.eval (XOp.add.eval (XOp.add.eval R
    (XOp.shl.eval (XOp.and.eval (XOp.shr.eval x (toWord 1)) (toWord ap.m1)) (toWord ap.st)))
    (XOp.shl.eval (XOp.shr.eval x (toWord ap.s3)) (toWord ap.s4))) (XOp.and.eval x 1)
def src (M : Mem) (ap : AP) (R : ℕ) (n : ℕ) : Word := rd M (addrW ap (toWord R) (toWord n)).toNat
def apC : AP := ⟨1099511627775, 63, 0, 1⟩
def ldPs (ap : AP) : List Prim :=
  [.const oK (toWord 1), .op .shr oT1 oU oK, .const oK (toWord ap.m1), .op .and oT1 oT1 oK,
   .const oK (toWord ap.st), .op .shl oT1 oT1 oK, .const oK (toWord ap.s3), .op .shr oT2 oU oK,
   .const oK (toWord ap.s4), .op .shl oT2 oT2 oK, .op .and oT3 oU cOne, .op .add oAd oR oT1,
   .op .add oAd oAd oT2, .op .add oAd oAd oT3]
def ldw (ap : AP) : XIR := .seq (.blk (ldPs ap)) (.load oX oAd)
def cpIR (ap : AP) (rb o n : ℕ) : XIR :=
  .seq (.blk [.const oK (toWord o), .op .add oU rb oK, .const oNp (toWord n)])
    (.loopK oCp oNp (toWord n) (.seq (ldw ap) (.seq (.out oX) (.blk [.op .add oU oU cOne]))))
def cmpMask (projected : Bool) : List Prim :=
  if projected then [.const oK (BitVec.ofNat 64 Multiproof.TruncatedMerkle.trimShift),
    .op .shr oY oY oK, .op .shl oY oY oK] else []
def cmpW (ap : AP) (rb oa ob : ℕ) (projected : Bool := false) : XIR :=
  .seq (.blk [.const oK (toWord oa), .op .add oU rb oK])
    (.seq (ldw ap) (.seq (.blk [.op .or oY oX oX, .const oK (toWord ob), .op .add oU rb oK])
      (.seq (ldw ap) (.blk (cmpMask projected ++ [.op .eq oB2 oX oY, .op .and oFl oFl oB2])))))
def sibcIR (ap : AP) (rb o : ℕ) : XIR :=
  .seq (.blk [.const oFl 1])
    (.seq (cmpW ap rb (o - 4) (o + 1)) (.seq (cmpW ap rb (o - 3) (o + 2))
      (.seq (cmpW ap rb (o - 2) (o + 3)) (.seq (cmpW ap rb (o - 1) (o + 4) true)
        (.ite oFl (cpIR ap rb (o + 5) 4) (cpIR ap rb (o + 1) 4))))))
def segIR (ap : AP) : ℕ → Seg → XIR
  | _, .nil => .blk []
  | d, .cat x y => .seq (segIR ap d x) (segIR ap d y)
  | _, .wd x => .seq (.blk [.const oX x]) (.out oX)
  | d, .cp o n => cpIR ap (oBd d) o n
  | d, .rep c s x => .seq (.blk [.op .or (oBd (d + 1)) (oBd d) (oBd d), .const (oNd d) (toWord c)])
      (.loopK (oCd d) (oNd d) (toWord c)
        (.seq (segIR ap (d + 1) x) (.blk [.const oK (toWord s), .op .add (oBd (d + 1)) (oBd (d + 1)) oK])))
  | d, .shw o => .seq (.blk [.const oK (toWord o), .op .add oU (oBd d) oK])
      (.seq (ldw ap) (.seq (.blk [.op .or oY oX oX, .op .add oU oU cOne]) (.seq (ldw ap)
        (.seq (.blk [.const oK (toWord 56), .op .shl oX oX oK, .const oK (toWord 8), .op .shr oY oY oK,
          .op .add oX oY oX])
          (.out oX)))))
  | d, .sh8 o => .seq (.blk [.const oK (toWord o), .op .add oU (oBd d) oK])
      (.seq (ldw ap) (.seq (.blk [.const oK (toWord 8), .op .shr oX oX oK]) (.out oX)))
  | d, .kite x y => .ite oKF (segIR ap d x) (segIR ap d y)
  | d, .sibc o => sibcIR ap (oBd d) o
def depthSeg : Seg → ℕ
  | .cat x y | .kite x y => max (depthSeg x) (depthSeg y)
  | .rep _ _ x => depthSeg x + 1
  | _ => 0
def okSeg : Seg → Bool
  | .cat x y | .kite x y => okSeg x && okSeg y
  | .rep c _ x => decide (c < 2 ^ 32) && okSeg x
  | .cp _ n => decide (n < 2 ^ 32)
  | .sibc o => decide (4 ≤ o)
  | _ => true
structure Ctx (M₀ : Mem) (R : ℕ) (κ : Bool) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M₀.size
  heap : ∀ y, regs ≤ y → rd s.M y = rd M₀ y
  r : rd s.M oR = toWord R
  k : rd s.M oKF = 0 ↔ κ = false
def Prot (d r : ℕ) : Prop := r = oR ∨ r = oKF ∨ (226 ≤ r ∧ r < 226 + 3 * d) ∨ r = 228 + 3 * d
def segCost : Seg → ℕ
  | .nil => 1
  | .cat x y => segCost x + segCost y + 1
  | .wd _ => 3
  | .cp _ n => 14 + 36 * n
  | .rep c _ x => 12 + c * (segCost x + 7)
  | .shw _ => 79
  | .sh8 _ => 39
  | .kite x y => max (segCost x) (segCost y) + 1
  | .sibc _ => 463
def segSize : Seg → ℕ
  | .nil => 1
  | .cat x y | .kite x y => segSize x + segSize y + 1
  | .wd _ => 3
  | .cp _ _ => 50
  | .rep _ _ x => segSize x + 19
  | .shw _ => 79
  | .sh8 _ => 39
  | .sibc _ => 405
def segOuts : Seg → ℕ
  | .nil => 0
  | .cat x y => segOuts x + segOuts y
  | .kite x y => max (segOuts x) (segOuts y)
  | .wd _ | .shw _ | .sh8 _ => 1
  | .cp _ n => n
  | .rep c _ x => c * segOuts x
  | .sibc _ => 4
theorem shr_toWordSg {a k : ℕ} (ha : a < 2 ^ 64) (hk : k < 64) :
    XOp.shr.eval (toWord a) (toWord k) = toWord (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_ushiftRight, toNat_toWord ha, toNat_toWord (by (clear * - hk; omega) : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk, toNat_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) ha),
    Nat.shiftRight_eq_div_pow]
theorem shl_toWordSg {a k : ℕ} (hk : k < 64) (hb : a * 2 ^ k < 2 ^ 64) :
    XOp.shl.eval (toWord a) (toWord k) = toWord (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  have ha : a < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hb
  rw [BitVec.toNat_shiftLeft, toNat_toWord ha, toNat_toWord (by (clear * - hk; omega) : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk, toNat_toWord hb, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb]
theorem and_one_toWordSg {a : ℕ} (ha : a < 2 ^ 64) :
    XOp.and.eval (toWord a) 1 = toWord (a % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_and, toNat_toWord ha, show (1 : Word).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, toNat_toWord (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - a; omega)))]
theorem and_mask_toWord {a m k : ℕ} (ha : a < 2 ^ 64) (hm : m + 1 = 2 ^ k) (hk : k ≤ 64) :
    XOp.and.eval (toWord a) (toWord m) = toWord (a % 2 ^ k) := by
  have hk' : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hk
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_and, toNat_toWord ha, toNat_toWord (by (clear * - hm hk'; omega)), show m = 2 ^ k - 1 by (clear * - hm hk'; omega),
    Nat.and_two_pow_sub_one_eq_mod, toNat_toWord (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hk')]
theorem toNat_toWord_le (n : ℕ) : (toWord n).toNat ≤ n := by
  simp only [toWord, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
theorem addrW_apC {R n : ℕ} (h : R + n < 2 ^ 40) : addrW apC (toWord R) (toWord n) = toWord (R + n) := by
  have hn : n < 2 ^ 64 := by (clear * - n R h; omega)
  have h2 : n / 2 ^ 1 < 2 ^ 64 := by (clear * - n R h hn; omega)
  have h3 : n / 2 ^ 1 % 2 ^ 40 = n / 2 ^ 1 := Nat.mod_eq_of_lt (by (clear * - n R h hn h2; omega))
  have h4 : n / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by (clear * - h hn; omega))
  simp only [addrW, apC]
  rw [shr_toWordSg hn (by norm_num), and_mask_toWord (k := 40) h2 (by norm_num) (by norm_num), h3,
    shl_toWordSg (by norm_num) (by (clear * - h hn h2; omega)), shr_toWordSg hn (by norm_num), h4,
    shl_toWordSg (by norm_num) (by norm_num), and_one_toWordSg hn, add_toWord, add_toWord, add_toWord]
  congr 1
  (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - R n; omega))
theorem src_apC (M : Mem) {R n : ℕ} (h : R + n < 2 ^ 40) : src M apC R n = rd M (R + n) := by
  rw [src, addrW_apC h, toNat_toWord (by (clear * - R n h; omega))]
theorem hA_apC {R : ℕ} (h1 : regs ≤ R) (h2 : R < 2 ^ 62) : ∀ x, regs ≤ (addrW apC (toWord R) x).toNat := by
  intro x
  have hR : (toWord R).toNat = R := toNat_toWord (by (clear * - h2; omega))
  have e1 : (XOp.shl.eval (XOp.and.eval (XOp.shr.eval x (toWord 1)) (toWord apC.m1)) (toWord apC.st)).toNat
      < 2 ^ 41 := by
    simp only [XOp.eval, apC, BitVec.toNat_shiftLeft, BitVec.toNat_and]
    have e : (toWord 1).toNat % 64 = 1 := rfl
    rw [e, Nat.shiftLeft_eq]
    have : ((x >>> 1).toNat &&& (toWord 1099511627775).toNat) ≤ 1099511627775 :=
      le_trans Nat.and_le_right (toNat_toWord_le _)
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by (clear * - this; omega))
  have e2 : (XOp.shl.eval (XOp.shr.eval x (toWord apC.s3)) (toWord apC.s4)).toNat ≤ 1 := by
    simp only [XOp.eval, apC, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
    have e : (toWord 63).toNat % 64 = 63 := rfl
    have e' : (toWord 0).toNat % 64 = 0 := rfl
    rw [e, e', Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow_zero, Nat.mul_one]
    have := x.isLt
    exact le_trans (Nat.mod_le _ _) (by (clear * - this; omega))
  have e3 : (XOp.and.eval x 1).toNat ≤ 1 := by
    simp only [XOp.eval, BitVec.toNat_and]
    exact Nat.and_le_right
  simp only [addrW]
  generalize XOp.shl.eval (XOp.and.eval (XOp.shr.eval x (toWord 1)) (toWord apC.m1)) (toWord apC.st) = A at e1
  generalize XOp.shl.eval (XOp.shr.eval x (toWord apC.s3)) (toWord apC.s4) = B at e2
  generalize XOp.and.eval x 1 = C at e3
  simp only [XOp.eval, BitVec.toNat_add, hR]
  simp only [regs] at h1 ⊢
  rw [Nat.mod_eq_of_lt (by (clear * - R A B C h1 h2 hR e1 e2 e3; omega)), Nat.mod_eq_of_lt (by (clear * - h1 h2 hR e1 e2; omega)), Nat.mod_eq_of_lt (by (clear * - h1 h2 hR e1; omega))]
  (clear * - R A B C h1 h2 hR e1 e2 e3; omega)
def wrL : XIR → List ℕ
  | .blk ps => ps.map Prim.dst
  | .load d _ | .input d _ => [d]
  | .store .. => [cTmp]
  | .out _ => []
  | .seq p q | .ite _ p q => wrL p ++ wrL q
  | .loopK c _ _ b => c :: cTmp :: wrL b
  | .loopT c _ _ b => c :: wrL b
theorem writes_wrL : ∀ (P : XIR) (r : ℕ), Writes P r → r ∈ wrL P
  | .blk ps, r, ⟨p, hp, he⟩ => List.mem_map.2 ⟨p, hp, he⟩
  | .load _ _, _, h | .input _ _, _, h | .store _ _, _, h => List.mem_singleton.2 h
  | .out _, _, h => h.elim
  | .seq p q, r, h | .ite _ p q, r, h => List.mem_append.2 (h.imp (writes_wrL p r) (writes_wrL q r))
  | .loopK c _ _ b, r, h => by
    rcases h with rfl | rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (writes_wrL b r h))
  | .loopT c _ _ b, r, h => by
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (writes_wrL b r h)
def LW (r : ℕ) : Prop := r = cTmp ∨ (200 ≤ r ∧ r ≤ 224 ∧ r ≠ 201 ∧ r ≠ 209)
def OW (d r : ℕ) : Prop :=
  LW r ∨ ∃ e, d ≤ e ∧ (r = 226 + 3 * e ∨ r = 227 + 3 * e ∨ r = 231 + 3 * e)
theorem lw_cpIR (ap : AP) (rb o n r : ℕ) (h : Writes (cpIR ap rb o n) r) : LW r := by
  have := writes_wrL _ _ h
  simp only [cpIR, ldw, ldPs, wrL, List.map_cons, List.map_nil, Prim.dst, List.cons_append,
    List.nil_append, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at this
  simp only [LW, oK, oT1, oT2, oT3, oAd, oX, oU, oNp, oCp, cTmp] at this ⊢; (clear * - this; omega)
theorem lw_cmpW (ap : AP) (rb oa ob r : ℕ) (mode : Bool) (h : Writes (cmpW ap rb oa ob mode) r) : LW r := by
  have := writes_wrL _ _ h
  cases mode <;>
    simp only [cmpW, cmpMask, Bool.false_eq_true, ite_false, ite_true, ldw, ldPs, wrL,
      List.map_cons, List.map_nil, Prim.dst, List.cons_append,List.nil_append,List.mem_cons,
      List.mem_nil_iff,or_false,List.mem_append] at this <;>
    simp only [LW,oK,oT1,oT2,oT3,oAd,oX,oU,oY,oB2,oFl,cTmp] at this ⊢ <;>
    (clear * - this; omega)
theorem lw_sibcIR (ap : AP) (rb o r : ℕ) (h : Writes (sibcIR ap rb o) r) : LW r := by
  rcases h with ⟨p, hp, rfl⟩ | h | h | h | h | h | h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; simp [LW, Prim.dst, oFl]
  all_goals first | exact lw_cmpW _ _ _ _ _ _ h | exact lw_cpIR _ _ _ _ _ h
theorem ow_segIR (ap : AP) : ∀ (seg : Seg) (d r : ℕ), Writes (segIR ap d seg) r → OW d r
  | .nil, _, _, h => by simp [segIR, Writes] at h
  | .cat x y, d, r, h => h.elim (ow_segIR ap x d r) (ow_segIR ap y d r)
  | .kite x y, d, r, h => h.elim (ow_segIR ap x d r) (ow_segIR ap y d r)
  | .wd _, _, r, h => by
    simp [segIR, Writes, Prim.dst] at h; exact .inl (.inr (by (clear * - r h; (try simp only [oX] at *); omega)))
  | .cp o n, d, r, h => .inl (lw_cpIR ap _ o n r h)
  | .sibc o, d, r, h => .inl (lw_sibcIR ap _ o r h)
  | .shw o, d, r, h => by
    have := writes_wrL _ _ h
    simp only [segIR, ldw, ldPs, wrL, List.map_cons, List.map_nil, Prim.dst, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false, List.mem_append] at this
    left; (clear * - r this; (try simp only [LW, oK, oT1, oT2, oT3, oAd, oX, oU, oY, cTmp] at *); omega)
  | .sh8 o, d, r, h => by
    have := writes_wrL _ _ h
    simp only [segIR, ldw, ldPs, wrL, List.map_cons, List.map_nil, Prim.dst, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false, List.mem_append] at this
    left; (clear * - r this; (try simp only [LW, oK, oT1, oT2, oT3, oAd, oX, oU, cTmp] at *); omega)
  | .rep c s x, d, r, h => by
    simp only [segIR, Writes, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with ⟨p, hp, rfl⟩ | rfl | rfl | h | ⟨p, hp, rfl⟩
    · rcases hp with rfl | rfl
      · exact .inr ⟨d, le_rfl, by simp [Prim.dst, oBd]; (clear * - d; omega)⟩
      · exact .inr ⟨d, le_rfl, by simp [Prim.dst, oNd]⟩
    · exact .inr ⟨d, le_rfl, by simp [oCd]⟩
    · exact .inl (.inl rfl)
    · rcases ow_segIR ap x (d + 1) r h with h | ⟨e, he, h⟩
      · exact .inl h
      · exact .inr ⟨e, by (clear * - d e he; omega), h⟩
    · rcases hp with rfl | rfl
      · exact .inl (.inr (by simp [Prim.dst, oK]))
      · exact .inr ⟨d, le_rfl, by simp [Prim.dst, oBd]; (clear * - d; omega)⟩
theorem not_ow_prot {d r : ℕ} (hp : Prot d r) (hw : OW d r) : False := by
  simp only [Prot, OW, LW, oR, oKF, cTmp] at hp hw
  rcases hw with h | ⟨e, he, h⟩ <;> omega
theorem noW_segIR (ap : AP) (seg : Seg) (d r : ℕ) (hp : Prot d r) : ¬ Writes (segIR ap d seg) r :=
  fun h => not_ow_prot hp (ow_segIR ap seg d r h)
def LoKSg : XIR → Prop
  | .blk ps => ∀ p ∈ ps, p.dst < regs
  | .load d _ => d < regs
  | .input d _ => d < regs
  | .out _ => True
  | .seq p q => LoKSg p ∧ LoKSg q
  | .ite _ p q => LoKSg p ∧ LoKSg q
  | .loopK c _ _ b => c < regs ∧ LoKSg b
  | _ => False
theorem iterL_hframeSg {f : St → St} {c : ℕ} (hc : c < regs)
    (hf : ∀ s, ∀ x, regs ≤ x → rd (f s).M x = rd s.M x) :
    ∀ k s, ∀ x, regs ≤ x → rd (iterL f c k s).M x = rd s.M x
  | 0, _, _, _ => rfl
  | k + 1, s, x, hx => (iterL_hframeSg hc hf k _ x hx).trans
      ((rd_decS (by (clear * - c x hc hx; omega)) _).trans (hf s x hx))
theorem hframeKSg (I : Array Word) : ∀ (P : XIR) (s : St), LoKSg P → ∀ x, regs ≤ x →
    rd (semXIR I P s).M x = rd s.M x
  | .blk _, _, h, _, hx => rd_runPrims_of_not_writes (fun p hp he => by have := h p hp; omega) _
  | .load _ _, _, h, _, hx => rd_set_ne (by simp only [LoKSg] at h; omega)
  | .input _ _, _, h, _, hx => rd_set_ne (by simp only [LoKSg] at h; omega)
  | .out _, _, _, _, _ => rfl
  | .seq p q, s, h, x, hx => (hframeKSg I q _ h.2 x hx).trans (hframeKSg I p s h.1 x hx)
  | .ite _ p q, s, h, x, hx => by
    simp only [semXIR]; split
    · exact hframeKSg I q s h.2 x hx
    · exact hframeKSg I p s h.1 x hx
  | .loopK c n K b, s, h, x, hx => by
    simp only [semXIR]
    rw [iterL_hframeSg h.1 (fun s' x' hx' => hframeKSg I b s' h.2 x' hx') _ _ x hx]
    exact entryK_frame _ (by have := h.1; (clear * - c x hx this; omega)) (by (clear * - x hx; (try simp only [cTmp, regs] at *); omega))
  | .store .., _, h, _, _ => h.elim
  | .loopT .., _, h, _, _ => h.elim
theorem entryK_countSg {c n : ℕ} {K : Word} {M : Mem} (hM : Inv M) (hc : 4 < c) (hcr : c < regs)
    (hn : n ≠ c) (hN : rd M n = K) : rd (entryK c n K M) c = K := by
  have hs := hM.1
  unfold entryK
  dsimp only
  have h1 : rd (M.setIfInBounds c K) n = K := by rw [rd_set_ne (Ne.symm hn), hN]
  have h2 : rd (M.setIfInBounds c K) c = K := rd_set_self (by (clear * - hc hcr hs; (try simp only [regs] at *); omega))
  rw [h1, h2, rd_set_self (by (clear * - hs; (try simp only [size_set, cTmp, regs] at *); omega))]
  have : XOp.ltu.eval K K = 0 := by simp [XOp.eval]
  rw [this, if_pos rfl, rd_set_ne (by simp only [cTmp]; (clear * - hc; omega)), h2]
theorem inv_entryKSg {c n : ℕ} {K : Word} {M : Mem} (hM : Inv M) (hc : 4 < c) :
    Inv (entryK c n K M) :=
  inv_of_frame hM (size_entryK ..) fun i hi =>
    entryK_frame _ (by (clear * - hc hi; omega)) (by simp only [cTmp]; (clear * - hi; omega))
theorem inv_decSSg {c : ℕ} {s : St} (hM : Inv s.M) (hc : 4 ≤ c) : Inv (decS c s).M :=
  inv_of_frame hM (size_decS ..) fun i hi => rd_decS (by (clear * - hc hi; omega)) _
theorem wf_ldw (ap : AP) : WF (ldw ap) := by
  simp +decide only [ldw, ldPs, WF, Prim.dst, oK, oT1, oT2, oT3, oAd, oX, List.mem_cons,
    List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true]
theorem wf_cpIR (ap : AP) (rb o n : ℕ) : WF (cpIR ap rb o n) := by
  refine ⟨by simp +decide only [WF, Prim.dst, oK, oU, oNp, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, or_false, and_true], ⟨by simp [oCp, oNp, cTmp], by simp [oCp, regs], fun h => ?_,
    wf_ldw ap, trivial, by simp +decide only [WF, Prim.dst, oU]⟩⟩
  have := writes_wrL _ _ h
  simp [wrL, ldw, ldPs, Prim.dst, oCp, oK, oT1, oT2, oT3, oAd, oX, oU] at this
theorem wf_cmpW (ap : AP) (rb oa ob : ℕ) (mode : Bool) : WF (cmpW ap rb oa ob mode) := by
  cases mode <;> exact
    ⟨by simp +decide only [WF, Prim.dst, oK, oU, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp,
    forall_eq, or_false, and_true], wf_ldw ap,
   by simp +decide only [WF, Prim.dst, oY, oK, oU, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp,
    forall_eq, or_false, and_true], wf_ldw ap,
   by simp +decide only [cmpMask, Bool.false_eq_true, ite_false, ite_true, List.cons_append, List.nil_append, WF, Prim.dst, oK, oY, oB2, oFl, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp,
    forall_eq, or_false, and_true]⟩
theorem wf_sibcIR (ap : AP) (rb o : ℕ) : WF (sibcIR ap rb o) :=
  ⟨by simp +decide only [WF, Prim.dst, oFl, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp,
    forall_eq, or_false], wf_cmpW .., wf_cmpW .., wf_cmpW .., wf_cmpW .., wf_cpIR .., wf_cpIR ..⟩
theorem wf_segIR (ap : AP) : ∀ (seg : Seg) (d : ℕ), depthSeg seg + d ≤ 9 → WF (segIR ap d seg)
  | .nil, _, _ => by simp +decide only [segIR, WF]
  | .cat x y, d, h => ⟨wf_segIR ap x d (by simp [depthSeg] at h; (clear * - x d y h; omega)),
      wf_segIR ap y d (by simp [depthSeg] at h; (clear * - y d x h; omega))⟩
  | .kite x y, d, h => ⟨wf_segIR ap x d (by simp [depthSeg] at h; (clear * - x d y h; omega)),
      wf_segIR ap y d (by simp [depthSeg] at h; (clear * - y d x h; omega))⟩
  | .wd _, _, _ => by simp +decide only [segIR, WF, Prim.dst, oX, List.mem_cons, List.mem_nil_iff,
    forall_eq, or_false, and_true]
  | .cp .., _, _ => wf_cpIR ..
  | .sibc .., _, _ => wf_sibcIR ..
  | .shw _, _, _ => ⟨by simp +decide only [WF, Prim.dst, oK, oU, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, or_false, and_true], wf_ldw ap, by simp +decide only [
    WF, Prim.dst, oY, oU], wf_ldw ap,
      by simp +decide only [WF, Prim.dst, oK, oX, oY], trivial⟩
  | .sh8 _, _, _ => ⟨by simp +decide only [WF, Prim.dst, oK, oU, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, or_false, and_true], wf_ldw ap, by simp +decide only [
    WF, Prim.dst, oK, oX], trivial⟩
  | .rep c s x, d, h => by
    simp only [depthSeg] at h
    refine ⟨by simp +decide only [WF, Prim.dst, oBd, oNd, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false]; (clear * - d x; omega), ⟨by simp [oCd, oNd, cTmp]; (clear * - d x; omega),
      by simp [oCd, regs]; (clear * - d x h; omega), fun hw => ?_, wf_segIR ap x (d + 1) (by (clear * - x d h; omega)),
      by simp [WF, Prim.dst, oK, oBd]; (clear * - d x; omega)⟩⟩
    rcases hw with hw | ⟨p, hp, he⟩
    · exact noW_segIR ap x (d + 1) _ (.inr (.inr (.inl ⟨by simp only [oCd]; (clear * - d x; omega), by simp only [oCd]; (clear * - d x; omega)⟩))) hw
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl <;> simp [Prim.dst, oK, oCd, oBd] at he
      all_goals (clear * - x d he; omega)
theorem loK_ldw (ap : AP) : LoKSg (ldw ap) := by
  simp +decide only [ldw, ldPs, LoKSg, Prim.dst, oK, oT1, oT2, oT3, oAd, oX, regs, List.mem_cons,
    List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true]
theorem loK_cpIR (ap : AP) (rb o n : ℕ) : LoKSg (cpIR ap rb o n) :=
  ⟨by simp +decide only [LoKSg, Prim.dst, oK, oU, oNp, regs, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, or_false, and_true], by simp [oCp, regs], loK_ldw ap, trivial,
    by simp +decide only [LoKSg, Prim.dst, oU, regs]⟩
theorem loK_cmpW (ap : AP) (rb oa ob : ℕ) (mode : Bool) : LoKSg (cmpW ap rb oa ob mode) := by
  cases mode <;> exact
    ⟨by simp +decide only [LoKSg, Prim.dst, oK, oU, regs, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, or_false, and_true], loK_ldw ap,
   by simp +decide only [LoKSg, Prim.dst, oY, oK, oU, regs, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, or_false, and_true], loK_ldw ap,
   by simp +decide only [cmpMask, Bool.false_eq_true, ite_false, ite_true, List.cons_append, List.nil_append, LoKSg, Prim.dst, oK, oY, oB2, oFl, regs, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, or_false, and_true]⟩
theorem loK_sibcIR (ap : AP) (rb o : ℕ) : LoKSg (sibcIR ap rb o) :=
  ⟨by simp +decide only [LoKSg, Prim.dst, oFl, regs, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, or_false], loK_cmpW .., loK_cmpW .., loK_cmpW .., loK_cmpW ..,
    loK_cpIR .., loK_cpIR ..⟩
theorem loK_segIR (ap : AP) : ∀ (seg : Seg) (d : ℕ), depthSeg seg + d ≤ 9 → LoKSg (segIR ap d seg)
  | .nil, _, _ => by simp +decide only [segIR, LoKSg]
  | .cat x y, d, h => ⟨loK_segIR ap x d (by simp [depthSeg] at h; (clear * - x d y h; omega)),
      loK_segIR ap y d (by simp [depthSeg] at h; (clear * - y d x h; omega))⟩
  | .kite x y, d, h => ⟨loK_segIR ap x d (by simp [depthSeg] at h; (clear * - x d y h; omega)),
      loK_segIR ap y d (by simp [depthSeg] at h; (clear * - y d x h; omega))⟩
  | .wd _, _, _ => by simp +decide only [segIR, LoKSg, Prim.dst, oX, regs, List.mem_cons,
    List.mem_nil_iff, forall_eq, or_false, and_true]
  | .cp .., _, _ => loK_cpIR ..
  | .sibc .., _, _ => loK_sibcIR ..
  | .shw _, _, _ => ⟨by simp +decide only [LoKSg, Prim.dst, oK, oU, regs, List.mem_cons,
    List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true], loK_ldw ap, by simp +decide only [LoKSg, Prim.dst, oY, oU, regs],
      loK_ldw ap, by simp +decide only [LoKSg, Prim.dst, oK, oX, oY, regs], trivial⟩
  | .sh8 _, _, _ => ⟨by simp +decide only [LoKSg, Prim.dst, oK, oU, regs, List.mem_cons,
    List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true], loK_ldw ap, by simp +decide only [LoKSg, Prim.dst, oK, oX, regs],
      trivial⟩
  | .rep c s x, d, h => by
    simp only [depthSeg] at h
    exact ⟨by simp +decide only [LoKSg, Prim.dst, oBd, oNd, regs, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false]; (clear * - d x h; omega), by simp [oCd, regs]; (clear * - d x h; omega),
      loK_segIR ap x (d + 1) (by (clear * - x d h; omega)), by simp [LoKSg, Prim.dst, oK, oBd, regs]; (clear * - d x h; omega)⟩
theorem noLoopT_cpIR (ap : AP) (rb o n : ℕ) : NoLoopT (cpIR ap rb o n) := by
  simp [cpIR, ldw, NoLoopT]
theorem noLoopT_sibcIR (ap : AP) (rb o : ℕ) : NoLoopT (sibcIR ap rb o) := by
  simp [sibcIR, cmpW, cmpMask, cpIR, ldw, NoLoopT]
theorem noLoopT_segIR (ap : AP) : ∀ (seg : Seg) (d : ℕ), NoLoopT (segIR ap d seg)
  | .nil, _ | .wd _, _ | .shw _, _ | .sh8 _, _ => by simp [segIR, ldw, NoLoopT]
  | .cat x y, d | .kite x y, d => ⟨noLoopT_segIR ap x d, noLoopT_segIR ap y d⟩
  | .cp .., _ => noLoopT_cpIR ..
  | .sibc .., _ => noLoopT_sibcIR ..
  | .rep c s x, d => ⟨trivial, noLoopT_segIR ap x (d + 1), trivial⟩
theorem ctx_sem {M₀ : Mem} {R : ℕ} {κ : Bool} (I : Array Word) {P : XIR} (hL : LoKSg P) (hw : WF P)
    (h1 : ¬ Writes P oR) (h2 : ¬ Writes P oKF) {s : St} (hc : Ctx M₀ R κ s) : Ctx M₀ R κ (semXIR I P s) where
  inv := inv_sem I hw hc.inv
  size := (size_sem I P s).trans hc.size
  heap y hy := (hframeKSg I P s hL y hy).trans (hc.heap y hy)
  r := (frame I P s hw hc.inv oR (by simp [oR, regs]) h1).trans hc.r
  k := by rw [frame I P s hw hc.inv oKF (by simp [oKF, regs]) h2]; exact hc.k
theorem ctx_segIR {M₀ : Mem} {R : ℕ} {κ : Bool} (I : Array Word) (ap : AP) (seg : Seg) (d : ℕ)
    (hd : depthSeg seg + d ≤ 9) {s : St} (hc : Ctx M₀ R κ s) : Ctx M₀ R κ (semXIR I (segIR ap d seg) s) :=
  ctx_sem I (loK_segIR ap seg d hd) (wf_segIR ap seg d hd) (noW_segIR ap seg d _ (.inl rfl))
    (noW_segIR ap seg d _ (.inr (.inl rfl))) hc
theorem iterL_emit (I : Array Word) {b : XIR} {c K : ℕ} (Q : ℕ → St → Prop) (out : ℕ → List Word)
    (hf : ∀ j s, j < K → Q j s → (semXIR I b s).o.toList = s.o.toList ++ out j ∧
      Q (j + 1) (decS c (semXIR I b s))) :
    ∀ m j s, j + m ≤ K → Q j s → (iterL (semXIR I b) c m s).o.toList =
      s.o.toList ++ (List.range m).flatMap (fun i => out (j + i)) ∧ Q (j + m) (iterL (semXIR I b) c m s)
  | 0, j, s, _, h => ⟨by simp only [iterL, List.range_zero, List.flatMap_nil, List.append_nil], h⟩
  | m + 1, j, s, hm, h => by
    obtain ⟨h1, h2⟩ := hf j s (by (clear * - j K m hm; omega)) h
    obtain ⟨g1, g2⟩ := iterL_emit I Q out hf m (j + 1) _ (by (clear * - j m K hm; omega)) h2
    refine ⟨?_, by rw [show j + (m + 1) = j + 1 + m by (clear * - j m K; omega)]; exact g2⟩
    rw [iterL, g1, show (decS c (semXIR I b s)).o = (semXIR I b s).o from rfl, h1, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map, List.append_assoc, Nat.add_zero]
    simp only [Nat.add_assoc, Nat.add_comm 1, Nat.succ_eq_add_one, Nat.add_zero]
theorem loopK_emit (I : Array Word) {c n K : ℕ} {b : XIR} (Q : ℕ → St → Prop) (out : ℕ → List Word)
    (s : St) (hM : Inv s.M) (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c) (hK : K < 2 ^ 64)
    (hN : rd s.M n = toWord K) (h0 : Q 0 ⟨entryK c n (toWord K) s.M, s.o⟩)
    (hf : ∀ j s, j < K → Q j s → (semXIR I b s).o.toList = s.o.toList ++ out j ∧
      Q (j + 1) (decS c (semXIR I b s))) :
    (semXIR I (.loopK c n (toWord K) b) s).o.toList = s.o.toList ++ (List.range K).flatMap out ∧
      Q K (semXIR I (.loopK c n (toWord K) b) s) := by
  have e : (rd (entryK c n (toWord K) s.M) c).toNat = K := by
    rw [entryK_countSg hM hc hcr hn hN, toNat_toWord hK]
  have := iterL_emit I Q out hf K 0 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - K; omega))) h0
  simp only [Nat.zero_add] at this
  have e2 : semXIR I (.loopK c n (toWord K) b) s =
      iterL (semXIR I b) c K ⟨entryK c n (toWord K) s.M, s.o⟩ := by
    simp only [semXIR]; rw [e]
  rw [e2]; exact this
theorem ctx_decS {M₀ : Mem} {R : ℕ} {κ : Bool} {c : ℕ} (hc4 : 4 ≤ c) (hc : c < regs) (h1 : c ≠ oR)
    (h2 : c ≠ oKF) {s : St} (h : Ctx M₀ R κ s) : Ctx M₀ R κ (decS c s) where
  inv := inv_decSSg h.inv hc4
  size := (size_decS c s).trans h.size
  heap y hy := (rd_decS (by omega) s).trans (h.heap y hy)
  r := (rd_decS h1 s).trans h.r
  k := by rw [rd_decS h2]; exact h.k
theorem ctx_entryK {M₀ : Mem} {R : ℕ} {κ : Bool} {c n : ℕ} {K : Word} (hc4 : 4 < c) (hc : c < regs)
    (h1 : c ≠ oR) (h2 : c ≠ oKF) {s : St} (h : Ctx M₀ R κ s) : Ctx M₀ R κ ⟨entryK c n K s.M, s.o⟩ where
  inv := inv_entryKSg h.inv hc4
  size := (size_entryK ..).trans h.size
  heap y hy := (entryK_frame _ (by omega) (by (clear * - hy; (try simp only [cTmp, regs] at *); omega))).trans (h.heap y hy)
  r := (entryK_frame _ h1 (by simp [cTmp, oR])).trans h.r
  k := by rw [show rd (entryK c n K s.M) oKF = rd s.M oKF from entryK_frame _ h2 (by simp [cTmp, oKF])]; exact h.k
theorem one_cOne {M : Mem} (h : Inv M) : rd M cOne = 1 := h.2 0 (by decide)
theorem ldw_sem (I : Array Word) (ap : AP) (s : St) (hM : Inv s.M)
    (hA : regs ≤ (addrW ap (rd s.M oR) (rd s.M oU)).toNat) :
    rd (semXIR I (ldw ap) s).M oX = rd s.M (addrW ap (rd s.M oR) (rd s.M oU)).toNat ∧
      (semXIR I (ldw ap) s).o = s.o := by
  have hs := hM.1
  have h1 := one_cOne hM
  simp only [regs] at hs hA
  have hv : rd (runPrims (ldPs ap) s.M) oAd = addrW ap (rd s.M oR) (rd s.M oU) := by
    simp only [ldPs, runPrims, List.foldl, Prim.run]
    simp (disch := (simp only [size_set, oK, oT1, oT2, oT3, oAd, oX, oU, oR, cOne]; omega))
      only [rd_set_self, rd_set_ne, h1]
    simp only [addrW]
  have hh : ∀ a, regs ≤ a → rd (runPrims (ldPs ap) s.M) a = rd s.M a := fun a ha =>
    rd_runPrims_of_not_writes (fun p hp he => by
      simp only [ldPs, List.mem_cons, List.mem_nil_iff, or_false] at hp
      simp only [regs] at ha
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Prim.dst, oK, oT1, oT2, oT3, oAd] at he <;> (clear * - ha he; omega)) _
  constructor
  · simp only [ldw, semXIR]
    rw [rd_set_self (by rw [size_runPrims]; simp only [oX]; (clear * - hs; omega)), hv, hh _ (by simp only [regs]; omega)]
  · simp only [ldw, semXIR]
theorem nw_of {P : XIR} {i : ℕ} (h : i ∉ wrL P) : ¬ Writes P i := fun hw => h (writes_wrL P i hw)
theorem loK_blk {ps : List Prim} (h : ∀ p ∈ ps, p.dst < regs) : LoKSg (.blk ps) := h
theorem wf_blk' {ps : List Prim} (h : ∀ p ∈ ps, 4 ≤ p.dst) : WF (.blk ps) := h
theorem ldw_src (I : Array Word) (ap : AP) {M₀ : Mem} {R : ℕ} {κ : Bool}
    (hA : ∀ x, regs ≤ (addrW ap (toWord R) x).toNat) (s : St) (hc : Ctx M₀ R κ s) {u : ℕ}
    (hu : rd s.M oU = toWord u) :
    rd (semXIR I (ldw ap) s).M oX = src M₀ ap R u ∧ (semXIR I (ldw ap) s).o = s.o := by
  have hA' : regs ≤ (addrW ap (rd s.M oR) (rd s.M oU)).toNat := by rw [hc.r, hu]; exact hA _
  obtain ⟨h1, h2⟩ := ldw_sem I ap s hc.inv hA'
  refine ⟨?_, h2⟩
  rw [h1, hc.heap _ hA', hc.r, hu]; rfl
theorem ctx_ldw (I : Array Word) (ap : AP) {M₀ : Mem} {R : ℕ} {κ : Bool} {s : St} (hc : Ctx M₀ R κ s) :
    Ctx M₀ R κ (semXIR I (ldw ap) s) :=
  ctx_sem I (loK_ldw ap) (wf_ldw ap) (nw_of (by simp [wrL, ldw, ldPs, Prim.dst, oK, oT1, oT2, oT3, oAd, oX, oR]))
    (nw_of (by simp [wrL, ldw, ldPs, Prim.dst, oK, oT1, oT2, oT3, oAd, oX, oKF])) hc
theorem ldw_keep (I : Array Word) (ap : AP) (s : St) (hM : Inv s.M) {r : ℕ} (hr : r < regs)
    (h : r ∉ [oK, oT1, oT2, oT3, oAd, oX]) : rd (semXIR I (ldw ap) s).M r = rd s.M r :=
  frame I _ s (wf_ldw ap) hM r hr (nw_of (by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
    simp [wrL, ldw, ldPs, Prim.dst, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, eq_comm]))
theorem cpIR_sem (I : Array Word) (ap : AP) {M₀ : Mem} {R : ℕ} {κ : Bool}
    (hA : ∀ x, regs ≤ (addrW ap (toWord R) x).toNat) {rb o n b : ℕ} (hrb : rb ≠ oK) (hn : n < 2 ^ 64)
    (s : St) (hc : Ctx M₀ R κ s) (hb : rd s.M rb = toWord b) :
    (semXIR I (cpIR ap rb o n) s).o.toList =
      s.o.toList ++ (List.range n).map (fun j => src M₀ ap R (b + o + j)) := by
  have hs := hc.inv.1
  simp only [regs] at hs
  have hb1 : semXIR I (.blk [.const oK (toWord o), .op .add oU rb oK, .const oNp (toWord n)]) s =
      ⟨runPrims [.const oK (toWord o), .op .add oU rb oK, .const oNp (toWord n)] s.M, s.o⟩ := rfl
  have r1 : rd (runPrims [.const oK (toWord o), .op .add oU rb oK, .const oNp (toWord n)] s.M) oU =
      toWord (b + o) := by
    simp only [runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, oK, oU, oNp] at *; omega)) only [rd_set_self, rd_set_ne]
    rw [hb, add_toWord]
  have r2 : rd (runPrims [.const oK (toWord o), .op .add oU rb oK, .const oNp (toWord n)] s.M) oNp =
      toWord n := by
    simp only [runPrims, List.foldl, Prim.run]
    simp (disch := ((clear * - s n hs; (try simp only [size_set, oK, oU, oNp] at *); omega))) only [rd_set_self]
  have c1 := ctx_sem (M₀ := M₀) I (P := .blk [.const oK (toWord o), .op .add oU rb oK, .const oNp (toWord n)])
    (loK_blk (by simp [Prim.dst, oK, oU, oNp, regs])) (wf_blk' (by simp [Prim.dst, oK, oU, oNp]))
    (nw_of (by simp [wrL, Prim.dst, oK, oU, oNp, oR])) (nw_of (by simp [wrL, Prim.dst, oK, oU, oNp, oKF])) hc
  rw [hb1] at c1
  rw [show semXIR I (cpIR ap rb o n) s = semXIR I (.loopK oCp oNp (toWord n)
      (.seq (ldw ap) (.seq (.out oX) (.blk [.op .add oU oU cOne]))))
      ⟨runPrims [.const oK (toWord o), .op .add oU rb oK, .const oNp (toWord n)] s.M, s.o⟩ from rfl]
  generalize runPrims [.const oK (toWord o), .op .add oU rb oK, .const oNp (toWord n)] s.M = M1 at r1 r2 c1 ⊢
  have := loopK_emit I (c := oCp) (n := oNp) (K := n)
    (b := .seq (ldw ap) (.seq (.out oX) (.blk [.op .add oU oU cOne])))
    (fun j s' => Ctx M₀ R κ s' ∧ rd s'.M oU = toWord (b + o + j)) (fun j => [src M₀ ap R (b + o + j)])
    ⟨M1, s.o⟩ c1.inv (by simp [oCp]) (by simp [oCp, regs]) (by simp [oCp, oNp]) hn r2
    ⟨ctx_entryK (by simp [oCp]) (by simp [oCp, regs]) (by simp [oCp, oR]) (by simp [oCp, oKF]) c1,
      by rw [entryK_frame _ (by simp [oCp, oU]) (by simp [oU, cTmp])]; exact r1⟩
    (fun j s' _ ⟨q1, q2⟩ => by
      obtain ⟨l1, l2⟩ := ldw_src I ap hA s' q1 q2
      have k2 := ctx_ldw I ap (s := s') q1
      have u2 := ldw_keep I ap s' q1.inv (r := oU) (by simp [oU, regs]) (by simp [oU, oK, oT1, oT2, oT3, oAd, oX])
      simp only [semXIR_seq]
      generalize semXIR I (ldw ap) s' = s2 at l1 l2 k2 u2 ⊢
      have hs2 := k2.inv.1
      simp only [regs] at hs2
      refine ⟨by simp [semXIR, l2, l1], ⟨ctx_decS (by simp [oCp]) (by simp [oCp, regs]) (by simp [oCp, oR])
        (by simp [oCp, oKF]) ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
      · exact inv_runPrims (by simp [Prim.dst, oU]) k2.inv
      · simp [semXIR, k2.size]
      · intro y hy
        simp only [semXIR, runPrims, List.foldl, Prim.run]
        rw [rd_set_ne (by (clear * - hy; (try simp only [regs, oU] at *); omega))]; exact k2.heap y hy
      · simp only [semXIR, runPrims, List.foldl, Prim.run]
        rw [rd_set_ne (by simp [oU, oR])]; exact k2.r
      · simp only [semXIR, runPrims, List.foldl, Prim.run]
        rw [rd_set_ne (by simp [oU, oKF])]; exact k2.k
      · rw [rd_decS (by simp [oCp, oU])]
        simp only [semXIR, runPrims, List.foldl, Prim.run]
        rw [rd_set_self (by simp only [oU]; (clear * - hs2; omega)), u2, q2, one_cOne k2.inv, add_one_toWord, Nat.add_assoc])
  rw [this.1, flatMap_single]
theorem ctx_blk {M₀ : Mem} {R : ℕ} {κ : Bool} {ps : List Prim}
    (h : ∀ p ∈ ps, 4 ≤ p.dst ∧ p.dst < regs ∧ p.dst ≠ oR ∧ p.dst ≠ oKF) {s : St} (hc : Ctx M₀ R κ s) :
    Ctx M₀ R κ ⟨runPrims ps s.M, s.o⟩ :=
  ctx_sem (P := .blk ps) #[] (fun p hp => (h p hp).2.1) (fun p hp => (h p hp).1)
    (fun ⟨p, hp, he⟩ => (h p hp).2.2.1 he) (fun ⟨p, hp, he⟩ => (h p hp).2.2.2 he) hc
theorem semXIR_blk (I : Array Word) (ps : List Prim) (s : St) : semXIR I (.blk ps) s = ⟨runPrims ps s.M, s.o⟩ :=
  rfl
theorem shr_c (x : Word) (k : ℕ) (hk : k < 64) : XOp.shr.eval x (toWord k) = x >>> k := by
  simp only [XOp.eval]; congr 1; rw [toNat_toWord (by (clear * - k hk; omega)), Nat.mod_eq_of_lt hk]
theorem shl_c (x : Word) (k : ℕ) (hk : k < 64) : XOp.shl.eval x (toWord k) = x <<< k := by
  simp only [XOp.eval]; congr 1; rw [toNat_toWord (by (clear * - k hk; omega)), Nat.mod_eq_of_lt hk]
theorem keep_of (I : Array Word) {P : XIR} {s : St} (hw : WF P) (hM : Inv s.M) {r : ℕ} (hr : r < regs)
    (h : r ∉ wrL P) : rd (semXIR I P s).M r = rd s.M r :=
  frame I P s hw hM r hr (nw_of h)
set_option maxHeartbeats 600000 in
theorem cmpW_sem (I : Array Word) (ap : AP) {M₀ : Mem} {R : ℕ} {κ : Bool}
    (mode : Bool) (hA : ∀ x, regs ≤ (addrW ap (toWord R) x).toNat) (s : St) (hc : Ctx M₀ R κ s) {rb b oa ob : ℕ}
    (hrb : 224 < rb) (hrr : rb < regs) (hb : rd s.M rb = toWord b) :
    Ctx M₀ R κ (semXIR I (cmpW ap rb oa ob mode) s) ∧ (semXIR I (cmpW ap rb oa ob mode) s).o = s.o ∧
      rd (semXIR I (cmpW ap rb oa ob mode) s).M rb = toWord b ∧
      rd (semXIR I (cmpW ap rb oa ob mode) s).M oFl =
        XOp.and.eval (rd s.M oFl) (XOp.eq.eval (src M₀ ap R (b + ob)) (if mode then Multiproof.TruncatedMerkle.wordLabel (src M₀ ap R (b + oa))
          else src M₀ ap R (b + oa))) := by
  have hs := hc.inv.1
  simp only [regs] at hs hrr
  have cW := ctx_sem I (loK_cmpW ap rb oa ob mode) (wf_cmpW ap rb oa ob mode)
    (nw_of (by cases mode <;> simp [wrL, cmpW, cmpMask, ldw, ldPs, Prim.dst, oK, oT1, oT2, oT3, oAd, oX, oU, oY, oB2, oFl, oR]))
    (nw_of (by cases mode <;> simp [wrL, cmpW, cmpMask, ldw, ldPs, Prim.dst, oK, oT1, oT2, oT3, oAd, oX, oU, oY, oB2, oFl, oKF])) hc
  have bW : rd (semXIR I (cmpW ap rb oa ob mode) s).M rb = toWord b := by
    rw [keep_of I (wf_cmpW ap rb oa ob mode) hc.inv (by simp only [regs]; (clear * - hrr; omega)) (by
      cases mode <;> simp only [wrL, cmpW, cmpMask, Bool.false_eq_true, ite_false, ite_true, ldw, ldPs, Prim.dst, oK, oT1, oT2, oT3, oAd, oX, oU, oY, oB2, oFl, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.mem_nil_iff,
        or_false] <;> (clear * - hrb hrr; omega))]
    exact hb
  refine ⟨cW, ?_, bW, ?_⟩ <;> clear cW bW <;> simp only [cmpW, semXIR_seq, semXIR_blk]
  all_goals
    have c1 := ctx_blk (ps := [.const oK (toWord oa), .op .add oU rb oK]) (by simp [Prim.dst, oK, oU, oR, oKF, regs]) hc
    have u1 : rd (runPrims [.const oK (toWord oa), .op .add oU rb oK] s.M) oU = toWord (b + oa) := by
      simp only [runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, oK, oU] at *; omega)) only [rd_set_self, rd_set_ne]
      rw [hb, add_toWord]
    have w1 : ∀ p ∈ [Prim.const oK (toWord oa), .op .add oU rb oK], p.dst ≠ rb := by
      simp [Prim.dst, oK, oU]; (clear * - hrb hrr; omega)
    have b1 : rd (runPrims [.const oK (toWord oa), .op .add oU rb oK] s.M) rb = toWord b := by
      rw [rd_runPrims_of_not_writes w1]; exact hb
    have f1 : rd (runPrims [.const oK (toWord oa), .op .add oU rb oK] s.M) oFl = rd s.M oFl :=
      rd_runPrims_of_not_writes (by simp [Prim.dst, oK, oU, oFl]) _
    obtain ⟨l1, l2⟩ := ldw_src I ap hA _ c1 (by (try dsimp only); exact u1)
    have c2 := ctx_ldw I ap c1
    have w2 : rb ∉ [oK, oT1, oT2, oT3, oAd, oX] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, oK, oT1, oT2, oT3, oAd, oX]; (clear * - hrb hrr; omega)
    have b2 := ldw_keep I ap _ c1.inv (r := rb) (by simp only [regs]; (clear * - hrr; omega)) w2
    have f2 := ldw_keep I ap _ c1.inv (r := oFl) (by simp [oFl, regs]) (by simp [oFl, oK, oT1, oT2, oT3, oAd, oX])
    generalize semXIR I (ldw ap) ⟨runPrims [.const oK (toWord oa), .op .add oU rb oK] s.M, s.o⟩ = s2 at l1 l2 c2 b2 f2
    rw [b1] at b2; rw [f1] at f2
    have hs2 := c2.inv.1
    simp only [regs] at hs2
    have c3 := ctx_blk (ps := [.op .or oY oX oX, .const oK (toWord ob), .op .add oU rb oK])
      (by simp [Prim.dst, oY, oK, oU, oR, oKF, regs]) c2
    have u3 : rd (runPrims [.op .or oY oX oX, .const oK (toWord ob), .op .add oU rb oK] s2.M) oU =
        toWord (b + ob) := by
      simp only [runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, oY, oU, oX, oK] at *; omega)) only [rd_set_self, rd_set_ne]
      rw [b2, add_toWord]
    have y3 : rd (runPrims [.op .or oY oX oX, .const oK (toWord ob), .op .add oU rb oK] s2.M) oY =
        src M₀ ap R (b + oa) := by
      simp only [runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, oY, oU, oX, oK] at *; omega)) only [rd_set_self, rd_set_ne]
      rw [l1, or_self_eval]
    have f3 : rd (runPrims [.op .or oY oX oX, .const oK (toWord ob), .op .add oU rb oK] s2.M) oFl =
        rd s.M oFl := by
      rw [rd_runPrims_of_not_writes (by simp [Prim.dst, oY, oK, oU, oFl])]; exact f2
    obtain ⟨l4, l5⟩ := ldw_src I ap hA _ c3 (by (try dsimp only); exact u3)
    have y4 := ldw_keep I ap _ c3.inv (r := oY) (by simp [oY, regs]) (by simp [oY, oK, oT1, oT2, oT3, oAd, oX])
    have f4 := ldw_keep I ap _ c3.inv (r := oFl) (by simp [oFl, regs]) (by simp [oFl, oK, oT1, oT2, oT3, oAd, oX])
    generalize h4 : semXIR I (ldw ap) ⟨runPrims [.op .or oY oX oX, .const oK (toWord ob), .op .add oU rb oK] s2.M, s2.o⟩ = s4 at l4 l5 y4 f4
    have c4 : Ctx M₀ R κ s4 := by rw [← h4]; exact ctx_ldw I ap c3
    have hs4 := c4.inv.1
    simp only [regs] at hs4
  · rw [l5]; exact l2
  · cases mode <;>
      simp only [cmpMask, Bool.false_eq_true, ite_false, ite_true, List.cons_append, List.nil_append,
        runPrims,List.foldl,Prim.run] <;>
      simp (disch := first | decide | (simp only [size_set,oK,oB2,oX,oY,oFl] at *; omega)) only
        [rd_set_self,rd_set_ne] <;>
      rw [l4,y4,y3,f4,f3]
    congr 1
theorem flag4 (W : ℕ → Word) (b o : ℕ) :
    XOp.and.eval (XOp.and.eval (XOp.and.eval (XOp.and.eval 1
      (XOp.eq.eval (W (b + o + 1 + 0)) (W (b + o - 4 + 0))))
      (XOp.eq.eval (W (b + o + 1 + 1)) (W (b + o - 4 + 1))))
      (XOp.eq.eval (W (b + o + 1 + 2)) (W (b + o - 4 + 2))))
      (XOp.eq.eval (W (b + o + 1 + 3)) (Multiproof.TruncatedMerkle.wordLabel (W (b + o - 4 + 3)))) = 0 ↔
    ¬ ((List.range 4).map (fun j => W (b + o + 1 + j)) = (List.range 4).map (fun j => projectSiblingWord j (W (b + o - 4 + j)))) := by
  have e : ∀ f : ℕ → Word, (List.range 4).map f = [f 0, f 1, f 2, f 3] := fun f => rfl
  rw [e, e]
  simp only [List.cons.injEq, and_true, projectSiblingWord]
  simp only [ite_eq_right (by decide : ¬ (0 : Nat) = 3), ite_eq_right (by decide : ¬ (1 : Nat) = 3),
    ite_eq_right (by decide : ¬ (2 : Nat) = 3), ite_eq_left (rfl : (3 : Nat) = 3)]
  generalize W (b + o + 1 + 0) = x0
  generalize W (b + o + 1 + 1) = x1
  generalize W (b + o + 1 + 2) = x2
  generalize W (b + o + 1 + 3) = x3
  generalize W (b + o - 4 + 0) = y0
  generalize W (b + o - 4 + 1) = y1
  generalize W (b + o - 4 + 2) = y2
  generalize Multiproof.TruncatedMerkle.wordLabel (W (b + o - 4 + 3)) = y3
  simp only [XOp.eval]
  by_cases h0 : x0 = y0 <;> by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2 <;> by_cases h3 : x3 = y3 <;>
    simp +decide [h0, h1, h2, h3]
theorem sibcIR_sem (I : Array Word) (ap : AP) {M₀ : Mem} {R : ℕ} {κ : Bool}
    (hA : ∀ x, regs ≤ (addrW ap (toWord R) x).toNat) (s : St) (hc : Ctx M₀ R κ s) {rb b o : ℕ}
    (hrb : 224 < rb) (hrr : rb < regs) (ho : 4 ≤ o) (hb : rd s.M rb = toWord b) :
    (semXIR I (sibcIR ap rb o) s).o.toList = s.o.toList ++ segOut (src M₀ ap R) κ b (.sibc o) := by
  have hs := hc.inv.1
  simp only [regs] at hs hrr
  simp only [sibcIR, semXIR_seq, semXIR_blk]
  have c0 := ctx_blk (ps := [.const oFl 1]) (by simp [Prim.dst, oFl, oR, oKF, regs]) hc
  have f0 : rd (runPrims [.const oFl 1] s.M) oFl = 1 := by
    simp only [runPrims, List.foldl, Prim.run]; exact rd_set_self (by simp only [oFl]; (clear * - hs; omega))
  have w0 : ∀ p ∈ [Prim.const oFl 1], p.dst ≠ rb := by simp [Prim.dst, oFl]; (clear * - hrb hrr; omega)
  have b0 : rd (runPrims [.const oFl 1] s.M) rb = toWord b := by
    rw [rd_runPrims_of_not_writes w0]; exact hb
  have hrr' : rb < regs := by simp only [regs]; (clear * - hrr; omega)
  obtain ⟨c1, o1, b1, f1⟩ := cmpW_sem I ap false hA _ c0 (oa := o - 4) (ob := o + 1) hrb hrr' b0
  generalize semXIR I (cmpW ap rb (o - 4) (o + 1)) ⟨runPrims [.const oFl 1] s.M, s.o⟩ = s1 at c1 o1 b1 f1
  obtain ⟨c2, o2, b2, f2⟩ := cmpW_sem I ap false hA _ c1 (oa := o - 3) (ob := o + 2) hrb hrr' b1
  generalize semXIR I (cmpW ap rb (o - 3) (o + 2)) s1 = s2 at c2 o2 b2 f2
  obtain ⟨c3, o3, b3, f3⟩ := cmpW_sem I ap false hA _ c2 (oa := o - 2) (ob := o + 3) hrb hrr' b2
  generalize semXIR I (cmpW ap rb (o - 2) (o + 3)) s2 = s3 at c3 o3 b3 f3
  obtain ⟨c4, o4, b4, f4⟩ := cmpW_sem I ap true hA _ c3 (oa := o - 1) (ob := o + 4) hrb hrr' b3
  generalize semXIR I (cmpW ap rb (o - 1) (o + 4) true) s3 = s4 at c4 o4 b4 f4
  rw [f3, f2, f1, f0] at f4
  simp only [Bool.false_eq_true, ite_false, ite_true] at f4
  rw [show b + (o + 1) = b + o + 1 + 0 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), show b + (o + 2) = b + o + 1 + 1 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega),
    show b + (o + 3) = b + o + 1 + 2 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), show b + (o + 4) = b + o + 1 + 3 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega),
    show b + (o - 4) = b + o - 4 + 0 by (clear * - ho; omega), show b + (o - 3) = b + o - 4 + 1 by (clear * - ho; omega),
    show b + (o - 2) = b + o - 4 + 2 by (clear * - ho; omega), show b + (o - 1) = b + o - 4 + 3 by (clear * - ho; omega)] at f4
  have key := flag4 (src M₀ ap R) b o
  rw [← f4] at key
  have hO : s4.o = s.o := by rw [o4, o3, o2, o1]
  rw [semXIR_ite, segOut]
  by_cases hq : (List.range 4).map (fun j => src M₀ ap R (b + o + 1 + j)) =
      (List.range 4).map (fun j => projectSiblingWord j (src M₀ ap R (b + o - 4 + j)))
  · rw [if_neg (fun h => (key.1 h) hq), if_pos hq,
      cpIR_sem I ap hA (by simp only [oK]; (clear * - hrb hrr; omega)) (by norm_num) _ c4 b4, hO]
    simp only [Nat.add_assoc]
  · rw [if_pos (key.2 hq), if_neg hq,
      cpIR_sem I ap hA (by simp only [oK]; (clear * - hrb hrr; omega)) (by norm_num) _ c4 b4, hO]
    simp only [Nat.add_assoc]
theorem segIR_sem (I : Array Word) (ap : AP) {M₀ : Mem} {R : ℕ} {κ : Bool}
    (hA : ∀ x, regs ≤ (addrW ap (toWord R) x).toNat) :
    ∀ (seg : Seg) (d b : ℕ) (s : St), okSeg seg = true → depthSeg seg + d ≤ 9 → Ctx M₀ R κ s →
      rd s.M (oBd d) = toWord b →
      (semXIR I (segIR ap d seg) s).o.toList = s.o.toList ++ segOut (src M₀ ap R) κ b seg
  | .nil, _, _, s, _, _, _, _ => by simp [segIR, segOut, semXIR_blk]
  | .cat x y, d, b, s, hok, hd, hc, hb => by
    simp only [okSeg, Bool.and_eq_true] at hok
    simp only [depthSeg] at hd
    have h1 := segIR_sem I ap hA x d b s hok.1 (by (clear * - x d y hd; omega)) hc hb
    have c1 := ctx_segIR I ap x d (by (clear * - x d y hd; omega)) hc
    have k1 : rd (semXIR I (segIR ap d x) s).M (oBd d) = toWord b :=
      (frame I _ s (wf_segIR ap x d (by (clear * - x d y hd; omega))) hc.inv _ (by simp only [oBd, regs]; (clear * - d x y hd; omega))
        (noW_segIR ap x d _ (.inr (.inr (.inr rfl))))).trans hb
    rw [segIR, semXIR_seq, segIR_sem I ap hA y d b _ hok.2 (by (clear * - y d x hd; omega)) c1 k1, h1, segOut, List.append_assoc]
  | .kite x y, d, b, s, hok, hd, hc, hb => by
    simp only [okSeg, Bool.and_eq_true] at hok
    simp only [depthSeg] at hd
    rw [segIR, semXIR_ite, segOut]
    cases κ
    · rw [if_pos (hc.k.2 rfl), if_neg (by decide)]
      exact segIR_sem I ap hA y d b s hok.2 (by (clear * - y d x hd; omega)) hc hb
    · rw [if_neg (fun h => absurd (hc.k.1 h) (by decide)), if_pos rfl]
      exact segIR_sem I ap hA x d b s hok.1 (by (clear * - x d y hd; omega)) hc hb
  | .wd x, _, _, s, _, _, hc, _ => by
    have hs := hc.inv.1
    simp only [regs] at hs
    simp [segIR, segOut, semXIR, runPrims, Prim.run, rd_set_self (show oX < s.M.size by simp only [oX]; omega)]
  | .cp o n, d, b, s, hok, _, hc, hb => by
    simp only [okSeg, decide_eq_true_eq] at hok
    have := cpIR_sem I ap hA (rb := oBd d) (o := o) (n := n) (b := b) (by simp only [oBd, oK]; (clear * - d; omega)) (by (clear * - n o d hok; omega)) s hc hb
    rw [segIR, segOut]; exact this
  | .sibc o, d, b, s, hok, hd, hc, hb => by
    simp only [okSeg, decide_eq_true_eq] at hok
    simp only [depthSeg] at hd
    rw [segIR]
    exact sibcIR_sem I ap hA s hc (by simp only [oBd]; (clear * - d o hd; omega)) (by simp only [oBd, regs]; (clear * - d o hd; omega)) hok hb
  | .shw o, d, b, s, _, _, hc, hb => by
    have hs := hc.inv.1
    simp only [regs] at hs
    simp only [segIR, semXIR_seq, semXIR_blk]
    have c1 := ctx_blk (ps := [.const oK (toWord o), .op .add oU (oBd d) oK]) (by simp [Prim.dst, oK, oU, oR, oKF, regs]) hc
    have u1 : rd (runPrims [.const oK (toWord o), .op .add oU (oBd d) oK] s.M) oU = toWord (b + o) := by
      simp only [runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, oK, oU, oBd] at *; omega)) only [rd_set_self, rd_set_ne]
      rw [hb, add_toWord]
    obtain ⟨l1, l2⟩ := ldw_src I ap hA _ c1 (by (try dsimp only); exact u1)
    have c2 := ctx_ldw I ap c1
    have u2 := ldw_keep I ap _ c1.inv (r := oU) (by simp [oU, regs]) (by simp [oU, oK, oT1, oT2, oT3, oAd, oX])
    generalize semXIR I (ldw ap) ⟨runPrims [.const oK (toWord o), .op .add oU (oBd d) oK] s.M, s.o⟩ = s2 at l1 l2 c2 u2
    have hs2 := c2.inv.1
    simp only [regs] at hs2
    have c3 := ctx_blk (ps := [.op .or oY oX oX, .op .add oU oU cOne]) (by simp [Prim.dst, oY, oU, oR, oKF, regs]) c2
    have u3 : rd (runPrims [.op .or oY oX oX, .op .add oU oU cOne] s2.M) oU = toWord (b + o + 1) := by
      simp only [runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, oY, oU, oX, cOne] at *; omega)) only [rd_set_self, rd_set_ne]
      rw [u2, u1, one_cOne c2.inv, add_one_toWord]
    have y3 : rd (runPrims [.op .or oY oX oX, .op .add oU oU cOne] s2.M) oY = src M₀ ap R (b + o) := by
      simp only [runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, oY, oU, oX] at *; omega)) only [rd_set_self, rd_set_ne]
      rw [l1, or_self_eval]
    obtain ⟨l4, l5⟩ := ldw_src I ap hA _ c3 (by (try dsimp only); exact u3)
    have y4 := ldw_keep I ap _ c3.inv (r := oY) (by simp [oY, regs]) (by simp [oY, oK, oT1, oT2, oT3, oAd, oX])
    generalize h4 : semXIR I (ldw ap) ⟨runPrims [.op .or oY oX oX, .op .add oU oU cOne] s2.M, s2.o⟩ = s4 at l4 l5 y4
    have c4 : Ctx M₀ R κ s4 := by rw [← h4]; exact ctx_ldw I ap c3
    have hs4 := c4.inv.1
    simp only [regs] at hs4
    simp only [semXIR, runPrims, List.foldl, Prim.run, Array.toList_push, l5, l2, segOut]
    simp (disch := first | decide | (simp only [size_set, oY, oX, oK] at *; omega)) only [rd_set_self, rd_set_ne]
    rw [l4, y4, y3, shl_c _ _ (by norm_num), shr_c _ _ (by norm_num)]
    rfl
  | .sh8 o, d, b, s, _, _, hc, hb => by
    have hs := hc.inv.1
    simp only [regs] at hs
    simp only [segIR, semXIR_seq, semXIR_blk]
    have c1 := ctx_blk (ps := [.const oK (toWord o), .op .add oU (oBd d) oK]) (by simp [Prim.dst, oK, oU, oR, oKF, regs]) hc
    have u1 : rd (runPrims [.const oK (toWord o), .op .add oU (oBd d) oK] s.M) oU = toWord (b + o) := by
      simp only [runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, oK, oU, oBd] at *; omega)) only [rd_set_self, rd_set_ne]
      rw [hb, add_toWord]
    obtain ⟨l1, l2⟩ := ldw_src I ap hA _ c1 (by (try dsimp only); exact u1)
    have c2 := ctx_ldw I ap c1
    generalize semXIR I (ldw ap) ⟨runPrims [.const oK (toWord o), .op .add oU (oBd d) oK] s.M, s.o⟩ = s2 at l1 l2 c2
    have hs2 := c2.inv.1
    simp only [regs] at hs2
    simp only [semXIR, runPrims, List.foldl, Prim.run, Array.toList_push, l2, segOut]
    simp (disch := first | decide | (simp only [size_set, oX, oK] at *; omega)) only [rd_set_self, rd_set_ne]
    rw [l1, shr_c _ _ (by norm_num)]
  | .rep c s' x, d, b, s, hok, hd, hc, hb => by
    simp only [okSeg, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [depthSeg] at hd
    have hs := hc.inv.1
    simp only [regs] at hs
    rw [segIR, semXIR_seq, semXIR_blk]
    have c1 := ctx_blk (ps := [.op .or (oBd (d + 1)) (oBd d) (oBd d), .const (oNd d) (toWord c)])
      (by simp [Prim.dst, oBd, oNd, oR, oKF, regs]; (clear * - d c x s hd; omega)) hc
    have b1 : rd (runPrims [.op .or (oBd (d + 1)) (oBd d) (oBd d), .const (oNd d) (toWord c)] s.M)
        (oBd (d + 1)) = toWord b := by
      simp only [runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, oBd, oNd] at *; omega)) only [rd_set_self, rd_set_ne]
      rw [or_self_eval, hb]
    have n1 : rd (runPrims [.op .or (oBd (d + 1)) (oBd d) (oBd d), .const (oNd d) (toWord c)] s.M)
        (oNd d) = toWord c := by
      simp only [runPrims, List.foldl, Prim.run]
      simp (disch := ((clear * - d s c x hd hs; (try simp only [size_set, oBd, oNd] at *); omega))) only [rd_set_self, rd_set_ne]
    generalize runPrims [.op .or (oBd (d + 1)) (oBd d) (oBd d), .const (oNd d) (toWord c)] s.M = M1 at c1 b1 n1 ⊢
    have := loopK_emit I (c := oCd d) (n := oNd d) (K := c)
      (b := .seq (segIR ap (d + 1) x) (.blk [.const oK (toWord s'), .op .add (oBd (d + 1)) (oBd (d + 1)) oK]))
      (fun j s'' => Ctx M₀ R κ s'' ∧ rd s''.M (oBd (d + 1)) = toWord (b + s' * j))
      (fun j => segOut (src M₀ ap R) κ (b + s' * j) x) ⟨M1, s.o⟩ c1.inv
      (by simp only [oCd]; (clear * - d c x s; omega)) (by simp only [oCd, regs]; (clear * - d c x s hd; omega)) (by simp only [oCd, oNd]; (clear * - d c x s; omega))
      (by (clear * - c x d s hok; omega)) n1
      ⟨ctx_entryK (by simp only [oCd]; (clear * - d c x s; omega)) (by simp only [oCd, regs]; (clear * - d c x s hd; omega)) (by simp only [oCd, oR]; (clear * - d c x s; omega))
        (by simp only [oCd, oKF]; (clear * - d c x s; omega)) c1,
        by rw [entryK_frame _ (by simp only [oCd, oBd]; (clear * - d c x s; omega)) (by simp only [oBd, cTmp]; (clear * - d c x s; omega))]; simpa using b1⟩
      (fun j s'' _ ⟨q1, q2⟩ => by
        have h1 := segIR_sem I ap hA x (d + 1) (b + s' * j) s'' hok.2 (by (clear * - x d c s hd j; omega)) q1 q2
        have c2 := ctx_segIR I ap x (d + 1) (by (clear * - x d c s hd j; omega)) q1
        have k2 : rd (semXIR I (segIR ap (d + 1) x) s'').M (oBd (d + 1)) = toWord (b + s' * j) :=
          (frame I _ s'' (wf_segIR ap x (d + 1) (by (clear * - x d c s hd j; omega))) q1.inv _ (by simp only [oBd, regs]; (clear * - d c x s hd j; omega))
            (noW_segIR ap x (d + 1) _ (.inr (.inr (.inr rfl))))).trans q2
        simp only [semXIR_seq, semXIR_blk]
        generalize semXIR I (segIR ap (d + 1) x) s'' = s3 at h1 c2 k2 ⊢
        have hs3 := c2.inv.1
        simp only [regs] at hs3
        refine ⟨h1, ctx_decS (by simp only [oCd]; (clear * - d c x s j s3; omega)) (by simp only [oCd, regs]; (clear * - d c x s hd j s3; omega))
          (by simp only [oCd, oR]; (clear * - d c x s j s3; omega)) (by simp only [oCd, oKF]; (clear * - d c x s j s3; omega))
          (ctx_blk (by simp [Prim.dst, oK, oBd, oR, oKF, regs]; (clear * - d c x s hd j s3; omega)) c2), ?_⟩
        rw [rd_decS (by simp only [oCd, oBd]; (clear * - d c x s j s3; omega))]
        simp only [runPrims, List.foldl, Prim.run]
        simp (disch := first | decide | (simp only [size_set, oBd, oK] at *; omega)) only [rd_set_self, rd_set_ne]
        rw [k2, add_toWord]; congr 1; ring)
    rw [this.1, segOut]
theorem sizeIR_segIR (ap : AP) : ∀ (seg : Seg) (d : ℕ), sizeIR (segIR ap d seg) = segSize seg
  | .nil, _ => by simp [segIR, sizeIR, segSize, blkSteps]
  | .cat x y, d | .kite x y, d => by
    simp only [segIR, sizeIR, segSize, sizeIR_segIR ap x d, sizeIR_segIR ap y d]
  | .wd _, _ => by simp [segIR, sizeIR, segSize, blkSteps]
  | .cp _ _, _ => by simp [segIR, cpIR, ldw, ldPs, sizeIR, segSize, blkSteps]
  | .rep _ _ x, d => by
    simp only [segIR, sizeIR, segSize, sizeIR_segIR ap x (d + 1), blkSteps, List.length_cons,
      List.length_nil]
    norm_num; (clear * - x; omega)
  | .shw _, _ => by simp [segIR, ldw, ldPs, sizeIR, segSize, blkSteps]
  | .sh8 _, _ => by simp [segIR, ldw, ldPs, sizeIR, segSize, blkSteps]
  | .sibc _, _ => by simp [segIR, sibcIR, cmpW, cmpMask, cpIR, ldw, ldPs, sizeIR, segSize, blkSteps]
theorem outs_segIR (ap : AP) : ∀ (seg : Seg) (d t : ℕ), outs (segIR ap d seg) t ≤ segOuts seg
  | .nil, _, _ => by simp [segIR, outs, segOuts]
  | .cat x y, d, t => by
    have := outs_segIR ap x d t; have := outs_segIR ap y d t
    simp only [segIR, outs, segOuts]; omega
  | .kite x y, d, t => by
    have := outs_segIR ap x d t; have := outs_segIR ap y d t
    simp only [segIR, outs, segOuts]; omega
  | .wd _, _, _ => by simp [segIR, outs, segOuts]
  | .cp _ n, _, _ => by
    have := toNat_toWord_le n
    simp [segIR, cpIR, ldw, outs, segOuts]; (clear * - this; omega)
  | .rep c _ x, d, t => by
    have h1 := outs_segIR ap x (d + 1) t
    have h2 := toNat_toWord_le c
    simp only [segIR, outs, segOuts, Nat.add_zero, Nat.zero_add]
    exact Nat.mul_le_mul h2 h1
  | .shw _, _, _ => by simp [segIR, ldw, outs, segOuts]
  | .sh8 _, _, _ => by simp [segIR, ldw, outs, segOuts]
  | .sibc _, _, _ => by simp [segIR, sibcIR, cmpW, cmpMask, cpIR, ldw, outs, segOuts, toNat_toWord]
end Lvm.X
end
namespace Lvm.X
open RecursionFast Lvm
def lanesOf (l : List ℕ) : ℕ := (l.map fun len => 5 + len / 8).sum
theorem walk_lt : ∀ (u : ℕ) (l : List ℕ), ∀ x ∈ walk u l, u ≤ x.1 ∧ x.1 + 5 + x.2 / 8 ≤ u + lanesOf l
  | _, [], x, hx => by cases hx
  | u, len :: r, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [lanesOf, List.map_cons, List.sum_cons]; (clear * - u len r; omega)
    · have := walk_lt _ r x hx
      simp only [lanesOf, List.map_cons, List.sum_cons] at this ⊢; (clear * - u x len r this; omega)
theorem entAt_congr {W W' : ℕ → Word} {u len : ℕ} (h : ∀ v < u + 5 + len / 8, W v = W' v) :
    entAt W u len = entAt W' u len := by
  have e1 : wsAt W (u + 1) (len / 8) = wsAt W' (u + 1) (len / 8) :=
    List.map_congr_left fun j hj => h _ (by simp at hj; (clear * - hj; omega))
  have e2 : wsAt W (u + 1 + len / 8) 4 = wsAt W' (u + 1 + len / 8) 4 :=
    List.map_congr_left fun j hj => h _ (by simp at hj; (clear * - hj; omega))
  simp only [entAt, e1, e2]
end Lvm.X
end
section
section ScopeLvm6XLeaf
namespace Lvm6.X
open RecursionFast RecursionFast.Keccak Lvm.X
abbrev Cols := ℕ → ℕ → Word
def blkW (n : ℕ) (q : Cols) (i : ℕ) : List Word := [q 0 (n + i), q 1 (n + i), q 2 (n + i), q 3 (n + i)]
def xs6 (n : ℕ) (q : Cols) : List Digest := (List.range n).map fun i => digW (blkW n q i)
def leafWords (n : ℕ) (q : Cols) : List Word :=
  toWord 0 :: toWord n :: (List.range n).flatMap (blkW n q)
theorem witWords_xs6 (n : ℕ) (q : Cols) : witWords (.leaf (xs6 n q)) = leafWords n q := by
  simp only [witWords, leafWords, xs6, List.length_map, List.length_range, List.flatMap_map]
  refine congrArg (fun l => toWord 0 :: toWord n :: l) ?_
  exact List.flatMap_congr fun i _ => packBytes_digW (by simp [blkW])
def u64 (w : Word) : UInt64 := UInt64.ofBitVec w
theorem byteOf_u64 (w : Word) {k : ℕ} (hk : k < 8) : byteOf (u64 w) k = (w.toNat / 256 ^ k).toUInt8 := by
  refine byte_ext fun r hr => ?_
  rw [byteOf_bit _ hk hr]
  simp only [u64, UInt64.toBitVec_ofBitVec, Nat.toUInt8]
  rw [show (UInt8.ofNat (w.toNat / 256 ^ k)).toBitVec = BitVec.ofNat 8 (w.toNat / 256 ^ k) from rfl,
    BitVec.getLsbD_ofNat, show (256 : ℕ) ^ k = 2 ^ (8 * k) by rw [pow_mul]; norm_num,
    Nat.testBit_div_two_pow, BitVec.getLsbD, show r + 8 * k = 8 * k + r by ring]
  simp [hr]
theorem dLane_digW {ws : List Word} (hl : ws.length = 4) {j : ℕ} (hj : j < 4) :
    dLane (digW ws) j = u64 (ws.getD j 0) := by
  refine word_ext fun k hk => ?_
  rw [dLane, byteOf_blockLane _ _ hk, byteOf_u64 _ hk]
  have h32 : 8 * j + k < 32 := by omega
  rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, digW]
  rw [Vector.getElem?_ofFn, dif_pos h32, Option.getD_some, ← wordByte_eq_getD, wordByte,
    show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]
  def rLV : ℕ := 240
  def rLP : ℕ := 241
  def rLA : ℕ := 242
  def rLS : ℕ := 243
  def rLN : ℕ := 244
  def rLC : ℕ := 245
def lfStep : XIR := .seq (.blk [.op .add rLA rLA rLS]) (.seq (.load rLV rLA) (.out rLV))
def lfBody : XIR :=
  .seq (.blk [.op .or rLA rLP rLP]) (.seq (.load rLV rLA) (.seq (.out rLV)
    (.seq lfStep (.seq lfStep (.seq lfStep (.blk [.op .add rLP rLP cOne]))))))
def leafOutIR (n colB S : ℕ) : XIR :=
  .seq (.blk [.const rLV 0]) (.seq (.out rLV) (.seq (.blk [.const rLV (toWord n)]) (.seq (.out rLV)
    (.seq (.blk [.const rLP (toWord (colB + n)), .const rLS (toWord S), .const rLN (toWord n)])
      (.loopK rLC rLN (toWord n) lfBody)))))
theorem wf_leafOutIR (n colB S : ℕ) : WF (leafOutIR n colB S) := by
  simp +decide [leafOutIR, lfBody, lfStep, WF, Writes, Prim.dst, rLV, rLP, rLA, rLS, rLN, rLC, regs, cTmp]
theorem noLoopT_leafOutIR (n colB S : ℕ) : NoLoopT (leafOutIR n colB S) := by
  simp [leafOutIR, lfBody, lfStep, NoLoopT]
theorem sizeIR_leafOutIR (n colB S : ℕ) : sizeIR (leafOutIR n colB S) = 50 := by
  simp [leafOutIR, lfBody, lfStep, sizeIR, blkSteps]
theorem cost_leafOutIR (n colB S t : ℕ) (hn : n < 2 ^ 64) : cost (leafOutIR n colB S) t = 22 + 28 * n := by
  simp [leafOutIR, lfBody, lfStep, cost, blkSteps, toNat_toWord hn]
  ring
theorem outs_leafOutIR (n colB S t : ℕ) (hn : n < 2 ^ 64) : outs (leafOutIR n colB S) t = 2 + 4 * n := by
  simp only [leafOutIR, lfBody, lfStep, outs, toNat_toWord hn]
  omega
section Sem
variable (I : Array Word)
theorem lfBody_sem (s : St) (hM : Inv s.M) {p S : ℕ} (hp0 : regs ≤ p) (hP : rd s.M rLP = toWord p)
    (hS : rd s.M rLS = toWord S) (hp : p + 3 * S + 1 < 2 ^ 64) :
    (semXIR I lfBody s).o.toList =
      s.o.toList ++ [rd s.M p, rd s.M (p + S), rd s.M (p + 2 * S), rd s.M (p + 3 * S)] ∧
    rd (semXIR I lfBody s).M rLP = toWord (p + 1) ∧ rd (semXIR I lfBody s).M rLS = toWord S ∧
    (∀ x, regs ≤ x → rd (semXIR I lfBody s).M x = rd s.M x) ∧ Inv (semXIR I lfBody s).M := by
  have hs := hM.1
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  simp only [regs] at hs hp0
  have wf : WF lfBody := by simp +decide [lfBody, lfStep, WF, Prim.dst, rLV, rLP, rLA]
  refine ⟨?_, ?_, ?_, fun x hx => ?_, inv_sem I wf hM⟩
  · simp only [lfBody, lfStep, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push,
      List.append_assoc, List.cons_append, List.nil_append]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rLV, rLP, rLA, rLS]; omega) | (simp only [rLV, rLP, rLA, rLS]; omega))
      only [rd_set_self, rd_set_ne, hP, hS, XOp.eval, BitVec.or_self, add_toWord, toWord_add,
        toNat_toWord (show p < 2 ^ 64 by omega), toNat_toWord (show p + S < 2 ^ 64 by omega),
        toNat_toWord (show p + S + S < 2 ^ 64 by omega), toNat_toWord (show p + S + S + S < 2 ^ 64 by omega)]
    rw [show p + 2 * S = p + S + S by ring, show p + 3 * S = p + S + S + S by ring]
  · simp only [lfBody, lfStep, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rLV, rLP, rLA, rLS]; omega))
      only [rd_set_self, rd_set_ne, hP, h1, XOp.eval]
    exact toWord_add_one p
  · simp only [lfBody, lfStep, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rLV, rLP, rLA, rLS]; omega))
      only [rd_set_ne, hS]
  · simp only [regs] at hx
    simp only [lfBody, lfStep, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [rLV, rLP, rLA, rLS]; omega)) only [rd_set_ne]
theorem leafOutIR_sem (s : St) (hM : Inv s.M) {n colB S : ℕ} (hcol : regs ≤ colB) (hS : colB + 2 * n + 3 * S < 2 ^ 64) :
    (semXIR I (leafOutIR n colB S) s).o.toList =
      s.o.toList ++ witWords (.leaf (xs6 n fun m r => rd s.M (colB + m * S + r))) ∧
    (∀ x, regs ≤ x → rd (semXIR I (leafOutIR n colB S) s).M x = rd s.M x) ∧
    Inv (semXIR I (leafOutIR n colB S) s).M := by
  rw [witWords_xs6]
  have hcol' : 256 ≤ colB := hcol
  have hs := hM.1
  simp only [regs] at hs
  have hn : n < 2 ^ 64 := by omega
  set pre : XIR := .seq (.blk [.const rLV 0]) (.seq (.out rLV) (.seq (.blk [.const rLV (toWord n)])
    (.seq (.out rLV) (.blk [.const rLP (toWord (colB + n)), .const rLS (toWord S), .const rLN (toWord n)]))))
    with hpre
  have e : semXIR I (leafOutIR n colB S) s = semXIR I (.loopK rLC rLN (toWord n) lfBody) (semXIR I pre s) := by
    simp only [leafOutIR, hpre, semXIR_seq]
  have wpre : WF pre := by simp +decide [hpre, WF, Prim.dst, rLV, rLP, rLS, rLN]
  have hM0 := inv_sem I wpre hM
  have hs0 := hM0.1
  simp only [regs] at hs0
  have o0 : (semXIR I pre s).o.toList = s.o.toList ++ [toWord 0, toWord n] := by
    simp only [hpre, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push, List.append_assoc,
      List.cons_append, List.nil_append]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds]; omega) | omega)
      only [rd_set_self, rLV]
    rfl
  have r0 : rd (semXIR I pre s).M rLP = toWord (colB + n) ∧ rd (semXIR I pre s).M rLS = toWord S ∧
      rd (semXIR I pre s).M rLN = toWord n ∧ ∀ x, regs ≤ x → rd (semXIR I pre s).M x = rd s.M x := by
    simp only [hpre, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds]; omega) | omega)
        only [rd_set_self, rd_set_ne, rLV, rLP, rLS, rLN]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds]; omega) | omega)
        only [rd_set_self, rd_set_ne, rLV, rLP, rLS, rLN]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds]; omega) | omega)
        only [rd_set_self, rd_set_ne, rLV, rLP, rLS, rLN]
    · simp only [regs] at hx
      simp (disch := first | decide | omega) only [rd_set_ne, rLV, rLP, rLS, rLN]
  obtain ⟨p0, s0', n0, k0⟩ := r0
  rw [e]
  generalize semXIR I pre s = s0 at hM0 hs0 o0 p0 s0' n0 k0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ rd s'.M rLP = toWord (colB + n + j) ∧
    rd s'.M rLS = toWord S ∧ (∀ x, regs ≤ x → rd s'.M x = rd s.M x) ∧
    s'.o.toList = s.o.toList ++ [toWord 0, toWord n] ++ (List.range j).flatMap
      (blkW n fun m r => rd s.M (colB + m * S + r))
  have hE : ∀ i, i ≠ rLC → i ≠ cTmp → rd (entryK rLC rLN (toWord n) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK rLC rLN (toWord n) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), ?_, ?_, fun x hx => ?_, ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), p0, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), s0']
    · simp only [regs] at hx
      rw [hE _ (by simp only [rLC]; omega) (by simp only [cTmp]; omega), k0 x (by simp only [regs]; omega)]
    · rw [o0]; simp
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS rLC (semXIR I lfBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := lfBody_sem I s' i1 (p := colB + n + j) (S := S) (by simp only [regs]; omega) i2 i3 (by omega)
    have hd : ∀ y, y ≠ rLC → rd (decS rLC (semXIR I lfBody s')).M y = rd (semXIR I lfBody s').M y :=
      fun y hy => rd_decS (Ne.symm hy) _
    have hx : ∀ y, regs ≤ y → y ≠ rLC := fun y hy => by simp only [regs, rLC] at *; omega
    refine ⟨inv_decS b5 (by decide), ?_, ?_, fun x hx' => ?_, ?_⟩
    · rw [hd _ (by decide), b2, Nat.add_assoc]
    · rw [hd _ (by decide), b3]
    · rw [hd _ (hx x hx'), b4 x hx', i4 x hx']
    · rw [show (decS rLC (semXIR I lfBody s')).o = (semXIR I lfBody s').o from rfl]
      have hr : ∀ a, colB ≤ a → rd s'.M a = rd s.M a := fun a ha => i4 a (by simp only [regs]; omega)
      have hb : [rd s'.M (colB + n + j), rd s'.M (colB + n + j + S), rd s'.M (colB + n + j + 2 * S),
          rd s'.M (colB + n + j + 3 * S)] = blkW n (fun m r => rd s.M (colB + m * S + r)) j := by
        have e : ∀ x y : ℕ, x = y → rd s.M x = rd s.M y := fun _ _ h => h ▸ rfl
        rw [hr _ (by omega), hr _ (by omega), hr _ (by omega), hr _ (by omega)]
        simp only [blkW, List.cons.injEq, and_true]
        exact ⟨e _ _ (by ring), e _ _ (by ring), e _ _ (by ring), e _ _ (by ring)⟩
      rw [b1, i5, hb, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      simp only [List.append_assoc]
  have hfin := loopK_run I lfBody P s0 hM0 (c := rLC) (n := rLN) (K := n)
    (by decide) (by decide) (by decide) n0 hn h0 hstep
  obtain ⟨f1, -, -, f4, f5⟩ := hfin
  refine ⟨?_, f4, f1⟩
  rw [f5, leafWords]
  simp
end Sem
end Lvm6.X
end ScopeLvm6XLeaf
section ScopeLvm6XBridge
set_option autoImplicit false
namespace Lvm6.X
open RecursionFast RecursionFast.Keccak Lvm.X LeanVM.Parameters
def colsOf (k : ℕ) (q : Stack) : Cols := fun s r => (slot k q r s).toBitVec
theorem xs6_colsOf (k : ℕ) (q : Stack) : xs6 (2 ^ k) (colsOf k q) = blocksOfAt k q := by
  simp only [xs6, blocksOfAt]
  refine List.map_congr_left fun i _ => digest_ext_dLane fun j hj => ?_
  rw [dLane_digW (by simp [blkW]) hj, dLane_ofWords _ hj]
  interval_cases j <;> rfl
end Lvm6.X
end ScopeLvm6XBridge
section ScopeLvm6XChild
namespace Lvm6.X
open RecursionFast Lvm.X
def sigOf (W : ℕ → Word) (b : ℕ) : Sig :=
  ⟨(W b).toNat, (List.range wotsLen).map fun e => digW (wsAt W (b + 1 + 4 * e) 4),
    (List.range sigHeight).map fun e => digW (wsAt W (b + 1 + 4 * wotsLen + 4 * e) 4)⟩
theorem flatMap_wsAt4 (W : ℕ → Word) (u : ℕ) :
    ∀ k, (List.range k).flatMap (fun e => wsAt W (u + 4 * e) 4) = wsAt W u (4 * k)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_wsAt4 W u k, List.flatMap_singleton,
      show 4 * (k + 1) = 4 * k + 4 by ring, wsAt_add]
theorem sigWords_sigOf (W : ℕ → Word) (b : ℕ) : sigWords (sigOf W b) = wsAt W b 597 := by
  have e1 : (List.range wotsLen).flatMap (fun e => packBytes (digW (wsAt W (b + 1 + 4 * e) 4)).toList) =
      wsAt W (b + 1) 532 := by
    rw [List.flatMap_congr (fun e _ => packBytes_digW (length_wsAt W _ 4)), flatMap_wsAt4 W (b + 1) wotsLen,
      show 4 * wotsLen = 532 from rfl]
  have e2 : (List.range sigHeight).flatMap
      (fun e => packBytes (digW (wsAt W (b + 1 + 4 * wotsLen + 4 * e) 4)).toList) = wsAt W (b + 533) 64 := by
    rw [List.flatMap_congr (fun e _ => packBytes_digW (length_wsAt W _ 4)),
      flatMap_wsAt4 W (b + 1 + 4 * wotsLen) sigHeight, show 4 * wotsLen = 532 from rfl,
      show 4 * sigHeight = 64 from rfl, show b + 1 + 532 = b + 533 by ring]
  simp only [sigWords, sigOf, List.flatMap_map, e1, e2, toWord_toNat]
  rw [show 597 = 1 + 532 + 64 from rfl, wsAt_add, wsAt_add, show b + 1 + 532 = b + 533 by ring,
    show wsAt W b 1 = [W b] by simp [wsAt]]
  simp
  def rCV : ℕ := 246
  def rCP : ℕ := 247
  def rCN : ℕ := 248
  def rCC : ℕ := 249
def cpBody : XIR := .seq (.load rCV rCP) (.seq (.out rCV) (.blk [.op .add rCP rCP cOne]))
def outCpIR (src n : ℕ) : XIR :=
  .seq (.blk [.const rCP (toWord src), .const rCN (toWord n)]) (.loopK rCC rCN (toWord n) cpBody)
theorem wf_outCpIR (src n : ℕ) : WF (outCpIR src n) := by
  simp +decide [outCpIR, cpBody, WF, Writes, Prim.dst, rCV, rCP, rCN, rCC, regs, cTmp]
theorem noLoopT_outCpIR (src n : ℕ) : NoLoopT (outCpIR src n) := by
  simp [outCpIR, cpBody, NoLoopT]
theorem sizeIR_outCpIR (src n : ℕ) : sizeIR (outCpIR src n) = 20 := by
  simp [outCpIR, cpBody, sizeIR, blkSteps]
theorem cost_outCpIR (src n t : ℕ) (hn : n < 2 ^ 64) : cost (outCpIR src n) t = 12 + 8 * n := by
  simp [outCpIR, cpBody, cost, blkSteps, toNat_toWord hn]
  ring
theorem outs_outCpIR (src n t : ℕ) (hn : n < 2 ^ 64) : outs (outCpIR src n) t = n := by
  simp [outCpIR, cpBody, outs, toNat_toWord hn]
section Sem
variable (I : Array Word)
theorem outCpIR_sem (s : St) (hM : Inv s.M) {src n : ℕ} (hsrcr : regs ≤ src) (hsrc : src + n < 2 ^ 64) :
    (semXIR I (outCpIR src n) s).o.toList = s.o.toList ++ wsAt (rd s.M) src n ∧
    (∀ x, regs ≤ x → rd (semXIR I (outCpIR src n) s).M x = rd s.M x) ∧
    Inv (semXIR I (outCpIR src n) s).M := by
  have hs := hM.1
  simp only [regs] at hs hsrcr
  have hn : n < 2 ^ 64 := by omega
  set pre : XIR := .blk [.const rCP (toWord src), .const rCN (toWord n)] with hpre
  have e : semXIR I (outCpIR src n) s = semXIR I (.loopK rCC rCN (toWord n) cpBody) (semXIR I pre s) := by
    simp only [outCpIR, hpre, semXIR_seq]
  have wpre : WF pre := by simp +decide [hpre, WF, Prim.dst, rCP, rCN]
  have hM0 := inv_sem I wpre hM
  have r0 : rd (semXIR I pre s).M rCP = toWord src ∧ rd (semXIR I pre s).M rCN = toWord n ∧
      (semXIR I pre s).o = s.o ∧ ∀ x, regs ≤ x → rd (semXIR I pre s).M x = rd s.M x := by
    simp only [hpre, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, trivial, fun x hx => ?_⟩
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rCP, rCN]; omega))
        only [rd_set_self, rd_set_ne]
    · simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rCP, rCN]; omega))
        only [rd_set_self, rd_set_ne]
    · simp only [regs] at hx
      simp (disch := first | decide | (simp only [rCP, rCN]; omega)) only [rd_set_ne]
  obtain ⟨p0, n0, o0, k0⟩ := r0
  rw [e]
  generalize semXIR I pre s = s0 at hM0 p0 n0 o0 k0
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ rd s'.M rCP = toWord (src + j) ∧
    (∀ x, regs ≤ x → rd s'.M x = rd s.M x) ∧ s'.o.toList = s.o.toList ++ wsAt (rd s.M) src j
  have hE : ∀ i, i ≠ rCC → i ≠ cTmp → rd (entryK rCC rCN (toWord n) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK rCC rCN (toWord n) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), ?_, fun x hx => ?_, ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), p0, Nat.add_zero]
    · simp only [regs] at hx
      rw [hE _ (by simp only [rCC]; omega) (by simp only [cTmp]; omega), k0 x (by simp only [regs]; omega)]
    · rw [o0]; simp [wsAt]
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS rCC (semXIR I cpBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4⟩
    have hs' := i1.1
    have h1 : rd s'.M cOne = 1 := i1.2 0 (by decide)
    simp only [regs] at hs'
    have wb : WF cpBody := by simp +decide [cpBody, WF, Prim.dst, rCV, rCP]
    have hd : ∀ y, y ≠ rCC → rd (decS rCC (semXIR I cpBody s')).M y = rd (semXIR I cpBody s').M y :=
      fun y hy => rd_decS (Ne.symm hy) _
    refine ⟨inv_decS (inv_sem I wb i1) (by decide), ?_, fun x hx => ?_, ?_⟩
    · rw [hd _ (by decide)]
      simp only [cpBody, semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rCV, rCP]; omega))
        only [rd_set_self, rd_set_ne, i2, h1, XOp.eval]
      rw [toWord_add_one, Nat.add_assoc]
    · rw [hd _ (by simp only [regs, rCC] at *; omega)]
      simp only [regs] at hx
      simp only [cpBody, semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [rCV, rCP]; omega)) only [rd_set_ne]
      exact i3 x (by simp only [regs]; omega)
    · rw [show (decS rCC (semXIR I cpBody s')).o = (semXIR I cpBody s').o from rfl]
      simp only [cpBody, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push]
      simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rCV, rCP]; omega))
        only [rd_set_self, rd_set_ne, i2, toNat_toWord (show src + j < 2 ^ 64 by omega)]
      rw [i4, i3 _ (by simp only [regs]; omega), wsAt_add, List.append_assoc]
      simp [wsAt]
  have hfin := loopK_run I cpBody P s0 hM0 (c := rCC) (n := rCN) (K := n)
    (by decide) (by decide) (by decide) n0 hn h0 hstep
  obtain ⟨f1, -, f3, f4⟩ := hfin
  exact ⟨f4, f3, f1⟩
end Sem
def readTrace6 (lens : List ℕ) (W : ℕ → Word) : Trace :=
  q0Ent W :: (walk 6 lens).map fun x => entAt W x.1 x.2
end Lvm6.X
end ScopeLvm6XChild
section ScopeLvm6XLeft
set_option autoImplicit false
namespace Lvm6.X
open RecursionFast Lvm Lvm.X
def okX : Seg → Bool
  | .nil | .wd _ | .sh8 _ => true
  | .cat x y => okX x && okX y
  | .cp _ n => decide (n < 2 ^ 32)
  | .rep c _ x => decide (c < 2 ^ 32) && okX x
  | .sibc o => decide (4 ≤ o)
  | _ => false
theorem okSeg_of_okX : ∀ (s : Seg), okX s = true → okSeg s = true
  | .nil, _ => rfl
  | .cat x y, h => by
    simp only [okX, Bool.and_eq_true] at h
    simp only [okSeg, okSeg_of_okX x h.1, okSeg_of_okX y h.2, Bool.and_self]
  | .wd _, _ => rfl
  | .cp _ _, h => h
  | .rep _ _ x, h => by
    simp only [okX, Bool.and_eq_true] at h
    simp only [okSeg, h.1, okSeg_of_okX x h.2, Bool.and_self]
  | .shw _, h => by simp [okX] at h
  | .sh8 _, _ => rfl
  | .kite _ _, h => by simp [okX] at h
  | .sibc _, h => h
theorem cost_segIR_okX (ap : AP) (t : ℕ) : ∀ (s : Seg) (d : ℕ), okX s = true → cost (segIR ap d s) t = segCost s
  | .nil, _, _ => by simp [segIR, cost, segCost, blkSteps]
  | .cat x y, d, h => by
    simp only [okX, Bool.and_eq_true] at h
    simp only [segIR, cost, segCost, cost_segIR_okX ap t x d h.1, cost_segIR_okX ap t y d h.2]
  | .wd _, _, _ => by simp [segIR, cost, segCost, blkSteps]
  | .cp _ n, _, h => by
    simp only [okX, decide_eq_true_eq] at h
    simp [segIR, cpIR, ldw, ldPs, cost, segCost, blkSteps, toNat_toWord (show n < 2 ^ 64 by omega)] <;> omega
  | .rep c _ x, d, h => by
    simp only [okX, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [segIR, cost, segCost, blkSteps, List.length_cons, List.length_nil, cost_segIR_okX ap t x (d + 1) h.2,
      toNat_toWord (show c < 2 ^ 64 by omega)]
    norm_num
    ring
  | .shw _, _, h => by simp [okX] at h
  | .sh8 _, _, _ => by simp [segIR, ldw, ldPs, cost, segCost, blkSteps]
  | .kite _ _, _, h => by simp [okX] at h
  | .sibc _, _, _ => by simp [segIR, sibcIR, cmpW, cmpMask, cpIR, ldw, ldPs, cost, segCost, blkSteps, toNat_toWord]
def entSeg (u len : ℕ) : Seg := .cat (.wd (toWord len)) (.cp (u + 1) (len / 8 + 4))
def trSegs6 : ℕ → List ℕ → Seg
  | _, [] => .nil
  | u, len :: r => .cat (entSeg u len) (trSegs6 (u + 5 + len / 8) r)
def trSeg6 (lens : List ℕ) : Seg :=
  .cat (.wd (toWord (lens.length + 1))) (.cat (.wd (toWord 7)) (.cat (.sh8 1) (.cat (.cp 2 4) (trSegs6 6 lens))))
section Words
variable (W : ℕ → Word)
theorem trW6 : ∀ (u : ℕ) (r : List ℕ), (∀ len ∈ r, len % 8 = 0) →
    ((walk u r).map fun x => entAt W x.1 x.2).flatMap
        (fun e => bytesWords e.1.data.toList ++ packBytes e.2.toList) = segOut W false 0 (trSegs6 u r)
  | _, [], _ => rfl
  | u, len :: r, h8 => by
    simp only [walk, List.map_cons, List.flatMap_cons]
    rw [entryWords_entAt W u len (h8 len (by simp)), trW6 _ r (fun l hl => h8 l (List.mem_cons_of_mem _ hl))]
    simp only [trSegs6, entSeg, segOut, entW, wsAt, Nat.zero_add, List.cons_append, List.nil_append,
      List.append_assoc]
theorem logWords_readTrace6 (lens : List ℕ) (h8 : ∀ len ∈ lens, len % 8 = 0) :
    logWords (readTrace6 lens W) = segOut W false 0 (trSeg6 lens) := by
  rw [logWords, readTrace6, List.flatMap_cons, entryWords_q0, trW6 W 6 lens h8]
  simp only [trSeg6, segOut, List.length_cons, List.length_map, length_walk, wsAt, Nat.zero_add,
    List.cons_append, List.nil_append]
end Words
theorem readTrace6_congr {W W' : ℕ → Word} (lens : List ℕ) (h : ∀ v < 6 + lanesOf lens, W v = W' v) :
    readTrace6 lens W = readTrace6 lens W' := by
  have hq : q0Ent W = q0Ent W' := by
    have e1 : W 1 = W' 1 := h 1 (by omega)
    have e2 : wsAt W 2 4 = wsAt W' 2 4 := List.map_congr_left fun j hj => h _ (by simp at hj; omega)
    simp only [q0Ent, e1, e2]
  rw [readTrace6, readTrace6, hq]
  congr 1
  exact List.map_congr_left fun x hx => entAt_congr fun v hv => h v (by have := walk_lt 6 lens x hx; omega)
def segsF (f : ℕ → ℕ → Seg) : ℕ → List ℕ → Seg
  | _, [] => .nil
  | u, len :: r => .cat (f u len) (segsF f (u + 5 + len / 8) r)
theorem trSegs6_eq : ∀ (u : ℕ) (r : List ℕ), trSegs6 u r = segsF entSeg u r
  | _, [] => rfl
  | u, len :: r => by rw [trSegs6, segsF, trSegs6_eq _ r]
def rep1 (c s : ℕ) (x : Seg) : Seg := if c = 1 then x else .rep c s x
def runLens (rs : List (ℕ × ℕ)) : List ℕ := rs.flatMap fun r => List.replicate r.1 r.2
def runsF (f : ℕ → ℕ → Seg) : ℕ → List (ℕ × ℕ) → Seg
  | _, [] => .nil
  | u, r :: rs => .cat (rep1 r.1 (5 + r.2 / 8) (f u r.2)) (runsF f (u + r.1 * (5 + r.2 / 8)) rs)
def blkLens (bs : List (ℕ × List (ℕ × ℕ))) : List ℕ :=
  bs.flatMap fun b => (List.replicate b.1 (runLens b.2)).flatten
def blksF (f : ℕ → ℕ → Seg) : ℕ → List (ℕ × List (ℕ × ℕ)) → Seg
  | _, [] => .nil
  | u, b :: bs => .cat (rep1 b.1 (lanesOf (runLens b.2)) (runsF f u b.2))
      (blksF f (u + b.1 * lanesOf (runLens b.2)) bs)
theorem lanesOf_append (l₁ l₂ : List ℕ) : lanesOf (l₁ ++ l₂) = lanesOf l₁ + lanesOf l₂ := by
  simp only [lanesOf, List.map_append, List.sum_append]
theorem lanesOf_replicate (c len : ℕ) : lanesOf (List.replicate c len) = c * (5 + len / 8) := by
  simp only [lanesOf, List.map_replicate, List.sum_replicate, smul_eq_mul]
theorem lanesOf_flatten_replicate (L : List ℕ) : ∀ t, lanesOf (List.replicate t L).flatten = t * lanesOf L
  | 0 => by simp [lanesOf]
  | t + 1 => by rw [List.replicate_succ, List.flatten_cons, lanesOf_append, lanesOf_flatten_replicate L t]; ring
section Comp
variable (W : ℕ → Word)
def Shift (f : ℕ → ℕ → Seg) : Prop := ∀ b u len, segOut W false b (f u len) = segOut W false 0 (f (b + u) len)
theorem shift_entSeg : Shift W entSeg := fun b u len => by
  simp only [entSeg, segOut, Nat.zero_add, List.cons_append, List.nil_append, List.cons.injEq, true_and]
  exact List.map_congr_left fun j _ => by rw [Nat.add_assoc b u 1]
theorem segOut_rep_succ (b c s : ℕ) (x : Seg) :
    segOut W false b (.rep (c + 1) s x) = segOut W false b x ++ segOut W false (b + s) (.rep c s x) := by
  simp only [segOut]
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.mul_zero, Nat.add_zero]
  congr 1
  exact List.flatMap_congr fun j _ => by congr 1; simp only [Nat.succ_eq_add_one]; ring
theorem segOut_rep1 (b c s : ℕ) (x : Seg) : segOut W false b (rep1 c s x) = segOut W false b (.rep c s x) := by
  unfold rep1
  split_ifs with h
  · subst h; rw [segOut_rep_succ]; simp [segOut]
  · rfl
theorem segOut_segsF_append (f : ℕ → ℕ → Seg) : ∀ (u : ℕ) (l₁ l₂ : List ℕ),
    segOut W false 0 (segsF f u (l₁ ++ l₂)) =
      segOut W false 0 (segsF f u l₁) ++ segOut W false 0 (segsF f (u + lanesOf l₁) l₂)
  | u, [], l₂ => by simp [segsF, segOut, lanesOf]
  | u, len :: r, l₂ => by
    rw [List.cons_append, segsF, segsF, segOut, segOut, segOut_segsF_append f _ r l₂, List.append_assoc]
    simp only [lanesOf, List.map_cons, List.sum_cons]
    rw [show u + 5 + len / 8 + (List.map (fun len => 5 + len / 8) r).sum =
      u + (5 + len / 8 + (List.map (fun len => 5 + len / 8) r).sum) by omega]
theorem segOut_rep_run {f : ℕ → ℕ → Seg} (hf : Shift W f) (u len : ℕ) : ∀ (c b : ℕ),
    segOut W false b (.rep c (5 + len / 8) (f u len)) = segOut W false 0 (segsF f (b + u) (List.replicate c len))
  | 0, _ => by simp [segOut, segsF]
  | c + 1, b => by
    rw [segOut_rep_succ, segOut_rep_run hf u len c, hf, List.replicate_succ, segsF, segOut,
      show b + (5 + len / 8) + u = b + u + 5 + len / 8 by omega]
theorem segOut_runsF {f : ℕ → ℕ → Seg} (hf : Shift W f) : ∀ (rs : List (ℕ × ℕ)) (b u : ℕ),
    segOut W false b (runsF f u rs) = segOut W false 0 (segsF f (b + u) (runLens rs))
  | [], _, _ => rfl
  | r :: rs, b, u => by
    have e : runLens (r :: rs) = List.replicate r.1 r.2 ++ runLens rs := by simp [runLens]
    rw [runsF, segOut, segOut_rep1, segOut_rep_run W hf, segOut_runsF hf rs, e, segOut_segsF_append,
      lanesOf_replicate, show b + (u + r.1 * (5 + r.2 / 8)) = b + u + r.1 * (5 + r.2 / 8) by omega]
theorem segOut_rep_blk {f : ℕ → ℕ → Seg} (hf : Shift W f) (u : ℕ) (rs : List (ℕ × ℕ)) : ∀ (t b : ℕ),
    segOut W false b (.rep t (lanesOf (runLens rs)) (runsF f u rs)) =
      segOut W false 0 (segsF f (b + u) (List.replicate t (runLens rs)).flatten)
  | 0, _ => by simp [segOut, segsF]
  | t + 1, b => by
    rw [segOut_rep_succ, segOut_rep_blk hf u rs t, segOut_runsF W hf, List.replicate_succ, List.flatten_cons,
      segOut_segsF_append, show b + lanesOf (runLens rs) + u = b + u + lanesOf (runLens rs) by omega]
theorem segOut_blksF {f : ℕ → ℕ → Seg} (hf : Shift W f) : ∀ (bs : List (ℕ × List (ℕ × ℕ))) (u : ℕ),
    segOut W false 0 (blksF f u bs) = segOut W false 0 (segsF f u (blkLens bs))
  | [], _ => rfl
  | b :: bs, u => by
    have e : blkLens (b :: bs) = (List.replicate b.1 (runLens b.2)).flatten ++ blkLens bs := by simp [blkLens]
    rw [blksF, segOut, segOut_rep1, segOut_rep_blk W hf, segOut_blksF hf bs, e, segOut_segsF_append,
      lanesOf_flatten_replicate, Nat.zero_add]
end Comp
def leftPre (tB : ℕ) : XIR := .blk [.const oR (toWord tB), .const (oBd 0) (toWord 0), .const oKF 0]
end Lvm6.X
end ScopeLvm6XLeft
end
