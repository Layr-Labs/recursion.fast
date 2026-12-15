-- Tag-aware XIR log index (`idxIR4T`) and tag-aware full/228-bit/224-bit binary search (`lookTIR`),
-- sorting entries by `(sortTag(I[x]), a0, a1, a2, a3, x)` so P17 (228-bit, tag 0) and P17B
-- (224-bit bipartite, tags 1 and 2) never collide with Fiat-Shamir entries (tag 3).
import BipartiteMerkle
import ProjectedMachineLookup
import LvmXDecCost

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

namespace Lvm.Bip

open RecursionFast Lvm.X Multiproof.TruncatedMerkle

/-! ## 224-bit packed word projection lemmas (mirror of `ProjectedTapeWords`) -/

private theorem trim224_getFin (d : Digest) (i : Fin 32) :
    (trimDigest224 d)[i] = if kept224 i then d[i] else 0 := by
  have h := trimDigest224_byte d i
  change (trimDigest224 d)[i].toFin = if kept224 i then d[i].toFin else 0 at h
  by_cases hk : kept224 i
  · rw [ite_eq_left hk] at h ⊢; exact UInt8.toFin_inj.mp h
  · rw [ite_eq_right hk] at h ⊢; exact UInt8.toFin_inj.mp h

private theorem trim224_getElem (d : Digest) (i : ℕ) (hi : i < 32) :
    (trimDigest224 d)[i] = if i < 24 ∨ 28 ≤ i then d[i] else 0 :=
  trim224_getFin d ⟨i, hi⟩

private theorem prefix224_slice (d : Digest) (j : ℕ) (hj : j < 3) :
    ((trimDigest224 d).toList.drop (8 * j)).take 8 = (d.toList.drop (8 * j)).take 8 := by
  apply List.ext_getElem
  · simp
  · intro k hl hr
    simp only [List.length_take, List.length_drop, Vector.length_toList] at hl hr
    simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
    rw [trim224_getElem, ite_eq_left]
    exact Or.inl (by omega)

private theorem last224_slice (d : Digest) :
    ((trimDigest224 d).toList.drop 24).take 8 = [0, 0, 0, 0] ++ d.toList.drop 28 := by
  apply List.ext_getElem
  · simp
  · intro k hl hr
    have hk : k < 8 := by simpa using hl
    simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
    rw [trim224_getElem]
    by_cases h4 : k < 4
    · have hno : ¬ (24 + k < 24 ∨ 28 ≤ 24 + k) := by omega
      rw [ite_eq_right hno,
        List.getElem_append_left (show k < ([0, 0, 0, 0] : List UInt8).length by simp; omega)]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    · have hyes : 24 + k < 24 ∨ 28 ≤ 24 + k := Or.inr (by omega)
      rw [ite_eq_left hyes,
        List.getElem_append_right (show ([0, 0, 0, 0] : List UInt8).length ≤ k by simp; omega)]
      simp only [List.length_cons, List.length_nil, List.getElem_drop, Vector.getElem_toList]
      congr 1; omega

theorem packed_trim224_early (d : Digest) {j : ℕ} (hj : j < 3) :
    (packBytes (trimDigest224 d).toList).getD j 0 = (packBytes d.toList).getD j 0 := by
  rw [cr_pk_getD', cr_pk_getD', prefix224_slice d j hj]

theorem packed_trim224_last (d : Digest) :
    (packBytes (trimDigest224 d).toList).getD 3 0 = wordLabel224 ((packBytes d.toList).getD 3 0) := by
  rw [cr_pk_getD', cr_pk_getD']
  change toWord (ofLE (((trimDigest224 d).toList.drop 24).take 8)) =
    wordLabel224 (toWord (ofLE ((d.toList.drop 24).take 8)))
  rw [last224_slice]
  have hlen : (d.toList.drop 24).length = 8 := by simp
  have hwhole : (d.toList.drop 24).take 8 = d.toList.drop 24 := List.take_of_length_le hlen.le
  rw [hwhole]
  have hsplit : (d.toList.drop 24).drop 4 = d.toList.drop 28 := by simp [List.drop_drop]
  have hdiv32 : ofLE (d.toList.drop 28) = ofLE (d.toList.drop 24) / 2 ^ 32 := by
    rw [← hsplit]
    exact (ofLE_drop_div _ 4 (by omega : 4 ≤ (d.toList.drop 24).length)).symm
  have hfit : ofLE (d.toList.drop 24) < 2 ^ 64 := by
    have h := ofLE_lt (d.toList.drop 24); rwa [hlen] at h
  have hzeros : ofLE ([0, 0, 0, 0] ++ d.toList.drop 28) = ofLE (d.toList.drop 24) / 2 ^ 32 * 2 ^ 32 := by
    rw [ofLE_concat, show ofLE ([0, 0, 0, 0] : List UInt8) = 0 from rfl, Nat.zero_add, hdiv32]
    change 2 ^ 32 * (ofLE (d.toList.drop 24) / 2 ^ 32) = _
    rw [Nat.mul_comm]
  have hfit2 : ofLE (d.toList.drop 24) / 2 ^ 32 * 2 ^ 32 < 2 ^ 64 :=
    (Nat.div_mul_le_self _ _).trans_lt hfit
  apply BitVec.eq_of_toNat_eq
  rw [hzeros, toNat_toWord hfit2]
  simp only [wordLabel224, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    toNat_toWord hfit, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt hfit2).symm

theorem wordLabel224_toNat (w : Word) : (wordLabel224 w).toNat = w.toNat / 2 ^ 32 * 2 ^ 32 := by
  simp only [wordLabel224, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt ((Nat.div_mul_le_self _ _).trans_lt w.isLt)

theorem wordLabel224_le (w : Word) : wordLabel224 w ≤ w := by
  rw [BitVec.le_def, wordLabel224_toNat]; exact Nat.div_mul_le_self _ _

theorem wordLabel224_le_mono {a b : Word} (h : a ≤ b) : wordLabel224 a ≤ wordLabel224 b := by
  rw [BitVec.le_def, wordLabel224_toNat, wordLabel224_toNat]
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right h)

theorem wordLabel224_lower_bound (q a : Word) (ht : wordLabel224 q = q) :
    a < q ↔ wordLabel224 a < q := by
  constructor
  · intro h
    have hle : (wordLabel224 a).toNat ≤ a.toNat := wordLabel224_le a
    change a.toNat < q.toNat at h; change (wordLabel224 a).toNat < q.toNat; omega
  · intro h
    by_contra hc
    have hw := wordLabel224_le_mono (BitVec.not_lt.mp hc)
    rw [ht] at hw
    change q.toNat ≤ (wordLabel224 a).toNat at hw
    change (wordLabel224 a).toNat < q.toNat at h
    omega

theorem trimmed224_lex_compare (q a : Digest) (hq : trimDigest224 q = q) :
    lexW (lanes a) (lanes q) = lexW (lanes (trimDigest224 a)) (lanes q) := by
  have wordFixed : wordLabel224 ((lanes q).getD 3 0) = (lanes q).getD 3 0 := by
    have h := (packed_trim224_last q).symm; rwa [hq] at h
  unfold lanes at wordFixed ⊢
  rw [cr_pk_digest_eq4 a, cr_pk_digest_eq4 (trimDigest224 a), cr_pk_digest_eq4 q,
    packed_trim224_early _ (by decide : 0 < 3), packed_trim224_early _ (by decide : 1 < 3),
    packed_trim224_early _ (by decide : 2 < 3), packed_trim224_last]
  have same : decide ((packBytes a.toList).getD 3 0 < (packBytes q.toList).getD 3 0) =
      decide (wordLabel224 ((packBytes a.toList).getD 3 0) < (packBytes q.toList).getD 3 0) :=
    congrArg (fun prop : Prop => @decide prop (Classical.propDecidable prop))
      (propext (wordLabel224_lower_bound _ _ wordFixed)) |> fun h => by simpa using h
  simp only [lexW, Bool.and_false, Bool.or_false, same]

theorem label224_lex_le (d : Digest) :
    lexW (lanes (trimDigest224 d)) (lanes d) = true ∨ lanes (trimDigest224 d) = lanes d := by
  by_cases e : wordLabel224 ((lanes d).getD 3 0) = (lanes d).getD 3 0
  · right; unfold lanes at e ⊢
    rw [cr_pk_digest_eq4 (trimDigest224 d), cr_pk_digest_eq4 d,
      packed_trim224_early _ (by decide : 0 < 3), packed_trim224_early _ (by decide : 1 < 3),
      packed_trim224_early _ (by decide : 2 < 3), packed_trim224_last, e]
  · left
    have hle := wordLabel224_le ((lanes d).getD 3 0)
    have hlt : wordLabel224 ((lanes d).getD 3 0) < (lanes d).getD 3 0 := by
      apply BitVec.lt_def.mpr
      exact Nat.lt_of_le_of_ne hle (fun h => e (BitVec.eq_of_toNat_eq h))
    unfold lanes at hlt ⊢
    rw [cr_pk_digest_eq4 (trimDigest224 d), cr_pk_digest_eq4 d,
      packed_trim224_early _ (by decide : 0 < 3), packed_trim224_early _ (by decide : 1 < 3),
      packed_trim224_early _ (by decide : 2 < 3), packed_trim224_last]
    simp only [lexW, hlt, decide_true, decide_eq_true_eq, Bool.or_true, Bool.or_false,
      Bool.and_true, Bool.and_false, lt_irrefl, true_and, false_or, or_false]

theorem projected224_before {a b : Digest} (before : lexW (lanes a) (lanes b) = true)
    (unique : trimDigest224 a ≠ trimDigest224 b) :
    lexW (lanes a) (lanes (trimDigest224 b)) = true := by
  have diff : lanes (trimDigest224 a) ≠ lanes (trimDigest224 b) :=
    fun e => unique (packBytes_digest_inj e)
  have len : (lanes (trimDigest224 a)).length = (lanes (trimDigest224 b)).length := by
    simp [lanes, packBytes_digest_length]
  rcases lexW_total _ _ len diff with forward | backward
  · rwa [trimmed224_lex_compare _ _ (trimDigest224_idempotent b)]
  · rw [← trimmed224_lex_compare _ _ (trimDigest224_idempotent a)] at backward
    have opposite : lexW (lanes b) (lanes a) = true := by
      rcases label224_lex_le a with earlier | equal
      · exact lexW_trans _ _ _ backward earlier
      · rwa [equal] at backward
    have cycle := lexW_trans _ _ _ before opposite
    rw [lexW_irrefl] at cycle
    exact Bool.noConfusion cycle

def lanesLabel224 (a : List Word) : List Word := a.take 3 ++ [wordLabel224 (a.getD 3 0)]

theorem lanesLabel224_digest (d : Digest) : lanesLabel224 (lanes d) = lanes (trimDigest224 d) := by
  unfold lanesLabel224 lanes
  conv_lhs => arg 1; arg 2; rw [cr_pk_digest_eq4 d]
  rw [cr_pk_digest_eq4 (trimDigest224 d), packed_trim224_early _ (by decide : 0 < 3),
    packed_trim224_early _ (by decide : 1 < 3), packed_trim224_early _ (by decide : 2 < 3),
    packed_trim224_last]
  rfl

theorem decide_lanesLabel224 (A : List Word) (hA : A.length = 4) (t0 t1 t2 t3 : Word) (p : Bool) :
    (p && decide (A.getD 0 0 = t0) && decide (A.getD 1 0 = t1) && decide (A.getD 2 0 = t2) &&
      decide (wordLabel224 (A.getD 3 0) = t3)) = (p && decide (lanesLabel224 A = [t0, t1, t2, t3])) := by
  match A, hA with
  | [a0, a1, a2, a3], _ => simp [lanesLabel224, Bool.and_assoc]

/-! ## Sort tag permutation (`0 = 65B`, `1 = 66/257/481B`, `2 = 64/256/512B`, `3 = other`) -/

/-- Permuted tag index putting P17B's 65-byte and 66/257/481-byte tags first to minimize XIR size. -/
def sortTagLen (n : ℕ) : ℕ :=
  if n = 65 then 0
  else if n = 66 ∨ n = 257 ∨ n = 481 then 1
  else if n = 64 ∨ n = 256 ∨ n = 512 then 2
  else 3

def sortTagOfQTag : Fin 4 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 3

theorem sortTagLen_eq (n : ℕ) : sortTagLen n = sortTagOfQTag (qTagLen n) := by
  unfold sortTagLen qTagLen
  by_cases h65 : n = 65
  · subst h65; rfl
  · by_cases h1 : n = 66 ∨ n = 257 ∨ n = 481
    · rcases h1 with rfl | rfl | rfl <;> rfl
    · by_cases h0 : n = 64 ∨ n = 256 ∨ n = 512
      · rcases h0 with rfl | rfl | rfl <;> rfl
      · simp [h65, h1, h0, sortTagOfQTag]

theorem sortTagOfQTag_inj {a b : Fin 4} (h : sortTagOfQTag a = sortTagOfQTag b) : a = b := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [sortTagOfQTag] at h ⊢

def sortTagW (w : Word) : Word := toWord (sortTagLen w.toNat)

/-- Tag-prefixed sort key `(sortTagW(I[x]), a0, a1, a2, a3, x)`. -/
def keyWT (I : Array Word) (x : Word) : List Word := sortTagW (I.getD x.toNat 0) :: keyW I x

def keyLtT (I : Array Word) (x y : Word) : Bool := lexW (keyWT I x) (keyWT I y)

theorem keyLtT_order (I : Array Word) : SOrd (keyLtT I) where
  irrefl a := lexW_irrefl _
  trans a b c := lexW_trans _ _ _
  total a b hab := lexW_total _ _ (by simp [keyWT, keyW]) fun e => hab (by
    simp only [keyWT, keyW, List.cons.injEq] at e; exact e.2.2.2.2.2.1)

/-! ## Branch-free tag computation (`tagPs`, 21 prims) and tagged comparator (`cmpIRT`) -/

/-- Compute `d := sortTagW(M[q]) ∈ {0, 1, 2, 3}` using only `d, rKc, rT1, rT2`. -/
def tagPs (d q : ℕ) : List Prim :=
  [.const rKc 65, .op .eq rT1 q rKc,
   .const rKc 3, .op .sub d rKc rT1, .op .sub d d rT1, .op .sub d d rT1,
   .const rKc 66, .op .eq rT1 q rKc,
   .const rKc 257, .op .eq rT2 q rKc, .op .or rT1 rT1 rT2,
   .const rKc 481, .op .eq rT2 q rKc, .op .or rT1 rT1 rT2,
   .op .sub d d rT1, .op .sub d d rT1,
   .const rKc 64, .op .eq rT1 q rKc,
   .const rKc 256, .op .eq rT2 q rKc, .op .or rT1 rT1 rT2,
   .const rKc 512, .op .eq rT2 q rKc, .op .or rT1 rT1 rT2,
   .op .sub d d rT1]

private theorem word_eq_of_toNat {v : Word} {n : ℕ} (hn : n < 2 ^ 64) (h : v.toNat = n) :
    v = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change v.toNat = (toWord n).toNat
  rw [h, toNat_toWord hn]

private theorem sortTagOfQTag_lt (q : Fin 4) : sortTagOfQTag q < 2 ^ 64 := by
  fin_cases q <;> decide

private theorem tagVal_eq (v : Word) :
    let i0 := XOp.eq.eval v 65
    let d1 := XOp.sub.eval (XOp.sub.eval (XOp.sub.eval 3 i0) i0) i0
    let i1 := XOp.or.eval (XOp.or.eval (XOp.eq.eval v 66) (XOp.eq.eval v 257)) (XOp.eq.eval v 481)
    let d2 := XOp.sub.eval (XOp.sub.eval d1 i1) i1
    let i2 := XOp.or.eval (XOp.or.eval (XOp.eq.eval v 64) (XOp.eq.eval v 256)) (XOp.eq.eval v 512)
    XOp.sub.eval d2 i2 = sortTagW v := by
  dsimp only
  by_cases h65 : v = 65; · subst h65; decide
  by_cases h66 : v = 66; · subst h66; decide
  by_cases h257 : v = 257; · subst h257; decide
  by_cases h481 : v = 481; · subst h481; decide
  by_cases h64 : v = 64; · subst h64; decide
  by_cases h256 : v = 256; · subst h256; decide
  by_cases h512 : v = 512; · subst h512; decide
  have n65 : v.toNat ≠ 65 := fun h => h65 (word_eq_of_toNat (by decide) h)
  have n66 : v.toNat ≠ 66 := fun h => h66 (word_eq_of_toNat (by decide) h)
  have n257 : v.toNat ≠ 257 := fun h => h257 (word_eq_of_toNat (by decide) h)
  have n481 : v.toNat ≠ 481 := fun h => h481 (word_eq_of_toNat (by decide) h)
  have n64 : v.toNat ≠ 64 := fun h => h64 (word_eq_of_toNat (by decide) h)
  have n256 : v.toNat ≠ 256 := fun h => h256 (word_eq_of_toNat (by decide) h)
  have n512 : v.toNat ≠ 512 := fun h => h512 (word_eq_of_toNat (by decide) h)
  simp only [XOp.eval, h65, h66, h257, h481, h64, h256, h512, ↓reduceIte,
    sortTagW, sortTagLen, n65, n66, n257, n481, n64, n256, n512, or_self]
  decide

private theorem tagPs_sem (I : Array Word) (s : St) (hM : Inv s.M) {d : ℕ} (hd : d = rKa ∨ d = rKb) :
    rd (semXIR I (.blk (tagPs d rQL)) s).M d = sortTagW (rd s.M rQL) := by
  have hs := hM.1; simp only [regs] at hs
  rcases hd with rfl | rfl <;>
  · simp only [tagPs, semXIR, runPrims, List.foldl, Prim.run, rKa, rKb, rQL, rKc, rT1, rT2]
    simp (disch := first | decide | omega | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne]
    exact tagVal_eq _

/-- Fold tag comparison `sortTagW(I[rX])` vs `sortTagW(I[rY])` on top of `rF`. -/
def cmpTagIR : XIR :=
  .seq (.input rQL rX) (.seq (.blk (tagPs rKa rQL))
    (.seq (.input rQL rY) (.seq (.blk (tagPs rKb rQL))
      (.blk [.op .ltu rG rKa rKb, .op .eq rH rKa rKb, .op .and rH rH rF, .op .or rF rG rH]))))

/-- Tagged comparison: `rF := keyLtT I (src[i]) (src[j])`. -/
def cmpIRT : XIR := .seq cmpIR cmpTagIR

theorem wf_cmpTagIR : WF cmpTagIR := by
  simp +decide [cmpTagIR, tagPs, WF, Prim.dst, rQL, rKa, rKb, rKc, rT1, rT2, rG, rH, rF]

theorem lo_cmpTagIR : Lo cmpTagIR := by
  simp +decide [cmpTagIR, tagPs, Lo, Prim.dst, regs, rQL, rKa, rKb, rKc, rT1, rT2, rG, rH, rF]

theorem wf_cmpIRT : WF cmpIRT := ⟨wf_cmpIR, wf_cmpTagIR⟩
theorem lo_cmpIRT : Lo cmpIRT := ⟨lo_cmpIR, lo_cmpTagIR⟩

private theorem cmpIR_keepXY (I : Array Word) (s : St) (hM : Inv s.M)
    (hi : regs ≤ (rd s.M rSrc + rd s.M rI).toNat) (hj : regs ≤ (rd s.M rSrc + rd s.M rJ).toNat) :
    rd (semXIR I cmpIR s).M rX = rd s.M (rd s.M rSrc + rd s.M rI).toNat ∧
    rd (semXIR I cmpIR s).M rY = rd s.M (rd s.M rSrc + rd s.M rJ).toNat := by
  have hs := hM.1; simp only [regs] at hs
  let p1 : XIR := .seq (.blk [.op .add rAd rSrc rI]) (.load rX rAd)
  let p2 : XIR := .seq (.blk [.op .add rAd rSrc rJ]) (.load rY rAd)
  let rest : XIR := .seq (aposIR rPa rX) (.seq (aposIR rPb rY)
    (.seq (.blk [.op .ltu rF rX rY]) (.seq (cmpWord 3) (.seq (cmpWord 2) (.seq (cmpWord 1) (cmpWord 0))))))
  have hcmpeq : semXIR I cmpIR s = semXIR I rest (semXIR I p2 (semXIR I p1 s)) := rfl
  rw [hcmpeq]
  have wf1 : WF p1 := by simp +decide [p1, WF, Prim.dst, rAd, rX]
  have wf2 : WF p2 := by simp +decide [p2, WF, Prim.dst, rAd, rY]
  have wfr : WF rest := by
    simp +decide [rest, aposIR, ceil8Ps, cmpWord, WF, Prim.dst, rPa, rPb, rQL, rKc, rT2, rF, rAd, rKa, rKb, rG, rH]
  have hM1 := inv_sem I wf1 hM
  have hM2 := inv_sem I wf2 hM1
  have hrX : rd (semXIR I rest (semXIR I p2 (semXIR I p1 s))).M rX = rd (semXIR I p2 (semXIR I p1 s)).M rX :=
    frame I rest _ wfr hM2 rX (by decide) (by
      simp +decide [rest, aposIR, ceil8Ps, cmpWord, Writes, Prim.dst, rPa, rPb, rQL, rKc, rT2, rF, rAd, rKa, rKb, rG, rH, rX])
  have hrY : rd (semXIR I rest (semXIR I p2 (semXIR I p1 s))).M rY = rd (semXIR I p2 (semXIR I p1 s)).M rY :=
    frame I rest _ wfr hM2 rY (by decide) (by
      simp +decide [rest, aposIR, ceil8Ps, cmpWord, Writes, Prim.dst, rPa, rPb, rQL, rKc, rT2, rF, rAd, rKa, rKb, rG, rH, rY])
  rw [hrX, hrY]
  have hX2 : rd (semXIR I p2 (semXIR I p1 s)).M rX = rd (semXIR I p1 s).M rX :=
    frame I p2 _ wf2 hM1 rX (by decide) (by simp +decide [p2, Writes, Prim.dst, rAd, rY, rX])
  have hSrc1 : rd (semXIR I p1 s).M rSrc = rd s.M rSrc :=
    frame I p1 _ wf1 hM rSrc (by decide) (by simp +decide [p1, Writes, Prim.dst, rAd, rX, rSrc])
  have hJ1 : rd (semXIR I p1 s).M rJ = rd s.M rJ :=
    frame I p1 _ wf1 hM rJ (by decide) (by simp +decide [p1, Writes, Prim.dst, rAd, rX, rJ])
  have hH1 : ∀ y, regs ≤ y → rd (semXIR I p1 s).M y = rd s.M y :=
    hframe I p1 s (by simp +decide [p1, Lo, Prim.dst, regs, rAd, rX])
  have hX1 : rd (semXIR I p1 s).M rX = rd s.M (rd s.M rSrc + rd s.M rI).toNat := by
    simp only [p1, semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by simp only [size_set, rX]; omega), rd_set_self (by simp only [rAd]; omega),
      rd_set_ne (by simp only [rAd, regs] at hi ⊢; omega)]
  have hY2 : rd (semXIR I p2 (semXIR I p1 s)).M rY = rd s.M (rd s.M rSrc + rd s.M rJ).toNat := by
    have hs1 := hM1.1; simp only [regs] at hs1
    simp only [p2, semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
    rw [rd_set_self (by simp only [size_set, rY]; omega), rd_set_self (by simp only [rAd]; omega),
      hSrc1, hJ1, rd_set_ne (by simp only [rAd, regs] at hj ⊢; omega), hH1 _ hj]
  exact ⟨hX2.trans hX1, hY2⟩

theorem cmpIRT_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (hi : regs ≤ (rd s.M rSrc + rd s.M rI).toNat) (hj : regs ≤ (rd s.M rSrc + rd s.M rJ).toNat) :
    rd (semXIR I cmpIRT s).M rF = bW (keyLtT I (rd s.M (rd s.M rSrc + rd s.M rI).toNat)
      (rd s.M (rd s.M rSrc + rd s.M rJ).toNat)) := by
  have hF0 := cmpIR_sem I s hM hi hj
  obtain ⟨hX0, hY0⟩ := cmpIR_keepXY I s hM hi hj
  have hM0 := inv_sem I wf_cmpIR hM
  rw [cmpIRT, semXIR_seq]
  set x := rd s.M (rd s.M rSrc + rd s.M rI).toNat
  set y := rd s.M (rd s.M rSrc + rd s.M rJ).toNat
  generalize semXIR I cmpIR s = s0 at hF0 hX0 hY0 hM0
  have hs0 := hM0.1; simp only [regs] at hs0
  rw [cmpTagIR, semXIR_seq]
  have hwf1 : WF (.input rQL rX) := by simp +decide [WF, rQL]
  have hM1 := inv_sem I hwf1 hM0
  have hq1 : rd (semXIR I (.input rQL rX) s0).M rQL = I.getD x.toNat 0 := by
    simp only [semXIR]; rw [rd_set_self (by simp only [rQL]; omega), hX0]
  have hY1 : rd (semXIR I (.input rQL rX) s0).M rY = y := by
    simp only [semXIR]; rw [rd_set_ne (by decide), hY0]
  have hF1 : rd (semXIR I (.input rQL rX) s0).M rF = bW (keyLt I x y) := by
    simp only [semXIR]; rw [rd_set_ne (by decide), hF0]
  generalize semXIR I (.input rQL rX) s0 = s1 at hM1 hq1 hY1 hF1
  rw [semXIR_seq]
  have hwf2 : WF (.blk (tagPs rKa rQL)) := by simp +decide [tagPs, WF, Prim.dst, rKa, rKc, rT1, rT2]
  have hM2 := inv_sem I hwf2 hM1
  have hKa2 : rd (semXIR I (.blk (tagPs rKa rQL)) s1).M rKa = sortTagW (I.getD x.toNat 0) := by
    rw [tagPs_sem I s1 hM1 (.inl rfl), hq1]
  have hY2 : rd (semXIR I (.blk (tagPs rKa rQL)) s1).M rY = y :=
    (frame I _ s1 hwf2 hM1 rY (by decide) (by simp +decide [tagPs, Writes, Prim.dst, rKa, rKc, rT1, rT2, rY])).trans hY1
  have hF2 : rd (semXIR I (.blk (tagPs rKa rQL)) s1).M rF = bW (keyLt I x y) :=
    (frame I _ s1 hwf2 hM1 rF (by decide) (by simp +decide [tagPs, Writes, Prim.dst, rKa, rKc, rT1, rT2, rF])).trans hF1
  generalize semXIR I (.blk (tagPs rKa rQL)) s1 = s2 at hM2 hKa2 hY2 hF2
  have hs2 := hM2.1; simp only [regs] at hs2
  rw [semXIR_seq]
  have hwf3 : WF (.input rQL rY) := by simp +decide [WF, rQL]
  have hM3 := inv_sem I hwf3 hM2
  have hq3 : rd (semXIR I (.input rQL rY) s2).M rQL = I.getD y.toNat 0 := by
    simp only [semXIR]; rw [rd_set_self (by simp only [rQL]; omega), hY2]
  have hKa3 : rd (semXIR I (.input rQL rY) s2).M rKa = sortTagW (I.getD x.toNat 0) := by
    simp only [semXIR]; rw [rd_set_ne (by decide), hKa2]
  have hF3 : rd (semXIR I (.input rQL rY) s2).M rF = bW (keyLt I x y) := by
    simp only [semXIR]; rw [rd_set_ne (by decide), hF2]
  generalize semXIR I (.input rQL rY) s2 = s3 at hM3 hq3 hKa3 hF3
  rw [semXIR_seq]
  have hwf4 : WF (.blk (tagPs rKb rQL)) := by simp +decide [tagPs, WF, Prim.dst, rKb, rKc, rT1, rT2]
  have hM4 := inv_sem I hwf4 hM3
  have hKb4 : rd (semXIR I (.blk (tagPs rKb rQL)) s3).M rKb = sortTagW (I.getD y.toNat 0) := by
    rw [tagPs_sem I s3 hM3 (.inr rfl), hq3]
  have hKa4 : rd (semXIR I (.blk (tagPs rKb rQL)) s3).M rKa = sortTagW (I.getD x.toNat 0) :=
    (frame I _ s3 hwf4 hM3 rKa (by decide) (by simp +decide [tagPs, Writes, Prim.dst, rKb, rKc, rT1, rT2, rKa])).trans hKa3
  have hF4 : rd (semXIR I (.blk (tagPs rKb rQL)) s3).M rF = bW (keyLt I x y) :=
    (frame I _ s3 hwf4 hM3 rF (by decide) (by simp +decide [tagPs, Writes, Prim.dst, rKb, rKc, rT1, rT2, rF])).trans hF3
  generalize semXIR I (.blk (tagPs rKb rQL)) s3 = s4 at hM4 hKa4 hKb4 hF4
  have hs4 := hM4.1; simp only [regs] at hs4
  simp only [semXIR, runPrims, List.foldl, Prim.run]
  simp (disch := first | decide | (simp only [size_set, rG, rH, rF]; omega)) only [rd_set_self, rd_set_ne]
  rw [hKa4, hKb4, hF4, fold_bW]
  rfl

/-! ## Tagged merge sort (`idxIR4T`) -/

def chooseIRT : XIR := .ite rG (.ite rH cmpIRT (.blk [.const rF 1])) (.blk [.const rF 0])
def stepIRT : XIR := .seq blockIR (.seq flagsIR (.seq chooseIRT (.seq advIR tailIR)))
def passIR4T (pL : ℕ) : XIR := .seq (.seq (passPre4 pL) (.loopT rCS rNS ⟨0, 1, 5⟩ stepIRT)) (.blk swapPs)
def sortIR4T (bX pL : ℕ) : XIR := .seq (sortPre4 bX pL) (.loopK rCP rNP 64 (passIR4T pL))
def idxIR4T (bX pL : ℕ) : XIR := .seq (walkIR4 bX pL) (sortIR4T bX pL)

theorem wf_chooseIRT : WF chooseIRT := ⟨⟨wf_cmpIRT, by simp +decide [WF, Prim.dst, rF]⟩, by simp +decide [WF, Prim.dst, rF]⟩
theorem lo_chooseIRT : Lo chooseIRT := ⟨⟨lo_cmpIRT, by simp +decide [Lo, Prim.dst, regs, rF]⟩, by simp +decide [Lo, Prim.dst, regs, rF]⟩

theorem nw_chooseIRT : ∀ r ∈ regL, ¬ Writes chooseIRT r := by
  simp +decide [regL, Writes, chooseIRT, cmpIRT, cmpIR, cmpTagIR, tagPs, cmpWord, aposIR, ceil8Ps,
    Prim.dst, rAd, rX, rY, rPa, rPb, rKa, rKb, rF, rG, rH, rQL, rKc, rT1, rT2, rI, rIE, rJ, rJE,
    rKk, rW2, rN, rSrc, rDst]

theorem wf_idxIR4T (bX pL : ℕ) : WF (idxIR4T bX pL) := by
  simp +decide [idxIR4T, walkIR4, walkPre4, walkBody, sortIR4T, sortPre4, passIR4T, passPre4, swapPs,
    stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpIR, cmpTagIR, tagPs, cmpWord,
    aposIR, ceil8Ps, minPs, readAt, WF, Writes, Prim.dst, rA, rN, rP, rXA, rQL, rT1, rT2, rKc, rCW, rW2,
    rSrc, rDst, rI, rIE, rJ, rJE, rKk, rAd, rX, rY, rPa, rPb, rKa, rKb, rF, rG, rH, rCP, rNP, rCS,
    rNS, rV, regs, cTmp, cOne]

theorem outs_idxIR4T (bX pL t : ℕ) : outs (idxIR4T bX pL) t = 0 := by
  simp [idxIR4T, walkIR4, walkPre4, walkBody, sortIR4T, sortPre4, passIR4T, passPre4, swapPs,
    stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpIR, cmpTagIR, tagPs, cmpWord,
    aposIR, ceil8Ps, minPs, readAt, outs]

theorem hasOut_idxIR4T (bX pL : ℕ) : hasOut (idxIR4T bX pL) = false := by
  simp [idxIR4T, walkIR4, walkPre4, walkBody, sortIR4T, sortPre4, passIR4T, passPre4, swapPs,
    stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpIR, cmpTagIR, tagPs, cmpWord,
    aposIR, ceil8Ps, minPs, readAt, hasOut]

theorem sizeIR_idxIR4T_val (bX pL : ℕ) : sizeIR (idxIR4T bX pL) = 406 := by
  simp only [idxIR4T, walkIR4, walkPre4, walkBody, sortIR4T, sortPre4, passIR4T, passPre4, swapPs,
    stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpIR, cmpTagIR, tagPs, cmpWord,
    aposIR, ceil8Ps, minPs, readAt, sizeIR, blkSteps, List.length_cons, List.length_nil, List.length_append]
  norm_num

theorem cost_idxIR4T (bX pL t : ℕ) : cost (idxIR4T bX pL) t = 2592 + t / 5 * 19039 := by
  simp only [idxIR4T, walkIR4, walkPre4, walkBody, sortIR4T, sortPre4, passIR4T, passPre4, swapPs,
    stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpIR, cmpTagIR, tagPs, cmpWord,
    aposIR, ceil8Ps, minPs, readAt, cost, blkSteps, List.length_cons, List.length_nil, List.length_append,
    Aff.eval, Nat.one_mul]
  norm_num
  (clear * - t; omega)

theorem safe_idxIR4T (bX pL : ℕ) {I : Array Word} {t : ℕ} (hp : pL < 2 ^ 64)
    (h : (I.getD pL 0).toNat ≤ t / 5) : Safe I t (idxIR4T bX pL) := by
  unfold idxIR4T walkIR4 sortIR4T passIR4T
  have hcnt : ∀ (p : XIR) (d : ℕ), WF p → d < regs → ∀ s : St, Inv s.M →
      (rd (semXIR I (.seq p (readAt d pL)) s).M d).toNat ≤ Aff.eval ⟨0, 1, 5⟩ t :=
    fun p d hP hd s hM => by rw [rd_seq_readAt I p s hP hM hd hp]; simpa [Aff.eval] using h
  refine .seq (.loopT (safe_of_noLoopT (by simp [walkPre4, readAt, NoLoopT]))
    (hcnt _ rN (by simp +decide [WF, Prim.dst, rP, rXA]) (by simp [rN, regs]))
    (safe_of_noLoopT (by simp [walkBody, NoLoopT]))) (.seq (safe_of_noLoopT (by
      simp [sortPre4, readAt, NoLoopT])) (.loopK (.seq (.loopT (safe_of_noLoopT (by
      simp [passPre4, readAt, NoLoopT])) (hcnt _ rNS (by simp +decide only [WF, Prim.dst, rI, rIE,
        rJ, rJE, rKk]) (by simp [rNS, regs])) (safe_of_noLoopT (by
        simp [stepIRT, blockIR, flagsIR, chooseIRT, advIR, tailIR, cmpIRT, cmpIR, cmpTagIR, cmpWord,
          aposIR, NoLoopT]))) (.blk _))))

private theorem chooseIRT_sem (I : Array Word) (s : St) (hM : Inv s.M) {S D n w : ℕ} {src : ℕ → Word}
    {τ : MS} (hR : Regs s.M S D n w τ) (hrS : regs ≤ S) (hbS : S + n < 2 ^ 64) (hB : Bnd n τ)
    (hsrc : ∀ a < n, rd s.M (S + a) = src a)
    (hG : rd s.M rG = bW (decide (τ.i < τ.iE))) (hH : rd s.M rH = bW (decide (τ.j < τ.jE))) :
    rd (semXIR I chooseIRT s).M rF = bW (takeL (keyLtT I) src τ) := by
  obtain ⟨b1, b2, b3, b4⟩ := hB
  have hs := hM.1; simp only [regs] at hs hrS
  rw [chooseIRT, semXIR_ite]
  by_cases g : τ.i < τ.iE
  · rw [hG, decide_eq_true g, if_neg bW_ne_zero, semXIR_ite]
    by_cases h : τ.j < τ.jE
    · rw [hH, decide_eq_true h, if_neg bW_ne_zero]
      have ha : ∀ a < n, regs ≤ (rd s.M rSrc + toWord a).toNat ∧
          rd s.M (rd s.M rSrc + toWord a).toNat = src a := fun a ha => by
        rw [hR.S, toWord_add, toNat_toWord (by omega), hsrc a ha]
        exact ⟨by simp only [regs]; omega, rfl⟩
      rw [cmpIRT_sem I s hM (by rw [hR.i]; exact (ha _ (by omega)).1)
        (by rw [hR.j]; exact (ha _ (by omega)).1), hR.i, hR.j, (ha _ (by omega)).2,
        (ha _ (by omega)).2]
      simp [takeL, g, h]
    · rw [hH, decide_eq_false h, if_pos bW_false]
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      rw [rd_set_self (by simp only [rF]; omega)]; simp [takeL, g, h, bW]
  · rw [hG, decide_eq_false g, if_pos bW_false]
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rF]; omega)]; simp [takeL, g, bW]

private theorem stepIRT_sem (I : Array Word) (s : St) {S D n w : ℕ} {src : ℕ → Word} {σ : MS}
    (hL : Lay S D n w s.M.size) (hR : Rel S D n w src s.M σ) (hk : σ.k < n) :
    Rel S D n w src (semXIR I stepIRT s).M (mstep (keyLtT I) src n w σ) ∧
      (mstep (keyLtT I) src n w σ).k = σ.k + 1 := by
  obtain ⟨hM, hRg, hsrc, hdst, hB⟩ := hR
  obtain ⟨tk, tdst, tB, tav⟩ := bstart_props hB hk (hL.pw (by omega))
  have hR1 := blockIR_sem I s hM hRg hB hk hL.bn hL.bw
  have hM1 := inv_sem I wf_blockIR hM
  have hH1 := hframe I _ s lo_blockIR
  have hz1 := size_sem I blockIR s
  have Lr := hL.rS; have Ld := hL.rD; have LbS := hL.bS
  simp only [regs] at Lr Ld
  simp only [mstep]; rw [stepIRT, semXIR_seq]
  generalize bstart n w σ = τ at tk tdst tB tav hR1
  generalize semXIR I blockIR s = s1 at hR1 hM1 hH1 hz1
  obtain ⟨b1, b2, b3, b4⟩ := tB
  have hfl : rd (semXIR I flagsIR s1).M rG = bW (decide (τ.i < τ.iE)) ∧
      rd (semXIR I flagsIR s1).M rH = bW (decide (τ.j < τ.jE)) := by
    have hs1 := hM1.1; simp only [regs] at hs1
    simp only [flagsIR, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rG, rH]; omega)) only [rd_set_self, rd_set_ne]
    · rw [hR1.i, hR1.iE, ltW_toWord (by omega) (by omega)]
    · rw [hR1.j, hR1.jE, ltW_toWord (by omega) (by omega)]
  have hR2 := hR1.sem (I := I) hM1 wf_flagsIR nw_flagsIR
  have hM2 := inv_sem I wf_flagsIR hM1
  have hH2 := hframe I _ s1 lo_flagsIR
  have hz2 := size_sem I flagsIR s1
  rw [semXIR_seq]
  generalize semXIR I flagsIR s1 = s2 at hfl hR2 hM2 hH2 hz2
  have hsrc2 : ∀ a < n, rd s2.M (S + a) = src a := fun a ha => by
    rw [hH2 _ (by simp only [regs]; omega), hH1 _ (by simp only [regs]; omega), hsrc a ha]
  have hF := chooseIRT_sem I s2 hM2 hR2 hL.rS LbS ⟨b1, b2, b3, b4⟩ hsrc2 hfl.1 hfl.2
  have hR3 := hR2.sem (I := I) hM2 wf_chooseIRT nw_chooseIRT
  have hM3 := inv_sem I wf_chooseIRT hM2
  have hH3 := hframe I _ s2 lo_chooseIRT
  have hz3 := size_sem I chooseIRT s2
  rw [semXIR_seq]
  generalize semXIR I chooseIRT s2 = s3 at hF hR3 hM3 hH3 hz3
  have hsrc3 : ∀ a < n, rd s3.M (S + a) = src a := fun a ha => by
    rw [hH3 _ (by simp only [regs]; omega), hsrc2 a ha]
  have hdst3 : ∀ a < n, rd s3.M (D + a) = τ.dst a := fun a ha => by
    rw [hH3 _ (by simp only [regs]; omega), hH2 _ (by simp only [regs]; omega),
      hH1 _ (by simp only [regs]; omega), hdst a ha, tdst]
  have hL3 : Lay S D n w s3.M.size := by rw [hz3, hz2, hz1]; exact hL
  rw [semXIR_seq, advIR, semXIR_ite, hF]
  by_cases hT : takeL (keyLtT I) src τ = true
  · have hi : τ.i < τ.iE := by simp [takeL] at hT; exact hT.1
    rw [hT, if_neg bW_ne_zero, if_pos rfl]
    obtain ⟨a1, a2, a3⟩ := adv_blk I s3 hM3 (.inl rfl) hR3.S hR3.i
    have hR4 : Regs (semXIR I (.blk [.op .add rAd rSrc rI, .op .add rI rI cOne]) s3).M S D n w
        { τ with i := τ.i + 1 } := ⟨a2, (a3 rIE (by simp [regL]) (by decide)).trans hR3.iE,
      (a3 rJ (by simp [regL]) (by decide)).trans hR3.j, (a3 rJE (by simp [regL]) (by decide)).trans hR3.jE,
      (a3 rKk (by simp [regL]) (by decide)).trans hR3.k, (a3 rW2 (by simp [regL]) (by decide)).trans hR3.w,
      (a3 rN (by simp [regL]) (by decide)).trans hR3.n, (a3 rSrc (by simp [regL]) (by decide)).trans hR3.S,
      (a3 rDst (by simp [regL]) (by decide)).trans hR3.D⟩
    have hP : Lo (.blk [.op .add rAd rSrc rI, .op .add rI rI cOne]) := by simp +decide [Lo, Prim.dst, regs, rAd, rI]
    have hM4 := inv_sem I (P := .blk [.op .add rAd rSrc rI, .op .add rI rI cOne])
      (by simp +decide [WF, Prim.dst, rAd, rI]) hM3
    obtain ⟨t1, t2, t3, t4⟩ := tail_sem I _ hM4 (by rw [size_sem]; exact hL3) hR4 (by show τ.k < n; omega)
      (h := τ.i) (by omega) a1 (fun a ha => by rw [hframe I _ s3 hP _ (by simp only [regs]; omega), hsrc3 a ha])
      (fun a ha => by rw [hframe I _ s3 hP _ (by simp only [regs]; omega), hdst3 a ha])
    exact ⟨⟨t1, t2, t3, t4, ⟨by show τ.i + 1 ≤ τ.iE; omega, b2, b3, b4⟩⟩, by simp only; omega⟩
  · have hj : τ.j < τ.jE := by
      by_contra hj; apply hT
      simp only [takeL, hj, decide_false, Bool.not_false, Bool.true_or, Bool.and_true, decide_eq_true_eq]
      omega
    rw [Bool.not_eq_true] at hT
    rw [hT, if_pos bW_false, if_neg (by simp)]
    obtain ⟨a1, a2, a3⟩ := adv_blk I s3 hM3 (.inr rfl) hR3.S hR3.j
    have hR4 : Regs (semXIR I (.blk [.op .add rAd rSrc rJ, .op .add rJ rJ cOne]) s3).M S D n w
        { τ with j := τ.j + 1 } := ⟨(a3 rI (by simp [regL]) (by decide)).trans hR3.i,
      (a3 rIE (by simp [regL]) (by decide)).trans hR3.iE, a2, (a3 rJE (by simp [regL]) (by decide)).trans hR3.jE,
      (a3 rKk (by simp [regL]) (by decide)).trans hR3.k, (a3 rW2 (by simp [regL]) (by decide)).trans hR3.w,
      (a3 rN (by simp [regL]) (by decide)).trans hR3.n, (a3 rSrc (by simp [regL]) (by decide)).trans hR3.S,
      (a3 rDst (by simp [regL]) (by decide)).trans hR3.D⟩
    have hP : Lo (.blk [.op .add rAd rSrc rJ, .op .add rJ rJ cOne]) := by simp +decide [Lo, Prim.dst, regs, rAd, rJ]
    have hM4 := inv_sem I (P := .blk [.op .add rAd rSrc rJ, .op .add rJ rJ cOne])
      (by simp +decide [WF, Prim.dst, rAd, rJ]) hM3
    obtain ⟨t1, t2, t3, t4⟩ := tail_sem I _ hM4 (by rw [size_sem]; exact hL3) hR4 (by show τ.k < n; omega)
      (h := τ.j) (by omega) a1 (fun a ha => by rw [hframe I _ s3 hP _ (by simp only [regs]; omega), hsrc3 a ha])
      (fun a ha => by rw [hframe I _ s3 hP _ (by simp only [regs]; omega), hdst3 a ha])
    exact ⟨⟨t1, t2, t3, t4, ⟨b1, by show τ.j + 1 ≤ τ.jE; omega, b3, b4⟩⟩, by simp only; omega⟩

private theorem stepLoopT (I : Array Word) {S D n w : ℕ} {src : ℕ → Word} :
    ∀ (m : ℕ) (s : St) (σ : MS), Lay S D n w s.M.size → Rel S D n w src s.M σ → σ.k + m = n →
      Rel S D n w src (iterL (semXIR I stepIRT) rCS m s).M (mrun (keyLtT I) src n w m σ)
  | 0, _, _, _, hR, _ => hR
  | m + 1, s, σ, hL, hR, hm => by
    obtain ⟨h1, h2⟩ := stepIRT_sem I s hL hR (by omega)
    simp only [iterL, mrun]
    exact stepLoopT I m _ _ (by rw [size_decS, size_sem]; exact hL) (h1.decS hL.rS hL.rD) (by rw [h2]; omega)

private theorem passIR4T_sem {bX pL : ℕ} (hpL : pL ≤ 2 ^ 60) (I : Array Word) (s : St) (hM : Inv s.M)
    {S D n w : ℕ} (hL : Lay S D n w s.M.size) (hn : I.getD pL 0 = toWord n)
    (hS : rd s.M rSrc = toWord S) (hD : rd s.M rDst = toWord D) (hW : rd s.M rW2 = toWord w)
    (hN : rd s.M rN = toWord n) :
    Inv (semXIR I (passIR4T pL) s).M ∧ rd (semXIR I (passIR4T pL) s).M rSrc = toWord D ∧
    rd (semXIR I (passIR4T pL) s).M rDst = toWord S ∧
    rd (semXIR I (passIR4T pL) s).M rW2 = toWord (min (2 * w) n) ∧ rd (semXIR I (passIR4T pL) s).M rN = toWord n ∧
    ∀ a < n, rd (semXIR I (passIR4T pL) s).M (D + a) =
      passF (keyLtT I) (fun a => rd s.M (S + a)) n w (fun a => rd s.M (D + a)) a := by
  have hs := hM.1; have Lbn := hL.bn; have Lbw := hL.bw; simp only [regs] at hs
  have hP0 : WF (passPre4 pL) := by simp +decide [passPre4, readAt, WF, Prim.dst, rI, rIE, rJ, rJE, rKk, rNS, rA]
  have hlo0 : Lo (passPre4 pL) := by simp +decide [Lo, passPre4, readAt, Prim.dst, regs, rI, rIE, rJ, rJE, rKk, rNS, rA]
  have hcnt : rd (semXIR I (passPre4 pL) s).M rNS = toWord n := by
    rw [passPre4, rd_seq_readAt I _ s (by simp +decide [WF, Prim.dst, rI, rIE, rJ, rJE, rKk]) hM (by decide) (by omega), hn]
  have hR0 : Regs (semXIR I (passPre4 pL) s).M S D n w ⟨0, 0, 0, 0, 0, 0, fun a => rd s.M (D + a)⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [passPre4, readAt, semXIR, runPrims, List.foldl, Prim.run] <;>
    simp (disch := first | decide | (simp only [size_set, rI, rIE, rJ, rJE, rKk, rNS, rA]; omega)) only [rd_set_self, rd_set_ne] <;>
    first | exact hW | exact hN | exact hS | exact hD | rfl
  have hM0 := inv_sem I hP0 hM; have hH0 := hframe I _ s hlo0; have hz0 := size_sem I (passPre4 pL) s
  rw [passIR4T, semXIR_seq, semXIR_seq]
  generalize semXIR I (passPre4 pL) s = s0 at hcnt hR0 hM0 hH0 hz0
  have hs0 := hM0.1; simp only [regs] at hs0
  have e : semXIR I (.loopT rCS rNS ⟨0, 1, 5⟩ stepIRT) s0 =
      iterL (semXIR I stepIRT) rCS n ⟨entryT rCS rNS s0.M, s0.o⟩ := by
    simp only [semXIR, rd_entryT (show rCS < s0.M.size by simp only [rCS]; omega), hcnt,
      toNat_toWord (show n < 2 ^ 64 by omega)]
  rw [e]
  have hRel : Rel S D n w (fun a => rd s.M (S + a)) (entryT rCS rNS s0.M)
      ⟨0, 0, 0, 0, 0, 0, fun a => rd s.M (D + a)⟩ :=
    Rel.set (M := s0.M) ⟨hM0, hR0, fun a _ => hH0 _ (le_trans hL.rS (by omega)),
      fun a _ => hH0 _ (le_trans hL.rD (by omega)), by simp [Bnd]⟩ (by decide) (by decide) (by decide) hL.rS hL.rD _
  have h1 := stepLoopT I n ⟨entryT rCS rNS s0.M, s0.o⟩ _ (by rw [size_entryT, hz0]; exact hL) hRel (by simp)
  generalize iterL (semXIR I stepIRT) rCS n ⟨entryT rCS rNS s0.M, s0.o⟩ = s1 at h1
  obtain ⟨hM1, hR1, -, hd1, -⟩ := h1
  have hs1 := hM1.1; simp only [regs] at hs1
  have hlo : Lo (.blk swapPs) := by simp +decide [Lo, swapPs, minPs, Prim.dst, regs, rV, rSrc, rDst, rW2, rT1, rT2, rKc]
  refine ⟨inv_sem I (by simp +decide [WF, swapPs, minPs, Prim.dst, rV, rSrc, rDst, rW2, rT1, rT2, rKc]) hM1,
    ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  rotate_left 4
  · rw [hframe I _ s1 hlo _ (le_trans hL.rD (by omega)), hd1 a ha]; rfl
  all_goals
    simp only [swapPs, minPs, semXIR, runPrims, List.foldl, List.cons_append, List.nil_append, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rV, rSrc, rDst, rW2, rT1, rT2, rKc]; omega)) only [rd_set_self, rd_set_ne]
    simp only [hR1.S, hR1.D, hR1.w, hR1.n, or_self_eval, add_toWord]
  rw [minP_toWord (by omega) (by omega), two_mul]

/-- Tag-sorted index specification (`SortedT4`). -/
structure SortedT4 (pL : ℕ) (I : Array Word) (L : Log) (X : ℕ → Word) : Prop where
  srt : ∀ a b, a < b → b < L.length → keyLtT I (X a) (X b) = true
  cov : ∀ a < L.length, ∃ k < L.length, X a = toWord (posE4 pL L k)
  all : ∀ k < L.length, ∃ a < L.length, X a = toWord (posE4 pL L k)

theorem idxIR4T_sorted {bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size) :
    SortedT4 pL (extractorInput c π L).toArray L
      (fun a => rd (semXIR (extractorInput c π L).toArray (idxIR4T bX pL) s).M (bX + a)) := by
  set I := (extractorInput c π L).toArray with hI
  have hend := tape_entries_end4 c π L hs
  have h5 : 5 * L.length ≤ entryOff L L.length := by
    have := length_logEntries L
    rwa [entries_length, ← entryOff_length] at this
  have hn : I.getD pL 0 = toWord L.length := by rw [hI, getD_toArray]; exact tape_getD_posL4 c π L hs
  have hn2 : L.length < 2 ^ 62 := by (clear * - hs ht hend h5; omega)
  set n := L.length
  have hw2 : ∀ k < n, rd (semXIR I (walkIR4 bX pL) s).M (bX + k) = toWord (pL + 1 + entryOff L k) :=
    fun k hk => walk_spec4 hbX hbX2 hpL c π L hs hq ht s hM (by omega) hk
  have hw1 : Inv (semXIR I (walkIR4 bX pL) s).M := inv_sem I (wf_walkIR4 bX pL) hM
  have hWsz : (semXIR I (walkIR4 bX pL) s).M.size = s.M.size := size_sem ..
  rw [idxIR4T, semXIR_seq]
  generalize semXIR I (walkIR4 bX pL) s = sW at hw1 hw2 hWsz
  have hinj : ∀ a b, a < n → b < n → rd sW.M (bX + a) = rd sW.M (bX + b) → a = b := by
    intro a b ha hb heq
    rw [hw2 a ha, hw2 b hb] at heq
    have hlt : ∀ k < n, pL + 1 + entryOff L k < 2 ^ 64 := fun k hk =>
      lt_of_lt_of_le (Nat.add_lt_add_left (entryOff_lt L hk le_rfl) (pL + 1)) (hend.trans ht)
    have he2 := congrArg BitVec.toNat heq
    rw [toNat_toWord (hlt a ha), toNat_toWord (hlt b hb)] at he2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    · have := entryOff_lt L hlt' hb.le; omega
    · have := entryOff_lt L hgt' ha.le; omega
  -- Run 64 passes of `passIR4T`
  have hsW := hw1.1; simp only [regs] at hsW
  have hP0 : WF (sortPre4 bX pL) := by simp +decide [sortPre4, readAt, WF, Prim.dst, rN, rA, rW2, rSrc, rDst, rNP]
  have hlo0 : Lo (sortPre4 bX pL) := by simp +decide [Lo, sortPre4, readAt, Prim.dst, regs, rN, rA, rW2, rSrc, rDst, rNP]
  have h0 : rd (semXIR I (sortPre4 bX pL) sW).M rN = toWord n ∧ rd (semXIR I (sortPre4 bX pL) sW).M rW2 = toWord 1 ∧
      rd (semXIR I (sortPre4 bX pL) sW).M rSrc = toWord bX ∧
      rd (semXIR I (sortPre4 bX pL) sW).M rDst = toWord (bX + n) ∧ rd (semXIR I (sortPre4 bX pL) sW).M rNP = 64 := by
    have hN := rd_readAt I sW hw1 (d := rN) (pos := pL) (by decide) (by omega)
    have hM' := inv_sem I (P := readAt rN pL) (by simp +decide [readAt, WF, Prim.dst, rN, rA]) hw1
    rw [hn] at hN; rw [sortPre4, semXIR_seq]
    generalize semXIR I (readAt rN pL) sW = s' at hN hM'
    have hs' := hM'.1; simp only [regs] at hs'
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rN, rW2, rSrc, rDst, rNP]; omega)) only [rd_set_self, rd_set_ne]
    · exact hN
    · rfl
    · rfl
    · rw [hN]; exact add_toWord _ _
  have hM0 := inv_sem I hP0 hw1; have hH0 := hframe I _ sW hlo0; have hz0 := size_sem I (sortPre4 bX pL) sW
  rw [sortIR4T, semXIR_seq]
  generalize semXIR I (sortPre4 bX pL) sW = s0 at h0 hM0 hH0 hz0
  obtain ⟨n0, w0, S0, D0, P0⟩ := h0
  have e : semXIR I (.loopK rCP rNP 64 (passIR4T pL)) s0 =
      iterL (semXIR I (passIR4T pL)) rCP 64 ⟨entryK rCP rNP 64 s0.M, s0.o⟩ := by
    simp only [semXIR, entryK64 hM0 P0]; rfl
  rw [e]
  have hE : ∀ i, i ≠ rCP → i ≠ cTmp → rd (entryK rCP rNP 64 s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME : Inv (entryK rCP rNP 64 s0.M) := inv_of_frame hM0 (size_entryK ..)
    fun i hi => hE i (by simp only [rCP]; omega) (by simp only [cTmp]; omega)
  generalize hS0 : (⟨entryK rCP rNP 64 s0.M, s0.o⟩ : St) = T at hE hME
  have hLay : ∀ p, Lay (baseX4 bX n p) (baseX4 bX n (p + 1)) n (wseq n p) s.M.size := fun p => by
    have := wseq_le n p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, this, wseq_pos (p := p)⟩ <;>
      unfold baseX4 <;> simp only [regs] at hbX ⊢ <;> split_ifs <;> omega
  have hPI : ∀ p, Inv (iterL (semXIR I (passIR4T pL)) rCP p T).M ∧
      (iterL (semXIR I (passIR4T pL)) rCP p T).M.size = s.M.size ∧
      rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rSrc = toWord (baseX4 bX n p) ∧
      rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rDst = toWord (baseX4 bX n (p + 1)) ∧
      rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rW2 = toWord (wseq n p) ∧
      rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rN = toWord n := by
    intro p; induction p with
    | zero =>
      simp only [iterL]; rw [← hS0]
      refine ⟨hME, by rw [size_entryK, hz0, hWsz], ?_, ?_, ?_, ?_⟩
      · rw [hE _ (by decide) (by decide), S0]; simp only [baseX4, Nat.zero_mod, if_true]
      · rw [hE _ (by decide) (by decide), D0]; simp only [baseX4]; rfl
      · rw [hE _ (by decide) (by decide), w0]; rfl
      · rw [hE _ (by decide) (by decide), n0]
    | succ p ih =>
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
      obtain ⟨j1, j2, j3, j4, j5, -⟩ := passIR4T_sem (bX := bX) hpL I _ i1 (by rw [i2]; exact hLay p) hn i3 i4 i5 i6
      rw [iterL_succ']
      refine ⟨inv_of_frame j1 (size_decS ..) fun i hi => rd_decS (by simp only [rCP]; omega) _,
        by rw [size_decS, size_sem, i2], ?_, ?_, ?_, ?_⟩
      · rw [rd_decS (by decide), j2]
      · exact (rd_decS (by decide) _).trans (j3.trans (congrArg toWord (baseX4_two bX n p).symm))
      · exact (rd_decS (by decide) _).trans (j4.trans (by simp only [wseq]))
      · rw [rd_decS (by decide), j5]
  have hXp : ∀ p, ∀ a < n, rd (iterL (semXIR I (passIR4T pL)) rCP (p + 1) T).M (baseX4 bX n (p + 1) + a) =
      passF (keyLtT I) (fun a => rd (iterL (semXIR I (passIR4T pL)) rCP p T).M (baseX4 bX n p + a)) n (wseq n p)
        (fun a => rd (iterL (semXIR I (passIR4T pL)) rCP p T).M (baseX4 bX n (p + 1) + a)) a := fun p a ha => by
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hPI p
    have hL := hLay p; rw [← i2] at hL
    rw [iterL_succ', rd_decS (by have := hL.rD; simp only [regs, rCP] at *; omega)]
    exact (passIR4T_sem (bX := bX) hpL I _ i1 hL hn i3 i4 i5 i6).2.2.2.2.2 a ha
  have hX0 : ∀ a < n, rd (iterL (semXIR I (passIR4T pL)) rCP 0 T).M (baseX4 bX n 0 + a) = rd sW.M (bX + a) :=
    fun a ha => by
      simp only [iterL, baseX4, Nat.zero_mod, if_true]
      rw [← hS0, hE _ (by simp only [rCP, regs] at hbX ⊢; omega) (by simp only [cTmp, regs] at hbX ⊢; omega),
        hH0 _ (by simp only [regs] at hbX ⊢; omega)]
  obtain ⟨r1, r2, r3⟩ := passes_ok (keyLtT_order I) (by omega)
    (fun p a => rd (iterL (semXIR I (passIR4T pL)) rCP p T).M (baseX4 bX n p + a))
    (fun p a => rd (iterL (semXIR I (passIR4T pL)) rCP p T).M (baseX4 bX n (p + 1) + a)) hXp
    (fun a b ha hb h => hinj a b ha hb (by rwa [hX0 a ha, hX0 b hb] at h))
  have hB64 : baseX4 bX n 64 = bX := if_pos (by decide)
  simp only [hB64] at r1 r2 r3
  refine ⟨r1, fun a ha => ?_, fun k hk => ?_⟩
  · obtain ⟨k, hk, he⟩ := r2 a ha
    exact ⟨k, hk, by rw [he, hX0 k hk, hw2 k hk]; rfl⟩
  · obtain ⟨a, ha, he⟩ := r3 k hk
    exact ⟨a, ha, by rw [he, hX0 k hk, hw2 k hk]; rfl⟩

/-! ## Tag-aware binary search (`lookTIR`) -/

/-- Fold tag comparison `sortTagW(I[rX])` vs compile-time target sortTag `st ∈ {0, 1, 2}` on top of `rF`. -/
def cmpTagTargetIR : ℕ → XIR
  | 0 => .seq (.input rQL rX) (.blk [.const rKc 65, .op .eq rH rQL rKc, .op .and rF rH rF])
  | 1 => .seq (.input rQL rX) (.blk
      [.const rKc 65, .op .eq rG rQL rKc,
       .const rKc 66, .op .eq rH rQL rKc,
       .const rKc 257, .op .eq rT2 rQL rKc, .op .or rH rH rT2,
       .const rKc 481, .op .eq rT2 rQL rKc, .op .or rH rH rT2,
       .op .and rH rH rF, .op .or rF rG rH])
  | _ => .seq (.input rQL rX) (.blk (tagPs rKa rQL ++
      [.const rKc 2, .op .ltu rG rKa rKc, .op .eq rH rKa rKc, .op .and rH rH rF, .op .or rF rG rH]))

/-- Conjoin `sortTagW(I[rX]) = toWord st` into `rFd` for `st ∈ {0, 1, 2}`. -/
def eqTagTargetIR : ℕ → XIR
  | 0 => .seq (.input rQL rX) (.blk [.const rKc 65, .op .eq rH rQL rKc, .op .and rFd rFd rH])
  | 1 => .seq (.input rQL rX) (.blk
      [.const rKc 66, .op .eq rH rQL rKc,
       .const rKc 257, .op .eq rT2 rQL rKc, .op .or rH rH rT2,
       .const rKc 481, .op .eq rT2 rQL rKc, .op .or rH rH rT2,
       .op .and rFd rFd rH])
  | _ => .seq (.input rQL rX) (.blk
      [.const rKc 64, .op .eq rH rQL rKc,
       .const rKc 256, .op .eq rT2 rQL rKc, .op .or rH rH rT2,
       .const rKc 512, .op .eq rT2 rQL rKc, .op .or rH rH rT2,
       .op .and rFd rFd rH])

def ansLtTIR (st : ℕ) : XIR := .seq ansLtIR (cmpTagTargetIR st)

def bsBody4T (st bX : ℕ) : XIR :=
  .ite rLn (.seq (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
      .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) (.seq (.load rX rAd)
    (.seq (ansLtTIR st) (.ite rF (.blk [.op .add rLo rMd cOne, .op .sub rLn rLn rHf,
      .op .sub rLn rLn cOne]) (.blk [.op .or rLn rHf rHf]))))) (.blk [])

def eqProjectedWord224 : XIR :=
  .seq (.blk [.const rKc 3, .op .add rAd rPa rKc]) (.seq (.input rKa rAd)
    (.blk [.const rKc 32, .op .shr rKa rKa rKc, .op .shl rKa rKa rKc,
      .op .eq rH rKa rQ3, .op .and rFd rFd rH]))

def foundProjected224IR (bX : ℕ) : XIR :=
  .seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc]) (.seq (.load rX rAd)
    (.seq (aposIR rPa rX) (.seq (.blk [.op .ltu rFd rLo rN]) (.seq (eqTWord 0 rQ0)
      (.seq (eqTWord 1 rQ1) (.seq (eqTWord 2 rQ2) eqProjectedWord224))))))

/-- Found check by mode (`0` = full 256-bit, `1` = 228-bit projected, `2` = 224-bit projected) and sortTag `st`. -/
def foundTIR (mode st bX : ℕ) : XIR :=
  let base := match mode with
    | 0 => foundIR4 bX
    | 1 => foundProjectedIR bX
    | _ => foundProjected224IR bX
  .seq base (eqTagTargetIR st)

/-- Tag-aware lookup (`mode`: `0` full, `1` 228-bit, `2` 224-bit; `st ∈ {0, 1, 2}` sortTag). -/
def lookTIR (mode st bX pL : ℕ) : XIR :=
  .seq (lookPre4 pL) (.seq (.loopK rCB rNB 64 (bsBody4T st bX)) (foundTIR mode st bX))

/-- Search predicate on tag-sorted index. -/
def ltTT (st : ℕ) (I : Array Word) (X : ℕ → Word) (T : List Word) (a : ℕ) : Bool :=
  lexW (sortTagW (I.getD (X a).toNat 0) :: ansW I (X a)) (toWord st :: T)

private def cmpTagTargetWord (st : ℕ) (v : Word) (p : Bool) : Word :=
  match st with
  | 0 => XOp.and.eval (XOp.eq.eval v 65) (bW p)
  | 1 => XOp.or.eval (XOp.eq.eval v 65)
      (XOp.and.eval (XOp.or.eval (XOp.or.eval (XOp.eq.eval v 66) (XOp.eq.eval v 257)) (XOp.eq.eval v 481)) (bW p))
  | _ => XOp.or.eval (XOp.ltu.eval (sortTagW v) 2) (XOp.and.eval (XOp.eq.eval (sortTagW v) 2) (bW p))

private theorem cmpTagTarget_word (st : ℕ) (hst : st ≤ 2) (v : Word) (p : Bool) :
    cmpTagTargetWord st v p =
      bW (decide (sortTagW v < toWord st) || (decide (sortTagW v = toWord st) && p)) := by
  have hstCases : st = 0 ∨ st = 1 ∨ st = 2 := by omega
  rcases hstCases with rfl | rfl | rfl
  · by_cases h65 : v = 65
    · subst h65; cases p <;> decide
    · have n65 : v.toNat ≠ 65 := fun h => h65 (word_eq_of_toNat (by decide) h)
      have hne : sortTagW v ≠ toWord 0 := by
        unfold sortTagW sortTagLen; simp only [n65, ↓reduceIte]
        split_ifs <;> decide
      have hlt : ¬ (sortTagW v < toWord 0) := by
        rw [BitVec.lt_def]; simp [toWord]
      simp only [cmpTagTargetWord, XOp.eval, h65, ↓reduceIte, hne, hlt, decide_false, Bool.false_and, Bool.or_self]
      cases p <;> decide
  · by_cases h65 : v = 65; · subst h65; cases p <;> decide
    by_cases h66 : v = 66; · subst h66; cases p <;> decide
    by_cases h257 : v = 257; · subst h257; cases p <;> decide
    by_cases h481 : v = 481; · subst h481; cases p <;> decide
    have n65 : v.toNat ≠ 65 := fun h => h65 (word_eq_of_toNat (by decide) h)
    have n66 : v.toNat ≠ 66 := fun h => h66 (word_eq_of_toNat (by decide) h)
    have n257 : v.toNat ≠ 257 := fun h => h257 (word_eq_of_toNat (by decide) h)
    have n481 : v.toNat ≠ 481 := fun h => h481 (word_eq_of_toNat (by decide) h)
    have hgt : sortTagW v = toWord 2 ∨ sortTagW v = toWord 3 := by
      unfold sortTagW sortTagLen; simp only [n65, n66, n257, n481, or_self, ↓reduceIte]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hgt with hg | hg <;>
    · simp only [cmpTagTargetWord, hg, XOp.eval, h65, h66, h257, h481, ↓reduceIte]; cases p <;> decide
  · simp only [cmpTagTargetWord]; rw [fold_bW]; rfl

private def eqTagTargetWord (st : ℕ) (v : Word) (p : Bool) : Word :=
  match st with
  | 0 => XOp.and.eval (bW p) (XOp.eq.eval v 65)
  | 1 => XOp.and.eval (bW p)
      (XOp.or.eval (XOp.or.eval (XOp.eq.eval v 66) (XOp.eq.eval v 257)) (XOp.eq.eval v 481))
  | _ => XOp.and.eval (bW p)
      (XOp.or.eval (XOp.or.eval (XOp.eq.eval v 64) (XOp.eq.eval v 256)) (XOp.eq.eval v 512))

private theorem eqTagTarget_word (st : ℕ) (hst : st ≤ 2) (v : Word) (p : Bool) :
    eqTagTargetWord st v p =
      bW (p && decide (sortTagW v = toWord st)) := by
  have hstCases : st = 0 ∨ st = 1 ∨ st = 2 := by omega
  rcases hstCases with rfl | rfl | rfl
  · by_cases h65 : v = 65; · subst h65; cases p <;> decide
    have n65 : v.toNat ≠ 65 := fun h => h65 (word_eq_of_toNat (by decide) h)
    have hne : sortTagW v ≠ toWord 0 := by
      unfold sortTagW sortTagLen; simp only [n65, ↓reduceIte]; split_ifs <;> decide
    simp only [eqTagTargetWord, XOp.eval, h65, ↓reduceIte, hne, decide_false, Bool.and_false]
    cases p <;> decide
  · by_cases h66 : v = 66; · subst h66; cases p <;> decide
    by_cases h257 : v = 257; · subst h257; cases p <;> decide
    by_cases h481 : v = 481; · subst h481; cases p <;> decide
    have n66 : v.toNat ≠ 66 := fun h => h66 (word_eq_of_toNat (by decide) h)
    have n257 : v.toNat ≠ 257 := fun h => h257 (word_eq_of_toNat (by decide) h)
    have n481 : v.toNat ≠ 481 := fun h => h481 (word_eq_of_toNat (by decide) h)
    have hne : sortTagW v ≠ toWord 1 := by
      unfold sortTagW sortTagLen; simp only [n66, n257, n481, or_self, ↓reduceIte]; split_ifs <;> decide
    simp only [eqTagTargetWord, XOp.eval, h66, h257, h481, ↓reduceIte, hne, decide_false, Bool.and_false]
    cases p <;> decide
  · by_cases h64 : v = 64; · subst h64; cases p <;> decide
    by_cases h256 : v = 256; · subst h256; cases p <;> decide
    by_cases h512 : v = 512; · subst h512; cases p <;> decide
    have n64 : v.toNat ≠ 64 := fun h => h64 (word_eq_of_toNat (by decide) h)
    have n256 : v.toNat ≠ 256 := fun h => h256 (word_eq_of_toNat (by decide) h)
    have n512 : v.toNat ≠ 512 := fun h => h512 (word_eq_of_toNat (by decide) h)
    have hne : sortTagW v ≠ toWord 2 := by
      unfold sortTagW sortTagLen; simp only [n64, n256, n512, or_self, ↓reduceIte]; split_ifs <;> decide
    simp only [eqTagTargetWord, XOp.eval, h64, h256, h512, ↓reduceIte, hne, decide_false, Bool.and_false]
    cases p <;> decide

theorem wf_cmpTagTargetIR (st : ℕ) : WF (cmpTagTargetIR st) := by
  rcases st with _ | _ | st <;>
    simp +decide [cmpTagTargetIR, tagPs, WF, Prim.dst, rQL, rKa, rKc, rT1, rT2, rG, rH, rF]

theorem wf_eqTagTargetIR (st : ℕ) : WF (eqTagTargetIR st) := by
  rcases st with _ | _ | st <;>
    simp +decide [eqTagTargetIR, WF, Prim.dst, rQL, rKc, rT2, rH, rFd]

theorem wf_eqProjectedWord224 : WF eqProjectedWord224 := by
  simp +decide [eqProjectedWord224, WF, Prim.dst, rKc, rAd, rKa, rH, rFd]

theorem wf_lookTIR (mode st bX pL : ℕ) : WF (lookTIR mode st bX pL) := by
  have h1 : WF (lookPre4 pL) := by simp +decide [lookPre4, readAt, WF, Prim.dst, rN, rA, rLo, rLn, rNB]
  have h2 : WF (bsBody4T st bX) := by
    simp only [bsBody4T, ansLtTIR, WF]
    exact ⟨⟨by simp +decide [WF, Prim.dst, rKc, rHf, rMd, rAd], by simp +decide [WF, rX],
      ⟨wf_ansLtIR, wf_cmpTagTargetIR st⟩,
      ⟨by simp +decide [WF, Prim.dst, rLo, rLn], by simp +decide [WF, Prim.dst, rLn]⟩⟩, by simp⟩
  have hnwCB : ¬ Writes (bsBody4T st bX) rCB := by
    have hct : ¬ Writes (cmpTagTargetIR st) rCB := by
      rcases st with _ | _ | st <;>
        simp +decide [cmpTagTargetIR, tagPs, Writes, Prim.dst, rQL, rKa, rKc, rT1, rT2, rG, rH, rF, rCB]
    simp only [bsBody4T, ansLtTIR, Writes, not_or, not_and]
    refine ⟨⟨by simp +decide [Writes, Prim.dst, rKc, rHf, rMd, rAd, rCB],
      by simp +decide [Writes, rX, rCB],
      ⟨by simp +decide [ansLtIR, aposIR, ceil8Ps, cmpTWord, Writes, Prim.dst, rQL, rKc, rT2, rPa, rAd, rKa, rG, rH, rF, rCB], hct⟩,
      ⟨by simp +decide [Writes, Prim.dst, rLo, rLn, rCB], by simp +decide [Writes, Prim.dst, rLn, rCB]⟩⟩,
      by simp [Writes]⟩
  have h3 : WF (foundTIR mode st bX) := by
    refine ⟨?_, wf_eqTagTargetIR st⟩
    rcases mode with _ | _ | mode
    · exact (by have h := cr_wf_look bX pL; rw [lookIR4_eq] at h; exact h.2.2)
    · exact (by have h := wf_lookProjectedIR bX pL; exact h.2.2)
    · simp +decide [foundProjected224IR, aposIR, ceil8Ps, eqTWord, wf_eqProjectedWord224, WF, Prim.dst,
        rKc, rAd, rX, rFd, rPa, rQL, rT2]
  exact ⟨h1, ⟨⟨by decide, by decide, hnwCB, h2⟩, h3⟩⟩

theorem loK_lookTIR (mode st bX pL : ℕ) : LoK (lookTIR mode st bX pL) := by
  have h1 : LoK (lookPre4 pL) := by simp +decide [lookPre4, readAt, LoK, Prim.dst, regs, rN, rA, rLo, rLn, rNB]
  have h2 : LoK (bsBody4T st bX) := by
    have hct : LoK (cmpTagTargetIR st) := by
      rcases st with _ | _ | st <;>
        simp +decide [cmpTagTargetIR, tagPs, LoK, Prim.dst, regs, rQL, rKa, rKc, rT1, rT2, rG, rH, rF]
    have hal : LoK ansLtIR := by
      simp +decide [ansLtIR, aposIR, ceil8Ps, cmpTWord, LoK, Prim.dst, regs, rQL, rKc, rT2, rPa, rAd, rKa, rG, rH, rF]
    simp only [bsBody4T, ansLtTIR, LoK]
    exact ⟨⟨by simp +decide [LoK, Prim.dst, regs, rKc, rHf, rMd, rAd], by simp +decide [LoK, regs, rX],
      ⟨hal, hct⟩, ⟨by simp +decide [LoK, Prim.dst, regs, rLo, rLn], by simp +decide [LoK, Prim.dst, regs, rLn]⟩⟩,
      by simp⟩
  have h3 : LoK (foundTIR mode st bX) := by
    have het : LoK (eqTagTargetIR st) := by
      rcases st with _ | _ | st <;>
        simp +decide [eqTagTargetIR, LoK, Prim.dst, regs, rQL, rKc, rT2, rH, rFd]
    refine ⟨?_, het⟩
    rcases mode with _ | _ | mode
    · exact (by have h := cr_loK_look bX pL; rw [lookIR4_eq] at h; exact h.2.2)
    · simp +decide [foundProjectedIR, aposIR, ceil8Ps, eqTWord, eqProjectedWord, LoK, Prim.dst, regs,
        rKc, rAd, rX, rFd, rPa, rQL, rT2, rKa, rH]
    · simp +decide [foundProjected224IR, aposIR, ceil8Ps, eqTWord, eqProjectedWord224, LoK, Prim.dst, regs,
        rKc, rAd, rX, rFd, rPa, rQL, rT2, rKa, rH]
  exact ⟨h1, ⟨⟨by decide, h2⟩, h3⟩⟩

theorem nw_lookTIR (mode st bX pL : ℕ) {r : ℕ} (hr : 117 ≤ r) : ¬ Writes (lookTIR mode st bX pL) r := by
  have hct : ¬ Writes (cmpTagTargetIR st) r := by
    rcases st with _ | _ | st <;>
    · simp [cmpTagTargetIR, tagPs, Writes, Prim.dst, rQL, rKa, rKc, rT1, rT2, rG, rH, rF]; omega
  have het : ¬ Writes (eqTagTargetIR st) r := by
    rcases st with _ | _ | st <;>
    · simp [eqTagTargetIR, Writes, Prim.dst, rQL, rKc, rT2, rH, rFd]; omega
  have hbase : ¬ Writes (match mode with | 0 => foundIR4 bX | 1 => foundProjectedIR bX | _ => foundProjected224IR bX) r := by
    rcases mode with _ | _ | mode
    · simp [foundIR4, aposIR, ceil8Ps, eqTWord, Writes, Prim.dst, rKc, rAd, rX, rPa, rQL, rT2, rFd, rKa, rH]; omega
    · simp [foundProjectedIR, aposIR, ceil8Ps, eqTWord, eqProjectedWord, Writes, Prim.dst, rKc, rAd, rX, rPa, rQL, rT2, rFd, rKa, rH]; omega
    · simp [foundProjected224IR, aposIR, ceil8Ps, eqTWord, eqProjectedWord224, Writes, Prim.dst, rKc, rAd, rX, rPa, rQL, rT2, rFd, rKa, rH]; omega
  simp [lookTIR, lookPre4, bsBody4T, ansLtTIR, ansLtIR, cmpTWord, aposIR, ceil8Ps, readAt, foundTIR,
    Writes, Prim.dst, rN, rA, rLo, rLn, rNB, rKc, rHf, rMd, rAd, rX, rPa, rKa, rF, rG, rH, rFd,
    rQL, rT2, rCB, cTmp, hct, het, hbase]
  omega

theorem noLoopT_lookTIR (mode st bX pL : ℕ) : NoLoopT (lookTIR mode st bX pL) := by
  have h1 : NoLoopT (cmpTagTargetIR st) := by rcases st with _ | _ | st <;> simp [cmpTagTargetIR, NoLoopT]
  have h2 : NoLoopT (eqTagTargetIR st) := by rcases st with _ | _ | st <;> simp [eqTagTargetIR, NoLoopT]
  have h3 : NoLoopT (match mode with | 0 => foundIR4 bX | 1 => foundProjectedIR bX | _ => foundProjected224IR bX) := by
    rcases mode with _ | _ | mode <;>
      simp [foundIR4, foundProjectedIR, foundProjected224IR, aposIR, eqTWord, eqProjectedWord, eqProjectedWord224, NoLoopT]
  simp [lookTIR, lookPre4, readAt, bsBody4T, ansLtTIR, ansLtIR, aposIR, cmpTWord, foundTIR, NoLoopT, h1, h2, h3]

theorem outs_lookTIR (mode st bX pL t : ℕ) : outs (lookTIR mode st bX pL) t = 0 := by
  have h1 : outs (cmpTagTargetIR st) t = 0 := by rcases st with _ | _ | st <;> simp [cmpTagTargetIR, outs]
  have h2 : outs (eqTagTargetIR st) t = 0 := by rcases st with _ | _ | st <;> simp [eqTagTargetIR, outs]
  have h3 : outs (match mode with | 0 => foundIR4 bX | 1 => foundProjectedIR bX | _ => foundProjected224IR bX) t = 0 := by
    rcases mode with _ | _ | mode <;>
      simp [foundIR4, foundProjectedIR, foundProjected224IR, aposIR, eqTWord, eqProjectedWord, eqProjectedWord224, outs]
  simp [lookTIR, lookPre4, readAt, bsBody4T, ansLtTIR, ansLtIR, aposIR, cmpTWord, foundTIR, outs, h1, h2, h3]

theorem hasOut_lookTIR (mode st bX pL : ℕ) : hasOut (lookTIR mode st bX pL) = false := by
  have h1 : hasOut (cmpTagTargetIR st) = false := by rcases st with _ | _ | st <;> simp [cmpTagTargetIR, hasOut]
  have h2 : hasOut (eqTagTargetIR st) = false := by rcases st with _ | _ | st <;> simp [eqTagTargetIR, hasOut]
  have h3 : hasOut (match mode with | 0 => foundIR4 bX | 1 => foundProjectedIR bX | _ => foundProjected224IR bX) = false := by
    rcases mode with _ | _ | mode <;>
      simp [foundIR4, foundProjectedIR, foundProjected224IR, aposIR, eqTWord, eqProjectedWord, eqProjectedWord224, hasOut]
  simp [lookTIR, lookPre4, readAt, bsBody4T, ansLtTIR, ansLtIR, aposIR, cmpTWord, foundTIR, hasOut, h1, h2, h3]

def lookTIRSize (mode st : ℕ) : ℕ :=
  (match st with | 0 => 204 | 1 => 234 | _ => 270) + (match mode with | 0 => 0 | _ => 6)

def lookTIRCost (mode st : ℕ) : ℕ :=
  (match st with | 0 => 7006 | 1 => 8170 | _ => 10474) + (match mode with | 0 => 0 | _ => 6)

theorem size_lookTIR (mode st bX pL : ℕ) :
    sizeIR (lookTIR mode st bX pL) = lookTIRSize mode st := by
  rcases mode with _ | _ | mode <;> rcases st with _ | _ | st <;>
  · simp only [lookTIR, lookTIRSize, lookPre4, readAt, bsBody4T, ansLtTIR, ansLtIR, cmpTagTargetIR, tagPs,
      aposIR, ceil8Ps, cmpTWord, foundTIR, foundIR4, foundProjectedIR, foundProjected224IR,
      eqTagTargetIR, eqTWord, eqProjectedWord, eqProjectedWord224, sizeIR, blkSteps,
      List.length_cons, List.length_nil, List.length_append]
    decide

theorem cost_lookTIR (mode st bX pL t : ℕ) :
    cost (lookTIR mode st bX pL) t = lookTIRCost mode st := by
  rcases mode with _ | _ | mode <;> rcases st with _ | _ | st <;>
  · simp only [lookTIR, lookTIRCost, lookPre4, readAt, bsBody4T, ansLtTIR, ansLtIR, cmpTagTargetIR, tagPs,
      aposIR, ceil8Ps, cmpTWord, foundTIR, foundIR4, foundProjectedIR, foundProjected224IR,
      eqTagTargetIR, eqTWord, eqProjectedWord, eqProjectedWord224, cost, blkSteps,
      List.length_cons, List.length_nil, List.length_append]
    decide

/-! ## Semantics of `lookTIR` on a `SortedT4` index -/

private theorem ansLtTIR_sem (st : ℕ) (hst : st ≤ 2) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (ansLtTIR st) s).M rF =
      bW (lexW (sortTagW (I.getD (rd s.M rX).toNat 0) :: ansW I (rd s.M rX))
        (toWord st :: [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3])) := by
  have h1 := ansLtIR_sem I s hM
  have hM1 := inv_sem I wf_ansLtIR hM
  have hX1 : rd (semXIR I ansLtIR s).M rX = rd s.M rX :=
    frame I ansLtIR s wf_ansLtIR hM rX (by decide) (by
      simp +decide [ansLtIR, aposIR, ceil8Ps, cmpTWord, Writes, Prim.dst, rQL, rKc, rT2, rPa, rAd, rKa, rG, rH, rF, rX])
  rw [ansLtTIR, semXIR_seq]
  set p := lexW (ansW I (rd s.M rX)) [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3]
  set x := rd s.M rX
  generalize semXIR I ansLtIR s = s1 at h1 hM1 hX1
  have hs1 := hM1.1; simp only [regs] at hs1
  have hres := cmpTagTarget_word st hst (I.getD x.toNat 0) p
  rcases (show st = 0 ∨ st = 1 ∨ st = 2 by omega) with rfl | rfl | rfl
  · simp only [cmpTagTargetIR, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rQL, rKc, rH, rF]; omega)) only [rd_set_self, rd_set_ne]
    rw [hX1, h1]; exact hres
  · simp only [cmpTagTargetIR, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rQL, rKc, rG, rH, rT2, rF]; omega)) only [rd_set_self, rd_set_ne]
    rw [hX1, h1]; exact hres
  · have hwfIn : WF (.input rQL rX) := by simp +decide [WF, rQL]
    have hM2 := inv_sem I hwfIn hM1
    have hq2 : rd (semXIR I (.input rQL rX) s1).M rQL = I.getD x.toNat 0 := by
      simp only [semXIR]; rw [rd_set_self (by simp only [rQL]; omega), hX1]
    have hF2 : rd (semXIR I (.input rQL rX) s1).M rF = bW p := by
      simp only [semXIR]; rw [rd_set_ne (by decide), h1]
    change rd (semXIR I (.seq (.input rQL rX) (.blk (tagPs rKa rQL ++ _))) s1).M rF = _
    rw [semXIR_seq]
    generalize semXIR I (.input rQL rX) s1 = s2 at hM2 hq2 hF2
    have hrun : semXIR I (.blk (tagPs rKa rQL ++ [.const rKc 2, .op .ltu rG rKa rKc, .op .eq rH rKa rKc, .op .and rH rH rF, .op .or rF rG rH])) s2 =
        semXIR I (.blk [.const rKc 2, .op .ltu rG rKa rKc, .op .eq rH rKa rKc, .op .and rH rH rF, .op .or rF rG rH])
          (semXIR I (.blk (tagPs rKa rQL)) s2) := by
      simp only [semXIR, runPrims, List.foldl_append]
    rw [hrun]
    have hwfT : WF (.blk (tagPs rKa rQL)) := by simp +decide [tagPs, WF, Prim.dst, rKa, rKc, rT1, rT2]
    have hM3 := inv_sem I hwfT hM2
    have hKa3 : rd (semXIR I (.blk (tagPs rKa rQL)) s2).M rKa = sortTagW (I.getD x.toNat 0) := by
      rw [tagPs_sem I s2 hM2 (.inl rfl), hq2]
    have hF3 : rd (semXIR I (.blk (tagPs rKa rQL)) s2).M rF = bW p :=
      (frame I _ s2 hwfT hM2 rF (by decide) (by simp +decide [tagPs, Writes, Prim.dst, rKa, rKc, rT1, rT2, rF])).trans hF2
    generalize semXIR I (.blk (tagPs rKa rQL)) s2 = s3 at hM3 hKa3 hF3
    have hs3 := hM3.1; simp only [regs] at hs3
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rKc, rG, rH, rF]; omega)) only [rd_set_self, rd_set_ne]
    rw [hKa3, hF3]; exact hres

private theorem ansLtTIR_frame (st : ℕ) (I : Array Word) (s : St) (hM : Inv s.M) {q : ℕ}
    (hq : q ∈ [rHf, rMd] ++ srL) : rd (semXIR I (ansLtTIR st) s).M q = rd s.M q := by
  have hwf : WF (ansLtTIR st) := ⟨wf_ansLtIR, wf_cmpTagTargetIR st⟩
  refine frame I _ s hwf hM q ((by decide : ∀ r ∈ [rHf, rMd] ++ srL, r < regs) q hq) ?_
  have hnw1 : ¬ Writes ansLtIR q := by
    simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [ansLtIR, aposIR, ceil8Ps, cmpTWord, Writes, Prim.dst, rQL, rKc, rT2, rPa, rAd, rKa, rG, rH, rF,
        rHf, rMd, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3]
  have hnw2 : ¬ Writes (cmpTagTargetIR st) q := by
    simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases st with _ | _ | st <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [cmpTagTargetIR, tagPs, Writes, Prim.dst, rQL, rKa, rKc, rT1, rT2, rG, rH, rF,
        rHf, rMd, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3]
  exact fun h => h.elim hnw1 hnw2

private theorem bsBody4T_sem {bX : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (st : ℕ) (hst : st ≤ 2)
    (I : Array Word) (s : St) (hM : Inv s.M) {n lo len : ℕ} {T : List Word} {X : ℕ → Word}
    (hR : SRegs s.M n lo len T) (hlo : lo + len ≤ n) (hn : n < 2 ^ 62)
    (hX : ∀ a < n, rd s.M (bX + a) = X a) :
    Inv (semXIR I (bsBody4T st bX) s).M ∧
    SRegs (semXIR I (bsBody4T st bX) s).M n (bsStep (ltTT st I X T) (lo, len)).1
      (bsStep (ltTT st I X T) (lo, len)).2 T ∧
    ∀ x, regs ≤ x → rd (semXIR I (bsBody4T st bX) s).M x = rd s.M x := by
  have hs := hM.1; simp only [regs] at hs
  rw [bsBody4T, semXIR_ite, hR.len]
  by_cases h0 : len = 0
  · subst h0; simp only [show (toWord 0 = (0 : Word)) from rfl, ↓reduceIte, semXIR, runPrims, List.foldl]
    exact ⟨hM, by simpa [bsStep] using hR, fun _ _ => trivial⟩
  · have hnz : toWord len ≠ 0 := fun h => h0 (by
      have := congrArg BitVec.toNat h; rw [toNat_toWord (by omega)] at this; exact this)
    rw [if_neg hnz]
    have hwf1 : WF (.seq (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) (.load rX rAd)) := by
      simp +decide [WF, Prim.dst, rKc, rHf, rMd, rAd, rX]
    have hlo1 : Lo (.seq (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) (.load rX rAd)) := by
      simp +decide [Lo, Prim.dst, regs, rKc, rHf, rMd, rAd, rX]
    have hmid : lo + len / 2 < n := by omega
    have h1 : rd (semXIR I (.seq (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) (.load rX rAd)) s).M rHf = toWord (len / 2) ∧
        rd (semXIR I (.seq (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) (.load rX rAd)) s).M rMd = toWord (lo + len / 2) ∧
        rd (semXIR I (.seq (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) (.load rX rAd)) s).M rX = X (lo + len / 2) := by
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      refine ⟨?_, ?_, ?_⟩
      · simp (disch := first | decide | (simp only [size_set, rKc, rHf, rMd, rAd, rX]; omega)) only [rd_set_self, rd_set_ne]
        rw [hR.len, shr_one_toWord (by omega)]
      · simp (disch := first | decide | (simp only [size_set, rKc, rHf, rMd, rAd, rX]; omega)) only [rd_set_self, rd_set_ne]
        rw [hR.lo, hR.len, shr_one_toWord (by omega), add_toWord]
      · simp (disch := first | decide | (simp only [size_set, rKc, rHf, rMd, rAd, rX]; omega)) only [rd_set_self, rd_set_ne]
        rw [hR.lo, hR.len, shr_one_toWord (by omega), add_toWord,
          show XOp.add.eval (toWord (lo + len / 2)) (BitVec.ofNat 64 bX) = toWord (lo + len / 2 + bX) from add_toWord _ _,
          toNat_toWord (by omega)]
        simp (disch := simp only [rKc, rHf, rMd, rAd, regs] at hbX ⊢; omega) only [rd_set_ne]
        rw [show lo + len / 2 + bX = bX + (lo + len / 2) by omega, hX _ hmid]
    have hR1 := hR.sem (I := I) hM hwf1 (by simp +decide [srL, Writes, Prim.dst, rKc, rHf, rMd, rAd, rX, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
    have hM1 := inv_sem I hwf1 hM; have hH1 := hframe I _ s hlo1
    have e1 : semXIR I (.seq (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) (.seq (.load rX rAd)
        (.seq (ansLtTIR st) (.ite rF (.blk [.op .add rLo rMd cOne, .op .sub rLn rLn rHf,
        .op .sub rLn rLn cOne]) (.blk [.op .or rLn rHf rHf]))))) s =
      semXIR I (.seq (ansLtTIR st) (.ite rF (.blk [.op .add rLo rMd cOne, .op .sub rLn rLn rHf,
        .op .sub rLn rLn cOne]) (.blk [.op .or rLn rHf rHf])))
        (semXIR I (.seq (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
        .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) (.load rX rAd)) s) := rfl
    rw [e1]
    generalize semXIR I (.seq (.blk [.const rKc 1, .op .shr rHf rLn rKc, .op .add rMd rLo rHf,
      .const rKc (BitVec.ofNat 64 bX), .op .add rAd rMd rKc]) (.load rX rAd)) s = s1 at h1 hR1 hM1 hH1
    have hF2 := ansLtTIR_sem st hst I s1 hM1
    rw [h1.2.2, hR1.q] at hF2
    have hR2 : SRegs (semXIR I (ansLtTIR st) s1).M n lo len T :=
      ⟨(ansLtTIR_frame st I s1 hM1 (by decide)).trans hR1.lo,
       (ansLtTIR_frame st I s1 hM1 (by decide)).trans hR1.len,
       (ansLtTIR_frame st I s1 hM1 (by decide)).trans hR1.n, by
        rw [ansLtTIR_frame st I s1 hM1 (by decide), ansLtTIR_frame st I s1 hM1 (by decide),
          ansLtTIR_frame st I s1 hM1 (by decide), ansLtTIR_frame st I s1 hM1 (by decide)]; exact hR1.q⟩
    have hHf2 := (ansLtTIR_frame st I s1 hM1 (by decide)).trans h1.1
    have hMd2 := (ansLtTIR_frame st I s1 hM1 (by decide)).trans h1.2.1
    have hM2 := inv_sem I (P := ansLtTIR st) ⟨wf_ansLtIR, wf_cmpTagTargetIR st⟩ hM1
    have hlo2 : Lo (ansLtTIR st) := ⟨by simp +decide [ansLtIR, aposIR, ceil8Ps, cmpTWord, Lo, Prim.dst, regs, rQL, rKc, rT2, rPa, rAd, rKa, rG, rH, rF],
      by rcases st with _ | _ | st <;> simp +decide [cmpTagTargetIR, tagPs, Lo, Prim.dst, regs, rQL, rKa, rKc, rT1, rT2, rG, rH, rF]⟩
    have hH2 := hframe I (ansLtTIR st) s1 hlo2
    rw [semXIR_seq]
    generalize semXIR I (ansLtTIR st) s1 = s2 at hF2 hR2 hHf2 hMd2 hM2 hH2
    have hs2 := hM2.1; have hc1 : rd s2.M cOne = 1 := hM2.2 0 (by decide); simp only [regs] at hs2
    rw [semXIR_ite, hF2]; unfold bsStep; rw [if_neg h0]
    by_cases hp : ltTT st I X T (lo + len / 2) = true
    · have hp' : lexW (sortTagW (I.getD (X (lo + len / 2)).toNat 0) :: ansW I (X (lo + len / 2))) (toWord st :: T) = true := hp
      rw [hp', if_neg bW_ne_zero, if_pos hp]
      have hwf3 : WF (.blk [.op .add rLo rMd cOne, .op .sub rLn rLn rHf, .op .sub rLn rLn cOne]) := by
        simp +decide [WF, Prim.dst, rLo, rLn]
      have hlo3 : Lo (.blk [.op .add rLo rMd cOne, .op .sub rLn rLn rHf, .op .sub rLn rLn cOne]) := by
        simp +decide [Lo, Prim.dst, regs, rLo, rLn]
      refine ⟨inv_sem I hwf3 hM2, ⟨?_, ?_, ?_, ?_⟩, fun x hx => (hframe I _ s2 hlo3 x hx).trans ((hH2 x hx).trans (hH1 x hx))⟩
      · simp only [semXIR, runPrims, List.foldl, Prim.run]
        simp (disch := first | decide | (simp only [size_set, rLo, rLn]; omega)) only [rd_set_self, rd_set_ne]
        rw [hMd2, hc1, add_one_toWord]
      · simp only [semXIR, runPrims, List.foldl, Prim.run]
        simp (disch := first | decide | (simp only [size_set, rLo, rLn]; omega)) only [rd_set_self, rd_set_ne]
        rw [hR2.len, hHf2, hc1, sub_toWord (by omega) (by omega), show (1 : Word) = toWord 1 from rfl,
          sub_toWord (by omega) (by omega)]
      · exact (frame I _ s2 hwf3 hM2 rN (by decide) (by simp +decide [Writes, Prim.dst, rLo, rLn, rN])).trans hR2.n
      · have fq : ∀ r ∈ [rQ0, rQ1, rQ2, rQ3], rd (semXIR I _ s2).M r = rd s2.M r := fun r hr =>
          frame I _ s2 hwf3 hM2 r ((by decide : ∀ r ∈ [rQ0, rQ1, rQ2, rQ3], r < regs) r hr) (by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl <;> simp +decide [Writes, Prim.dst, rLo, rLn, rQ0, rQ1, rQ2, rQ3])
        rw [fq rQ0 (by simp), fq rQ1 (by simp), fq rQ2 (by simp), fq rQ3 (by simp)]; exact hR2.q
    · rw [Bool.not_eq_true] at hp
      have hp' : lexW (sortTagW (I.getD (X (lo + len / 2)).toNat 0) :: ansW I (X (lo + len / 2))) (toWord st :: T) = false := hp
      rw [hp', if_pos bW_false, if_neg (by simp [hp])]
      have hwf3 : WF (.blk [.op .or rLn rHf rHf]) := by simp +decide [WF, Prim.dst, rLn]
      have hlo3 : Lo (.blk [.op .or rLn rHf rHf]) := by simp +decide [Lo, Prim.dst, regs, rLn]
      refine ⟨inv_sem I hwf3 hM2, ⟨?_, ?_, ?_, ?_⟩, fun x hx => (hframe I _ s2 hlo3 x hx).trans ((hH2 x hx).trans (hH1 x hx))⟩
      · exact (frame I _ s2 hwf3 hM2 rLo (by decide) (by simp +decide [Writes, Prim.dst, rLn, rLo])).trans hR2.lo
      · simp only [semXIR, runPrims, List.foldl, Prim.run]
        rw [rd_set_self (by simp only [rLn]; omega), hHf2, or_self_eval]
      · exact (frame I _ s2 hwf3 hM2 rN (by decide) (by simp +decide [Writes, Prim.dst, rLn, rN])).trans hR2.n
      · have fq : ∀ r ∈ [rQ0, rQ1, rQ2, rQ3], rd (semXIR I _ s2).M r = rd s2.M r := fun r hr =>
          frame I _ s2 hwf3 hM2 r ((by decide : ∀ r ∈ [rQ0, rQ1, rQ2, rQ3], r < regs) r hr) (by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl <;> simp +decide [Writes, Prim.dst, rLn, rQ0, rQ1, rQ2, rQ3])
        rw [fq rQ0 (by simp), fq rQ1 (by simp), fq rQ2 (by simp), fq rQ3 (by simp)]; exact hR2.q

private theorem bsLoop4T {bX : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (st : ℕ) (hst : st ≤ 2)
    (I : Array Word) {n : ℕ} {T : List Word} {X : ℕ → Word} (hn : n < 2 ^ 62) :
    ∀ (m : ℕ) (s : St) (lo len : ℕ), Inv s.M → SRegs s.M n lo len T → lo + len ≤ n →
      (∀ a < n, rd s.M (bX + a) = X a) →
      Inv (iterL (semXIR I (bsBody4T st bX)) rCB m s).M ∧
      SRegs (iterL (semXIR I (bsBody4T st bX)) rCB m s).M n (bsRun (ltTT st I X T) m (lo, len)).1
        (bsRun (ltTT st I X T) m (lo, len)).2 T ∧
      ∀ x, regs ≤ x → rd (iterL (semXIR I (bsBody4T st bX)) rCB m s).M x = rd s.M x
  | 0, s, _, _, hM, hR, _, _ => ⟨hM, hR, fun _ _ => rfl⟩
  | m + 1, s, lo, len, hM, hR, hlo, hX => by
    obtain ⟨h1, h2, h3⟩ := bsBody4T_sem hbX hbX2 st hst I s hM hR hlo hn hX
    have hM' : Inv (decS rCB (semXIR I (bsBody4T st bX) s)).M :=
      inv_of_frame h1 (size_decS ..) fun i hi => rd_decS (by simp only [rCB]; omega) _
    obtain ⟨k1, k2, k3⟩ := bsLoop4T hbX hbX2 st hst I hn m _ _ _ hM' h2.decS (bsStep_le hlo)
      (fun a ha => by rw [rd_decS (by simp only [rCB, regs] at hbX ⊢; omega), h3 _ (by simp only [regs] at hbX ⊢; omega), hX a ha])
    exact ⟨k1, k2, fun x hx => (k3 x hx).trans ((rd_decS (by simp only [rCB, regs] at hx ⊢; omega) _).trans (h3 x hx))⟩

private theorem foundProjected224IR_sem {bX : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60)
    (I : Array Word) (s : St) (hM : Inv s.M) {n lo len : ℕ} {T : List Word}
    (hR : SRegs s.M n lo len T) (hlo : lo ≤ n) (hn : n < 2 ^ 62) :
    rd (semXIR I (foundProjected224IR bX) s).M rFd =
      bW (decide (lo < n) && decide (lanesLabel224 (ansW I (rd s.M (bX + lo))) = T)) ∧
    rd (semXIR I (foundProjected224IR bX) s).M rLo = toWord lo ∧
    rd (semXIR I (foundProjected224IR bX) s).M rX = rd s.M (bX + lo) := by
  have hs := hM.1; simp only [regs] at hs
  set x := rd s.M (bX + lo)
  have hwf1 : WF (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc]) (.load rX rAd)) := by
    simp +decide [WF, Prim.dst, rKc, rAd, rX]
  have hx1 : rd (semXIR I (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc]) (.load rX rAd)) s).M rX = x := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, rX]; omega)]
    simp (disch := first | decide | (simp only [size_set, rKc, rAd]; omega)) only [rd_set_self, rd_set_ne]
    rw [hR.lo, show XOp.add.eval (toWord lo) (BitVec.ofNat 64 bX) = toWord (lo + bX) from add_toWord _ _,
      toNat_toWord (by omega), rd_set_ne (by simp only [rAd, regs] at hbX ⊢; omega),
      rd_set_ne (by simp only [rKc, regs] at hbX ⊢; omega), show lo + bX = bX + lo by omega]
  have hR1 := hR.sem (I := I) hM hwf1 (by simp +decide [srL, Writes, Prim.dst, rKc, rAd, rX, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
  have hM1 := inv_sem I hwf1 hM
  have e : semXIR I (foundProjected224IR bX) s =
      semXIR I (.seq (aposIR rPa rX) (.seq (.blk [.op .ltu rFd rLo rN])
        (.seq (eqTWord 0 rQ0) (.seq (eqTWord 1 rQ1) (.seq (eqTWord 2 rQ2) eqProjectedWord224)))))
        (semXIR I (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc]) (.load rX rAd)) s) := rfl
  rw [e]
  generalize semXIR I (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc]) (.load rX rAd)) s = s1 at hx1 hR1 hM1
  rw [semXIR_seq]
  have ha2 := aposIR_sem I s1 hM1 (.inl ⟨rfl, rfl⟩); rw [hx1] at ha2
  have hx2 : rd (semXIR I (aposIR rPa rX) s1).M rX = x := (aposIR_frame' I s1 hM1 (by simp)).trans hx1
  have hR2 := hR1.sem (I := I) (P := aposIR rPa rX) hM1 wf_aposIR' (by
    simp only [srL, aposIR, ceil8Ps, Writes, List.cons_append, List.nil_append]; decide)
  have hM2 := inv_sem I wf_aposIR' hM1
  generalize semXIR I (aposIR rPa rX) s1 = s2 at ha2 hx2 hR2 hM2
  rw [semXIR_seq]
  have hs2 := hM2.1; simp only [regs] at hs2
  have hwf3 : WF (.blk [.op .ltu rFd rLo rN]) := by simp +decide [WF, Prim.dst, rFd]
  have hf3 : rd (semXIR I (.blk [.op .ltu rFd rLo rN]) s2).M rFd = bW (decide (lo < n)) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rFd]; omega), hR2.lo, hR2.n, ltW_toWord (by omega) (by omega)]
  have hfr3 : ∀ q ∈ [rPa, rX] ++ srL, rd (semXIR I (.blk [.op .ltu rFd rLo rN]) s2).M q = rd s2.M q := fun q hq => by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_ne ((by decide : ∀ r ∈ [rPa, rX] ++ srL, rFd ≠ r) q hq)
  have hM3 := inv_sem I hwf3 hM2
  generalize semXIR I (.blk [.op .ltu rFd rLo rN]) s2 = s3 at hf3 hfr3 hM3
  have step : ∀ (s' : St), Inv s'.M → (∀ q ∈ [rPa, rX] ++ srL, rd s'.M q = rd s2.M q) →
      ∀ (w r : ℕ) (p : Bool), w < 4 → (r = rQ0 ∨ r = rQ1 ∨ r = rQ2 ∨ r = rQ3) →
      rd s'.M rFd = bW p →
      rd (semXIR I (eqTWord w r) s').M rFd = bW (p && decide ((ansW I x).getD w 0 = rd s2.M r)) ∧
      Inv (semXIR I (eqTWord w r) s').M ∧
      (∀ q ∈ [rPa, rX] ++ srL, rd (semXIR I (eqTWord w r) s').M q = rd s2.M q) := fun s' hM' hq w r p hw hr hf => by
    have hrq : rd s'.M r = rd s2.M r := hq r (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
    refine ⟨?_, inv_sem I (wf_eqTWord w r) hM', fun q hqm => by
      have hf' : rd (semXIR I (eqTWord w r) s').M q = rd s'.M q :=
        frame I _ s' (wf_eqTWord w r) hM' q ((by decide : ∀ r ∈ [rPa, rX] ++ srL, r < regs) q hqm) (by
          simp only [srL, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hqm
          rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp +decide [eqTWord, Writes, Prim.dst, rKc, rAd, rKa, rH, rFd, rPa, rX, rLo, rLn, rN, rQ0, rQ1, rQ2, rQ3])
      exact hf'.trans (hq q hqm)⟩
    rw [eqTWord_sem I s' hM' hr, hf, hrq, hq rPa (by decide), ha2, ansW_getD I x hw, eq_bW, bW_and]
  rw [semXIR_seq]
  obtain ⟨f0, m0, q0⟩ := step s3 hM3 hfr3 0 rQ0 _ (by decide) (.inl rfl) hf3
  generalize semXIR I (eqTWord 0 rQ0) s3 = s4 at f0 m0 q0
  rw [semXIR_seq]
  obtain ⟨f1, m1, q1⟩ := step s4 m0 q0 1 rQ1 _ (by decide) (.inr (.inl rfl)) f0
  generalize semXIR I (eqTWord 1 rQ1) s4 = s5 at f1 m1 q1
  rw [semXIR_seq]
  obtain ⟨f2, m2, q2⟩ := step s5 m1 q1 2 rQ2 _ (by decide) (.inr (.inr (.inl rfl))) f1
  generalize semXIR I (eqTWord 2 rQ2) s5 = s6 at f2 m2 q2
  have hs6 := m2.1; simp only [regs] at hs6
  have heq224 : rd (semXIR I eqProjectedWord224 s6).M rFd =
      XOp.and.eval (rd s6.M rFd) (XOp.eq.eval (wordLabel224 (I.getD (rd s6.M rPa + 3).toNat 0)) (rd s6.M rQ3)) := by
    simp only [eqProjectedWord224, semXIR, runPrims, List.foldl, Prim.run, rKc, rAd, rPa, rKa, rH, rFd, rQ3]
    simp (disch := first | decide | omega | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne]
    rfl
  have hfr6 : ∀ q ∈ [rLo, rX], rd (semXIR I eqProjectedWord224 s6).M q = rd s6.M q := fun q hq =>
    frame I _ s6 wf_eqProjectedWord224 m2 q ((by decide : ∀ r ∈ [rLo, rX], r < regs) q hq) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl <;> simp +decide [eqProjectedWord224, Writes, Prim.dst, rKc, rAd, rKa, rH, rFd, rLo, rX])
  refine ⟨?_, by rw [hfr6 rLo (by simp), q2 rLo (by decide), hR2.lo], by rw [hfr6 rX (by simp), q2 rX (by decide), hx2]⟩
  rw [heq224, f2, q2 rPa (by decide), ha2, q2 rQ3 (by decide), eq_bW, bW_and]
  have answer := ansW_getD I x (by decide : 3 < 4)
  change (ansW I x).getD 3 0 = I.getD (aposW I x + 3).toNat 0 at answer
  rw [← answer, ← hR2.q, decide_lanesLabel224 _ (ansW_length I x)]

private theorem foundBase_rX {bX : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60)
    (I : Array Word) (s : St) (hM : Inv s.M) {n lo len : ℕ} {T : List Word}
    (hR : SRegs s.M n lo len T) (hlo : lo ≤ n) (hn : n < 2 ^ 62) (mode : ℕ) :
    let base := match mode with | 0 => foundIR4 bX | 1 => foundProjectedIR bX | _ => foundProjected224IR bX
    rd (semXIR I base s).M rX = rd s.M (bX + lo) := by
  have hs := hM.1; simp only [regs] at hs
  set x := rd s.M (bX + lo)
  have hwf1 : WF (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc]) (.load rX rAd)) := by
    simp +decide [WF, Prim.dst, rKc, rAd, rX]
  have hx1 : rd (semXIR I (.seq (.blk [.const rKc (BitVec.ofNat 64 bX), .op .add rAd rLo rKc]) (.load rX rAd)) s).M rX = x := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, rX]; omega)]
    simp (disch := first | decide | (simp only [size_set, rKc, rAd]; omega)) only [rd_set_self, rd_set_ne]
    rw [hR.lo, show XOp.add.eval (toWord lo) (BitVec.ofNat 64 bX) = toWord (lo + bX) from add_toWord _ _,
      toNat_toWord (by omega), rd_set_ne (by simp only [rAd, regs] at hbX ⊢; omega),
      rd_set_ne (by simp only [rKc, regs] at hbX ⊢; omega), show lo + bX = bX + lo by omega]
  have hM1 := inv_sem I hwf1 hM
  rcases mode with _ | _ | mode
  · exact (frame I _ _ (by simp +decide [aposIR, ceil8Ps, eqTWord, WF, Prim.dst, rPa, rQL, rKc, rT2, rFd, rAd, rKa, rH])
      hM1 rX (by decide) (by simp +decide [aposIR, ceil8Ps, eqTWord, Writes, Prim.dst, rPa, rQL, rKc, rT2, rFd, rAd, rKa, rH, rX])).trans hx1
  · exact (frame I _ _ (by simp +decide [aposIR, ceil8Ps, eqTWord, eqProjectedWord, WF, Prim.dst, rPa, rQL, rKc, rT2, rFd, rAd, rKa, rH])
      hM1 rX (by decide) (by simp +decide [aposIR, ceil8Ps, eqTWord, eqProjectedWord, Writes, Prim.dst, rPa, rQL, rKc, rT2, rFd, rAd, rKa, rH, rX])).trans hx1
  · exact (foundProjected224IR_sem hbX hbX2 I s hM hR hlo hn).2.2

/-- Match predicate on 4 answer words by `mode` (`0` = full, `1` = 228-bit, `2` = 224-bit). -/
def modeLanes : ℕ → List Word → List Word
  | 0, a => a
  | 1, a => lanesLabel a
  | _, a => lanesLabel224 a

private def foundBase (mode bX : ℕ) : XIR :=
  match mode with
  | 0 => foundIR4 bX
  | 1 => foundProjectedIR bX
  | _ => foundProjected224IR bX

private theorem wf_foundBase (mode bX : ℕ) : WF (foundBase mode bX) := by
  rcases mode with _ | _ | mode
  · have h := cr_wf_look bX 0; rw [lookIR4_eq] at h; exact h.2.2
  · exact (wf_lookProjectedIR bX 0).2.2
  · simp +decide [foundBase, foundProjected224IR, aposIR, ceil8Ps, eqTWord, wf_eqProjectedWord224,
      WF, Prim.dst, rKc, rAd, rX, rFd, rPa, rQL, rT2]

private theorem lo_foundBase (mode bX : ℕ) : Lo (foundBase mode bX) := by
  rcases mode with _ | _ | mode <;>
    simp +decide [foundBase, foundIR4, foundProjectedIR, foundProjected224IR, aposIR, ceil8Ps, eqTWord,
      eqProjectedWord, eqProjectedWord224, Lo, Prim.dst, regs, rKc, rAd, rX, rQL, rT2, rPa, rFd, rKa, rH]

theorem lookTIR_sem {bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (mode st : ℕ) (hst : st ≤ 2) (I : Array Word) (s : St) (hM : Inv s.M) {n : ℕ} {T : List Word}
    {X : ℕ → Word} (hn : I.getD pL 0 = toWord n) (hn2 : n < 2 ^ 62)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = T)
    (hX : ∀ a < n, rd s.M (bX + a) = X a) :
    let lo := (bsRun (ltTT st I X T) 64 (0, n)).1
    rd (semXIR I (lookTIR mode st bX pL) s).M rLo = toWord lo ∧
    rd (semXIR I (lookTIR mode st bX pL) s).M rFd = bW (decide (lo < n) &&
      decide (modeLanes mode (ansW I (rd s.M (bX + lo))) = T) &&
      decide (sortTagW (I.getD (rd s.M (bX + lo)).toNat 0) = toWord st)) ∧
    ∀ x, regs ≤ x → rd (semXIR I (lookTIR mode st bX pL) s).M x = rd s.M x := by
  have hs := hM.1; simp only [regs] at hs
  have hwf0 : WF (lookPre4 pL) := by simp +decide [lookPre4, readAt, WF, Prim.dst, rN, rA, rLo, rLn, rNB]
  have hlo0 : Lo (lookPre4 pL) := by simp +decide [lookPre4, readAt, Lo, Prim.dst, regs, rN, rA, rLo, rLn, rNB]
  have hR0 : SRegs (semXIR I (lookPre4 pL) s).M n 0 n T ∧ rd (semXIR I (lookPre4 pL) s).M rNB = 64 := by
    have hN := rd_readAt I s hM (d := rN) (pos := pL) (by decide) (by omega)
    have hwfr : WF (readAt rN pL) := by simp +decide [readAt, WF, Prim.dst, rN, rA]
    have hM' := inv_sem I hwfr hM
    have hq' : [rd (semXIR I (readAt rN pL) s).M rQ0, rd (semXIR I (readAt rN pL) s).M rQ1,
        rd (semXIR I (readAt rN pL) s).M rQ2, rd (semXIR I (readAt rN pL) s).M rQ3] = T := by
      have hf := fun r (hr : r ∈ [rQ0, rQ1, rQ2, rQ3]) => Lvm.X.frame I _ s hwfr hM r
        ((by decide : ∀ r ∈ [rQ0, rQ1, rQ2, rQ3], r < regs) r hr) (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> simp +decide [readAt, Writes, Prim.dst, rN, rA, rQ0, rQ1, rQ2, rQ3])
      rw [hf rQ0 (by simp), hf rQ1 (by simp), hf rQ2 (by simp), hf rQ3 (by simp)]; exact hT
    rw [hn] at hN; rw [lookPre4, semXIR_seq]
    generalize semXIR I (readAt rN pL) s = s' at hN hM' hq'
    have hs' := hM'.1; simp only [regs] at hs'
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLo, rLn, rNB]; omega)) only [rd_set_self, rd_set_ne]
    · rfl
    · rw [hN, or_self_eval]
    · exact hN
    · exact hq'
  have hM0 := inv_sem I hwf0 hM; have hH0 := hframe I (lookPre4 pL) s hlo0
  rw [lookTIR, semXIR_seq, semXIR_seq]
  generalize semXIR I (lookPre4 pL) s = s0 at hR0 hM0 hH0
  obtain ⟨hR0, hB0⟩ := hR0
  have e : semXIR I (.loopK rCB rNB 64 (bsBody4T st bX)) s0 =
      iterL (semXIR I (bsBody4T st bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ := by
    simp only [semXIR, entryKB hM0 hB0]; rfl
  rw [e]
  have hE : ∀ i, i ≠ rCB → i ≠ cTmp → rd (entryK rCB rNB 64 s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME : Inv (entryK rCB rNB 64 s0.M) := inv_of_frame hM0 (size_entryK ..)
    fun i hi => hE i (by simp only [rCB]; omega) (by simp only [cTmp]; omega)
  have hRE : SRegs (entryK rCB rNB 64 s0.M) n 0 n T :=
    ⟨(hE _ (by decide) (by decide)).trans hR0.lo, (hE _ (by decide) (by decide)).trans hR0.len,
      (hE _ (by decide) (by decide)).trans hR0.n, by
        rw [hE rQ0 (by decide) (by decide), hE rQ1 (by decide) (by decide),
          hE rQ2 (by decide) (by decide), hE rQ3 (by decide) (by decide)]; exact hR0.q⟩
  have hHE : ∀ x, regs ≤ x → rd (entryK rCB rNB 64 s0.M) x = rd s.M x := fun x hx => by
    rw [hE x (by simp only [rCB, regs] at hx ⊢; omega) (by simp only [cTmp, regs] at hx ⊢; omega), hH0 x hx]
  obtain ⟨l1, l2, l3⟩ := bsLoop4T hbX hbX2 st hst I (X := X) hn2 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ 0 n
    hME hRE (by omega) (fun a ha => by rw [hHE (bX + a) (by simp only [regs] at hbX ⊢; omega), hX a ha])
  generalize iterL (semXIR I (bsBody4T st bX)) rCB 64 ⟨entryK rCB rNB 64 s0.M, s0.o⟩ = s1 at l1 l2 l3
  have hle := bsRun_le (p := ltTT st I X T) (n := n) 64 0 n (by omega)
  have hH1 : ∀ x, regs ≤ x → rd s1.M x = rd s.M x := fun x hx => (l3 x hx).trans (hHE x hx)
  set lo := (bsRun (ltTT st I X T) 64 (0, n)).1
  have hbase : rd (semXIR I (foundBase mode bX) s1).M rFd =
        bW (decide (lo < n) && decide (modeLanes mode (ansW I (rd s.M (bX + lo))) = T)) ∧
      rd (semXIR I (foundBase mode bX) s1).M rLo = toWord lo ∧
      rd (semXIR I (foundBase mode bX) s1).M rX = rd s.M (bX + lo) ∧
      Inv (semXIR I (foundBase mode bX) s1).M ∧
      ∀ x, regs ≤ x → rd (semXIR I (foundBase mode bX) s1).M x = rd s.M x := by
    have hloLe : lo ≤ n := le_trans (Nat.le_add_right _ _) hle
    have hxEq : rd s1.M (bX + lo) = rd s.M (bX + lo) := hH1 _ (by simp only [regs] at hbX ⊢; omega)
    have hXbase : rd (semXIR I (foundBase mode bX) s1).M rX = rd s.M (bX + lo) := by
      have h := foundBase_rX hbX hbX2 I s1 l1 l2 hloLe hn2 mode
      rw [hxEq] at h; exact h
    have hwfB := wf_foundBase mode bX
    have hloB := lo_foundBase mode bX
    rcases mode with _ | _ | mode
    · obtain ⟨f1, f2⟩ := foundIR4_sem hbX hbX2 hpL I s1 l1 l2 hloLe hn2
      rw [hxEq] at f1
      exact ⟨f1, f2, hXbase, inv_sem I hwfB l1, fun x hx => (hframe I _ s1 hloB x hx).trans (hH1 x hx)⟩
    · obtain ⟨f1, f2⟩ := foundProjectedIR_sem hbX hbX2 I s1 l1 l2 hloLe hn2
      rw [hxEq] at f1
      exact ⟨f1, f2, hXbase, inv_sem I hwfB l1, fun x hx => (hframe I _ s1 hloB x hx).trans (hH1 x hx)⟩
    · obtain ⟨f1, f2, _⟩ := foundProjected224IR_sem hbX hbX2 I s1 l1 l2 hloLe hn2
      rw [hxEq] at f1
      exact ⟨f1, f2, hXbase, inv_sem I hwfB l1, fun x hx => (hframe I _ s1 hloB x hx).trans (hH1 x hx)⟩
  have hFT : foundTIR mode st bX = .seq (foundBase mode bX) (eqTagTargetIR st) := rfl
  rw [hFT, semXIR_seq]
  obtain ⟨hbFd, hbLo, hbX', hbM, hbH⟩ := hbase
  generalize semXIR I (foundBase mode bX) s1 = s2 at hbFd hbLo hbX' hbM hbH
  have hs2 := hbM.1; simp only [regs] at hs2
  have hloE : Lo (eqTagTargetIR st) := by
    rcases st with _ | _ | st <;> simp +decide [eqTagTargetIR, Lo, Prim.dst, regs, rQL, rKc, rT2, rH, rFd]
  have hLoE : rd (semXIR I (eqTagTargetIR st) s2).M rLo = toWord lo :=
    (frame I _ s2 (wf_eqTagTargetIR st) hbM rLo (by decide) (by
      rcases st with _ | _ | st <;> simp +decide [eqTagTargetIR, Writes, Prim.dst, rQL, rKc, rT2, rH, rFd, rLo])).trans hbLo
  have hFdE : rd (semXIR I (eqTagTargetIR st) s2).M rFd =
      bW (decide (lo < n) && decide (modeLanes mode (ansW I (rd s.M (bX + lo))) = T) &&
        decide (sortTagW (I.getD (rd s.M (bX + lo)).toNat 0) = toWord st)) := by
    have hew := eqTagTarget_word st hst (I.getD (rd s.M (bX + lo)).toNat 0)
      (decide (lo < n) && decide (modeLanes mode (ansW I (rd s.M (bX + lo))) = T))
    rcases (show st = 0 ∨ st = 1 ∨ st = 2 by omega) with rfl | rfl | rfl <;>
    · simp only [eqTagTargetIR, semXIR, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | (simp only [size_set, rQL, rKc, rT2, rH, rFd]; omega)) only [rd_set_self, rd_set_ne]
      rw [hbX', hbFd]; exact hew
  exact ⟨hLoE, hFdE, fun x hx => (hframe I _ s2 hloE x hx).trans (hbH x hx)⟩

/-! ## Pure lookup theorems on a `SortedT4` index -/

/-- Index of first entry matching `(qTag = qt, full digest = d)` (used at root `mode = 0`). -/
def fullTagIdx (L : Log) (qt : Fin 4) (d : Digest) : Option ℕ :=
  L.findIdx? fun e => decide (qTag e.1 = qt ∧ e.2 = d)

/-- Index of first entry matching `logicalAnswerBip e = (qt, d)` (used at inner/leaf `mode = 1, 2`). -/
def projTagIdx (L : Log) (qt : Fin 4) (d : Digest) : Option ℕ :=
  L.findIdx? fun e => decide (logicalAnswerBip e = (qt, d))

private theorem tagW_entry4 {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {k : ℕ} (hk : k < L.length) :
    sortTagW ((extractorInput c π L).toArray.getD (toWord (posE4 pL L k)).toNat 0) =
      toWord (sortTagOfQTag (qTag L[k].1)) := by
  have hD : RdDom pL c π L := ⟨hs, hq, ht⟩
  have hxl := hD.posE_lt hk
  have hqk := hq _ (List.getElem_mem hk)
  rw [toNat_toWord (show posE4 pL L k < 2 ^ 64 by omega), cr_tp_len hD hk]
  unfold sortTagW
  rw [toNat_toWord hqk, sortTagLen_eq]; rfl

theorem ltTT_mono {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) {X : ℕ → Word}
    (ordered : SortedT4 pL (extractorInput c π L).toArray L X) (st : ℕ) (T : List Word)
    (hTlen : T.length = 4) :
    ∀ a b, a < b → b < L.length →
      ltTT st (extractorInput c π L).toArray X T b = true →
      ltTT st (extractorInput c π L).toArray X T a = true := by
  set I := (extractorInput c π L).toArray
  intro a b hab hb htb
  have hsrt := ordered.srt a b hab hb
  have hkey : ∀ x, keyWT I x = (sortTagW (I.getD x.toNat 0) :: ansW I x) ++ [x] := fun x => by
    simp [keyWT, keyW_eq]
  rw [keyLtT, hkey, hkey, lexW_append _ _ (by simp [ansW_length])] at hsrt
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsrt
  rcases hsrt with hlt | ⟨heq, _⟩
  · exact lexW_trans _ _ _ hlt htb
  · unfold ltTT at htb ⊢; rwa [heq]

theorem lookTIR_spec_full {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (qt : Fin 4) (hqt : sortTagOfQTag qt ≤ 2)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) (t : Digest)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = packBytes t.toList) :
    let st := sortTagOfQTag qt
    (∀ k, fullTagIdx L qt t = some k → ∃ b < L.length,
      rd (semXIR (crTape c π L) (lookTIR 0 st bX pL) s).M rLo = toWord b ∧
      rd (semXIR (crTape c π L) (lookTIR 0 st bX pL) s).M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (fullTagIdx L qt t = none → rd (semXIR (crTape c π L) (lookTIR 0 st bX pL) s).M rFd = 0) ∧
    (∀ x, regs ≤ x → rd (semXIR (crTape c π L) (lookTIR 0 st bX pL) s).M x = rd s.M x) ∧
    Inv (semXIR (crTape c π L) (lookTIR 0 st bX pL) s).M ∧
    (∀ r, 117 ≤ r → r < regs → rd (semXIR (crTape c π L) (lookTIR 0 st bX pL) s).M r = rd s.M r) := by
  set I := crTape c π L
  set st := sortTagOfQTag qt
  obtain ⟨l1, l2, l3⟩ := lookTIR_sem hbX hbX2 hpL 0 st hqt I s hM (n := L.length) (X := Xi) (cr_tp_posL hD)
    hD.small hT hXs
  change rd (semXIR I (lookTIR 0 st bX pL) s).M rLo = toWord (bsRun (ltTT st I Xi (lanes t)) 64 (0, L.length)).1 at l1
  change rd (semXIR I (lookTIR 0 st bX pL) s).M rFd = bW (decide ((bsRun (ltTT st I Xi (lanes t)) 64 (0, L.length)).1 < L.length) &&
    decide (modeLanes 0 (ansW I (rd s.M (bX + (bsRun (ltTT st I Xi (lanes t)) 64 (0, L.length)).1))) = lanes t) &&
    decide (sortTagW (I.getD (rd s.M (bX + (bsRun (ltTT st I Xi (lanes t)) 64 (0, L.length)).1)).toNat 0) = toWord st)) at l2
  have hmono := ltTT_mono c π L hD.hs hD.hq hD.ht hX st (lanes t) (packBytes_digest_length t)
  obtain ⟨b1, b2, b3⟩ := bsRun_spec (p := ltTT st I Xi (lanes t)) (n := L.length)
    (by have := hD.small; omega) hmono
  set b := (bsRun (ltTT st I Xi (lanes t)) 64 (0, L.length)).1
  have hpair : ∀ a < L.length, ∃ k, ∃ hk : k < L.length, Xi a = toWord (posE4 pL L k) ∧
      sortTagW (I.getD (Xi a).toNat 0) = toWord (sortTagOfQTag (qTag L[k].1)) ∧
      ansW I (Xi a) = lanes L[k].2 := fun a ha => by
    obtain ⟨k, hk, he⟩ := hX.cov a ha
    exact ⟨k, hk, he, by rw [he]; exact tagW_entry4 c π L hD.hs hD.hq hD.ht hk,
      by rw [he]; exact ansW_entry4 c π L hD.hs hD.hq hD.ht hk⟩
  refine ⟨fun k hk => ?_, fun hk => ?_, l3, inv_sem I (wf_lookTIR 0 st bX pL) hM,
    fun r hr hr2 => frame I _ s (wf_lookTIR 0 st bX pL) hM r hr2 (nw_lookTIR 0 st bX pL hr)⟩
  · obtain ⟨hkL, hpred, hfirst⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    simp only [decide_eq_true_eq] at hpred
    obtain ⟨a, ha, heA⟩ := hX.all k hkL
    have haTag : sortTagW (I.getD (Xi a).toNat 0) = toWord st := by
      rw [heA, tagW_entry4 c π L hD.hs hD.hq hD.ht hkL, hpred.1]
    have haAns : ansW I (Xi a) = lanes t := by
      rw [heA]; exact (ansW_entry4 c π L hD.hs hD.hq hD.ht hkL).trans (congrArg lanes hpred.2)
    have haFalse : ltTT st I Xi (lanes t) a = false := by
      rw [ltTT, haTag, haAns, lexW_irrefl]
    have hba : b ≤ a := by by_contra hc; have := b2 a (by omega); rw [haFalse] at this; exact Bool.noConfusion this
    have hbL : b < L.length := lt_of_le_of_lt hba ha
    obtain ⟨j, hjL, heB, hjTag, hjAns⟩ := hpair b hbL
    have hnotlt : ltTT st I Xi (lanes t) b = false := b3 b le_rfl hbL
    have hkey : ∀ x, keyWT I x = (sortTagW (I.getD x.toNat 0) :: ansW I x) ++ [x] := fun x => by
      simp [keyWT, keyW_eq]
    have hsame : sortTagW (I.getD (Xi b).toNat 0) :: ansW I (Xi b) = toWord st :: lanes t := by
      by_cases hba' : b = a
      · rw [hba', haTag, haAns]
      · have hsrt := hX.srt b a (by omega) ha
        rw [keyLtT, hkey, hkey, lexW_append _ _ (by simp [ansW_length]), haTag, haAns] at hsrt
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsrt
        rcases hsrt with hlt | ⟨heq, _⟩
        · unfold ltTT at hnotlt; rw [hlt] at hnotlt; exact Bool.noConfusion hnotlt
        · exact heq
    have hjEq : qTag L[j].1 = qt ∧ L[j].2 = t := by
      simp only [List.cons.injEq, hjTag, hjAns] at hsame
      have hstEq : sortTagOfQTag (qTag L[j].1) = sortTagOfQTag qt := by
        have hnat := congrArg BitVec.toNat hsame.1
        rw [toNat_toWord (sortTagOfQTag_lt _), toNat_toWord (sortTagOfQTag_lt _)] at hnat
        exact hnat
      exact ⟨sortTagOfQTag_inj hstEq, packBytes_digest_inj hsame.2⟩
    have hjk : j = k := by
      have hkLt : posE4 pL L k < 2 ^ 64 := by have := hD.posE_lt hkL; omega
      have hjLt : posE4 pL L j < 2 ^ 64 := by have := hD.posE_lt hjL; omega
      by_cases hlt : j < k
      · have := hfirst j hlt; simp [hjEq.1, hjEq.2] at this
      · by_cases hgt : k < j
        · have hba' : b < a := by
            by_contra hc
            have hbaEq : b = a := by omega
            rw [hbaEq] at heB; rw [heA] at heB
            have hnat := congrArg BitVec.toNat heB
            rw [toNat_toWord hkLt, toNat_toWord hjLt] at hnat
            have := entryOff_lt L hgt hjL.le; unfold posE4 at hnat; omega
          have hsrt := hX.srt b a hba' ha
          rw [keyLtT, hkey, hkey, lexW_append _ _ (by simp [ansW_length]), hsame, haTag, haAns,
            lexW_irrefl, Bool.false_or] at hsrt
          simp only [lexW, decide_true, Bool.true_and, Bool.and_false, Bool.or_false,
            decide_eq_true_eq, BitVec.lt_def] at hsrt
          rw [heB, heA, toNat_toWord hjLt, toNat_toWord hkLt] at hsrt
          have := entryOff_lt L hgt hjL.le; unfold posE4 at hsrt; omega
        · omega
    subst hjk
    refine ⟨b, hbL, l1, ?_, heB⟩
    rw [l2, hXs _ hbL, hjTag, hjAns, hjEq.1, hjEq.2]
    simp [hbL, modeLanes, bW, st]
  · rw [l2]
    by_cases hbL : b < L.length
    · rw [hXs _ hbL]
      obtain ⟨j, hjL, _, hjTag, hjAns⟩ := hpair b hbL
      have hmiss := List.findIdx?_eq_none_iff.mp hk L[j] (List.getElem_mem hjL)
      simp only [decide_eq_false_iff_not] at hmiss
      rw [hjTag, hjAns]
      have hne : ¬ (lanes L[j].2 = lanes t ∧ toWord (sortTagOfQTag (qTag L[j].1)) = toWord st) := by
        rintro ⟨ha, ht'⟩
        apply hmiss
        have hstEq : sortTagOfQTag (qTag L[j].1) = sortTagOfQTag qt := by
          have hnat := congrArg BitVec.toNat ht'
          rw [toNat_toWord (sortTagOfQTag_lt _), toNat_toWord (sortTagOfQTag_lt _)] at hnat
          exact hnat
        exact ⟨sortTagOfQTag_inj hstEq, packBytes_digest_inj ha⟩
      by_cases ha : lanes L[j].2 = lanes t
      · have htn : toWord (sortTagOfQTag (qTag L[j].1)) ≠ toWord st := fun h => hne ⟨ha, h⟩
        simp [modeLanes, ha, htn, bW]
      · simp [modeLanes, ha, bW]
    · simp [hbL, bW]

theorem lookTIR_spec_proj {bX pL : ℕ} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (qt : Fin 4) (hqt : sortTagOfQTag qt ≤ 2)
    (hlabels : (L.map logicalAnswerBip).Nodup)
    (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) (t : Digest)
    (hfixed : trimForTag qt t = t)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = packBytes t.toList) :
    let mode := if qt = 0 then 1 else 2
    let st := sortTagOfQTag qt
    (∀ k, projTagIdx L qt t = some k → ∃ b < L.length,
      rd (semXIR (crTape c π L) (lookTIR mode st bX pL) s).M rLo = toWord b ∧
      rd (semXIR (crTape c π L) (lookTIR mode st bX pL) s).M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (projTagIdx L qt t = none → rd (semXIR (crTape c π L) (lookTIR mode st bX pL) s).M rFd = 0) ∧
    (∀ x, regs ≤ x → rd (semXIR (crTape c π L) (lookTIR mode st bX pL) s).M x = rd s.M x) ∧
    Inv (semXIR (crTape c π L) (lookTIR mode st bX pL) s).M ∧
    (∀ r, 117 ≤ r → r < regs → rd (semXIR (crTape c π L) (lookTIR mode st bX pL) s).M r = rd s.M r) := by
  set I := crTape c π L
  set mode := if qt = 0 then 1 else 2
  set st := sortTagOfQTag qt
  have hqt3 : qt ≠ 3 := by intro h; subst h; simp [st, sortTagOfQTag] at hqt
  have hmodeLanes : ∀ d : Digest, modeLanes mode (lanes d) = lanes (trimForTag qt d) := fun d => by
    rcases qt with ⟨v, hv⟩
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
    · simp only [mode, ↓reduceIte, modeLanes, trimForTag]; exact lanesLabel_digest d
    · simp only [mode, show (⟨1, by decide⟩ : Fin 4) ≠ 0 by decide, ↓reduceIte, modeLanes, trimForTag]
      exact lanesLabel224_digest d
    · simp only [mode, show (⟨2, by decide⟩ : Fin 4) ≠ 0 by decide, ↓reduceIte, modeLanes, trimForTag]
      exact lanesLabel224_digest d
    · exact absurd rfl hqt3
  have htrimLex : ∀ a : Digest, lexW (lanes a) (lanes t) = lexW (lanes (trimForTag qt a)) (lanes t) := fun a => by
    rcases qt with ⟨v, hv⟩
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
    · exact trimmed_lex_compare t a hfixed
    · exact trimmed224_lex_compare t a hfixed
    · exact trimmed224_lex_compare t a hfixed
    · exact absurd rfl hqt3
  have hprojBef : ∀ {a b : Digest}, lexW (lanes a) (lanes b) = true →
      trimForTag qt a ≠ trimForTag qt b → lexW (lanes a) (lanes (trimForTag qt b)) = true := by
    intro a b hlex hne
    rcases qt with ⟨v, hv⟩
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
    · exact projected_before hlex hne
    · exact projected224_before hlex hne
    · exact projected224_before hlex hne
    · exact absurd rfl hqt3
  obtain ⟨l1, l2, l3⟩ := lookTIR_sem hbX hbX2 hpL mode st hqt I s hM (n := L.length) (X := Xi) (cr_tp_posL hD)
    hD.small hT hXs
  change rd (semXIR I (lookTIR mode st bX pL) s).M rLo = toWord (bsRun (ltTT st I Xi (lanes t)) 64 (0, L.length)).1 at l1
  change rd (semXIR I (lookTIR mode st bX pL) s).M rFd = bW (decide ((bsRun (ltTT st I Xi (lanes t)) 64 (0, L.length)).1 < L.length) &&
    decide (modeLanes mode (ansW I (rd s.M (bX + (bsRun (ltTT st I Xi (lanes t)) 64 (0, L.length)).1))) = lanes t) &&
    decide (sortTagW (I.getD (rd s.M (bX + (bsRun (ltTT st I Xi (lanes t)) 64 (0, L.length)).1)).toNat 0) = toWord st)) at l2
  have hmono := ltTT_mono c π L hD.hs hD.hq hD.ht hX st (lanes t) (packBytes_digest_length t)
  obtain ⟨b1, b2, b3⟩ := bsRun_spec (p := ltTT st I Xi (lanes t)) (n := L.length)
    (by have := hD.small; omega) hmono
  set b := (bsRun (ltTT st I Xi (lanes t)) 64 (0, L.length)).1
  have hpair : ∀ a < L.length, ∃ k, ∃ hk : k < L.length, Xi a = toWord (posE4 pL L k) ∧
      sortTagW (I.getD (Xi a).toNat 0) = toWord (sortTagOfQTag (qTag L[k].1)) ∧
      ansW I (Xi a) = lanes L[k].2 := fun a ha => by
    obtain ⟨k, hk, he⟩ := hX.cov a ha
    exact ⟨k, hk, he, by rw [he]; exact tagW_entry4 c π L hD.hs hD.hq hD.ht hk,
      by rw [he]; exact ansW_entry4 c π L hD.hs hD.hq hD.ht hk⟩
  refine ⟨fun k hk => ?_, fun hk => ?_, l3, inv_sem I (wf_lookTIR mode st bX pL) hM,
    fun r hr hr2 => frame I _ s (wf_lookTIR mode st bX pL) hM r hr2 (nw_lookTIR mode st bX pL hr)⟩
  · obtain ⟨hkL, hlabel, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    simp only [decide_eq_true_eq] at hlabel
    have hkTag : qTag L[k].1 = qt := congrArg Prod.fst hlabel
    have hkTrim : trimForTag qt L[k].2 = t := by
      have h2 := congrArg Prod.snd hlabel; simpa only [logicalAnswerBip, projectAnswerBip, hkTag] using h2
    obtain ⟨a, ha, heA⟩ := hX.all k hkL
    have haTag : sortTagW (I.getD (Xi a).toNat 0) = toWord st := by
      rw [heA, tagW_entry4 c π L hD.hs hD.hq hD.ht hkL, hkTag]
    have haAns : ansW I (Xi a) = lanes L[k].2 := by
      rw [heA]; exact ansW_entry4 c π L hD.hs hD.hq hD.ht hkL
    have haFalse : ltTT st I Xi (lanes t) a = false := by
      rw [ltTT, haTag, haAns]; simp only [lexW, BitVec.lt_def, lt_irrefl, decide_false, decide_true, Bool.true_and, Bool.false_or]
      rw [htrimLex, hkTrim, lexW_irrefl]
    have hbefore : ∀ j < a, ltTT st I Xi (lanes t) j = true := fun j hj => by
      obtain ⟨l, hl, heJ, hjTag, hjAns⟩ := hpair j (hj.trans ha)
      have hsrt := hX.srt j a hj ha
      have hkey : ∀ x, keyWT I x = (sortTagW (I.getD x.toNat 0) :: ansW I x) ++ [x] := fun x => by
        simp [keyWT, keyW_eq]
      rw [keyLtT, hkey, hkey, lexW_append _ _ (by simp [ansW_length]), hjTag, hjAns, haTag, haAns] at hsrt
      have hdiffIdx : l ≠ k := fun heq => by
        subst l; have hbad := hX.srt j a hj ha; rw [heJ, heA, keyLtT, lexW_irrefl] at hbad; exact Bool.noConfusion hbad
      have hdiffLbl : logicalAnswerBip L[l] ≠ logicalAnswerBip L[k] := fun e => hdiffIdx
        ((List.Nodup.getElem_inj_iff hlabels (hi := by simpa using hl) (hj := by simpa using hkL)).mp (by simpa using e))
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsrt
      rcases hsrt with hlt | ⟨heq, _⟩
      · simp only [lexW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
        rw [ltTT, hjTag, hjAns]; simp only [lexW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rcases hlt with htlt | ⟨hteq, halex⟩
        · exact Or.inl htlt
        · right; refine ⟨hteq, ?_⟩
          have hlTag : qTag L[l].1 = qt := by
            have hnat := congrArg BitVec.toNat hteq
            rw [toNat_toWord (sortTagOfQTag_lt _), toNat_toWord (sortTagOfQTag_lt _)] at hnat
            exact sortTagOfQTag_inj hnat
          have hneTrim : trimForTag qt L[l].2 ≠ trimForTag qt L[k].2 := fun hte => hdiffLbl (by
            unfold logicalAnswerBip projectAnswerBip; rw [hlTag, hkTag, hte])
          rw [← hkTrim]; exact hprojBef halex hneTrim
      · simp only [List.cons.injEq] at heq
        have hlTag : qTag L[l].1 = qt := by
          have hnat := congrArg BitVec.toNat heq.1
          rw [toNat_toWord (sortTagOfQTag_lt _), toNat_toWord (sortTagOfQTag_lt _)] at hnat
          exact sortTagOfQTag_inj hnat
        exact absurd (by unfold logicalAnswerBip projectAnswerBip; rw [hlTag, hkTag, packBytes_digest_inj heq.2]) hdiffLbl
    have h1 : b ≤ a := by by_contra hc; have := b2 a (by omega); rw [haFalse] at this; exact Bool.noConfusion this
    have h2 : a ≤ b := by by_contra hc; have := hbefore b (by omega); rw [b3 b le_rfl (by omega)] at this; exact Bool.noConfusion this
    have hba : b = a := Nat.le_antisymm h1 h2
    refine ⟨b, hba ▸ ha, l1, ?_, hba ▸ heA⟩
    rw [l2, hXs _ (hba ▸ ha), hba, haTag, haAns, hmodeLanes, hkTrim]
    simp [ha, bW]
  · rw [l2]
    by_cases hbL : b < L.length
    · rw [hXs _ hbL]
      obtain ⟨j, hjL, _, hjTag, hjAns⟩ := hpair b hbL
      have hmiss := List.findIdx?_eq_none_iff.mp hk L[j] (List.getElem_mem hjL)
      simp only [decide_eq_false_iff_not] at hmiss
      rw [hjTag, hjAns, hmodeLanes]
      by_cases hteq : toWord (sortTagOfQTag (qTag L[j].1)) = toWord st
      · have hjTag' : qTag L[j].1 = qt := by
          have hnat := congrArg BitVec.toNat hteq
          rw [toNat_toWord (sortTagOfQTag_lt _), toNat_toWord (sortTagOfQTag_lt _)] at hnat
          exact sortTagOfQTag_inj hnat
        have hne : lanes (trimForTag qt L[j].2) ≠ lanes t := fun heq => hmiss (by
          unfold logicalAnswerBip projectAnswerBip; rw [hjTag', packBytes_digest_inj heq])
        simp [hbL, hne, bW]
      · simp [hbL, hteq, bW]
    · simp [hbL, bW]

end Lvm.Bip
