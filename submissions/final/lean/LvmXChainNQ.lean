-- Nonce-aware query word for the chain scan (compact Shape B v2, nonce table).
-- A target's table entry is `tl, o, nw, ni`: when `nw ≠ 0`, the target's last query word is not read from the
-- tape at `o + j − h` but is the nonce `(I[nw] >>> ni) &&& (ni >>> 6)` (a nonce of the compact proof's nonce
-- table, zero-extended to its 8-byte word). `nw = 0` gives `LvmXChainL`'s word.
import LvmXChainL

namespace Lvm.X

open RecursionFast

attribute [local irreducible] entryK storeM runPrims

/-- The nonce word of a table entry `(nw, ni)`: tape word `nw`, shifted right by `ni mod 64`, masked by
`ni >>> 6`. -/
def nonceWN (I : Array Word) (nw ni : Word) : Word :=
  XOp.and.eval (XOp.shr.eval (I.getD nw.toNat 0) ni) (XOp.shr.eval ni 6)

/-- The nonce condition of query word `j` for a target of `tl` bytes whose table word 2 is `nw`. -/
def isNonceN (tl : ℕ) (nw : Word) (j : ℕ) : Prop := j + 1 = (tl + 7) / 8 ∧ 0 < nw.toNat

instance (tl : ℕ) (nw : Word) (j : ℕ) : Decidable (isNonceN tl nw j) := by
  unfold isNonceN; infer_instance

/-- The table word `k` of the current target (`rPi`). -/
def tabWN (M : Mem) (k : ℕ) : Word := rd M (chB + 4 * (rd M rPi).toNat + k)

/-- **The expected word `j` of the current target**: header cell `hB + j` below `h`; the nonce word when `j` is the
target's last word and its table word 2 is not `0`; else the tape word `o + j − h`. -/
def exWN (I : Array Word) (M : Mem) (h o j : ℕ) : Word :=
  if j < h then rd M (hB + j)
  else if isNonceN (rd M rTl).toNat (tabWN M 2) j then nonceWN I (tabWN M 2) (tabWN M 3)
  else I.getD (o + j - h) 0

/-- The nonce fix-up after the tape read: the table words 2 and 3 of target `rPi`, the test
`eo = ⌈tl/8⌉ ∧ 0 < nw`, and then `rE := (I[nw] >>> ni) &&& (ni >>> 6)`. -/
def nonceFixIR : XIR :=
  .seq (.blk [.const rKd 4, .op .mul rAd4 rPi rKd, .const rKd (toWord (chB + 2)), .op .add rAd4 rAd4 rKd])
    (.seq (.load rKj rAd4)
      (.seq (.blk [.op .add rAd4 rAd4 cOne])
        (.seq (.load rMk5 rAd4)
          (.seq (.blk (ceil8Ps rAd4 rTl ++ [.op .eq rZ rEo rAd4, .const rKd 0, .op .ltu rAd4 rKd rKj,
              .op .and rZ rZ rAd4]))
            (.ite rZ (.seq (.input rAd4 rKj) (.blk [.op .shr rAd4 rAd4 rMk5, .const rKd 6,
                .op .shr rMk5 rMk5 rKd, .op .and rE rAd4 rMk5])) (.blk []))))))

/-- Query word `j = eo − 1`: the expected word from `H` (`j < h`), or from the tape and then the nonce fix-up. -/
def qryIRN : XIR :=
  .seq (.blk [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh])
    (.seq (.ite rZ (.seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) (.load rE rAd4))
        (.seq (.seq (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]) (.input rE rAd4)) nonceFixIR))
      (.blk [.op .eq rZ rWd rE, .op .and rMt rMt rZ, .op .add rEo rEo cOne]))

theorem wf_nonceFixIR : WF nonceFixIR := by
  simp +decide only [nonceFixIR, ceil8Ps, WF, Prim.dst, rKd, rAd4, rKj, rMk5, rZ, rE, rKc, rT2,
    List.cons_append, List.nil_append, and_true]

theorem lo_nonceFixIR : Lo nonceFixIR := by
  simp +decide only [nonceFixIR, ceil8Ps, Lo, Prim.dst, regs, rKd, rAd4, rKj, rMk5, rZ, rE, rKc, rT2,
    List.cons_append, List.nil_append, and_true]

theorem lo_qryIRN : Lo qryIRN := by
  simp +decide only [qryIRN, nonceFixIR, ceil8Ps, Lo, Prim.dst, regs, rKj, rZ, rKd, rAd4, rE, rMt, rEo,
    rMk5, rKc, rT2, List.cons_append, List.nil_append, and_true]

theorem wf_qryIRN : WF qryIRN := by
  simp +decide only [qryIRN, nonceFixIR, ceil8Ps, WF, Prim.dst, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rMk5,
    rKc, rT2, List.cons_append, List.nil_append, and_true]

theorem toWord_eq_iff {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : toWord a = toWord b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [toNat_toWord ha, toNat_toWord hb] at this
  · rintro rfl; rfl

/-- **The nonce fix-up**: `rE` becomes the nonce word when query word `j` is the target's last and table word 2 is
not `0`; otherwise it is kept. -/
theorem nonceFix_sem (I : Array Word) (s : St) (hM : Inv s.M) {p j : ℕ} (hp : p < 2 ^ 11)
    (hj : j + 1 < 2 ^ 64) (hP : rd s.M rPi = toWord p) (hE : rd s.M rEo = toWord (j + 1)) :
    rd (semXIR I nonceFixIR s).M rE =
      (if isNonceN (rd s.M rTl).toNat (rd s.M (chB + 4 * p + 2)) j then
        nonceWN I (rd s.M (chB + 4 * p + 2)) (rd s.M (chB + 4 * p + 3)) else rd s.M rE) := by
  have hs := hM.1
  simp only [regs] at hs
  have hq : regs ≤ chB + 4 * p + 2 := by simp only [chB_eq, regs]; omega
  -- block 1: `rAd4 := chB + 4p + 2`
  have e1 : semXIR I (.blk [.const rKd 4, .op .mul rAd4 rPi rKd, .const rKd (toWord (chB + 2)),
      .op .add rAd4 rAd4 rKd]) s = ⟨runPrims [.const rKd 4, .op .mul rAd4 rPi rKd,
      .const rKd (toWord (chB + 2)), .op .add rAd4 rAd4 rKd] s.M, s.o⟩ := rfl
  have a1 : rd (semXIR I (.blk [.const rKd 4, .op .mul rAd4 rPi rKd, .const rKd (toWord (chB + 2)),
      .op .add rAd4 rAd4 rKd]) s).M rAd4 = toWord (chB + 4 * p + 2) := by
    rw [e1]
    simp only [runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [rd_set_self, rd_set_ne]
    rw [hP, show (4 : Word) = toWord 4 from rfl, mulW_toWord, add_toWord]
    congr 1
    ring
  have f1 : ∀ i, i ≠ rKd → i ≠ rAd4 → rd (semXIR I (.blk [.const rKd 4, .op .mul rAd4 rPi rKd,
      .const rKd (toWord (chB + 2)), .op .add rAd4 rAd4 rKd]) s).M i = rd s.M i := fun i h1 h2 => by
    rw [e1]
    exact rd_runPrims_of_not_writes (by
      intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;>
        first | exact Ne.symm h1 | exact Ne.symm h2) _
  have hM1 := inv_sem I (P := .blk [.const rKd 4, .op .mul rAd4 rPi rKd, .const rKd (toWord (chB + 2)),
      .op .add rAd4 rAd4 rKd]) (by simp +decide only [WF, Prim.dst, rKd, rAd4]) hM
  rw [nonceFixIR, semXIR_seq]
  generalize semXIR I (.blk [.const rKd 4, .op .mul rAd4 rPi rKd, .const rKd (toWord (chB + 2)),
      .op .add rAd4 rAd4 rKd]) s = s1 at a1 f1 hM1
  -- load `rKj := nw`
  obtain ⟨l2, g2⟩ := load_semC I s1 hM1 (d := rKj) (a := rAd4) (by decide)
  have hM2 := inv_sem I (P := .load rKj rAd4) (by simp +decide only [WF, rKj]) hM1
  rw [semXIR_seq]
  generalize semXIR I (.load rKj rAd4) s1 = s2 at l2 g2 hM2
  have vNw : rd s2.M rKj = rd s.M (chB + 4 * p + 2) := by
    rw [l2, a1, toNat_toWord (by simp only [chB_eq]; omega),
      f1 _ (by simp only [chB_eq, rKd]; omega) (by simp only [chB_eq, rAd4]; omega)]
  -- `rAd4 += 1`
  obtain ⟨n3, k3⟩ := addOne_sem I s2 hM2 (a := chB + 4 * p + 2) (by rw [g2 _ (by decide), a1])
  have hM3 := inv_sem I (P := .blk [.op .add rAd4 rAd4 cOne]) (by simp +decide only [WF, Prim.dst,
    rAd4]) hM2
  rw [semXIR_seq]
  generalize semXIR I (.blk [.op .add rAd4 rAd4 cOne]) s2 = s3 at n3 k3 hM3
  -- load `rMk5 := ni`
  obtain ⟨l4, g4⟩ := load_semC I s3 hM3 (d := rMk5) (a := rAd4) (by decide)
  have hM4 := inv_sem I (P := .load rMk5 rAd4) (by simp +decide only [WF, rMk5]) hM3
  rw [semXIR_seq]
  generalize semXIR I (.load rMk5 rAd4) s3 = s4 at l4 g4 hM4
  have vNi : rd s4.M rMk5 = rd s.M (chB + 4 * p + 3) := by
    rw [l4, n3, toNat_toWord (by simp only [chB_eq]; omega),
      k3 _ (by simp only [chB_eq, rAd4]; omega), g2 _ (by simp only [chB_eq, rKj]; omega),
      f1 _ (by simp only [chB_eq, rKd]; omega) (by simp only [chB_eq, rAd4]; omega)]
  have r4 : ∀ i, i ≠ rKd → i ≠ rAd4 → i ≠ rKj → i ≠ rMk5 → rd s4.M i = rd s.M i :=
    fun i a b c d => by rw [g4 i d, k3 i b, g2 i c, f1 i a b]
  have vNw4 : rd s4.M rKj = rd s.M (chB + 4 * p + 2) := by rw [g4 _ (by decide), k3 _ (by decide), vNw]
  -- the test
  have hs4 := hM4.1
  simp only [regs] at hs4
  have hT : rd (semXIR I (.blk (ceil8Ps rAd4 rTl ++ [.op .eq rZ rEo rAd4, .const rKd 0,
      .op .ltu rAd4 rKd rKj, .op .and rZ rZ rAd4])) s4).M rZ =
      bW (decide (isNonceN (rd s.M rTl).toNat (rd s.M (chB + 4 * p + 2)) j)) := by
    simp only [semXIR, ceil8Ps, runPrims, List.foldl, List.cons_append, List.nil_append, Prim.run]
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [rd_set_self, rd_set_ne]
    rw [r4 rEo (by decide) (by decide) (by decide) (by decide), hE,
      r4 rTl (by decide) (by decide) (by decide) (by decide), vNw4]
    have hc : XOp.add.eval (XOp.shr.eval (rd s.M rTl) 3)
        (XOp.ltu.eval 0 (XOp.and.eval (rd s.M rTl) 7)) = ceil8 (rd s.M rTl) := by
      simp only [ceil8, XOp.eval]; rfl
    rw [hc, ← toWord_toNat (rd s.M rTl), ceil8_toWord (BitVec.isLt _), eq_bW,
      show (0 : Word) = toWord 0 from rfl, ← toWord_toNat (rd s.M (chB + 4 * p + 2)),
      ltW_toWord (by decide) (BitVec.isLt _), bW_and, toWord_toNat, toWord_toNat]
    have hb : ((rd s.M rTl).toNat + 7) / 8 < 2 ^ 64 := by have := BitVec.isLt (rd s.M rTl); omega
    congr 1
    by_cases h1 : j + 1 = ((rd s.M rTl).toNat + 7) / 8 <;>
      by_cases h2 : 0 < (rd s.M (chB + 4 * p + 2)).toNat <;>
      simp [isNonceN, h1, h2, toWord_eq_iff hj hb]
  have hM5 := inv_sem I (P := .blk (ceil8Ps rAd4 rTl ++ [.op .eq rZ rEo rAd4, .const rKd 0,
      .op .ltu rAd4 rKd rKj, .op .and rZ rZ rAd4])) (by simp +decide only [ceil8Ps, WF, Prim.dst, rAd4,
      rKc, rT2, rZ, rKd, List.cons_append, List.nil_append]) hM4
  rw [semXIR_seq]
  have ex5 : ∀ i, i ≠ rAd4 → i ≠ rKc → i ≠ rT2 → i ≠ rZ → i ≠ rKd →
      rd (semXIR I (.blk (ceil8Ps rAd4 rTl ++ [.op .eq rZ rEo rAd4, .const rKd 0,
        .op .ltu rAd4 rKd rKj, .op .and rZ rZ rAd4])) s4).M i = rd s4.M i := by
    intro i a b c d e
    simp only [semXIR, ceil8Ps, runPrims, List.foldl, List.cons_append, List.nil_append, Prim.run]
    simp only [rd_set_ne (Ne.symm a), rd_set_ne (Ne.symm b), rd_set_ne (Ne.symm c),
      rd_set_ne (Ne.symm d), rd_set_ne (Ne.symm e)]
  generalize semXIR I (.blk (ceil8Ps rAd4 rTl ++ [.op .eq rZ rEo rAd4, .const rKd 0,
      .op .ltu rAd4 rKd rKj, .op .and rZ rZ rAd4])) s4 = s5 at hT ex5 hM5
  have vNw5 : rd s5.M rKj = rd s.M (chB + 4 * p + 2) := by
    rw [ex5 _ (by decide) (by decide) (by decide) (by decide) (by decide), vNw4]
  have vNi5 : rd s5.M rMk5 = rd s.M (chB + 4 * p + 3) := by
    rw [ex5 _ (by decide) (by decide) (by decide) (by decide) (by decide), vNi]
  have vE5 : rd s5.M rE = rd s.M rE := by
    rw [ex5 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      r4 _ (by decide) (by decide) (by decide) (by decide)]
  rw [semXIR_ite, hT]
  by_cases hc : isNonceN (rd s.M rTl).toNat (rd s.M (chB + 4 * p + 2)) j
  · rw [if_pos hc, if_neg (by rw [decide_eq_true hc]; decide), semXIR_seq]
    have hs5 := hM5.1
    simp only [regs] at hs5
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [rd_set_self, rd_set_ne]
    rw [vNw5, vNi5]
    rfl
  · rw [if_neg hc, if_pos (by rw [decide_eq_false hc]; decide)]
    simp only [semXIR, runPrims, List.foldl]
    exact vE5

theorem tabWN_eq {M : Mem} {p : ℕ} (hP : rd M rPi = toWord p) (hp : p < 2 ^ 64) (k : ℕ) :
    tabWN M k = rd M (chB + 4 * p + k) := by
  rw [tabWN, hP, toNat_toWord hp]

/-- **A query word** (the nonce-aware twin of `qryIR_sem`): the match flag is and-ed with
`[word = exWN …]`, and `eo` advances. -/
theorem qryIRN_sem (I : Array Word) (s : St) (hM : Inv s.M) {j h o p : ℕ} {b : Bool}
    (hj : j + 2 < 2 ^ 64) (hh : h ≤ 16) (ho : o + j < 2 ^ 64) (hp : p < 2 ^ 11)
    (hE : rd s.M rEo = toWord (j + 1)) (hH : rd s.M rTh = toWord h) (hO : rd s.M rTo = toWord o)
    (hP : rd s.M rPi = toWord p) (hT : rd s.M rMt = bW b) :
    rd (semXIR I qryIRN s).M rMt = bW (b && decide (rd s.M rWd = exWN I s.M h o j)) ∧
    rd (semXIR I qryIRN s).M rEo = toWord (j + 2) := by
  have hs := hM.1
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  simp only [regs] at hs
  have w1 : WF (.blk [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh]) := by
    simp +decide only [WF, Prim.dst, rKj, rZ]
  have hM1 := inv_sem I w1 hM
  have hk1 : rd (semXIR I (.blk [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh]) s).M rKj =
      toWord j := by
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [semXIR,
      runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne]
    rw [hE, h1, toWord_sub_one j (by omega)]
  have hz1 : rd (semXIR I (.blk [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh]) s).M rZ =
      bW (decide (j < h)) := by
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [semXIR,
      runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne]
    rw [hE, h1, toWord_sub_one j (by omega), hH, ltW_toWord (by omega) (by omega)]
  have fr1 : ∀ r, r < regs → r ≠ rKj → r ≠ rZ →
      rd (semXIR I (.blk [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh]) s).M r = rd s.M r :=
    fun r hr h1 h2 => rd_runPrims_of_not_writes (by simp [Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩) _
  have hp1 : ∀ x, regs ≤ x →
      rd (semXIR I (.blk [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh]) s).M x = rd s.M x :=
    fun x hx => hframe I _ s (by simp +decide only [Lo, Prim.dst, regs, rKj, rZ]) x hx
  rw [qryIRN, semXIR_seq]
  generalize semXIR I (.blk [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh]) s = s1
    at hM1 hk1 hz1 fr1 hp1
  have hs1 := hM1.1
  simp only [regs] at hs1
  -- the expected word
  have hex : rd (semXIR I (.ite rZ (.seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj])
      (.load rE rAd4)) (.seq (.seq (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh])
      (.input rE rAd4)) nonceFixIR)) s1).M rE = exWN I s.M h o j := by
    rw [semXIR_ite, hz1, exWN]
    by_cases hjh : j < h
    · rw [if_neg (by rw [decide_eq_true hjh]; decide), if_pos hjh, semXIR_seq]
      have ha : rd (semXIR I (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) s1).M rAd4 =
          toWord (hB + j) := by
        simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [semXIR,
          runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne]
        rw [hk1, add_toWord]
      have hp : rd (semXIR I (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) s1).M
          (hB + j) = rd s.M (hB + j) := by
        rw [hframe I _ s1 (by simp +decide only [Lo, Prim.dst, regs, rKd, rAd4]) _
            (by simp only [regs, hB_eq]; omega),
          hp1 _ (by simp only [regs, hB_eq]; omega)]
      have z2 := size_sem I (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) s1
      generalize semXIR I (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) s1 = s2
        at ha hp z2
      simp only [semXIR]
      rw [rd_set_self (by simp only [rE]; omega), ha, toNat_toWord (by simp only [hB_eq]; omega), hp]
    · rw [if_pos (by rw [decide_eq_false hjh]; decide), if_neg hjh, semXIR_seq, semXIR_seq]
      have ha : rd (semXIR I (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]) s1).M rAd4 =
          toWord (o + j - h) := by
        simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [semXIR,
          runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne]
        rw [hk1, fr1 rTo (by decide) (by decide) (by decide), hO, add_toWord,
          fr1 rTh (by decide) (by decide) (by decide), hH, sub_toWord (by omega) (by omega)]
      have fa : ∀ i, i ≠ rAd4 → rd (semXIR I (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh])
          s1).M i = rd s1.M i := fun i hi =>
        rd_runPrims_of_not_writes (by simp [Prim.dst]; exact Ne.symm hi) _
      have hMa := inv_sem I (P := .blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh])
        (by simp +decide only [WF, Prim.dst, rAd4]) hM1
      have z2 := size_sem I (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]) s1
      generalize semXIR I (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]) s1 = s2
        at ha fa hMa z2
      have hs2 := hMa.1
      simp only [regs] at hs2
      -- the tape word
      have hMb := inv_sem I (P := .input rE rAd4) (by simp +decide only [WF, rE]) hMa
      have eb : rd (semXIR I (.input rE rAd4) s2).M rE = I.getD (o + j - h) 0 := by
        simp only [semXIR]
        rw [rd_set_self (by simp only [rE]; omega), ha, toNat_toWord (by omega)]
      have fb : ∀ i, i ≠ rE → rd (semXIR I (.input rE rAd4) s2).M i = rd s2.M i := fun i hi => by
        simp only [semXIR]; exact rd_set_ne (Ne.symm hi)
      generalize semXIR I (.input rE rAd4) s2 = s3 at hMb eb fb
      -- the nonce fix-up
      have r3 : ∀ i, i < regs → i ≠ rE → i ≠ rAd4 → i ≠ rKj → i ≠ rZ → rd s3.M i = rd s.M i :=
        fun i hi a b c d => by rw [fb i a, fa i b, fr1 i hi c d]
      have x3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx => by
        rw [fb x (by simp only [rE, regs] at hx ⊢; omega), fa x (by simp only [rAd4, regs] at hx ⊢; omega),
          hp1 x hx]
      rw [nonceFix_sem I s3 hMb (j := j) hp (by omega)
          (by rw [r3 _ (by decide) (by decide) (by decide) (by decide) (by decide), hP])
          (by rw [r3 _ (by decide) (by decide) (by decide) (by decide) (by decide), hE]),
        r3 _ (by decide) (by decide) (by decide) (by decide) (by decide),
        x3 _ (by simp only [chB_eq, regs]; omega), x3 _ (by simp only [chB_eq, regs]; omega), eb,
        tabWN_eq hP (by omega), tabWN_eq hP (by omega)]
  have fr2 : ∀ r, r = rWd ∨ r = rMt ∨ r = rEo →
      rd (semXIR I (.ite rZ (.seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj])
      (.load rE rAd4)) (.seq (.seq (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh])
      (.input rE rAd4)) nonceFixIR)) s1).M r = rd s1.M r := by
    intro r hr
    rcases hr with rfl | rfl | rfl <;>
    exact frame I _ s1 (by simp +decide only [WF, nonceFixIR, ceil8Ps, Prim.dst, rKd, rAd4, rE, rKj, rMk5,
        rKc, rT2, rZ, List.cons_append, List.nil_append, and_true]) hM1 _ (by decide) (by
        simp +decide only [Writes, nonceFixIR, ceil8Ps, Prim.dst, rKd, rAd4, rE, rKj, rMk5, rKc, rT2, rZ,
          rWd, rMt, rEo, cTmp, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff])
  have hM2 := inv_sem I (P := .ite rZ (.seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj])
    (.load rE rAd4)) (.seq (.seq (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]) (.input rE rAd4))
    nonceFixIR))
    (by simp +decide only [WF, nonceFixIR, ceil8Ps, Prim.dst, rKd, rAd4, rE, rKj, rMk5, rKc, rT2, rZ,
      List.cons_append, List.nil_append, and_true]) hM1
  rw [semXIR_seq]
  generalize semXIR I (.ite rZ (.seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj])
    (.load rE rAd4)) (.seq (.seq (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh])
    (.input rE rAd4)) nonceFixIR)) s1 = s2 at hex fr2 hM2
  have hs2 := hM2.1
  have h12 : rd s2.M cOne = 1 := hM2.2 0 (by decide)
  simp only [regs] at hs2
  have hw2 : rd s2.M rWd = rd s.M rWd := by
    rw [fr2 rWd (.inl rfl), fr1 rWd (by decide) (by decide) (by decide)]
  have hmt2 : rd s2.M rMt = bW b := by
    rw [fr2 rMt (.inr (.inl rfl)), fr1 rMt (by decide) (by decide) (by decide), hT]
  have heo2 : rd s2.M rEo = toWord (j + 1) := by
    rw [fr2 rEo (.inr (.inr rfl)), fr1 rEo (by decide) (by decide) (by decide), hE]
  simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [semXIR,
    runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne]
  rw [hw2, hex, hmt2, heo2, h12, eq_bW, bW_and, add_one_toWord]
  exact ⟨rfl, rfl⟩

end Lvm.X
