-- Chain scan with a trailer word per target (`Lvm.X.N`), for the short-nonce Shape-B proof (`CompactN`).
-- `LvmXChainL`'s scan takes a target's words from the header buffer and then from one run of tape words. In the
-- short format a ground group's nonce is not on the tape as a word, so a target may name one **trailer** word: its
-- index in the table's third word, its value in the cell `nvB + p` (written before the scan from the packed nonce,
-- `nvIR`). `qryIR` here is `Lvm.X.qryIR` followed by `fixIR`, which redoes the comparison at the trailer's index.
-- The rest is `LvmXChainL`'s proof over the new expected word `exW` (the unchanged pieces are used as they are).
import LvmXChainL

set_option autoImplicit false

namespace Lvm.X.N

open RecursionFast Lvm.X

attribute [local irreducible] entryK storeM runPrims

/-! ## Registers and memory -/

/-- The match flag before the query word. -/ def rSv : ℕ := 212
/-- The trailer's index, then its value. -/ def rTr : ℕ := 213

/-- The trailers' values, one cell per position (`hB + 1024`, inside the chain's region, between `H` and the
answers). -/
def nvB : ℕ := 16786432

theorem nvB_eq : nvB = 16786432 := rfl

/-! ## The query word with a trailer -/

/-- `rKj := j` (`rEo` is `j + 2` after `qryIR`), `rAd4 := chB + 4p + 2`. -/
def fixPs : List Prim :=
  [.const rKd 2, .op .sub rKj rEo rKd, .const rKd 4, .op .mul rAd4 rPi rKd,
   .const rKd (toWord (chB + 2)), .op .add rAd4 rAd4 rKd]

/-- `rAd4 := nvB + p`. -/
def valPs : List Prim := [.const rKd (toWord nvB), .op .add rAd4 rKd rPi]

/-- The trailer's comparison: the flag is the saved one and `[word = value]`. -/
def cmpPs : List Prim := [.op .eq rZ rWd rTr, .op .and rMt rSv rZ]

/-- **After `qryIR` on query word `j`**: at the trailer's index the flag is redone against the trailer's value. -/
def fixIR : XIR :=
  .seq (.blk fixPs) (.seq (.load rTr rAd4) (.seq (.blk [.op .eq rZ rKj rTr])
    (.ite rZ (.seq (.blk valPs) (.seq (.load rTr rAd4) (.blk cmpPs))) (.blk []))))

/-- **A query word**: the flag saved, `Lvm.X.qryIR`, then the trailer's fix. -/
def qryIR : XIR := .seq (.blk [.op .or rSv rMt rMt]) (.seq Lvm.X.qryIR fixIR)

/-- **The expected word** `j` of the current target `p = M[rPi]`: the trailer's value `M[nvB + p]` at the trailer's
index `M[chB + 4p + 2]`, else `Lvm.X.exW` (header, then tape). -/
def exW (I : Array Word) (M : Mem) (h o j : ℕ) : Word :=
  if toWord j = rd M (chB + 4 * (rd M rPi).toNat + 2) then rd M (nvB + (rd M rPi).toNat)
  else Lvm.X.exW I M h o j

theorem exW_congr {I : Array Word} {M M' : Mem} (h : ∀ y, regs ≤ y → rd M' y = rd M y)
    (hp : rd M' rPi = rd M rPi) (hh o j : ℕ) : exW I M' hh o j = exW I M hh o j := by
  unfold exW
  rw [hp, h _ (by simp only [chB_eq, regs]; omega), h _ (by simp only [nvB_eq, regs]; omega),
    Lvm.X.exW_congr h]

theorem lo_fixIR : Lo fixIR := by
  simp +decide only [fixIR, fixPs, valPs, cmpPs, Lo, Prim.dst, regs, rKj, rZ, rKd, rAd4, rMt, rTr, and_true]

theorem wf_fixIR : WF fixIR := by
  simp +decide only [fixIR, fixPs, valPs, cmpPs, WF, Prim.dst, rKj, rZ, rKd, rAd4, rMt, rTr, and_true]

theorem lo_qryIR : Lo qryIR := ⟨by simp +decide only [Lo, Prim.dst, regs, rSv], Lvm.X.lo_qryIR, lo_fixIR⟩

theorem wf_qryIR : WF qryIR := ⟨by simp +decide only [WF, Prim.dst, rSv], Lvm.X.wf_qryIR, wf_fixIR⟩

/-- What `qryIR` writes: its scratch, the flag, the entry offset. -/
theorem writes_qryIR {i : ℕ} (h : Writes qryIR i) :
    i = rSv ∨ i = rKj ∨ i = rZ ∨ i = rKd ∨ i = rAd4 ∨ i = rE ∨ i = rMt ∨ i = rEo ∨ i = rTr := by
  simp only [qryIR, Lvm.X.qryIR, fixIR, fixPs, valPs, cmpPs, Writes, Prim.dst, List.mem_cons,
    List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left, false_and, exists_false] at h
  omega

/-- **The fix**: with `rEo = j + 2`, the saved flag `bW b` and the flag `bW c` of the plain comparison. -/
theorem fixIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {j p : ℕ} {b c : Bool}
    (hj : j + 2 < 2 ^ 64) (hp : p < 2 ^ 11)
    (hE : rd s.M rEo = toWord (j + 2)) (hP : rd s.M rPi = toWord p) (hS : rd s.M rSv = bW b)
    (hT : rd s.M rMt = bW c) :
    rd (semXIR I fixIR s).M rMt =
      (if toWord j = rd s.M (chB + 4 * p + 2) then bW (b && decide (rd s.M rWd = rd s.M (nvB + p)))
       else bW c) := by
  have hs := hM.1
  simp only [regs] at hs
  have hf1 : ∀ r, r ≠ rKd → r ≠ rKj → r ≠ rAd4 → rd (semXIR I (.blk fixPs) s).M r = rd s.M r :=
    fun r a b c => rd_runPrims_of_not_writes (by
      simp only [fixPs, List.mem_cons, List.mem_nil_iff, or_false]
      rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Prim.dst] <;>
        first | exact Ne.symm a | exact Ne.symm b | exact Ne.symm c) _
  have hk1 : rd (semXIR I (.blk fixPs) s).M rKj = toWord j := by
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [semXIR,
      fixPs, runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne]
    rw [hE, show (2 : Word) = toWord 2 from rfl, sub_toWord hj (by omega)]
    rfl
  have ha1 : rd (semXIR I (.blk fixPs) s).M rAd4 = toWord (chB + 4 * p + 2) := by
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [semXIR,
      fixPs, runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne]
    rw [hP, show (4 : Word) = toWord 4 from rfl, mulW_toWord, add_toWord]
    congr 1
    omega
  have hM1 := inv_sem I (P := .blk fixPs) (by simp +decide only [fixPs, WF, Prim.dst, rKd, rKj, rAd4]) hM
  have hh1 := hframe I (.blk fixPs) s (by simp +decide only [fixPs, Lo, Prim.dst, regs, rKd, rKj, rAd4])
  rw [fixIR, semXIR_seq]
  generalize semXIR I (.blk fixPs) s = s1 at hf1 hk1 ha1 hM1 hh1
  -- the trailer's index
  obtain ⟨l1, l2⟩ := load_semC I s1 hM1 (d := rTr) (a := rAd4) (by decide)
  have hM2 := inv_sem I (P := .load rTr rAd4) (by simp +decide only [WF, rTr]) hM1
  have hh2 := hframe I (.load rTr rAd4) s1 (by simp +decide only [Lo, regs, rTr])
  rw [ha1, toNat_toWord (by simp only [chB_eq]; omega), hh1 _ (by simp only [chB_eq, regs]; omega)] at l1
  rw [semXIR_seq]
  generalize semXIR I (.load rTr rAd4) s1 = s2 at l1 l2 hM2 hh2
  have hs2 := hM2.1
  simp only [regs] at hs2
  have hz3 : rd (semXIR I (.blk [.op .eq rZ rKj rTr]) s2).M rZ =
      bW (decide (toWord j = rd s.M (chB + 4 * p + 2))) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rZ]; omega), l2 _ (by decide), hk1, l1, eq_bW]
  have hf3 : ∀ r, r ≠ rZ → rd (semXIR I (.blk [.op .eq rZ rKj rTr]) s2).M r = rd s2.M r :=
    fun r a => rd_runPrims_of_not_writes (by simp [Prim.dst]; exact Ne.symm a) _
  have hM3 := inv_sem I (P := .blk [.op .eq rZ rKj rTr]) (by simp +decide only [WF, Prim.dst, rZ]) hM2
  have hh3 := hframe I (.blk [.op .eq rZ rKj rTr]) s2 (by simp +decide only [Lo, Prim.dst, regs, rZ])
  rw [semXIR_seq]
  generalize semXIR I (.blk [.op .eq rZ rKj rTr]) s2 = s3 at hz3 hf3 hM3 hh3
  have r3 : ∀ r, r ≠ rZ → r ≠ rTr → r ≠ rKd → r ≠ rKj → r ≠ rAd4 → rd s3.M r = rd s.M r :=
    fun r a b c d e => by rw [hf3 r a, l2 r b, hf1 r c d e]
  have h3 : ∀ y, regs ≤ y → rd s3.M y = rd s.M y := fun y hy => by rw [hh3 y hy, hh2 y hy, hh1 y hy]
  have hs3 := hM3.1
  simp only [regs] at hs3
  rw [semXIR_ite, hz3]
  by_cases hjt : toWord j = rd s.M (chB + 4 * p + 2)
  · rw [if_pos hjt, decide_eq_true hjt, if_neg (by decide), semXIR_seq, semXIR_seq]
    have ha4 : rd (semXIR I (.blk valPs) s3).M rAd4 = toWord (nvB + p) := by
      simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [semXIR,
        valPs, runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne]
      rw [r3 rPi (by decide) (by decide) (by decide) (by decide) (by decide), hP, add_toWord]
    have hf4 : ∀ r, r ≠ rKd → r ≠ rAd4 → rd (semXIR I (.blk valPs) s3).M r = rd s3.M r :=
      fun r a b => rd_runPrims_of_not_writes (by
        simp only [valPs, List.mem_cons, List.mem_nil_iff, or_false]
        rintro q (rfl | rfl) <;> simp only [Prim.dst] <;> first | exact Ne.symm a | exact Ne.symm b) _
    have hM4 := inv_sem I (P := .blk valPs) (by simp +decide only [valPs, WF, Prim.dst, rKd, rAd4]) hM3
    have hh4 := hframe I (.blk valPs) s3 (by simp +decide only [valPs, Lo, Prim.dst, regs, rKd, rAd4])
    generalize semXIR I (.blk valPs) s3 = s4 at ha4 hf4 hM4 hh4
    obtain ⟨m1, m2⟩ := load_semC I s4 hM4 (d := rTr) (a := rAd4) (by decide)
    have hM5 := inv_sem I (P := .load rTr rAd4) (by simp +decide only [WF, rTr]) hM4
    rw [ha4, toNat_toWord (by simp only [nvB_eq]; omega), hh4 _ (by simp only [nvB_eq, regs]; omega),
      h3 _ (by simp only [nvB_eq, regs]; omega)] at m1
    generalize semXIR I (.load rTr rAd4) s4 = s5 at m1 m2 hM5
    have hs5 := hM5.1
    simp only [regs] at hs5
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [semXIR,
      cmpPs, runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne]
    rw [m1, m2 rWd (by decide), hf4 rWd (by decide) (by decide),
      r3 rWd (by decide) (by decide) (by decide) (by decide) (by decide),
      m2 rSv (by decide), hf4 rSv (by decide) (by decide),
      r3 rSv (by decide) (by decide) (by decide) (by decide) (by decide), hS, eq_bW, bW_and]
  · rw [if_neg hjt, decide_eq_false hjt, if_pos (by rfl)]
    simp only [semXIR, runPrims, List.foldl]
    rw [r3 rMt (by decide) (by decide) (by decide) (by decide) (by decide), hT]

/-- **A query word**: the flag after it is the flag before and `[word = exW]`; `rEo` moves on. -/
theorem qryIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {j h o p : ℕ} {b : Bool}
    (hj : j + 2 < 2 ^ 64) (hh : h ≤ 16) (ho : o + j < 2 ^ 64) (hp : p < 2 ^ 11)
    (hE : rd s.M rEo = toWord (j + 1)) (hH : rd s.M rTh = toWord h) (hO : rd s.M rTo = toWord o)
    (hT : rd s.M rMt = bW b) (hP : rd s.M rPi = toWord p) :
    rd (semXIR I qryIR s).M rMt = bW (b && decide (rd s.M rWd = exW I s.M h o j)) ∧
    rd (semXIR I qryIR s).M rEo = toWord (j + 2) := by
  have hs := hM.1
  simp only [regs] at hs
  -- the flag saved
  have w0 : WF (.blk [.op .or rSv rMt rMt]) := by simp +decide only [WF, Prim.dst, rSv]
  have hM0 := inv_sem I w0 hM
  have hv0 : rd (semXIR I (.blk [.op .or rSv rMt rMt]) s).M rSv = bW b := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rSv]; omega), hT]
    simp [XOp.eval]
  have f0 : ∀ r, r ≠ rSv → rd (semXIR I (.blk [.op .or rSv rMt rMt]) s).M r = rd s.M r :=
    fun r a => rd_runPrims_of_not_writes (by simp [Prim.dst]; exact Ne.symm a) _
  have hh0 := hframe I (.blk [.op .or rSv rMt rMt]) s (by simp +decide only [Lo, Prim.dst, regs, rSv])
  rw [qryIR, semXIR_seq, semXIR_seq]
  generalize semXIR I (.blk [.op .or rSv rMt rMt]) s = s0 at hM0 hv0 f0 hh0
  -- the plain query word
  obtain ⟨k1, k2⟩ := Lvm.X.qryIR_sem I s0 hM0 (j := j) (h := h) (o := o) (b := b) hj hh ho
    (by rw [f0 _ (by decide), hE]) (by rw [f0 _ (by decide), hH]) (by rw [f0 _ (by decide), hO])
    (by rw [f0 _ (by decide), hT])
  have hM1 := inv_sem I Lvm.X.wf_qryIR hM0
  have hh1 := hframe I Lvm.X.qryIR s0 Lvm.X.lo_qryIR
  have f1 : ∀ i < regs, ¬ Writes Lvm.X.qryIR i → rd (semXIR I Lvm.X.qryIR s0).M i = rd s0.M i :=
    fun i hi hw => frame I Lvm.X.qryIR s0 Lvm.X.wf_qryIR hM0 i hi hw
  have nw : ∀ r, r ≠ rKj → r ≠ rZ → r ≠ rKd → r ≠ rAd4 → r ≠ rE → r ≠ rMt → r ≠ rEo →
      ¬ Writes Lvm.X.qryIR r := fun r a b c d e f g hw => by
    simp only [Lvm.X.qryIR, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp,
      exists_eq_left] at hw
    omega
  rw [f0 _ (by decide), Lvm.X.exW_congr hh0] at k1
  generalize semXIR I Lvm.X.qryIR s0 = s1 at k1 k2 hM1 hh1 f1
  have e1 : ∀ r, r < regs → r ≠ rSv → r ≠ rKj → r ≠ rZ → r ≠ rKd → r ≠ rAd4 → r ≠ rE → r ≠ rMt → r ≠ rEo →
      rd s1.M r = rd s.M r := fun r hr a b c d e f g k => by
    rw [f1 r hr (nw r b c d e f g k), f0 r a]
  have y1 : ∀ y, regs ≤ y → rd s1.M y = rd s.M y := fun y hy => by rw [hh1 y hy, hh0 y hy]
  have hfx := fixIR_sem I s1 hM1 (j := j) (p := p) (b := b)
    (c := b && decide (rd s.M rWd = Lvm.X.exW I s.M h o j)) hj hp k2
    (by rw [e1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hP])
    (by rw [f1 _ (by decide) (nw _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)), hv0]) k1
  rw [y1 (chB + 4 * p + 2) (by simp only [chB_eq, regs]; omega), y1 (nvB + p) (by simp only [nvB_eq, regs]; omega),
    e1 rWd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)] at hfx
  refine ⟨?_, ?_⟩
  · rw [hfx, exW, hP, toNat_toWord (by omega)]
    split_ifs <;> rfl
  · rw [frame I fixIR s1 wf_fixIR hM1 rEo (by decide) (by
      simp only [fixIR, fixPs, valPs, cmpPs, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, or_false,
        exists_eq_or_imp, exists_eq_left, false_and, exists_false]
      decide), k2]

/-! ## The invariant -/

/-- **What the loop keeps**: `p` and the answers found; the current target (when `p < N`):
its length in `rTl`, its words `exW` (header `h ≤ 16`, tape offset `o < 2^62`); the heap outside
`H` and the answers is the loop's initial heap `M₀`. -/
structure Stat (I : Array Word) (T : ℕ → Digest → ByteArray) (N : ℕ) (M₀ : Mem) (x : SS)
    (s : St) : Prop where
  inv : Inv s.M
  size : chEnd ≤ s.M.size
  pi : rd s.M rPi = toWord x.1
  pN : x.1 ≤ N
  len : x.2.2.length = x.1
  th : (rd s.M rTh).toNat ≤ 16
  tof : (rd s.M rTo).toNat < 2 ^ 62
  tg : x.1 < N → rd s.M rTl = toWord (T x.1 x.2.1).size ∧ (T x.1 x.2.1).size < 2 ^ 64 ∧
    ∀ j < ((T x.1 x.2.1).size + 7) / 8, (packBytes (T x.1 x.2.1).data.toList).getD j 0 =
      exW I s.M (rd s.M rTh).toNat (rd s.M rTo).toNat j
  ans : ∀ q < x.1, ∀ m < 4,
    rd s.M (ansB + 4 * q + m) = (packBytes (x.2.2.getD q default).toList).getD m 0
  heap : ∀ y, regs ≤ y → (y < hB ∨ hB + 16 ≤ y) → (y < ansB ∨ chEnd ≤ y) → rd s.M y = rd M₀ y

/-- **The table realises the targets** `T p st` for `0 < p < N`: the length at `chB + 4p`, the
tape offset at `chB + 4p + 1`, and the words: the trailer's value `nvB + p` at the index `chB + 4p + 2` names,
else the state's 4, then the tape from the offset. Entry
`N` has an offset below `2^62` too (it is loaded after the last record). -/
def TabOK (I : Array Word) (T : ℕ → Digest → ByteArray) (N : ℕ) (M₀ : Mem) : Prop :=
  ∀ p, 0 < p → p ≤ N → (rd M₀ (chB + 4 * p + 1)).toNat < 2 ^ 62 ∧ (p < N → ∀ st : Digest,
    rd M₀ (chB + 4 * p) = toWord (T p st).size ∧ (T p st).size < 2 ^ 64 ∧
    ∀ j < ((T p st).size + 7) / 8, (packBytes (T p st).data.toList).getD j 0 =
      if toWord j = rd M₀ (chB + 4 * p + 2) then rd M₀ (nvB + p)
      else if j < 4 then (packBytes st.toList).getD j 0
      else I.getD ((rd M₀ (chB + 4 * p + 1)).toNat + (j - 4)) 0)

/-- `Stat` survives code that keeps `rPi, rTl, rTh, rTo` and the heap. -/
theorem Stat.frame {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem} {x : SS}
    {s s' : St} (h : Stat I T N M₀ x s) (hM : Inv s'.M) (hsz : s'.M.size = s.M.size)
    (hr : ∀ r, (r = rPi ∨ r = rTl ∨ r = rTh ∨ r = rTo) → rd s'.M r = rd s.M r)
    (hh : ∀ y, regs ≤ y → rd s'.M y = rd s.M y) : Stat I T N M₀ x s' where
  inv := hM
  size := hsz ▸ h.size
  pi := (hr _ (.inl rfl)).trans h.pi
  pN := h.pN
  len := h.len
  th := (hr rTh (.inr (.inr (.inl rfl)))).symm ▸ h.th
  tof := (hr rTo (.inr (.inr (.inr rfl)))).symm ▸ h.tof
  tg := fun hp => by
    obtain ⟨a, b, c⟩ := h.tg hp
    refine ⟨(hr _ (.inr (.inl rfl))).trans a, b, fun j hj => ?_⟩
    rw [c j hj, hr rTh (.inr (.inr (.inl rfl))), hr rTo (.inr (.inr (.inr rfl))), exW_congr hh (hr rPi (.inl rfl))]
  ans := fun q hq m hm => (hh _ (by simp only [ansB_eq, regs]; (clear * - hm; omega))).trans (h.ans q hq m hm)
  heap := fun y hy h1 h2 => (hh y hy).trans (h.heap y hy h1 h2)

/-! ## The pieces of one word -/

/-- The query or answer word. -/
def restIR (N : ℕ) : XIR := .seq (.blk [.op .ltu rZ rQw rEo]) (.ite rZ (ansIR N) qryIR)

/-- **One word of the log** (`Lvm.X.wordIR` with this module's `qryIR`). -/
def wordIR (N : ℕ) : XIR :=
  .seq (.input rWd rWp) (.seq (.blk [.const rKd 0, .op .eq rZ rEo rKd])
    (.seq (.ite rZ lenIR (.seq (.blk [.op .ltu rZ rQw rEo]) (.ite rZ (ansIR N) qryIR)))
      (.blk [.op .add rWp rWp cOne])))

/-- `qryIR` writes none of the cells the other pieces rely on. -/
theorem not_writes_qryIR (i : ℕ)
    (h : (i == rSv || i == rKj || i == rZ || i == rKd || i == rAd4 || i == rE || i == rMt || i == rEo ||
      i == rTr) = false) : ¬ Writes qryIR i := fun hw => by
  rcases writes_qryIR hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h

theorem wordIR_eq (N : ℕ) : wordIR N =
    .seq (.input rWd rWp) (.seq (.blk w2Ps) (.seq (.ite rZ lenIR (restIR N)) (.blk incPs))) := rfl

/-- The common head of a word: the word read, the test `eo = 0`. -/
theorem word_head (I : Array Word) (s : St) (hM : Inv s.M) (N : ℕ) :
    semXIR I (wordIR N) s = semXIR I (.blk incPs) (semXIR I (.ite rZ lenIR (restIR N))
      (semXIR I (.blk w2Ps) (semXIR I (.input rWd rWp) s))) := by
  rw [wordIR_eq]; rfl

/-! ## The four cases of one word -/

/-- **The length word.** -/
theorem word_len {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem} {x : SS}
    {s : St} (h : Stat I T N M₀ x s) {pos : ℕ} (hW : rd s.M rWp = toWord pos)
    (hpos : pos < 2 ^ 64) (hE : rd s.M rEo = 0) :
    Keep s (semXIR I (wordIR N) s) ∧ Stat I T N M₀ x (semXIR I (wordIR N) s) ∧
    rd (semXIR I (wordIR N) s).M rWp = toWord (pos + 1) ∧
    rd (semXIR I (wordIR N) s).M rEo = 1 ∧
    rd (semXIR I (wordIR N) s).M rQw = ceil8 (I.getD pos 0) ∧
    rd (semXIR I (wordIR N) s).M rMt = XOp.eq.eval (I.getD pos 0) (rd s.M rTl) := by
  have hM := h.inv
  obtain ⟨p1, p2, p3, p4⟩ := pre_sem I s hM hW (by (clear * - hpos; omega))
  have hh2 := hframe I (.seq (.input rWd rWp) (.blk w2Ps)) s (by
    simp +decide only [Lo, w2Ps, Prim.dst, regs, rWd, rKd, rZ, and_true])
  have z2 := size_sem I (.seq (.input rWd rWp) (.blk w2Ps)) s
  simp only [semXIR_seq] at hh2 z2
  rw [word_head I s hM N]
  generalize semXIR I (.blk w2Ps) (semXIR I (.input rWd rWp) s) = s2 at p1 p2 p3 p4 hh2 z2
  rw [semXIR_ite, p2, hE, if_neg (by decide)]
  obtain ⟨l1, l2, l3⟩ := lenIR_sem I s2 p4
  have hh3 := hframe I lenIR s2 lo_lenIR
  have z3 := size_sem I lenIR s2
  have hM3 := inv_sem I wf_lenIR p4
  have f3 : ∀ i < regs, ¬ Writes lenIR i → rd (semXIR I lenIR s2).M i = rd s2.M i :=
    fun i hi hw => frame I lenIR s2 wf_lenIR p4 i hi hw
  generalize semXIR I lenIR s2 = s3 at l1 l2 l3 hh3 z3 hM3 f3
  have w3 : rd s3.M rWp = toWord pos := by
    rw [f3 _ (by decide) (by simp +decide only [lenIR, ceil8Ps, Writes, Prim.dst, rWp, rQw, rMt,
      rEo, rKc, rT2, List.cons_append, List.nil_append]),
      p3 _ (by decide) (by decide) (by decide), hW]
  obtain ⟨i1, i2, hM4⟩ := inc_sem I s3 hM3 w3
  have hl : ∀ r, (r = rPi ∨ r = rTl ∨ r = rTh ∨ r = rTo) → rd (semXIR I (.blk incPs) s3).M r =
      rd s.M r := fun r hr => by
    have hr' : r < regs ∧ ¬ Writes lenIR r ∧ r ≠ rWd ∧ r ≠ rKd ∧ r ≠ rZ ∧ r ≠ rWp := by
      rcases hr with rfl | rfl | rfl | rfl <;>
        simp +decide only [lenIR, ceil8Ps, Writes, Prim.dst, regs, rWp, rQw, rMt, rEo, rKc, rT2,
          rPi, rTl, rTh, rTo, rWd, rKd, rZ, and_true, List.cons_append, List.nil_append]
    rw [i2 r hr'.2.2.2.2.2, f3 r hr'.1 hr'.2.1, p3 r hr'.2.2.1 hr'.2.2.2.1 hr'.2.2.2.2.1]
  have hH : ∀ y, regs ≤ y → rd (semXIR I (.blk incPs) s3).M y = rd s.M y := fun y hy => by
    rw [i2 y (by simp only [rWp, regs] at hy ⊢; (clear * - hy; omega)), hh3 y hy, hh2 y hy]
  refine ⟨⟨hl, hH⟩, h.frame hM4 (by rw [size_sem, z3, z2]) hl hH, i1, ?_, ?_, ?_⟩
  · rw [i2 _ (by decide), l3]
  · rw [i2 _ (by decide), l1, p1]
  · rw [i2 _ (by decide), l2, p1, p3 _ (by decide) (by decide) (by decide)]

/-- **A query word** `j < qw`. -/
theorem word_qry {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem} {x : SS}
    {s : St} (h : Stat I T N M₀ x s) (hN : N < 2 ^ 11) {pos j qw : ℕ} {b : Bool} (hW : rd s.M rWp = toWord pos)
    (hpos : pos < 2 ^ 64) (hj : j < qw) (hqw : qw < 2 ^ 62)
    (hE : rd s.M rEo = toWord (j + 1)) (hQ : rd s.M rQw = toWord qw) (hT : rd s.M rMt = bW b) :
    Keep s (semXIR I (wordIR N) s) ∧ Stat I T N M₀ x (semXIR I (wordIR N) s) ∧
    rd (semXIR I (wordIR N) s).M rWp = toWord (pos + 1) ∧
    rd (semXIR I (wordIR N) s).M rEo = toWord (j + 2) ∧
    rd (semXIR I (wordIR N) s).M rQw = toWord qw ∧
    rd (semXIR I (wordIR N) s).M rMt =
      bW (b && decide (I.getD pos 0 = exW I s.M (rd s.M rTh).toNat (rd s.M rTo).toNat j)) := by
  have hM := h.inv
  obtain ⟨p1, p2, p3, p4⟩ := pre_sem I s hM hW (by (clear * - hpos; omega))
  have hh2 := hframe I (.seq (.input rWd rWp) (.blk w2Ps)) s (by
    simp +decide only [Lo, w2Ps, Prim.dst, regs, rWd, rKd, rZ, and_true])
  have z2 := size_sem I (.seq (.input rWd rWp) (.blk w2Ps)) s
  simp only [semXIR_seq] at hh2 z2
  rw [word_head I s hM N]
  generalize semXIR I (.blk w2Ps) (semXIR I (.input rWd rWp) s) = s2 at p1 p2 p3 p4 hh2 z2
  have hne : rd s.M rEo ≠ 0 := by
    rw [hE]; intro e
    have := congrArg BitVec.toNat e
    rw [toNat_toWord (by (clear * - hj hqw; omega))] at this
    simp at this
  rw [semXIR_ite, p2, decide_eq_false hne, if_pos (by decide), restIR, semXIR_seq]
  -- the phase test: a query word
  have hs2 := p4.1
  simp only [regs] at hs2
  have q1 : rd (semXIR I (.blk [.op .ltu rZ rQw rEo]) s2).M rZ = 0 := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rZ]; (clear * - z2 hs2; omega)), p3 _ (by decide) (by decide) (by decide),
      p3 _ (by decide) (by decide) (by decide), hQ, hE, ltW_toWord (by (clear * - hqw; omega)) (by (clear * - hj hqw; omega)),
      decide_eq_false (by (clear * - hj; omega))]
    rfl
  have g1 : ∀ i, i ≠ rZ → rd (semXIR I (.blk [.op .ltu rZ rQw rEo]) s2).M i = rd s2.M i :=
    fun i hi => rd_runPrims_of_not_writes (by simp [Prim.dst]; exact Ne.symm hi) _
  have hM5 :=
    inv_sem I (P := .blk [.op .ltu rZ rQw rEo]) (by simp +decide only [WF, Prim.dst, rZ]) p4
  have hh5 := hframe I (.blk [.op .ltu rZ rQw rEo]) s2 (by simp +decide only [Lo, Prim.dst, regs,
    rZ])
  have z5 := size_sem I (.blk [.op .ltu rZ rQw rEo]) s2
  generalize semXIR I (.blk [.op .ltu rZ rQw rEo]) s2 = s5 at q1 g1 hM5 hh5 z5
  rw [semXIR_ite, q1, if_pos rfl]
  have r5 : ∀ r, r ≠ rZ → r ≠ rWd → r ≠ rKd → rd s5.M r = rd s.M r := fun r a b c => by
    rw [g1 r a, p3 r b c a]
  have hth : (rd s.M rTh).toNat ≤ 16 := h.th
  have hto : (rd s.M rTo).toNat < 2 ^ 62 := h.tof
  obtain ⟨k1, k2⟩ := qryIR_sem I s5 hM5 (j := j) (h := (rd s.M rTh).toNat) (o := (rd s.M rTo).toNat)
    (p := x.1) (b := b) (by (clear * - hj hqw; omega)) hth (by (clear * - hj hqw hto; omega))
    (by have := h.pN; (clear * - hN this; omega))
    (by rw [r5 _ (by decide) (by decide) (by decide), hE])
    (by rw [r5 _ (by decide) (by decide) (by decide), toWord_toNat])
    (by rw [r5 _ (by decide) (by decide) (by decide), toWord_toNat])
    (by rw [r5 _ (by decide) (by decide) (by decide), hT])
    (by rw [r5 _ (by decide) (by decide) (by decide), h.pi])
  have hh6 := hframe I qryIR s5 lo_qryIR
  have z6 := size_sem I qryIR s5
  have hM6 := inv_sem I wf_qryIR hM5
  have f6 : ∀ i < regs, ¬ Writes qryIR i → rd (semXIR I qryIR s5).M i = rd s5.M i :=
    fun i hi hw => frame I qryIR s5 wf_qryIR hM5 i hi hw
  have wd : rd s5.M rWd = I.getD pos 0 := by rw [g1 _ (by decide), p1]
  have ex : exW I s5.M (rd s.M rTh).toNat (rd s.M rTo).toNat j =
      exW I s.M (rd s.M rTh).toNat (rd s.M rTo).toNat j :=
    exW_congr (fun y hy => by rw [hh5 y hy, hh2 y hy]) (r5 rPi (by decide) (by decide) (by decide)) _ _ _
  rw [wd, ex] at k1
  generalize semXIR I qryIR s5 = s6 at k1 k2 hh6 z6 hM6 f6
  have w6 : rd s6.M rWp = toWord pos := by
    rw [f6 _ (by decide) (not_writes_qryIR _ (by decide)),
      r5 _ (by decide) (by decide) (by decide), hW]
  obtain ⟨i1, i2, hM7⟩ := inc_sem I s6 hM6 w6
  have hl : ∀ r, (r = rPi ∨ r = rTl ∨ r = rTh ∨ r = rTo ∨ r = rQw) →
      rd (semXIR I (.blk incPs) s6).M r = rd s.M r := fun r hr => by
    have hr' : r < regs ∧ ¬ Writes qryIR r ∧ r ≠ rWd ∧ r ≠ rKd ∧ r ≠ rZ ∧ r ≠ rWp := by
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, not_writes_qryIR _ (by decide), by decide, by decide, by decide, by decide⟩
    rw [i2 r hr'.2.2.2.2.2, f6 r hr'.1 hr'.2.1, r5 r hr'.2.2.2.2.1 hr'.2.2.1 hr'.2.2.2.1]
  have hH : ∀ y, regs ≤ y → rd (semXIR I (.blk incPs) s6).M y = rd s.M y := fun y hy => by
    rw [i2 y (by simp only [rWp, regs] at hy ⊢; (clear * - hy; omega)), hh6 y hy, hh5 y hy, hh2 y hy]
  have hl4 : ∀ r, (r = rPi ∨ r = rTl ∨ r = rTh ∨ r = rTo) →
      rd (semXIR I (.blk incPs) s6).M r = rd s.M r :=
    fun r hr => hl r (by rcases hr with h | h | h | h <;> simp [h])
  refine ⟨⟨hl4, hH⟩, h.frame hM7 (by rw [size_sem, z6, z5, z2]) hl4 hH, i1, ?_, ?_, ?_⟩
  · rw [i2 _ (by decide), k2]
  · rw [hl _ (.inr (.inr (.inr (.inr rfl)))), hQ]
  · rw [i2 _ (by decide), k1]


/-- The path to an answer word: past the length test and the phase test, then `ansPs`. -/
theorem word_ans_path {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem} {x : SS}
    {s : St} (h : Stat I T N M₀ x s) {pos qw m : ℕ} (hW : rd s.M rWp = toWord pos)
    (hpos : pos < 2 ^ 64) (hm : m < 4) (hqw : qw < 2 ^ 62)
    (hE : rd s.M rEo = toWord (1 + qw + m)) (hQ : rd s.M rQw = toWord qw) :
    ∃ s3 : St, Inv s3.M ∧ s3.M.size = s.M.size ∧ (∀ y, regs ≤ y → rd s3.M y = rd s.M y) ∧
      (∀ i < 4, rd s3.M (rS0 + i) = if i = m then I.getD pos 0 else rd s.M (rS0 + i)) ∧
      rd s3.M rZ = bW (decide (m = 3)) ∧
      (∀ r, r < regs → r ≠ rWd → r ≠ rKd → r ≠ rZ → r ≠ rKj → r ≠ rMk5 → r ≠ rS0 → r ≠ rS1 →
        r ≠ rS2 → r ≠ rS3 → rd s3.M r = rd s.M r) ∧
      semXIR I (wordIR N) s = semXIR I (.blk incPs)
        (semXIR I (.ite rZ (lastIR N) (.blk [.op .add rEo rEo cOne])) s3) := by
  have hM := h.inv
  obtain ⟨p1, p2, p3, p4⟩ := pre_sem I s hM hW (by (clear * - hpos; omega))
  have hh2 := hframe I (.seq (.input rWd rWp) (.blk w2Ps)) s (by
    simp +decide only [Lo, w2Ps, Prim.dst, regs, rWd, rKd, rZ, and_true])
  have z2 := size_sem I (.seq (.input rWd rWp) (.blk w2Ps)) s
  simp only [semXIR_seq] at hh2 z2
  rw [word_head I s hM N]
  generalize semXIR I (.blk w2Ps) (semXIR I (.input rWd rWp) s) = s2 at p1 p2 p3 p4 hh2 z2
  have hne : rd s.M rEo ≠ 0 := by
    rw [hE]; intro e
    have := congrArg BitVec.toNat e
    rw [toNat_toWord (by (clear * - hm hqw; omega))] at this
    simp at this
  rw [semXIR_ite, p2, decide_eq_false hne, if_pos (by decide), restIR, semXIR_seq]
  have hs2 := p4.1
  simp only [regs] at hs2
  have q1 : rd (semXIR I (.blk [.op .ltu rZ rQw rEo]) s2).M rZ = bW true := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rZ]; (clear * - z2 hs2; omega)), p3 _ (by decide) (by decide) (by decide),
      p3 _ (by decide) (by decide) (by decide), hQ, hE, ltW_toWord (by (clear * - hqw; omega)) (by (clear * - hm hqw; omega)),
      decide_eq_true (by (clear * - hm; omega))]
  have g1 : ∀ i, i ≠ rZ → rd (semXIR I (.blk [.op .ltu rZ rQw rEo]) s2).M i = rd s2.M i :=
    fun i hi => rd_runPrims_of_not_writes (by simp [Prim.dst]; exact Ne.symm hi) _
  have hM5 :=
    inv_sem I (P := .blk [.op .ltu rZ rQw rEo]) (by simp +decide only [WF, Prim.dst, rZ]) p4
  have hh5 := hframe I (.blk [.op .ltu rZ rQw rEo]) s2 (by simp +decide only [Lo, Prim.dst, regs,
    rZ])
  have z5 := size_sem I (.blk [.op .ltu rZ rQw rEo]) s2
  generalize semXIR I (.blk [.op .ltu rZ rQw rEo]) s2 = s5 at q1 g1 hM5 hh5 z5
  rw [semXIR_ite, q1, if_neg (by decide), ansIR, semXIR_seq]
  have r5 : ∀ r, r ≠ rZ → r ≠ rWd → r ≠ rKd → rd s5.M r = rd s.M r := fun r a b c => by
    rw [g1 r a, p3 r b c a]
  obtain ⟨a1, a2⟩ := ansPs_sem I s5 hM5 (qw := qw) (m := m) hm (by (clear * - hm hqw; omega)) (by rw [r5 _ (by decide) (by decide)
    (by decide), hE]) (by rw [r5 _ (by decide) (by decide) (by decide), hQ])
  refine ⟨semXIR I (.blk ansPs) s5, inv_sem I wf_ansPs hM5, by rw [size_sem, z5, z2],
    fun y hy => by rw [hframe I _ s5 lo_ansPs y hy, hh5 y hy, hh2 y hy], fun i hi => ?_, a2,
    fun r hr a b c d e f g k l => ?_, rfl⟩
  · rw [a1 i hi, g1 rWd (by decide), p1, g1 (rS0 + i) (by simp only [rS0, rZ]; (clear * - hi; omega)),
      p3 (rS0 + i) (by simp only [rS0, rWd]; (clear * - hi; omega)) (by simp only [rS0, rKd]; (clear * - hi; omega))
      (by simp only [rS0, rZ]; (clear * - hi; omega))]
  · rw [frame I _ s5 wf_ansPs hM5 r hr (by
      simp +decide only [Writes, ansPs, setSPs, Prim.dst, List.mem_cons, List.mem_nil_iff,
        exists_eq_or_imp, exists_eq_left, or_false, List.cons_append, List.nil_append]
      simp only [rKj, rKd, rMk5, rS0, rS1, rS2, rS3, rZ] at *
      lia), r5 r c a b]

/-- **A non-final answer word** `m < 3`. -/
theorem word_ans {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem} {x : SS}
    {s : St} (h : Stat I T N M₀ x s) {pos qw m : ℕ} (hW : rd s.M rWp = toWord pos)
    (hpos : pos < 2 ^ 64) (hm : m < 3) (hqw : qw < 2 ^ 62)
    (hE : rd s.M rEo = toWord (1 + qw + m)) (hQ : rd s.M rQw = toWord qw) :
    Keep s (semXIR I (wordIR N) s) ∧ Stat I T N M₀ x (semXIR I (wordIR N) s) ∧
    rd (semXIR I (wordIR N) s).M rWp = toWord (pos + 1) ∧
    rd (semXIR I (wordIR N) s).M rEo = toWord (1 + qw + (m + 1)) ∧
    rd (semXIR I (wordIR N) s).M rQw = toWord qw ∧
    rd (semXIR I (wordIR N) s).M rMt = rd s.M rMt ∧
    ∀ i < 4, rd (semXIR I (wordIR N) s).M (rS0 + i) =
      if i = m then I.getD pos 0 else rd s.M (rS0 + i) := by
  obtain ⟨s3, hM3, z3, hh3, hS3, hZ3, hr3, e⟩ :=
    word_ans_path h hW hpos (by (clear * - hm; omega)) hqw hE hQ
  rw [e, semXIR_ite, hZ3, decide_eq_false (by (clear * - hm; omega)), if_pos (by decide)]
  have hs3 := hM3.1
  have h13 : rd s3.M cOne = 1 := hM3.2 0 (by decide)
  simp only [regs] at hs3
  have k1 : rd (semXIR I (.blk [.op .add rEo rEo cOne]) s3).M rEo = toWord (1 + qw + (m + 1)) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rEo]; (clear * - z3 hs3; omega)), hr3 _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hE, h13,
      add_one_toWord, Nat.add_assoc]
  have g1 : ∀ i, i ≠ rEo → rd (semXIR I (.blk [.op .add rEo rEo cOne]) s3).M i = rd s3.M i :=
    fun i hi => rd_runPrims_of_not_writes (by simp [Prim.dst]; exact Ne.symm hi) _
  have hM4 := inv_sem I (P := .blk [.op .add rEo rEo cOne]) (by simp +decide only [WF, Prim.dst,
    rEo]) hM3
  have hh4 := hframe I (.blk [.op .add rEo rEo cOne]) s3 (by simp +decide only [Lo, Prim.dst, regs,
    rEo])
  have z4 := size_sem I (.blk [.op .add rEo rEo cOne]) s3
  generalize semXIR I (.blk [.op .add rEo rEo cOne]) s3 = s4 at k1 g1 hM4 hh4 z4
  have w4 : rd s4.M rWp = toWord pos := by
    rw [g1 _ (by decide), hr3 _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hW]
  obtain ⟨i1, i2, hM5⟩ := inc_sem I s4 hM4 w4
  have keep : ∀ r, r < regs → r ≠ rWd → r ≠ rKd → r ≠ rZ → r ≠ rKj → r ≠ rMk5 → r ≠ rS0 →
      r ≠ rS1 → r ≠ rS2 → r ≠ rS3 → r ≠ rEo → r ≠ rWp →
      rd (semXIR I (.blk incPs) s4).M r = rd s.M r := fun r hr a b c d e f g k l n o => by
    rw [i2 r o, g1 r n, hr3 r hr a b c d e f g k l]
  have hl4 : ∀ r, (r = rPi ∨ r = rTl ∨ r = rTh ∨ r = rTo) →
      rd (semXIR I (.blk incPs) s4).M r = rd s.M r := fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hH : ∀ y, regs ≤ y → rd (semXIR I (.blk incPs) s4).M y = rd s.M y := fun y hy => by
    rw [i2 y (by simp only [rWp, regs] at hy ⊢; (clear * - hy; omega)), hh4 y hy, hh3 y hy]
  refine ⟨⟨hl4, hH⟩, h.frame hM5 (by rw [size_sem, z4, z3]) hl4 hH, i1,
    by rw [i2 _ (by decide), k1], ?_, ?_, fun i hi => ?_⟩
  · rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hQ]
  · exact keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [i2 _ (by simp only [rS0, rWp]; (clear * - hi; omega)), g1 _ (by simp only [rS0, rEo]; (clear * - hi; omega)), hS3 i hi]

/-- **The last answer word**: after it, `eo = 0`, and the scan state advances iff `p < N` and the
flag is set (the record), with the answer `a` whose words are the four answer words. -/
theorem word_last {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem} {x : SS}
    {s : St} (h : Stat I T N M₀ x s) (hTab : TabOK I T N M₀) (hN : N < 2 ^ 11) {pos qw : ℕ}
    {b : Bool} (hW : rd s.M rWp = toWord pos) (hpos : pos < 2 ^ 64) (hqw : qw < 2 ^ 62)
    (hE : rd s.M rEo = toWord (1 + qw + 3)) (hQ : rd s.M rQw = toWord qw)
    (hT : rd s.M rMt = bW b) (a : Digest)
    (hA : ∀ i < 4, (if i = 3 then I.getD pos 0 else rd s.M (rS0 + i)) =
      (packBytes a.toList).getD i 0) :
    rd (semXIR I (wordIR N) s).M rWp = toWord (pos + 1) ∧
    rd (semXIR I (wordIR N) s).M rEo = 0 ∧
    Stat I T N M₀ (if x.1 < N ∧ b = true then (x.1 + 1, a, x.2.2 ++ [a]) else x)
      (semXIR I (wordIR N) s) := by
  obtain ⟨s3, hM3, z3, hh3, hS3, hZ3, hr3, e⟩ := word_ans_path h hW hpos (m := 3) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) hqw hE hQ
  rw [e, semXIR_ite, hZ3, decide_eq_true rfl, if_neg (by decide)]
  have hp : x.1 ≤ N := h.pN
  have hP3 : rd s3.M rPi = toWord x.1 := by
    rw [hr3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h.pi]
  have hT3 : rd s3.M rMt = bW b := by
    rw [hr3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hT]
  obtain ⟨s₁, hM₁, z₁, f₁, e₁⟩ := lastIR_sem I s3 hM3 (N := N) (p := x.1) (b := b) (by (clear * - hN; omega))
    (by (clear * - hN hp; omega)) hP3 hT3
  rw [e₁]
  have w₁ : ∀ r, r ≠ rKd → r ≠ rZ → r < regs → r ≠ rWd → r ≠ rKj → r ≠ rMk5 → r ≠ rS0 → r ≠ rS1 →
      r ≠ rS2 → r ≠ rS3 → rd s₁.M r = rd s.M r := fun r a b c d e f g k l m => by
    rw [f₁ r a b, hr3 r c d a b e f g k l m]
  have hh₁ : ∀ y, regs ≤ y → rd s₁.M y = rd s.M y := fun y hy => by
    rw [f₁ y (by simp only [rKd, regs] at hy ⊢; (clear * - hy; omega)) (by simp only [rZ, regs] at hy ⊢; (clear * - hy; omega)),
      hh3 y hy]
  have hS₁ : ∀ i < 4, rd s₁.M (rS0 + i) = (packBytes a.toList).getD i 0 := fun i hi => by
    rw [f₁ _ (by simp only [rS0, rKd]; (clear * - hi; omega)) (by simp only [rS0, rZ]; (clear * - hi; omega)), hS3 i hi, ← hA i hi]
  by_cases hc : x.1 < N ∧ b = true
  · rw [if_pos hc, if_pos hc]
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := recIR_sem I s₁ hM₁ (p := x.1) (by (clear * - hN hc; omega))
      (by rw [w₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h.pi]) (by rw [z₁, z3]; exact h.size)
    have z6 := size_sem I recIR s₁
    generalize semXIR I recIR s₁ = s6 at n1 n2 n3 n4 n5 n6 n7 z6
    have w6 : rd s6.M rWp = toWord pos := by
      rw [n6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), w₁ _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), hW]
    obtain ⟨t1, t2, t3, t4, t5⟩ := word_tail I s6 n7 w6
    generalize semXIR I (.blk incPs) (semXIR I (.blk [.const rEo 0]) s6) = s8 at t1 t2 t3 t4 t5
    -- the table entry `p + 1` is `M₀`'s
    have hM0 : ∀ k < 2, rd s₁.M (chB + 4 * (x.1 + 1) + k) = rd M₀ (chB + 4 * (x.1 + 1) + k) :=
      fun k hk => by
        rw [hh₁ _ (by simp only [chB_eq, regs]; (clear * - hN hc hk; omega)), h.heap _ (by simp only [chB_eq, regs]; (clear * - hN hc hk; omega))
          (.inl (by simp only [chB_eq, hB_eq]; (clear * - hN hc hk; omega))) (.inl (by simp only [chB_eq, ansB_eq]; (clear * - hN hc hk; omega)))]
    obtain ⟨hto, htg⟩ := hTab (x.1 + 1) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - x; omega))) (by (clear * - hc; omega))
    have r8 : ∀ r, r ≠ rWp → r ≠ rEo → rd s8.M r = rd s6.M r := t3
    refine ⟨t1, t2, ?_⟩
    have tl8 : rd s8.M rTl = rd M₀ (chB + 4 * (x.1 + 1)) := by
      rw [r8 _ (by decide) (by decide), n2]; exact hM0 0 (by norm_num)
    have to8 : rd s8.M rTo = rd M₀ (chB + 4 * (x.1 + 1) + 1) := by
      rw [r8 _ (by decide) (by decide), n3, hM0 1 (by norm_num)]
    have th8 : rd s8.M rTh = 4 := by rw [r8 _ (by decide) (by decide), n4]
    have heap8 : ∀ y, regs ≤ y → rd s8.M y =
        if ansB + 4 * x.1 ≤ y ∧ y < ansB + 4 * x.1 + 4 then (packBytes a.toList).getD
          (y - (ansB + 4 * x.1)) 0
        else if hB ≤ y ∧ y < hB + 4 then (packBytes a.toList).getD (y - hB) 0
        else rd s.M y := fun y hy => by
      rw [r8 y (by simp only [rWp, regs] at hy ⊢; (clear * - hy; omega)) (by simp only [rEo, regs] at hy ⊢; (clear * - hy; omega)),
        n5 y hy]
      split_ifs with q1 q2
      · exact hS₁ _ (by (clear * - q1; omega))
      · exact hS₁ _ (by (clear * - q2; omega))
      · exact hh₁ y hy
    exact {
      inv := t4
      size := by rw [t5, z6, z₁, z3]; exact h.size
      pi := by rw [r8 _ (by decide) (by decide), n1]
      pN := by simp only; (clear * - hc; omega)
      len := by simp [h.len]
      th := by rw [th8]; decide
      tof := by rw [to8]; exact hto
      tg := fun hlt => by
        obtain ⟨g1, g2, g3⟩ := htg hlt a
        refine ⟨by rw [tl8, g1], g2, fun j hj => ?_⟩
        have pi8 : rd s8.M rPi = toWord (x.1 + 1) := by rw [r8 _ (by decide) (by decide), n1]
        have c8 : ∀ y, regs ≤ y → (y < hB ∨ hB + 16 ≤ y) → (y < ansB ∨ chEnd ≤ y) →
            rd s8.M y = rd M₀ y := fun y hy h1 h2 => by
          rw [heap8 y hy, if_neg (by simp only [ansB_eq, chEnd] at h2 ⊢; (clear * - hN hc h2; omega)),
            if_neg (by simp only [hB_eq] at h1 ⊢; (clear * - h1 h2; omega))]
          exact h.heap y hy h1 h2
        rw [g3 j hj, th8, to8, show (4 : Word).toNat = 4 from rfl, exW, pi8,
          toNat_toWord (by (clear * - hN hc; omega)),
          c8 (chB + 4 * (x.1 + 1) + 2) (by simp only [chB_eq, regs]; (clear * -; omega))
            (.inl (by simp only [chB_eq, hB_eq]; (clear * - hN hc; omega)))
            (.inl (by simp only [chB_eq, ansB_eq]; (clear * - hN hc; omega))),
          c8 (nvB + (x.1 + 1)) (by simp only [nvB_eq, regs]; (clear * -; omega))
            (.inr (by simp only [nvB_eq, hB_eq]; (clear * -; omega)))
            (.inl (by simp only [nvB_eq, ansB_eq]; (clear * - hN hc; omega)))]
        by_cases hjt : toWord j = rd M₀ (chB + 4 * (x.1 + 1) + 2)
        · rw [if_pos hjt, if_pos hjt]
        · rw [if_neg hjt, if_neg hjt, Lvm.X.exW]
          by_cases hj4 : j < 4
          · rw [if_pos hj4, if_pos hj4, heap8 (hB + j) (by simp only [hB_eq, regs]; (clear * - hj4; omega)),
              if_neg (show ¬ (ansB + 4 * x.1 ≤ hB + j ∧ hB + j < ansB + 4 * x.1 + 4) by
                simp only [hB_eq, ansB_eq]; (clear * - hN hlt hj4; omega)),
              if_pos (show hB ≤ hB + j ∧ hB + j < hB + 4 by (clear * - hj4; omega)), show hB + j - hB = j by (clear * - hj4; omega)]
          · rw [if_neg hj4, if_neg hj4, show (rd M₀ (chB + 4 * (x.1 + 1) + 1)).toNat + j - 4 =
              (rd M₀ (chB + 4 * (x.1 + 1) + 1)).toNat + (j - 4) by (clear * - hto hj4; omega)]
      ans := fun q hq m hm => by
        simp only at hq ⊢
        rw [heap8 (ansB + 4 * q + m) (by simp only [ansB_eq, regs]; (clear * - hN hc hq hm; omega))]
        by_cases hqx : q = x.1
        · subst hqx
          rw [if_pos (by (clear * - hm; omega)), show ansB + 4 * x.1 + m - (ansB + 4 * x.1) = m by (clear * - hm; omega),
            List.getD_append_right _ _ _ _ (by rw [h.len]), h.len, Nat.sub_self]
          rfl
        · rw [if_neg (by (clear * - hq hm hqx; omega)), if_neg (by simp only [ansB_eq, hB_eq]; (clear * - hN hc hq hm; omega)),
            List.getD_append _ _ _ _ (by rw [h.len]; (clear * - hq hqx; omega))]
          exact h.ans q (by (clear * - hq hqx; omega)) m hm
      heap := fun y hy h1 h2 => by
        rw [heap8 y hy, if_neg (by simp only [ansB_eq, chEnd] at h2 ⊢; (clear * - hN hc h2; omega)),
          if_neg (by simp only [hB_eq] at h1 ⊢; (clear * - h1 h2; omega))]
        exact h.heap y hy h1 h2 }
  · rw [if_neg hc, if_neg hc]
    have w₁' : rd s₁.M rWp = toWord pos := by
      rw [w₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hW]
    obtain ⟨t1, t2, t3, t4, t5⟩ := word_tail I s₁ hM₁ w₁'
    refine ⟨t1, t2, h.frame t4 (by rw [t5, z₁, z3]) (fun r hr => ?_) (fun y hy => ?_)⟩
    · rcases hr with rfl | rfl | rfl | rfl <;>
        rw [t3 _ (by decide) (by decide), w₁ _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [t3 y (by simp only [rWp, regs] at hy ⊢; (clear * - hy; omega)) (by simp only [rEo, regs] at hy ⊢; (clear * - hy; omega)),
        hh₁ y hy]

/-! ## One entry -/

theorem Stat.decS {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem} {x : SS}
    {s : St} (h : Stat I T N M₀ x s) : Stat I T N M₀ x (Lvm.X.decS rCC s) :=
  h.frame (inv_of_frame h.inv (size_decS ..) fun i hi => rd_decS (by
    simp only [rCC]; (clear * - hi; omega)) _) (size_decS ..) (keep_decS s).1 (keep_decS s).2


/-- The query phase: from word `j` to word `qw`, the flag is the conjunction so far. -/
theorem qry_loop {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem} {x : SS}
    (s₀ : St) (A : Prop) [Decidable A] (hN : N < 2 ^ 11) {pos qw : ℕ} (hqw : qw < 2 ^ 62)
    (hpos : pos + 1 + qw < 2 ^ 64) :
    ∀ k j (s : St), j + k = qw → Stat I T N M₀ x s → Keep s₀ s →
      rd s.M rWp = toWord (pos + 1 + j) → rd s.M rEo = toWord (1 + j) →
      rd s.M rQw = toWord qw →
      rd s.M rMt = bW (decide (A ∧ ∀ j' < j, I.getD (pos + 1 + j') 0 =
        exW I s₀.M (rd s₀.M rTh).toNat (rd s₀.M rTo).toNat j')) →
      Stat I T N M₀ x (iterL (semXIR I (wordIR N)) rCC k s) ∧
      Keep s₀ (iterL (semXIR I (wordIR N)) rCC k s) ∧
      rd (iterL (semXIR I (wordIR N)) rCC k s).M rWp = toWord (pos + 1 + qw) ∧
      rd (iterL (semXIR I (wordIR N)) rCC k s).M rEo = toWord (1 + qw) ∧
      rd (iterL (semXIR I (wordIR N)) rCC k s).M rQw = toWord qw ∧
      rd (iterL (semXIR I (wordIR N)) rCC k s).M rMt = bW (decide (A ∧ ∀ j' < qw,
        I.getD (pos + 1 + j') 0 = exW I s₀.M (rd s₀.M rTh).toNat (rd s₀.M rTo).toNat j'))
  | 0, j, s, hj, h, hk, hW, hE, hQ, hT => by
    simp only [iterL]
    obtain rfl : j = qw := by (clear * - hj; omega)
    exact ⟨h, hk, hW, hE, hQ, hT⟩
  | k + 1, j, s, hj, h, hk, hW, hE, hQ, hT => by
    obtain ⟨K, h1, w1, e1, q1, t1⟩ := word_qry (N := N) h hN hW (by (clear * - pos j qw hpos k hj; omega)) (j := j) (qw := qw)
      (by (clear * - j qw pos k hj; omega)) hqw (by rw [hE, Nat.add_comm]) hQ hT
    have hK : Keep s₀ (Lvm.X.decS rCC (semXIR I (wordIR N) s)) :=
      (hk.trans K).trans (keep_decS _)
    simp only [iterL]
    refine qry_loop s₀ A hN hqw hpos k (j + 1) _ (by (clear * - j k qw pos hj; omega)) h1.decS hK ?_ ?_ ?_ ?_
    · rw [rd_decS (by decide), w1, Nat.add_assoc]
    · rw [rd_decS (by decide), e1, Nat.add_comm 1 (j + 1)]
    · rw [rd_decS (by decide), q1]
    · rw [rd_decS (by decide), t1, hk.1 _ (.inr (.inr (.inl rfl))), hk.1 _ (.inr (.inr (.inr rfl))),
        exW_congr hk.2 (hk.1 _ (.inl rfl))]
      refine congrArg bW ?_
      rw [← Bool.decide_and, decide_eq_decide]
      constructor
      · rintro ⟨⟨hA, hall⟩, hj'⟩
        refine ⟨hA, fun j' h => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
        · exact hall j' h
        · exact hj'
      · rintro ⟨hA, hall⟩
        exact ⟨⟨hA, fun j' h => hall j' (by (clear * - j' j pos qw k h; omega))⟩, hall j (by (clear * - j pos qw k; omega))⟩

/-- **One entry**: its `qWords e` words do `scanStep` on the scan state. -/
theorem entry_sem {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem} {x : SS}
    {s : St} (h : Stat I T N M₀ x s) (hTab : TabOK I T N M₀) (hN : N < 2 ^ 11) {pos : ℕ}
    {e : ByteArray × Digest} (hW : rd s.M rWp = toWord pos) (hE : rd s.M rEo = 0)
    (he : EntryAt I pos e) :
    Stat I T N M₀ (scanStep T N x e) (iterL (semXIR I (wordIR N)) rCC (qWords e) s) ∧
    rd (iterL (semXIR I (wordIR N)) rCC (qWords e) s).M rWp = toWord (pos + qWords e) ∧
    rd (iterL (semXIR I (wordIR N)) rCC (qWords e) s).M rEo = 0 := by
  have hfit := he.fit
  simp only [qWords] at hfit ⊢
  generalize hqw : (e.1.size + 7) / 8 = qw at hfit he
  have hqw62 : qw < 2 ^ 62 := by have := he.lt; (clear * - hqw this; omega)
  have hp6 : pos + 1 + qw + 1 + 1 + 1 < 2 ^ 64 := by (clear * - hfit; omega)
  rw [show 5 + qw = 1 + qw + 1 + 1 + 1 + 1 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), iterL_add, iterL_add, iterL_add, iterL_add,
    iterL_add, iterL_one, iterL_one, iterL_one, iterL_one, iterL_one]
  -- the length word
  obtain ⟨K1, h1, w1, e1, q1, t1⟩ := word_len (N := N) h hW (by (clear * - hqw hfit; omega)) hE
  rw [he.len, ceil8_toWord he.lt, hqw] at q1
  rw [he.len, eq_bW] at t1
  generalize semXIR I (wordIR N) s = s1 at K1 h1 w1 e1 q1 t1
  -- the query words
  obtain ⟨h2, K2, w2, e2, q2, t2⟩ := qry_loop (N := N) s (toWord e.1.size = rd s.M rTl) hN (pos := pos)
    hqw62 (by (clear * - hfit; omega)) qw 0 (Lvm.X.decS rCC s1) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) h1.decS (K1.trans (keep_decS _))
    (by rw [rd_decS (by decide), w1, Nat.add_zero]) (by rw [rd_decS (by decide), e1]; rfl)
    (by rw [rd_decS (by decide), q1]) (by
      rw [rd_decS (by decide), t1]
      exact congrArg bW (decide_eq_decide.mpr ⟨fun h => ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
        fun h => h.1⟩))
  generalize iterL (semXIR I (wordIR N)) rCC qw (Lvm.X.decS rCC s1) = s2 at h2 K2 w2 e2 q2 t2
  -- the flag means `q = T p st`
  set b := decide (toWord e.1.size = rd s.M rTl ∧ ∀ j' < qw, I.getD (pos + 1 + j') 0 =
    exW I s.M (rd s.M rTh).toNat (rd s.M rTo).toNat j') with hb
  have hbT : x.1 < N → (b = true ↔ e.1 = T x.1 x.2.1) := fun hx => by
    obtain ⟨g1, g2, g3⟩ := h.tg hx
    rw [hb, decide_eq_true_iff, g1]
    constructor
    · rintro ⟨hA, hall⟩
      have hs : e.1.size = (T x.1 x.2.1).size := by
        have := congrArg BitVec.toNat hA
        rwa [toNat_toWord he.lt, toNat_toWord g2] at this
      refine eq_of_packBytes hs fun j hj => ?_
      rw [← he.qry j (by (clear * - hj; omega)), hall j (by (clear * - hqw hj; omega)), g3 j (by (clear * - hqw hs hj; omega))]
    · intro hq
      refine ⟨by rw [hq], fun j' hj' => ?_⟩
      rw [he.qry j' (by (clear * - hqw hj'; omega)), ← g3 j' (by rw [← hq]; (clear * - hqw hj'; omega)), hq]
  -- the answer words
  obtain ⟨K3, h3, w3, e3, q3, t3, S3⟩ := word_ans (N := N) h2 w2 (by (clear * - hfit; omega)) (m := 0) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
    hqw62 (by rw [e2, Nat.add_zero]) q2
  generalize semXIR I (wordIR N) s2 = s3 at K3 h3 w3 e3 q3 t3 S3
  obtain ⟨K4, h4, w4, e4, q4, t4, S4⟩ := word_ans (N := N) h3.decS (pos := pos + 1 + qw + 1)
    (by rw [rd_decS (by decide), w3]) (by (clear * - hfit; omega)) (m := 1) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) hqw62
    (by rw [rd_decS (by decide), e3]) (by rw [rd_decS (by decide), q3])
  generalize semXIR I (wordIR N) (Lvm.X.decS rCC s3) = s4 at K4 h4 w4 e4 q4 t4 S4
  obtain ⟨K5, h5, w5, e5, q5, t5, S5⟩ := word_ans (N := N) h4.decS (pos := pos + 1 + qw + 1 + 1)
    (by rw [rd_decS (by decide), w4]) (by (clear * - hfit; omega)) (m := 2) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) hqw62
    (by rw [rd_decS (by decide), e4]) (by rw [rd_decS (by decide), q4])
  generalize semXIR I (wordIR N) (Lvm.X.decS rCC s4) = s5 at K5 h5 w5 e5 q5 t5 S5
  have hS : ∀ i < 4, (if i = 3 then I.getD (pos + 1 + qw + 1 + 1 + 1) 0
      else rd (Lvm.X.decS rCC s5).M (rS0 + i)) = (packBytes e.2.toList).getD i 0 := fun i hi => by
    have a0 := he.ans
    rw [hqw] at a0
    interval_cases i
    · rw [if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)), rd_decS (by decide), S5 0 (by (clear * - hi; omega)), if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)),
        rd_decS (by decide), S4 0 (by (clear * - hi; omega)), if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)), rd_decS (by decide), S3 0 (by (clear * - hi; omega)),
        if_pos rfl, ← a0 0 (by (clear * - hi; omega))]
      rfl
    · rw [if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)), rd_decS (by decide), S5 1 (by (clear * - hi; omega)), if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)),
        rd_decS (by decide), S4 1 (by (clear * - hi; omega)), if_pos rfl, ← a0 1 (by (clear * - hi; omega))]
    · rw [if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)), rd_decS (by decide), S5 2 (by (clear * - hi; omega)), if_pos rfl, ← a0 2 (by (clear * - hi; omega)),
        show pos + 1 + qw + 1 + 1 = pos + 1 + qw + 2 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
    · rw [if_pos rfl, ← a0 3 (by (clear * - hi; omega)), show pos + 1 + qw + 1 + 1 + 1 = pos + 1 + qw + 3 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  have hT5 : rd (Lvm.X.decS rCC s5).M rMt = bW b := by
    rw [rd_decS (by decide), t5, rd_decS (by decide), t4, rd_decS (by decide), t3, t2]
  obtain ⟨w6, e6, h6⟩ := word_last (N := N) h5.decS hTab hN (pos := pos + 1 + qw + 1 + 1 + 1)
    (qw := qw) (b := b) (by rw [rd_decS (by decide), w5]) hp6 hqw62
    (by rw [rd_decS (by decide), e5]) (by rw [rd_decS (by decide), q5]) hT5 e.2 hS
  have hx : (if x.1 < N ∧ b = true then (x.1 + 1, e.2, x.2.2 ++ [e.2]) else x) =
      scanStep T N x e := by
    unfold scanStep
    by_cases hx : x.1 < N
    · by_cases hq : e.1 = T x.1 x.2.1
      · rw [if_pos ⟨hx, (hbT hx).mpr hq⟩, if_pos ⟨hx, hq⟩]
      · rw [if_neg fun ⟨_, h⟩ => hq ((hbT hx).mp h), if_neg fun ⟨_, h⟩ => hq h]
    · rw [if_neg fun ⟨h, _⟩ => hx h, if_neg fun ⟨h, _⟩ => hx h]
  rw [hx] at h6
  refine ⟨h6.decS, ?_, ?_⟩
  · rw [rd_decS (by decide), w6, show pos + 1 + qw + 1 + 1 + 1 + 1 = pos + (1 + qw + 1 + 1 + 1 + 1) by
      (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  · rw [rd_decS (by decide), e6]

/-! ## The log -/

/-- **The loop over the log's words** runs the scan over its entries. -/
theorem scan_sem {I : Array Word} {T : ℕ → Digest → ByteArray} {N : ℕ} {M₀ : Mem}
    (hTab : TabOK I T N M₀) (hN : N < 2 ^ 11) :
    ∀ (L : Log) (x : SS) (s : St) (pos : ℕ), Stat I T N M₀ x s → rd s.M rWp = toWord pos →
      rd s.M rEo = 0 → EntriesAt I pos L →
      Stat I T N M₀ (L.foldl (scanStep T N) x) (iterL (semXIR I (wordIR N)) rCC (wordsOf L) s) ∧
      rd (iterL (semXIR I (wordIR N)) rCC (wordsOf L) s).M rWp = toWord (pos + wordsOf L) ∧
      rd (iterL (semXIR I (wordIR N)) rCC (wordsOf L) s).M rEo = 0
  | [], x, s, pos, h, hW, hE, _ => by
    simp only [wordsOf, List.map_nil, List.sum_nil, iterL, List.foldl_nil, Nat.add_zero]
    exact ⟨h, hW, hE⟩
  | e :: L, x, s, pos, h, hW, hE, hL => by
    have hw : wordsOf (e :: L) = qWords e + wordsOf L := by simp [wordsOf]
    rw [hw, iterL_add, List.foldl_cons]
    obtain ⟨h1, w1, e1⟩ := entry_sem h hTab hN hW hE hL.1
    obtain ⟨h2, w2, e2⟩ := scan_sem hTab hN L _ _ _ h1 w1 e1 hL.2
    exact ⟨h2, by rw [w2, Nat.add_assoc], e2⟩

/-! ## The whole scan -/

/-- **The table words realise the targets** (the list form of `TabOK`), with the trailers' values in the cells
`nvB + p` of `M`. Entry 0's third word is not `0`: the seed has no trailer. -/
def TabW (I : Array Word) (T : ℕ → Digest → ByteArray) (N : ℕ) (tab : List Word) (M : Mem) : Prop :=
  tab.length = 4 * (N + 1) ∧ tab.getD 2 0 ≠ 0 ∧
    ∀ p, 0 < p → p ≤ N → (tab.getD (4 * p + 1) 0).toNat < 2 ^ 62 ∧
    (p < N → ∀ st : Digest, tab.getD (4 * p) 0 = toWord (T p st).size ∧ (T p st).size < 2 ^ 64 ∧
      ∀ j < ((T p st).size + 7) / 8, (packBytes (T p st).data.toList).getD j 0 =
        if toWord j = tab.getD (4 * p + 2) 0 then rd M (nvB + p)
        else if j < 4 then (packBytes st.toList).getD j 0
        else I.getD ((tab.getD (4 * p + 1) 0).toNat + (j - 4)) 0)

/-- **The chain scan** for `N` targets (`Lvm.X.chainIR` with this module's `wordIR`). -/
def chainIR (pL N : ℕ) (tab : List Word) (sd : XIR) : XIR :=
  .seq (.seq (cntIR pL) (.seq (storesIR chB tab) (.seq sd (.blk (startPs pL)))))
    (.loopT rCC rCn5 ⟨0, 1, 1⟩ (wordIR N))

/-- **The chain scan, end to end**: on a domain tape of a SNARK proof, with a table that realises
the targets and a seed block that writes the seed's word, the answers at `ansB + 4q` are the
forward scan's; the heap outside `[chB, chEnd)` is kept. The trailers' values are read at `nvB + p` in the state the scan starts from. -/
theorem chainIR_sem {pL : ℕ} (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    {T : ℕ → Digest → ByteArray} {N : ℕ} (hN : N < 2 ^ 11) {tab : List Word} {sd : XIR}
    {st₀ : Digest} (s : St) (hT : TabW (extractorInput c π L).toArray T N tab s.M)
    (hsd : SeedOK sd (extractorInput c π L).toArray (T 0 st₀)) (h7 : (T 0 st₀).size = 7)
    (hM : Inv s.M) (hsz : chEnd ≤ s.M.size) :
    (scanC T N st₀ L).1 ≤ N ∧
    (∀ q < (scanC T N st₀ L).1, ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray (chainIR pL N tab sd) s).M (ansB + 4 * q + m) =
        (packBytes ((scanC T N st₀ L).2.2.getD q default).toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (chainIR pL N tab sd) s).M y = rd s.M y) := by
  set I := (extractorInput c π L).toArray with hI
  have hW : wordsOf L < 2 ^ 64 := by
    have := tape_entries_end4 c π L hs
    rw [entryOff_length] at this
    simp only [wordsOf]; (clear * - hs ht this; omega)
  have htl : tab.length = 4 * (N + 1) := hT.1
  -- the count
  have c1 := cnt_sem c π L hs hq ht s hM
  have hh1 : ∀ y, regs ≤ y → rd (semXIR I (cntIR pL) s).M y = rd s.M y := fun y hy => cnt_heap pL I s hM hy
  have hM1 := inv_sem I (wf_cntIR pL) hM
  have z1 := size_sem I (cntIR pL) s
  rw [chainIR, semXIR_seq, semXIR_seq, semXIR_seq]
  generalize semXIR I (cntIR pL) s = s1 at c1 hh1 hM1 z1
  -- the table
  obtain ⟨t1, t2, hM2, z2⟩ := storesIR_sem I tab chB s1 hM1 (by simp only [chB_eq, regs]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
    (by rw [z1, htl]; simp only [chB_eq, chEnd] at hsz ⊢; (clear * - hN hsz z1; omega)) (by rw [htl, chB_eq]; (clear * - hN; omega))
  try rw [semXIR_seq]
  generalize semXIR I (storesIR chB tab) s1 = s2 at t1 t2 hM2 z2
  have c2 : rd s2.M rCn5 = toWord (wordsOf L) := by
    rw [t2 _ (by decide) (by decide) (by decide) (.inl (by simp only [rCn5, chB_eq]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))), c1]
  -- the seed
  obtain ⟨wsd, -, hsd⟩ := hsd
  obtain ⟨d1, d2, d3⟩ := hsd s2 hM2 (by rw [z2, z1]; exact hsz)
  have hM3 := inv_sem I wsd hM2
  have z3 := size_sem I sd s2
  try rw [semXIR_seq]
  generalize semXIR I sd s2 = s3 at d1 d2 d3 hM3 z3
  -- the start
  have hs3 := hM3.1
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := startPs_vals pL s3.M hs3
  have e4 : semXIR I (.blk (startPs pL)) s3 = ⟨runPrims (startPs pL) s3.M, s3.o⟩ := rfl
  rw [e4]
  have hM4 : Inv (runPrims (startPs pL) s3.M) := inv_runPrims (by
    simp [startPs, Prim.dst, rWp, rEo, rPi, rTl, rTh, rTo, rMt]) hM3
  have hh4 : ∀ y, regs ≤ y → rd (runPrims (startPs pL) s3.M) y = rd s3.M y := fun y hy =>
    startPs_frame pL _ (by simp only [regs] at hy; simp only [rWp, rEo, rPi, rTl, rTh, rTo, rMt]; (clear * - hy; omega))
  have c4 : rd (runPrims (startPs pL) s3.M) rCn5 = toWord (wordsOf L) := by
    rw [startPs_frame pL _ (by decide), d2, c2]
  generalize hM4' : runPrims (startPs pL) s3.M = M4 at v1 v2 v3 v4 v5 v6 hM4 hh4 c4
  -- the loop
  have hc : rCC < M4.size := by have := hM4.1; simp only [regs] at this; simp only [rCC]; (clear * - this; omega)
  have e5 : semXIR I (.loopT rCC rCn5 ⟨0, 1, 1⟩ (wordIR N)) ⟨M4, s3.o⟩ =
      iterL (semXIR I (wordIR N)) rCC (wordsOf L) ⟨entryT rCC rCn5 M4, s3.o⟩ := by
    simp only [semXIR, rd_entryT hc, c4, toNat_toWord hW]
  rw [e5]
  have hE : Inv (entryT rCC rCn5 M4) := inv_of_frame hM4 (size_entryT ..)
    fun i hi => entryT_frame _ (by simp only [rCC]; (clear * - hi; omega))
  have ef : ∀ i, i ≠ rCC → rd (entryT rCC rCn5 M4) i = rd M4 i := fun i hi => entryT_frame _
    (Ne.symm hi)
  have zE : (entryT rCC rCn5 M4).size = s.M.size := by
    rw [size_entryT, ← hM4', size_runPrims, z3, z2, z1]
  -- the table and the seed in the loop's heap
  have tabE : ∀ i < tab.length, rd (entryT rCC rCn5 M4) (chB + i) = tab.getD i 0 := fun i hi => by
    rw [ef _ (by simp only [rCC, chB_eq]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - i; omega))), hh4 _ (by simp only [chB_eq, regs]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - i; omega))),
      d3 _ (by simp only [chB_eq, regs]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - i; omega)))
        (.inl (by rw [htl] at hi; simp only [chB_eq, hB_eq] at hi ⊢; (clear * - hN hi; omega))), t1 i hi]
  have hst : Stat I T N (entryT rCC rCn5 M4) (0, st₀, []) ⟨entryT rCC rCn5 M4, s3.o⟩ := {
    inv := hE
    size := by rw [zE]; exact hsz
    pi := by rw [ef _ (by decide), v3]
    pN := Nat.zero_le _
    len := rfl
    th := by rw [ef _ (by decide), v5]; decide
    tof := by rw [ef _ (by decide), v6]; decide
    tg := fun _ => by
      refine ⟨by rw [ef _ (by decide), v4, h7], by rw [h7]; norm_num, fun j hj => ?_⟩
      rw [h7] at hj
      obtain rfl : j = 0 := by (clear * - hj; omega)
      have hp0 : rd (entryT rCC rCn5 M4) rPi = toWord 0 := by rw [ef _ (by decide), v3]
      have ht2 : rd (entryT rCC rCn5 M4) (chB + 4 * (toWord 0).toNat + 2) = tab.getD 2 0 := by
        rw [toNat_toWord (by norm_num)]; exact tabE 2 (by rw [htl]; (clear * -; omega))
      rw [exW, hp0, ht2, if_neg (fun h => hT.2.1 h.symm)]
      rw [ef _ (by decide), v5, ef _ (by decide), v6, Lvm.X.exW, toNat_toWord (by norm_num),
        if_pos (by norm_num), Nat.add_zero, ef _ (by simp only [rCC, hB_eq]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)),
        hh4 _ (by simp only [hB_eq, regs]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)), d1]
    ans := fun q hq => absurd hq (Nat.not_lt_zero _)
    heap := fun _ _ _ _ => rfl }
  have hTab : TabOK I T N (entryT rCC rCn5 M4) := fun p hp0 hpN => by
    obtain ⟨a1, a2⟩ := hT.2.2 p hp0 hpN
    have r : ∀ k < 3, rd (entryT rCC rCn5 M4) (chB + 4 * p + k) = tab.getD (4 * p + k) 0 :=
      fun k hk => by rw [Nat.add_assoc, tabE _ (by rw [htl]; (clear * - hpN hk; omega))]
    have nv : rd (entryT rCC rCn5 M4) (nvB + p) = rd s.M (nvB + p) := by
      rw [ef _ (by simp only [rCC, nvB_eq]; (clear * -; omega)), hh4 _ (by simp only [nvB_eq, regs]; (clear * -; omega)),
        d3 _ (by simp only [nvB_eq, regs]; (clear * -; omega)) (.inr (by simp only [nvB_eq, hB_eq]; (clear * -; omega))),
        t2 _ (by simp only [cTmp, nvB_eq]; (clear * -; omega)) (by simp only [rAd4, nvB_eq]; (clear * -; omega))
          (by simp only [rKd, nvB_eq]; (clear * -; omega))
          (.inr (by rw [htl]; simp only [nvB_eq, chB_eq]; (clear * - hN; omega))),
        hh1 _ (by simp only [nvB_eq, regs]; (clear * -; omega))]
    refine ⟨by rw [r 1 (by norm_num)]; exact a1, fun hpN' st => ?_⟩
    obtain ⟨b1, b2, b3⟩ := a2 hpN' st
    refine ⟨by rw [show chB + 4 * p = chB + 4 * p + 0 from rfl, r 0 (by norm_num)]; exact b1, b2,
      fun j hj => ?_⟩
    rw [b3 j hj, r 1 (by norm_num), r 2 (by norm_num), nv]
  have hent := entriesAt_tape c π L hs hq ht 0 (Nat.zero_le _)
  simp only [entryOff, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
    List.drop_zero] at hent
  obtain ⟨g1, -, -⟩ := scan_sem hTab hN L (0, st₀, []) ⟨entryT rCC rCn5 M4, s3.o⟩ (pL + 1) hst
    (by rw [ef _ (by decide), v1]) (by rw [ef _ (by decide), v2]) hent
  refine ⟨g1.pN, fun q hq m hm => g1.ans q hq m hm, fun y hy hyc => ?_⟩
  have y1 : y < hB ∨ hB + 16 ≤ y := by
    rcases hyc with h | h
    · left; simp only [chB_eq, hB_eq] at h ⊢; (clear * - h; omega)
    · right; simp only [chEnd, hB_eq] at h ⊢; (clear * - h; omega)
  have y2 : y < ansB ∨ chEnd ≤ y := by
    rcases hyc with h | h
    · left; simp only [chB_eq, ansB_eq] at h ⊢; (clear * - h; omega)
    · right; exact h
  have y3 : y < chB ∨ chB + tab.length ≤ y := by
    rw [htl]
    rcases hyc with h | h
    · left; exact h
    · right; simp only [chEnd, chB_eq] at h ⊢; (clear * - hN h; omega)
  have hy' := hy
  simp only [regs] at hy'
  rw [g1.heap y hy y1 y2, ef _ (by simp only [rCC]; (clear * - hy'; omega)), hh4 y hy, d3 y hy y1,
    t2 y (by simp only [cTmp]; (clear * - hy'; omega)) (by simp only [rAd4]; (clear * - hy'; omega)) (by simp only [rKd]; (clear * - hy'; omega)) y3,
    hh1 y hy]

/-! ## Well formed, cost, size -/

theorem wf_wordIR (N : ℕ) : WF (wordIR N) := by
  simp +decide only [wordIR, lenIR, qryIR, Lvm.X.qryIR, fixIR, fixPs, valPs, cmpPs, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs,
    st4IR, nextIR, nextPre, nextPs, stNext, ceil8Ps, WF, Prim.dst, rWd, rWp, rEo, rQw, rMt,
    rTl, rTh, rTo, rPi, rZ, rKj, rAd4, rE, rS0, rS1, rS2, rS3, rKd, rMk5, rKc, rT2, cTmp, rSv, rTr,
    List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq, or_false, and_true,
    List.cons_append, List.nil_append]

theorem not_writes_wordIR_rCC (N : ℕ) : ¬ Writes (wordIR N) rCC := by
  simp +decide only [wordIR, lenIR, qryIR, Lvm.X.qryIR, fixIR, fixPs, valPs, cmpPs, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs,
    st4IR, nextIR, nextPre, nextPs, stNext, ceil8Ps, Writes, Prim.dst, rWd, rWp, rEo, rQw,
    rMt, rTl, rTh, rTo, rPi, rZ, rKj, rAd4, rE, rS0, rS1, rS2, rS3, rKd, rMk5, rKc, rT2, cTmp, rSv, rTr,
    rCC, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false,
    List.cons_append, List.nil_append]

theorem wf_chainIR (pL : ℕ) (N : ℕ) (tab : List Word) {sd : XIR} (hsd : WF sd) (hc : ¬ Writes sd rCC) :
    WF (chainIR pL N tab sd) := by
  refine ⟨⟨(wf_cntIR pL), wf_storesIR _ _, hsd,
    by simp +decide [startPs, WF, Prim.dst, rWp, rEo, rPi, rTl, rTh, rTo, rMt]⟩, ⟨by decide, by decide, by decide⟩, by decide, not_writes_wordIR_rCC N,
    wf_wordIR N⟩

theorem cost_wordIR (N t : ℕ) : cost (wordIR N) t = 165 := by
  simp only [wordIR, lenIR, qryIR, Lvm.X.qryIR, fixIR, fixPs, valPs, cmpPs, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext, ceil8Ps,
    cost, blkSteps, List.length_cons, List.length_nil, List.length_append]
  norm_num

theorem cost_chainIR (pL : ℕ) (N t : ℕ) (tab : List Word) (sd : XIR) :
    cost (chainIR pL N tab sd) t = 34 + 9 * tab.length + cost sd t + t / 5 * 24 + t * 168 := by
  simp only [chainIR, cost, cost_cntIR, cost_storesIR, cost_wordIR, startPs, blkSteps,
    List.length_cons, List.length_nil, Aff.eval, Nat.one_mul, Nat.div_one]
  norm_num
  (clear * - t tab sd; omega)

theorem sizeIR_chainIR (pL : ℕ) (N : ℕ) (tab : List Word) (sd : XIR) :
    sizeIR (chainIR pL N tab sd) = 302 + 10 * tab.length + sizeIR sd := by
  simp only [chainIR, cntIR, cntBody, readAt, wordIR, lenIR, qryIR, Lvm.X.qryIR, fixIR, fixPs, valPs, cmpPs, ansIR, ansPs, setSPs, lastIR,
    recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext, ceil8Ps, startPs, sizeIR, size_storesIR, blkSteps, List.length_cons,
    List.length_nil, List.length_append]
  norm_num
  (clear * - tab sd; omega)

theorem outs_chainIR (pL : ℕ) (N t : ℕ) (tab : List Word) {sd : XIR} (hsd : outs sd t = 0) :
    outs (chainIR pL N tab sd) t = 0 := by
  simp [chainIR, cntIR, cntBody, readAt, wordIR, lenIR, qryIR, Lvm.X.qryIR, fixIR, fixPs, valPs, cmpPs, ansIR, lastIR, recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext,
    outs, outs_storesIR, hsd]

/-! ## The loop bounds -/

theorem noLoopT_wordIR (N : ℕ) : NoLoopT (wordIR N) := by
  simp [wordIR, lenIR, qryIR, Lvm.X.qryIR, fixIR, ansIR, lastIR, recIR, recPre, st4IR, nextIR, nextPre, stNext,
    NoLoopT]

/-- **The chain's loop bounds** on every SNARK tape: the walk's count is `|L| ≤ t/5`, the scan's
is the log's word count `≤ t`. -/
theorem safe_chainIR {pL : ℕ} (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (N : ℕ)
    (tab : List Word) {sd : XIR} (hsd : NoLoopT sd) (hwf : WF sd) (hw : ¬ Writes sd rCn5) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length (chainIR pL N tab sd) := by
  set I := (extractorInput c π L).toArray
  have hc : Safe I (extractorInput c π L).length (cntIR pL) :=
    safe_cntIR pL (by have := tape_entries_end4 c π L hs; (clear * - ht this; omega)) (tape_count_le4 c π L hs ht)
  refine .loopT (.seq hc (.seq (safe_of_noLoopT (noLoopT_storesIR _ _)) (.seq (safe_of_noLoopT hsd)
    (.blk _)))) (fun s hM => ?_) (safe_of_noLoopT (noLoopT_wordIR N))
  rw [semXIR_seq, semXIR_seq, semXIR_seq]
  have hM1 := inv_sem I (wf_cntIR pL) hM
  have c1 := cnt_sem c π L hs hq ht s hM
  generalize semXIR I (cntIR pL) s = s1 at hM1 c1
  have hM2 := inv_sem I (wf_storesIR chB tab) hM1
  have c2 := frame I (storesIR chB tab) s1 (wf_storesIR _ _) hM1 rCn5 (by decide)
    (lo_free_storesIR _ _ _ (by decide) (by decide) (by decide))
  generalize semXIR I (storesIR chB tab) s1 = s2 at hM2 c2
  have c3 := frame I sd s2 hwf hM2 rCn5 (by decide) hw
  have hM3 := inv_sem I hwf hM2
  generalize semXIR I sd s2 = s3 at hM3 c3
  have c4 := frame I (.blk (startPs pL)) s3 (by simp [WF, startPs, Prim.dst, rWp, rEo, rPi, rTl, rTh,
    rTo, rMt]) hM3 rCn5 (by decide) (by simp [Writes, startPs, Prim.dst, rCn5, rWp, rEo, rPi, rTl,
    rTh, rTo, rMt])
  have hw := wordsOf_le c π L hs
  have := tape_entries_end4 c π L hs
  rw [c4, c3, c2, c1, toNat_toWord (by (clear * - ht hw; omega))]
  simp only [Aff.eval, Nat.zero_add, Nat.one_mul, Nat.div_one]
  (clear * - hw; omega)

end Lvm.X.N
