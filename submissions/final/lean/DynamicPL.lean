-- Dynamic range check `inRangeBCIR` (`lo ≤ I[4] ≤ hi` into `rIsSz`) used by the 3-format
-- compact extractor dispatch (`elseBC4` in `CompactBCert.lean`).
import BipartiteRead
import ShortFrontBMachine

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6

/-- Check `lo ≤ I[4] ∧ I[4] ≤ hi` into `rIsSz` (`1` if in range, `0` otherwise). -/
def inRangeBCIR (lo hi : ℕ) : XIR :=
  .seq (readAt rLen 4)
    (.blk [.const rB0 (toWord lo), .op .ltu rB0 rLen rB0,
           .const rA (toWord hi), .op .ltu rA rA rLen,
           .op .or rIsSz rB0 rA,
           .const rB0 1, .op .xor rIsSz rIsSz rB0])

theorem wf_inRangeBCIR (lo hi : ℕ) : WF (inRangeBCIR lo hi) := by
  simp +decide [inRangeBCIR, readAt, WF, Prim.dst, rLen, rB0, rA, rIsSz]

theorem lo_inRangeBCIR (lo hi : ℕ) : Lo (inRangeBCIR lo hi) := by
  simp +decide [inRangeBCIR, readAt, Lo, Prim.dst, rLen, rB0, rA, rIsSz, regs]

theorem noLoopT_inRangeBCIR (lo hi : ℕ) : NoLoopT (inRangeBCIR lo hi) := by
  simp [inRangeBCIR, readAt, NoLoopT]

theorem outs_inRangeBCIR (lo hi t : ℕ) : outs (inRangeBCIR lo hi) t = 0 := by
  simp [inRangeBCIR, readAt, outs]

theorem hasOut_inRangeBCIR (lo hi : ℕ) : hasOut (inRangeBCIR lo hi) = false := by
  simp [inRangeBCIR, readAt, hasOut]

theorem sizeIR_inRangeBCIR (lo hi : ℕ) : sizeIR (inRangeBCIR lo hi) = 17 := by
  simp [inRangeBCIR, readAt, sizeIR, blkSteps]

theorem cost_inRangeBCIR (lo hi t : ℕ) : cost (inRangeBCIR lo hi) t = 17 := by
  simp [inRangeBCIR, readAt, cost, blkSteps]

private theorem runPrims_cons (p : Prim) (ps : List Prim) (M : Mem) :
    runPrims (p :: ps) M = runPrims ps (p.run M) := rfl

private theorem runPrims_nil (M : Mem) : runPrims [] M = M := rfl

theorem inRangeBCIR_sem (lo hi : ℕ) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64)
    (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {n : ℕ} (h4 : I.getD 4 0 = toWord n) (hn : n < 2 ^ 64) :
    rd (semXIR I (inRangeBCIR lo hi) s).M rIsSz = (if lo ≤ n ∧ n ≤ hi then 1 else 0) ∧
    (semXIR I (inRangeBCIR lo hi) s).o = s.o ∧
    ∀ y, regs ≤ y → rd (semXIR I (inRangeBCIR lo hi) s).M y = rd s.M y := by
  refine ⟨?_, sem_o _ _ _ (hasOut_inRangeBCIR lo hi), hframe I _ s (lo_inRangeBCIR lo hi)⟩
  have hs := hM.1; simp only [regs] at hs
  have hrA : rA < s.M.size := by simp only [rA]; omega
  have hrL : rLen < s.M.size := by simp only [rLen]; omega
  have hrB : rB0 < s.M.size := by simp only [rB0]; omega
  have hrS : rIsSz < s.M.size := by simp only [rIsSz]; omega
  rw [inRangeBCIR, semXIR_seq, readAt, semXIR_seq]
  have hStep0 : semXIR I (.input rLen rA) (semXIR I (.blk [.const rA (BitVec.ofNat 64 4)]) s) =
      ⟨(s.M.setIfInBounds rA (BitVec.ofNat 64 4)).setIfInBounds rLen (toWord n), s.o⟩ := by
    simp only [semXIR, runPrims_cons, runPrims_nil, Prim.run]
    rw [rd_set_self hrA, show (BitVec.ofNat 64 4).toNat = 4 from rfl, h4]
  rw [hStep0]
  set M2 := (s.M.setIfInBounds rA (BitVec.ofNat 64 4)).setIfInBounds rLen (toWord n)
  have hsz2 : M2.size = s.M.size := by simp [M2]
  have hM2_L : rd M2 rLen = toWord n := rd_set_self (by simp [hrL])
  simp only [semXIR]
  rw [runPrims_cons, Prim.run]
  set M3 := M2.setIfInBounds rB0 (toWord lo)
  have h3L : rd M3 rLen = toWord n := by rw [rd_set_ne (by decide), hM2_L]
  have h3B : rd M3 rB0 = toWord lo := rd_set_self (by simp [hsz2, hrB])
  rw [runPrims_cons, Prim.run, h3L, h3B]
  have hltLo : XOp.ltu.eval (toWord n) (toWord lo) = if n < lo then 1 else 0 := by
    simp only [XOp.eval, BitVec.lt_def, toNat_toWord hn, toNat_toWord hlo]
  rw [hltLo]
  set M4 := M3.setIfInBounds rB0 (if n < lo then 1 else 0)
  have h4L : rd M4 rLen = toWord n := by rw [rd_set_ne (by decide), h3L]
  have h4B : rd M4 rB0 = if n < lo then 1 else 0 := rd_set_self (by simp [M3, hsz2, hrB])
  rw [runPrims_cons, Prim.run]
  set M5 := M4.setIfInBounds rA (toWord hi)
  have h5L : rd M5 rLen = toWord n := by rw [rd_set_ne (by decide), h4L]
  have h5B : rd M5 rB0 = if n < lo then 1 else 0 := by rw [rd_set_ne (by decide), h4B]
  have h5A : rd M5 rA = toWord hi := rd_set_self (by simp [M4, M3, hsz2, hrA])
  rw [runPrims_cons, Prim.run, h5A, h5L]
  have hltHi : XOp.ltu.eval (toWord hi) (toWord n) = if hi < n then 1 else 0 := by
    simp only [XOp.eval, BitVec.lt_def, toNat_toWord hhi, toNat_toWord hn]
  rw [hltHi]
  set M6 := M5.setIfInBounds rA (if hi < n then 1 else 0)
  have h6B : rd M6 rB0 = if n < lo then 1 else 0 := by rw [rd_set_ne (by decide), h5B]
  have h6A : rd M6 rA = if hi < n then 1 else 0 := rd_set_self (by simp [M5, M4, M3, hsz2, hrA])
  rw [runPrims_cons, Prim.run, h6B, h6A]
  have hOr : XOp.or.eval (if n < lo then 1 else 0) (if hi < n then 1 else 0) = if n < lo ∨ hi < n then 1 else 0 := by
    by_cases a : n < lo <;> by_cases b : hi < n <;> simp [a, b, XOp.eval]
  rw [hOr]
  set M7 := M6.setIfInBounds rIsSz (if n < lo ∨ hi < n then 1 else 0)
  have h7S : rd M7 rIsSz = if n < lo ∨ hi < n then 1 else 0 := rd_set_self (by simp [M6, M5, M4, M3, hsz2, hrS])
  rw [runPrims_cons, Prim.run]
  set M8 := M7.setIfInBounds rB0 1
  have h8S : rd M8 rIsSz = if n < lo ∨ hi < n then 1 else 0 := by rw [rd_set_ne (by decide), h7S]
  have h8B : rd M8 rB0 = 1 := rd_set_self (by simp [M7, M6, M5, M4, M3, hsz2, hrB])
  rw [runPrims_cons, Prim.run, h8S, h8B, runPrims_nil]
  rw [rd_set_self (by simp [M8, M7, M6, M5, M4, M3, hsz2, hrS])]
  by_cases hR : lo ≤ n ∧ n ≤ hi
  · rw [ite_eq_left hR, ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right hR, ite_eq_left (by omega)]; rfl

end Lvm6.CompactB
