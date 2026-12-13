import Transform26
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000
namespace Wide.Priced
open RecursionFast Finset Lvm.Nb Lvm.X Lvm6.Subfield32
attribute [local irreducible] entryK storeM
variable {N : ℕ}

def loadIndex : XIR := .blk [.const uX 511, .op .and rBs rQ uX, .op .shr uX rQ fU,
    .op .mul uX uX fW, .op .shl rBs rBs uX]
def advance : XIR := .blk [.op .add rQ rQ cOne, .op .add rA0 rA0 cOne]
def entryIndex (q : ℕ) := (q % 512) * 2^(q/512 * 9)

theorem bound_index {q : ℕ} (hq : q < 1536) : entryIndex q < 2^64 := by
  unfold entryIndex
  have hu : q / 512 ≤ 2 := by omega
  interval_cases h : q / 512 <;> norm_num <;> omega

theorem wfLoad : WF loadIndex := by simp +decide [loadIndex, WF, Prim.dst, rBs, uX]
theorem wfAdvance : WF advance := by simp +decide [advance, WF, Prim.dst, rQ, rA0]
theorem wfOne (N : ℕ) : WF (fillOne N) := ⟨wfLoad, wf_alphaNIR N, by change rA0 ≠ cTmp; decide, wfAdvance⟩

theorem index_read (I : Array Word) (s : St) (hm : Inv s.M) {q : ℕ} (hq : q < 1536)
    (hQ : rd s.M rQ = toWord q) (hU : rd s.M fU = toWord 9) (hW : rd s.M fW = toWord 9) :
    rd (semXIR I loadIndex s).M rBs = toWord (entryIndex q) := by
  have hs := hm.1
  simp only [regs] at hs
  simp only [loadIndex, semXIR, runPrims, List.foldl, Prim.run]
  simp (disch := first | decide | (simp only [size_set, rBs, uX]; clear * - hs; omega)) only
    [rd_set_self, rd_set_ne]
  rw [hQ, hU, hW, show (511 : Word) = toWord 511 from rfl,
    and_mask_toWord (k := 9) (by omega) (by decide) (by decide),
    shr_toWord (by omega) (by decide), mul_toWord, show (2:ℕ)^9 = 512 from rfl,
    shl_toWord (by omega) (bound_index hq)]
  rfl

theorem one_read (I : Array Word) (s : St) (hm : Inv s.M) (hn : N ≤ 27) {q ta a v : ℕ}
    (hq : q < 1536) (hta : regs ≤ ta) (ht : ta + N < 2^64)
    (ha : regs ≤ a) (ha2 : a < 2^64) (haz : a < s.M.size)
    (hQ : rd s.M rQ = toWord q) (hU : rd s.M fU = toWord 9) (hW : rd s.M fW = toWord 9)
    (hTr : rd s.M rTr = toWord ta) (hA : rd s.M rA0 = toWord a)
    (hT : ∀ i < N, rdK s.M (ta + i) = (wRow point N v).getD i 0) :
    rdK (semXIR I (fillOne N) s).M a = wAt point N v (entryIndex q) ∧
    rd (semXIR I (fillOne N) s).M rA0 = toWord (a+1) ∧
    rd (semXIR I (fillOne N) s).M rQ = toWord (q+1) ∧
    (∀ x, regs ≤ x → x ≠ a → rd (semXIR I (fillOne N) s).M x = rd s.M x) := by
  have bs := index_read I s hm hq hQ hU hW
  have m1 := inv_sem I wfLoad hm
  have z1 := size_sem I loadIndex s
  have hr1 := hframe I loadIndex s (by simp +decide [loadIndex, Lo, Prim.dst, regs, rBs, uX])
  have nl : ∀ r, (r = rA0 ∨ r = rTr ∨ r = rQ) → rd (semXIR I loadIndex s).M r = rd s.M r :=
    fun r h => frame I _ s wfLoad hm _ (by rcases h with rfl | rfl | rfl <;> decide)
      (by rcases h with rfl | rfl | rfl <;> simp +decide [loadIndex, Writes, Prim.dst, uX, rBs, rA0, rTr, rQ])
  have eq : fillOne N = .seq loadIndex (.seq (alphaNIR N) (.seq (.store rA0 fAl) advance)) := rfl
  rw [eq, semXIR_seq]
  generalize semXIR I loadIndex s = s1 at bs m1 z1 hr1 nl
  have tr := (nl _ (.inr (.inl rfl))).trans hTr
  have val := alphaNIR_sem I s1 m1 (N:=N) (T:=fun i => (wRow point N v).getD i 0)
    (by omega) (bound_index hq) hta ht bs tr (fun i hi => by
      rw [← hT i hi]; exact rdK_eq (hr1 _ (by omega)))
  have m2 := inv_sem I (wf_alphaNIR N) m1
  have z2 := size_sem I (alphaNIR N) s1
  have hr2 := hframeK I _ s1 (loK_alphaNIR (N:=N))
  have nr : ∀ r, (r = rA0 ∨ r = rQ) → rd (semXIR I (alphaNIR N) s1).M r = rd s1.M r :=
    fun r h => frame I _ s1 (wf_alphaNIR N) m1 _ (by rcases h with rfl | rfl <;> decide)
      (by rcases h with rfl | rfl <;> simp +decide [alphaNIR, alphaBody, Writes, Prim.dst, rBit, uT1,
        rTa, fG, fAl, uI, rN2, rC2, cTmp, rA0, rQ])
  rw [semXIR_seq]
  generalize semXIR I (alphaNIR N) s1 = s2 at val m2 z2 hr2 nr
  have a2 := (nr _ (.inl rfl)).trans ((nl _ (.inl rfl)).trans hA)
  have q2 := (nr _ (.inr rfl)).trans ((nl _ (.inr (.inr rfl))).trans hQ)
  obtain ⟨hit, miss, m3⟩ := store_sem I s2 m2 (p:=rA0) (v:=fAl) (by decide) (by decide) a2 ha ha2 (by omega)
  rw [semXIR_seq]
  generalize semXIR I (.store rA0 fAl) s2 = s3 at hit miss m3
  have hh := hframe I advance s3 (by simp +decide [advance, Lo, Prim.dst, regs, rQ, rA0])
  have a3 := (miss rA0 (by simp only [rA0,regs] at *; clear * - ha; omega) (by decide)).trans a2
  have q3 := (miss rQ (by simp only [rQ,regs] at *; clear * - ha; omega) (by decide)).trans q2
  have hs := m3.1
  have one : rd s3.M cOne = 1 := m3.2 0 (by decide)
  simp only [regs] at hs
  refine ⟨?_, ?_, ?_, fun x hx hxa => ?_⟩
  · rw [rdK_eq (hh a ha), rdK_eq hit]; exact val
  · simp only [advance, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set,rA0,rQ]; clear * - hs; omega)) only [rd_set_self, rd_set_ne]
    rw [a3, one, add_one_toWord]
  · simp only [advance, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set,rA0,rQ]; clear * - hs; omega)) only [rd_set_self, rd_set_ne]
    rw [q3, one, add_one_toWord]
  · rw [hh x hx, miss x hxa (by simp only [cTmp,regs] at *; clear * - hx; omega), hr2 _ hx, hr1 _ hx]
end Wide.Priced
