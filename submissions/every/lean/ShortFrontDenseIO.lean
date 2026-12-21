import ShortFrontMachine

namespace ShortFrontAligned
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X

/-- The virtual tape differs from the physical tape only inside the restored
prefix. All untrusted log lengths, query words and answers remain physical. -/
def DenseTape (physical virtual : Array Word) (s : St) : Prop :=
  ∀ a : Word, virtual.getD a.toNat 0 =
    if 5 ≤ a.toNat ∧ a.toNat < 5 + denseWords then
      Lvm.X.rd s.M (denseBase + (a.toNat - 5))
    else physical.getD a.toNat 0

def DenseScratchZero (s : St) : Prop :=
  Lvm.X.rd s.M rDensePos = 0 ∧ Lvm.X.rd s.M rDenseTmp = 0 ∧ Lvm.X.rd s.M rDenseAux = 0

def separate (d : Nat) : Prop := d ≠ rDensePos ∧ d ≠ rDenseTmp ∧ d ≠ rDenseAux

theorem wf_denseInput (d a : Nat) (hd : 4 ≤ d) : WF (denseInput d a) := by
  simp +decide [denseInput, WF, Prim.dst, rDensePos, rDenseTmp, rDenseAux, hd]

theorem out_denseInput (d a t : Nat) : outs (denseInput d a) t = 0 := rfl

theorem noLoop_denseInput (d a : Nat) : NoLoopT (denseInput d a) := by
  simp [denseInput, NoLoopT]

theorem cost_denseInput (d a t : Nat) : cost (denseInput d a) t ≤ 20 := by
  simp [denseInput, cost, blkSteps]

theorem logical_address (a : Word) :
    (a - 5).toNat < denseWords ↔ 5 ≤ a.toNat ∧ a.toNat < 5 + denseWords := by
  rw [BitVec.toNat_sub]
  have hRange := UInt64.toNat_lt (UInt64.ofNat a.toNat)
  change (2^64 - 5 + a.toNat) % 2^64 < denseWords ↔ _
  have hUpper := a.isLt
  simp only [denseWords, logicalFront] at *
  by_cases hLow : 5 ≤ a.toNat
  · have cut : 2^64 - 5 + a.toNat = 2^64 + (a.toNat - 5) := by omega
    rw [cut, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), and_iff_right hLow]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

def setScratch (M : Mem) (p q r : Word) : Mem :=
  ((M.setIfInBounds rDensePos p).setIfInBounds rDenseTmp q).setIfInBounds rDenseAux r

@[simp] theorem size_setScratch (M : Mem) (p q r : Word) : (setScratch M p q r).size = M.size := by
  simp [setScratch]

theorem rd_setScratch_other (M : Mem) (p q r : Word) (i : Nat) (h : separate i) :
    Lvm.X.rd (setScratch M p q r) i = Lvm.X.rd M i := by
  rcases h with ⟨hi, hj, hk⟩
  simp only [setScratch, rd_set_ne (Ne.symm hi), rd_set_ne (Ne.symm hj), rd_set_ne (Ne.symm hk)]

theorem scratch_reset (M : Mem) (h : DenseScratchZero ⟨M, #[]⟩) (p q r : Word) :
    setScratch (setScratch M p q r) 0 0 0 = M := by
  apply Array.ext
  · simp
  · intro j hL hR
    have same : ∀ j, Lvm.X.rd (setScratch (setScratch M p q r) 0 0 0) j = Lvm.X.rd M j := by
      intro j
      rcases h with ⟨hp, hq, hr⟩
      change Lvm.X.rd M rDensePos = 0 at hp
      change Lvm.X.rd M rDenseTmp = 0 at hq
      change Lvm.X.rd M rDenseAux = 0 at hr
      by_cases h1 : j = rDensePos
      · subst j
        have zero : Lvm.X.rd M 212 = 0 := hp
        by_cases fit : 212 < M.size <;>
          simp [setScratch, rd_set, size_set, rDensePos, rDenseTmp, rDenseAux, fit, zero]
      by_cases h2 : j = rDenseTmp
      · subst j
        have zero : Lvm.X.rd M 213 = 0 := hq
        by_cases fit : 213 < M.size <;>
          simp [setScratch, rd_set, size_set, rDensePos, rDenseTmp, rDenseAux, fit, zero]
      by_cases h3 : j = rDenseAux
      · subst j
        have zero : Lvm.X.rd M 214 = 0 := hr
        by_cases fit : 214 < M.size <;>
          simp [setScratch, rd_set, size_set, rDensePos, rDenseTmp, rDenseAux, fit, zero]
      · rw [rd_setScratch_other _ _ _ _ _ ⟨h1, h2, h3⟩, rd_setScratch_other _ _ _ _ _ ⟨h1, h2, h3⟩]
    simpa only [Lvm.X.rd, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hL,
      Array.getElem?_eq_getElem hR, Option.getD_some] using same j

theorem DenseTape.transfer {physical virtual : Array Word} {a b : St}
    (h : DenseTape physical virtual a)
    (keep : ∀ j < denseWords, Lvm.X.rd b.M (denseBase + j) = Lvm.X.rd a.M (denseBase + j)) :
    DenseTape physical virtual b := by
  intro address
  rw [h address]
  split
  · rename_i fit
    rw [keep _ (by omega)]
  · rfl

theorem mem_eq_of_reads {A B : Mem} (size : A.size = B.size)
    (same : ∀ i, Lvm.X.rd A i = Lvm.X.rd B i) : A = B := by
  apply Array.ext
  · exact size
  · intro i ha hb
    simpa only [Lvm.X.rd, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha,
      Array.getElem?_eq_getElem hb, Option.getD_some] using same i

theorem setScratch_comm_write (M : Mem) (p q r : Word) (d : Nat) (w : Word) (hd : separate d) :
    setScratch (M.setIfInBounds d w) p q r = (setScratch M p q r).setIfInBounds d w := by
  apply mem_eq_of_reads (by simp)
  intro i
  by_cases he : i = d
  · subst i
    rw [rd_setScratch_other _ _ _ _ _ hd]
    simp only [rd_set, size_setScratch, rd_setScratch_other _ _ _ _ _ hd]
  · rw [rd_set_ne (Ne.symm he)]
    simp only [setScratch, rd_set, size_set]
    split <;> simp only [Ne.symm he, false_and, ite_false]

private theorem nat_registers (s : St) (h : Inv s.M) :
    rDensePos < s.M.size ∧ rDenseTmp < s.M.size ∧ rDenseAux < s.M.size := by
  have hSz := h.1
  change 256 ≤ s.M.size at hSz
  unfold rDensePos rDenseTmp rDenseAux
  omega

theorem dense_prepare (physical : Array Word) (s : St) (a : Nat) (hInv : Inv s.M)
    (ha : separate a) (hz : DenseScratchZero s) :
    let j := Lvm.X.rd s.M a - 5
    let flag := XOp.ltu.eval j (toWord denseWords)
    semXIR physical (.blk [.const rDenseTmp 5, .op .sub rDensePos a rDenseTmp,
      .const rDenseTmp (toWord denseWords), .op .ltu rDenseTmp rDensePos rDenseTmp]) s =
      ⟨setScratch s.M j flag 0, s.o⟩ := by
  obtain ⟨hPos, hTmp, hAux⟩ := nat_registers s hInv
  obtain ⟨hApos, hAtmp, hAaux⟩ := ha
  have hPt : rDensePos ≠ rDenseTmp := by decide
  have hTp : rDenseTmp ≠ rDensePos := by decide
  have hAT : rDenseAux ≠ rDenseTmp := by decide
  have hAP : rDenseAux ≠ rDensePos := by decide
  have hPA : rDensePos ≠ rDenseAux := by decide
  have hTA : rDenseTmp ≠ rDenseAux := by decide
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run, size_set,
    rd_set_ne, Ne.symm hAtmp, hTp, hPt, hAT, hAP, hPA, hTA, rd_set_self hTmp,
    rd_set_self hPos, XOp.eval, St.mk.injEq]
  change _ = setScratch s.M _ _ _ ∧ _
  constructor
  · apply mem_eq_of_reads (by simp)
    intro i
    have hzA := hz.2.2
    by_cases hs1 : i = rDensePos
    · subst i
      simp [setScratch, hPos, hTmp, hAux, hPt, hTp, hAT, hAP, hPA, hTA, XOp.eval, rd_set_ne (Ne.symm hAtmp)]
    by_cases hs2 : i = rDenseTmp
    · subst i
      simp [setScratch, hPos, hTmp, hAux, hPt, hTp, hAT, hAP, hPA, hTA, XOp.eval, rd_set_ne (Ne.symm hAtmp)]
    by_cases hs3 : i = rDenseAux
    · subst i
      simp [setScratch, hPos, hTmp, hAux, hPt, hTp, hAT, hAP, hPA, hTA, hzA, XOp.eval]
    · simp [setScratch, rd_set_ne (Ne.symm hs1), rd_set_ne (Ne.symm hs2), rd_set_ne (Ne.symm hs3)]
  · trivial

theorem read_scratch_pos (M : Mem) (p q r : Word) (fit : rDensePos < M.size) :
    Lvm.X.rd (setScratch M p q r) rDensePos = p := by
  unfold setScratch
  rw [rd_set_ne (by decide : rDenseAux ≠ rDensePos), rd_set_ne (by decide : rDenseTmp ≠ rDensePos),
    rd_set_self fit]

theorem read_scratch_tmp (M : Mem) (p q r : Word) (fit : rDenseTmp < M.size) :
    Lvm.X.rd (setScratch M p q r) rDenseTmp = q := by
  unfold setScratch
  rw [rd_set_ne (by decide : rDenseAux ≠ rDenseTmp), rd_set_self (by simpa using fit)]

theorem scratch_stays_zero (M : Mem) (d : Nat) (w : Word) (z : DenseScratchZero ⟨M, #[]⟩)
    (dSeparate : separate d) : DenseScratchZero ⟨M.setIfInBounds d w, #[]⟩ := by
  rcases dSeparate with ⟨hp, hq, hr⟩
  unfold DenseScratchZero at z ⊢
  simpa only [rd_set_ne hp, rd_set_ne hq, rd_set_ne hr] using z

theorem reset_after_write (M : Mem) (d : Nat) (w p q r : Word) (z : DenseScratchZero ⟨M, #[]⟩)
    (hd : separate d) :
    setScratch ((setScratch M p q r).setIfInBounds d w) 0 0 0 = M.setIfInBounds d w := by
  rw [← setScratch_comm_write M p q r d w hd]
  exact scratch_reset _ (scratch_stays_zero M d w z hd) p q r

theorem offset_base_value (j : Word) (fit : j.toNat < denseWords) :
    (j + toWord denseBase).toNat = denseBase + j.toNat := by
  rw [BitVec.toNat_add, toNat_toWord (by decide), Nat.mod_eq_of_lt]
  · omega
  · change j.toNat + 33488896 < 2^64
    change j.toNat < 11819 at fit
    omega

theorem address_index (address : Word) (h : 5 ≤ address.toNat) :
    (address - 5).toNat = address.toNat - 5 := by
  rw [BitVec.toNat_sub]
  change (2^64 - 5 + address.toNat) % 2^64 = _
  have adjust : 2^64 - 5 + address.toNat = 2^64 + (address.toNat - 5) := by omega
  have top := address.isLt
  rw [adjust, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem reset_blocks (I : Array Word) (s : St) :
    semXIR I (.blk [.const rDensePos 0, .const rDenseTmp 0, .const rDenseAux 0]) s =
      ⟨setScratch s.M 0 0 0, s.o⟩ := rfl

private theorem select_scratch (M : Mem) (p q r x y : Word) :
    ((setScratch M p q r).setIfInBounds rDenseAux y).setIfInBounds rDensePos x =
      setScratch M x q y := by
  apply mem_eq_of_reads (by simp)
  intro i
  by_cases hp : i = rDensePos
  · subst i
    by_cases fit : 212 < M.size <;> simp [setScratch, rd_set, rDensePos, rDenseTmp, rDenseAux, fit]
  by_cases hq : i = rDenseTmp
  · subst i
    simp [setScratch, rd_set, rDensePos, rDenseTmp, rDenseAux]
  by_cases hr : i = rDenseAux
  · subst i
    simp [setScratch, rd_set, rDensePos, rDenseTmp, rDenseAux]
  · simp [setScratch, rd_set, Ne.symm hp, Ne.symm hq, Ne.symm hr]

theorem dense_load (I : Array Word) (s : St) (j : Word) (d : Nat)
    (hInv : Inv s.M) (hIdx : j.toNat < denseWords) :
    semXIR I (.seq (.blk [.const rDenseAux (toWord denseBase), .op .add rDensePos rDensePos rDenseAux])
      (.load d rDensePos)) ⟨setScratch s.M j 1 0, s.o⟩ =
      ⟨(setScratch s.M (j + toWord denseBase) 1 (toWord denseBase)).setIfInBounds
        d (Lvm.X.rd s.M (denseBase + j.toNat)), s.o⟩ := by
  obtain ⟨hPos, hTmp, hAux⟩ := nat_registers s hInv
  have hsep : separate (denseBase + j.toNat) := by
    unfold separate rDensePos rDenseTmp rDenseAux denseBase
    omega
  simp only [semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run,
    rd_set_ne (show rDenseAux ≠ rDensePos by decide), read_scratch_pos _ _ _ _ hPos,
    rd_set_self (show rDenseAux < (setScratch s.M j 1 0).size by simpa using hAux), XOp.eval,
    select_scratch]
  rw [offset_base_value _ hIdx,
    rd_setScratch_other _ _ _ _ _ hsep]

theorem denseInput_exact (physical virtual : Array Word) (s : St) (d a : Nat)
    (hInv : Inv s.M) (hTape : DenseTape physical virtual s) (hZero : DenseScratchZero s)
    (hd : separate d) (ha : separate a) :
    semXIR physical (denseInput d a) s = semXIR virtual (.input d a) s := by
  let address := Lvm.X.rd s.M a
  let j := address - 5
  have hj : j.toNat < denseWords ↔ 5 ≤ address.toNat ∧ address.toNat < 5 + denseWords :=
    logical_address address
  obtain ⟨hPos, hTmp, hAux⟩ := nat_registers s hInv
  have flag : XOp.ltu.eval j (toWord denseWords) = if j.toNat < denseWords then 1 else 0 := by
    simp only [XOp.eval, BitVec.lt_def, toNat_toWord (by decide : denseWords < 2^64)]
  unfold denseInput
  rw [semXIR_seq, dense_prepare physical s a hInv ha hZero]
  change semXIR physical _ ⟨setScratch s.M j (XOp.ltu.eval j (toWord denseWords)) 0, s.o⟩ = _
  rw [flag]
  by_cases fits : j.toNat < denseWords
  · rw [if_pos fits, semXIR_seq, semXIR_ite, read_scratch_tmp _ _ _ _ hTmp,
      if_neg (by decide : (1 : Word) ≠ 0), dense_load physical s j d hInv fits, reset_blocks]
    simp only [reset_after_write s.M d _ _ _ _ hZero hd, semXIR]
    have hFit := hj.mp fits
    rw [show Lvm.X.rd s.M a = address from rfl, hTape address, if_pos hFit, address_index address hFit.1]
  · rw [if_neg fits, semXIR_seq, semXIR_ite, read_scratch_tmp _ _ _ _ hTmp, if_pos rfl, reset_blocks]
    simp only [semXIR, rd_setScratch_other _ _ _ _ _ ha]
    rw [reset_after_write s.M d _ _ _ _ hZero hd]
    have hn : ¬ (5 ≤ address.toNat ∧ address.toNat < 5 + denseWords) := fun h => fits (hj.mpr h)
    rw [show Lvm.X.rd s.M a = address from rfl, hTape address, if_neg hn]

end ShortFrontAligned
