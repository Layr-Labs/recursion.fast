import PackedBundle0318

-- #901 CombinedCert, with the virtual tape extended through the last fold.
namespace Lvm6.Balanced.Dense
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open Lvm6.CompactB (DenseScratchZero address_index boundsOk_of_noLoopT' denseBase
  denseRegion_high last_pred_zero loadPL loadPL_eq_const_val mem_eq_of_reads
  noLoop_loadPL noLoop_startDyn noTape_ans noTape_stores pLSlot
  rDenseAux rDensePos rDenseTmp rd_setScratch_other read_scratch_pos
  read_scratch_tmp reset_after_write sem_other_tape separate setScratch
  startDyn tape_length_eq wf_loadPL wf_startDyn)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

abbrev denseWordsB : Nat := 2283
abbrev logicalFrontB : Nat := 18264

/-- Redirect tape reads in `[5, 5 + denseWordsB)` to RAM `[denseBase, denseBase + denseWordsB)`. -/
def denseInput (dst addr : Nat) : XIR :=
  .seq (.blk [.const rDenseTmp 5, .op .sub rDensePos addr rDenseTmp,
      .const rDenseTmp (toWord denseWordsB), .op .ltu rDenseTmp rDensePos rDenseTmp])
    (.seq (.ite rDenseTmp
      (.seq (.blk [.const rDenseAux (toWord denseBase), .op .add rDensePos rDensePos rDenseAux])
        (.load dst rDensePos))
      (.input dst addr))
      (.blk [.const rDensePos 0, .const rDenseTmp 0, .const rDenseAux 0]))

def denseQuery : XIR :=
  .seq (.blk [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh])
    (.seq (.ite rZ (.seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) (.load rE rAd4))
        (.seq (.blk [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]) (denseInput rE rAd4)))
      (.blk [.op .eq rZ rWd rE, .op .and rMt rMt rZ, .op .add rEo rEo cOne]))

def denseWord (N : Nat) : XIR :=
  .seq (denseInput rWd rWp) (.seq (.blk [.const rKd 0, .op .eq rZ rEo rKd])
    (.seq (.ite rZ lenIR (.seq (.blk [.op .ltu rZ rQw rEo]) (.ite rZ (ansIR N) denseQuery)))
      (.blk [.op .add rWp rWp cOne])))

def denseCntBody : XIR :=
  .seq (denseInput rQL rP) (.blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5,
    .op .add rP rP rKc]))

theorem wf_denseInput (d a : Nat) (hd : 4 ≤ d) : WF (denseInput d a) := by
  simp +decide [denseInput, WF, Prim.dst, rDensePos, rDenseTmp, rDenseAux, hd]

theorem noLoop_denseInput (d a : Nat) : NoLoopT (denseInput d a) := by
  simp [denseInput, NoLoopT]

theorem wf_denseCntBody : WF denseCntBody :=
  ⟨wf_denseInput _ _ (by decide), by simp +decide [WF]⟩

theorem wf_denseWord (N : Nat) : WF (denseWord N) := by
  simp +decide [denseWord, denseQuery, denseInput, lenIR, ansIR, ansPs, setSPs, lastIR,
    recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext, ceil8Ps, WF, Prim.dst,
    rWd, rWp, rEo, rQw, rMt, rTl, rTh, rTo, rPi, rZ, rKj, rAd4, rE, rS0,
    rS1, rS2, rS3, rKd, rMk5, rKc, rT2, rDensePos, rDenseTmp, rDenseAux]

theorem not_writes_denseWord_rCC (N : Nat) : ¬ Writes (denseWord N) Lvm.X.rCC := by
  simp +decide [denseWord, denseQuery, denseInput, lenIR, ansIR, ansPs, setSPs, lastIR,
    recIR, recPre, recPs, st4IR, nextIR, nextPre, nextPs, stNext, ceil8Ps, Writes, Prim.dst,
    rWd, rWp, rEo, rQw, rMt, rTl, rTh, rTo, rPi, rZ, rKj, rAd4, rE, rS0, rS1,
    rS2, rS3, rKd, rMk5, rKc, rT2, Lvm.X.rCC, rDensePos, rDenseTmp, rDenseAux]

private theorem denseStores_noOut : ∀ (b : ℕ) (ws : List Word), hasOut (storesIR b ws) = false
  | _, [] => rfl
  | b, _ :: ws => by simp only [storesIR, hasOut, denseStores_noOut (b + 1) ws, Bool.or_false]

def DenseTape (physical virtual : Array Word) (s : St) : Prop :=
  ∀ a : Word, virtual.getD a.toNat 0 =
    if 5 ≤ a.toNat ∧ a.toNat < 5 + denseWordsB then
      Lvm.X.rd s.M (denseBase + (a.toNat - 5))
    else physical.getD a.toNat 0

theorem logical_address (a : Word) :
    (a - 5).toNat < denseWordsB ↔ 5 ≤ a.toNat ∧ a.toNat < 5 + denseWordsB := by
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 5 + a.toNat) % 2 ^ 64 < denseWordsB ↔ _
  have hUpper := a.isLt
  simp only [denseWordsB] at *
  by_cases hLow : 5 ≤ a.toNat
  · have cut : 2 ^ 64 - 5 + a.toNat = 2 ^ 64 + (a.toNat - 5) := by omega
    rw [cut, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), and_iff_right hLow]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem DenseTape.transfer {physical virtual : Array Word} {a b : St}
    (h : DenseTape physical virtual a)
    (keep : ∀ j < denseWordsB, Lvm.X.rd b.M (denseBase + j) = Lvm.X.rd a.M (denseBase + j)) :
    DenseTape physical virtual b := by
  intro address
  rw [h address]
  split
  · rename_i fit
    rw [keep _ (by omega)]
  · rfl

private theorem nat_registers (s : St) (h : Inv s.M) :
    rDensePos < s.M.size ∧ rDenseTmp < s.M.size ∧ rDenseAux < s.M.size := by
  have hSz := h.1
  change 256 ≤ s.M.size at hSz
  unfold rDensePos rDenseTmp rDenseAux
  omega

theorem dense_prepare (physical : Array Word) (s : St) (a : Nat) (hInv : Inv s.M)
    (ha : separate a) (hz : DenseScratchZero s) :
    let j := Lvm.X.rd s.M a - 5
    let flag := XOp.ltu.eval j (toWord denseWordsB)
    semXIR physical (.blk [.const rDenseTmp 5, .op .sub rDensePos a rDenseTmp,
      .const rDenseTmp (toWord denseWordsB), .op .ltu rDenseTmp rDensePos rDenseTmp]) s =
      ⟨setScratch s.M j flag 0, s.o⟩ := by
  obtain ⟨hPos, hTmp, hAux⟩ := nat_registers s hInv
  obtain ⟨hApos, hAtmp, hAaux⟩ := ha
  have hPt : rDensePos ≠ rDenseTmp := by decide
  have hTp : rDenseTmp ≠ rDensePos := by decide
  have hAT : rDenseAux ≠ rDenseTmp := by decide
  have hAP : rDenseAux ≠ rDensePos := by decide
  have hPA : rDensePos ≠ rDenseAux := by decide
  have hTA : rDenseTmp ≠ rDenseAux := by decide
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run, rd_set_self hTmp,
    XOp.eval, St.mk.injEq]
  change _ = setScratch s.M _ _ _ ∧ _
  constructor
  · apply mem_eq_of_reads (by simp)
    intro i
    have hzA := hz.2.2
    by_cases hs1 : i = rDensePos
    · subst i
      simp [setScratch, hPos, hTmp, hTp, hAP, rd_set_ne (Ne.symm hAtmp)]
    by_cases hs2 : i = rDenseTmp
    · subst i
      simp [setScratch, hPos, hTmp, hTp, hAT, rd_set_ne (Ne.symm hAtmp)]
    by_cases hs3 : i = rDenseAux
    · subst i
      simp [setScratch, hPos, hTmp, hAux, hTp, hPA, hTA, hzA]
    · simp [setScratch, rd_set_ne (Ne.symm hs1), rd_set_ne (Ne.symm hs2), rd_set_ne (Ne.symm hs3)]
  · trivial

theorem offset_base_value (j : Word) (fit : j.toNat < denseWordsB) :
    (j + toWord denseBase).toNat = denseBase + j.toNat := by
  rw [BitVec.toNat_add, toNat_toWord (by decide), Nat.mod_eq_of_lt]
  · omega
  · change j.toNat + 33488896 < 2 ^ 64
    unfold denseWordsB at fit
    omega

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
  · simp [setScratch, Ne.symm hp, Ne.symm hq, Ne.symm hr]

theorem dense_load (I : Array Word) (s : St) (j : Word) (d : Nat)
    (hInv : Inv s.M) (hIdx : j.toNat < denseWordsB) :
    semXIR I (.seq (.blk [.const rDenseAux (toWord denseBase), .op .add rDensePos rDensePos rDenseAux])
      (.load d rDensePos)) ⟨setScratch s.M j 1 0, s.o⟩ =
      ⟨(setScratch s.M (j + toWord denseBase) 1 (toWord denseBase)).setIfInBounds
        d (Lvm.X.rd s.M (denseBase + j.toNat)), s.o⟩ := by
  obtain ⟨hPos, hTmp, hAux⟩ := nat_registers s hInv
  have hsep : separate (denseBase + j.toNat) := by
    unfold separate rDensePos rDenseTmp rDenseAux denseBase
    omega
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run,
    rd_set_ne (show rDenseAux ≠ rDensePos by decide), read_scratch_pos _ _ _ _ hPos,
    rd_set_self (show rDenseAux < (setScratch s.M j 1 0).size by simpa using hAux), XOp.eval,
    select_scratch]
  rw [offset_base_value _ hIdx, rd_setScratch_other _ _ _ _ _ hsep]

theorem denseInput_exact (physical virtual : Array Word) (s : St) (d a : Nat)
    (hInv : Inv s.M) (hTape : DenseTape physical virtual s) (hZero : DenseScratchZero s)
    (hd : separate d) (ha : separate a) :
    semXIR physical (denseInput d a) s = semXIR virtual (.input d a) s := by
  let address := Lvm.X.rd s.M a
  let j := address - 5
  have hj : j.toNat < denseWordsB ↔ 5 ≤ address.toNat ∧ address.toNat < 5 + denseWordsB :=
    logical_address address
  obtain ⟨hPos, hTmp, hAux⟩ := nat_registers s hInv
  have flag : XOp.ltu.eval j (toWord denseWordsB) = if j.toNat < denseWordsB then 1 else 0 := by
    simp only [XOp.eval, BitVec.lt_def, toNat_toWord (by decide : denseWordsB < 2 ^ 64)]
  unfold denseInput
  rw [semXIR_seq, dense_prepare physical s a hInv ha hZero]
  change semXIR physical _ ⟨setScratch s.M j (XOp.ltu.eval j (toWord denseWordsB)) 0, s.o⟩ = _
  rw [flag]
  by_cases fits : j.toNat < denseWordsB
  · rw [ite_eq_left fits, semXIR_seq, semXIR_ite, read_scratch_tmp _ _ _ _ hTmp,
      ite_eq_right (by decide : (1 : Word) ≠ 0), dense_load physical s j d hInv fits, reset_blocks]
    simp only [reset_after_write s.M d _ _ _ _ hZero hd, semXIR]
    have hFit := hj.mp fits
    rw [show Lvm.X.rd s.M a = address from rfl, hTape address, ite_eq_left hFit, address_index address hFit.1]
  · rw [ite_eq_right fits, semXIR_seq, semXIR_ite, read_scratch_tmp _ _ _ _ hTmp, ite_eq_left rfl, reset_blocks]
    simp only [semXIR, rd_setScratch_other _ _ _ _ _ ha]
    rw [reset_after_write s.M d _ _ _ _ hZero hd]
    have hn : ¬ (5 ≤ address.toNat ∧ address.toNat < 5 + denseWordsB) := fun h => fits (hj.mpr h)
    rw [show Lvm.X.rd s.M a = address from rfl, hTape address, ite_eq_right hn]

/-! ## 5. `denseChain` exact equivalence with `chainIR` on virtual tape -/

structure DenseState (physical virtual : Array Word) (s : St) : Prop where
  inv : Inv s.M
  tape : DenseTape physical virtual s
  scratch : DenseScratchZero s

theorem DenseState.frame {physical virtual : Array Word} {s : St} {p : XIR}
    (h : DenseState physical virtual s) (wf : WF p) (lo : Lo p)
    (hPos : ¬ Writes p rDensePos) (hTmp : ¬ Writes p rDenseTmp) (hAux : ¬ Writes p rDenseAux) :
    DenseState physical virtual (semXIR virtual p s) := by
  refine ⟨inv_sem _ wf h.inv, h.tape.transfer (fun i _ => hframe virtual p s lo _ (denseRegion_high i)), ?_⟩
  obtain ⟨a, b, c⟩ := h.scratch
  refine ⟨?_, ?_, ?_⟩
  · exact (Lvm.X.frame virtual p s wf h.inv rDensePos (by decide) hPos).trans a
  · exact (Lvm.X.frame virtual p s wf h.inv rDenseTmp (by decide) hTmp).trans b
  · exact (Lvm.X.frame virtual p s wf h.inv rDenseAux (by decide) hAux).trans c
theorem DenseState.input {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (d a : Nat) (hd : separate d) (ha : separate a)
    (lo : d < regs) (hw : 4 ≤ d) :
    DenseState physical virtual (semXIR physical (denseInput d a) s) := by
  rw [denseInput_exact physical virtual s d a h.inv h.tape h.scratch hd ha]
  rcases hd with ⟨hp, ht, hA⟩
  exact h.frame hw lo (Ne.symm hp) (Ne.symm ht) (Ne.symm hA)


theorem DenseState.block {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (ps : List Prim)
    (regsOnly : ∀ p ∈ ps, 4 ≤ p.dst ∧ p.dst < regs ∧ separate p.dst) :
    DenseState physical virtual (semXIR virtual (.blk ps) s) := by
  apply h.frame
  · intro p mem; exact (regsOnly p mem).1
  · intro p mem; exact (regsOnly p mem).2.1
  · rintro ⟨p, mem, eq⟩; exact (regsOnly p mem).2.2.1 eq
  · rintro ⟨p, mem, eq⟩; exact (regsOnly p mem).2.2.2.1 eq
  · rintro ⟨p, mem, eq⟩; exact (regsOnly p mem).2.2.2.2 eq

theorem denseQuery_exact (physical virtual : Array Word) (s : St) (h : DenseState physical virtual s) :
    semXIR physical denseQuery s = semXIR virtual qryIR s := by
  let pred : List Prim := [.op .sub rKj rEo cOne, .op .ltu rZ rKj rTh]
  let qPos : List Prim := [.op .add rAd4 rTo rKj, .op .sub rAd4 rAd4 rTh]
  let header : XIR := .seq (.blk [.const rKd (toWord hB), .op .add rAd4 rKd rKj]) (.load rE rAd4)
  let tail : List Prim := [.op .eq rZ rWd rE, .op .and rMt rMt rZ, .op .add rEo rEo cOne]
  let entry := semXIR virtual (.blk pred) s
  have hs : DenseState physical virtual entry := h.block pred (by
    simp +decide [pred, Prim.dst, separate, rKj, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have hr : DenseState physical virtual (semXIR virtual (.blk qPos) entry) := hs.block qPos (by
    simp +decide [qPos, Prim.dst, separate, rAd4, regs, rDensePos, rDenseTmp, rDenseAux])
  change semXIR physical (.seq (.blk pred)
      (.seq (.ite rZ header (.seq (.blk qPos) (denseInput rE rAd4))) (.blk tail))) s =
    semXIR virtual (.seq (.blk pred)
      (.seq (.ite rZ header (.seq (.blk qPos) (.input rE rAd4))) (.blk tail))) s
  simp only [semXIR_seq, sem_other_tape physical virtual (.blk pred) trivial,
    sem_other_tape physical virtual (.blk tail) trivial, semXIR_ite]
  change semXIR virtual (.blk tail) (if Lvm.X.rd entry.M rZ = 0 then
    semXIR physical (denseInput rE rAd4) (semXIR physical (.blk qPos) entry)
    else semXIR physical header entry) =
    semXIR virtual (.blk tail) (if Lvm.X.rd entry.M rZ = 0 then
    semXIR virtual (.input rE rAd4) (semXIR virtual (.blk qPos) entry)
    else semXIR virtual header entry)
  rw [sem_other_tape physical virtual (.blk qPos) trivial,
    denseInput_exact physical virtual _ _ _ hr.inv hr.tape hr.scratch (by unfold separate; decide) (by unfold separate; decide),
    sem_other_tape physical virtual header (by exact ⟨trivial, trivial⟩)]

theorem denseWord_exact (physical virtual : Array Word) (s : St) (n : Nat)
    (h : DenseState physical virtual s) :
    semXIR physical (denseWord n) s = semXIR virtual (wordIR n) s := by
  let flag : List Prim := [.const rKd 0, .op .eq rZ rEo rKd]
  let lt : List Prim := [.op .ltu rZ rQw rEo]
  let inc : List Prim := [.op .add rWp rWp cOne]
  let s0 := semXIR virtual (.input rWd rWp) s
  let entry := semXIR virtual (.blk flag) s0
  let body := semXIR virtual (.blk lt) entry
  have d : separate rWd := by unfold separate; decide
  have a : separate rWp := by unfold separate; decide
  have h0 : DenseState physical virtual s0 := by
    unfold s0
    rw [← denseInput_exact physical virtual s rWd rWp h.inv h.tape h.scratch d a]
    exact h.input rWd rWp d a (by decide) (by decide)
  have hEntry : DenseState physical virtual entry := h0.block flag (by
    simp +decide [flag, Prim.dst, separate, rKd, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have hBody : DenseState physical virtual body := hEntry.block lt (by
    simp +decide [lt, Prim.dst, separate, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  change semXIR physical (.seq (denseInput rWd rWp) (.seq (.blk flag)
    (.seq (.ite rZ lenIR (.seq (.blk lt) (.ite rZ (ansIR n) denseQuery))) (.blk inc)))) s =
    semXIR virtual (.seq (.input rWd rWp) (.seq (.blk flag)
      (.seq (.ite rZ lenIR (.seq (.blk lt) (.ite rZ (ansIR n) qryIR))) (.blk inc)))) s
  simp only [semXIR_seq, semXIR_ite, denseInput_exact physical virtual s rWd rWp h.inv h.tape h.scratch d a,
    sem_other_tape physical virtual (.blk flag) trivial, sem_other_tape physical virtual (.blk lt) trivial,
    sem_other_tape physical virtual (.blk inc) trivial, sem_other_tape physical virtual lenIR trivial,
    sem_other_tape physical virtual (ansIR n) (noTape_ans n)]
  rw [denseQuery_exact physical virtual body hBody]

theorem DenseState.record {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size) (p : Nat)
    (hp : p + 1 < 2 ^ 11) (hIndex : Lvm.X.rd s.M rPi = toWord p) :
    DenseState physical virtual (semXIR virtual recIR s) := by
  obtain ⟨_, _, _, _, heap, regsStable, inv⟩ := recIR_sem virtual s h.inv hp hIndex size
  refine ⟨inv, h.tape.transfer ?_, ?_⟩
  · intro j _
    rw [heap _ (denseRegion_high j)]
    have absent : ¬ (ansB + 4 * p ≤ denseBase + j ∧ denseBase + j < ansB + 4 * p + 4) := by
      unfold ansB denseBase; omega
    have absent' : ¬ (hB ≤ denseBase + j ∧ denseBase + j < hB + 4) := by
      unfold hB denseBase; omega
    rw [ite_eq_right absent, ite_eq_right absent']
  · refine ⟨?_, ?_, ?_⟩
    · rw [regsStable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.scratch.1
    · rw [regsStable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.scratch.2.1
    · rw [regsStable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.scratch.2.2

theorem DenseState.last {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (hs : chEnd ≤ s.M.size) (n : Nat) (hn : n < 2 ^ 11) :
    DenseState physical virtual (semXIR virtual (lastIR n) s) := by
  let initial := semXIR virtual (.blk (lastPs n)) s
  have initialGood : DenseState physical virtual initial := h.block _ (by
    simp +decide [lastPs, Prim.dst, separate, rKd, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have initialSz : chEnd ≤ initial.M.size := by
    rw [show initial.M.size = s.M.size from size_sem ..]; exact hs
  have index : Lvm.X.rd initial.M rPi = Lvm.X.rd s.M rPi := by
    unfold initial
    apply Lvm.X.frame virtual _ s
    · simp +decide [lastPs, WF, Prim.dst, rKd, rZ]
    · exact h.inv
    · decide
    · simp +decide [lastPs, Writes, Prim.dst, rKd, rZ, rPi]
  rw [lastIR_eq, semXIR_seq, semXIR_seq, semXIR_ite]
  change DenseState physical virtual (semXIR virtual (.blk [.const rEo 0])
    (if Lvm.X.rd initial.M rZ = 0 then semXIR virtual (.blk []) initial else semXIR virtual recIR initial))
  split
  · exact initialGood.block _ (by simp +decide [Prim.dst, separate, rEo, regs, rDensePos, rDenseTmp, rDenseAux])
  · rename_i hz
    let p := (Lvm.X.rd s.M rPi).toNat
    have hp : p < n := by
      by_contra no
      exact hz (last_pred_zero h.inv n (by omega) (by omega))
    have hIdx : Lvm.X.rd initial.M rPi = toWord p := by
      rw [index]; simp [p, toWord]
    exact (initialGood.record initialSz p (by omega) hIdx).block _ (by
      simp +decide [Prim.dst, separate, rEo, regs, rDensePos, rDenseTmp, rDenseAux])

theorem DenseState.answers {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (hs : chEnd ≤ s.M.size) (n : Nat) (hn : n < 2 ^ 11) :
    DenseState physical virtual (semXIR virtual (ansIR n) s) := by
  let start := semXIR virtual (.blk ansPs) s
  have state : DenseState physical virtual start := h.block _ (by
    simp +decide [ansPs, setSPs, Prim.dst, separate, rKd, rZ, rKj, rMk5, rS0, rS1, rS2, rS3,
      regs, rDensePos, rDenseTmp, rDenseAux])
  have size : chEnd ≤ start.M.size := by
    rw [show start.M.size = s.M.size from size_sem ..]; exact hs
  rw [ansIR, semXIR_seq, semXIR_ite]
  split
  · exact state.block _ (by simp +decide [Prim.dst, separate, rEo, regs, rDensePos, rDenseTmp, rDenseAux])
  · exact state.last size n hn

theorem DenseState.word {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (hs : chEnd ≤ s.M.size) (n : Nat) (hn : n < 2 ^ 11) :
    DenseState physical virtual (semXIR virtual (wordIR n) s) := by
  let initialLoad := semXIR virtual (.input rWd rWp) s
  let w2 : List Prim := [.const rKd 0, .op .eq rZ rEo rKd]
  let check : List Prim := [.op .ltu rZ rQw rEo]
  let upd : List Prim := [.op .add rWp rWp cOne]
  have good : DenseState physical virtual initialLoad := h.frame
    (by simp +decide [WF]) (by simp +decide [Lo])
    (by simp +decide [Writes]) (by simp +decide [Writes])
    (by simp +decide [Writes])
  let before := semXIR virtual (.blk w2) initialLoad
  let after := semXIR virtual (.blk check) before
  have next : DenseState physical virtual before := good.block _ (by
    simp +decide [w2, Prim.dst, separate, rKd, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have checked : DenseState physical virtual after := next.block _ (by
    simp +decide [check, Prim.dst, separate, rZ, regs, rDensePos, rDenseTmp, rDenseAux])
  have afterSize : chEnd ≤ after.M.size := by
    dsimp only [after, before, initialLoad]; simp only [size_sem]; exact hs
  change DenseState physical virtual
    (semXIR virtual (.seq (.input rWd rWp) (.seq (.blk w2)
      (.seq (.ite rZ lenIR (.seq (.blk check) (.ite rZ (ansIR n) qryIR))) (.blk upd)))) s)
  simp only [semXIR_seq, semXIR_ite]
  apply DenseState.block
  · split
    · split
      · exact checked.frame wf_qryIR lo_qryIR
          (by simp +decide [qryIR, Writes, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rDensePos])
          (by simp +decide [qryIR, Writes, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rDenseTmp])
          (by simp +decide [qryIR, Writes, rKj, rZ, rKd, rAd4, rE, rMt, rEo, rDenseAux])
      · exact checked.answers afterSize n hn
    · exact next.frame wf_lenIR lo_lenIR
        (by simp +decide [lenIR, ceil8Ps, Writes, rQw, rT2, rMt, rEo, rDensePos])
        (by simp +decide [lenIR, ceil8Ps, Writes, rQw, rT2, rMt, rEo, rDenseTmp])
        (by simp +decide [lenIR, ceil8Ps, Writes, rQw, rT2, rMt, rEo, rDenseAux])
  · simp +decide [upd, Prim.dst, separate, rWp, regs, rDensePos, rDenseTmp, rDenseAux]

theorem DenseState.keepRegister {physical virtual : Array Word} {s s' : St}
    (h : DenseState physical virtual s) (c : Nat) (lo : 4 ≤ c) (hi : c < regs)
    (sep : separate c) (size : s'.M.size = s.M.size)
    (same : ∀ i, c ≠ i → Lvm.X.rd s'.M i = Lvm.X.rd s.M i) : DenseState physical virtual s' := by
  refine ⟨⟨by rw [size]; exact h.inv.1, ?_⟩, h.tape.transfer ?_, ?_⟩
  · intro i hi'; rw [same i (by omega)]; exact h.inv.2 i hi'
  · intro j _; exact same _ (by have hh := denseRegion_high j; omega)
  · exact ⟨(same _ sep.1).trans h.scratch.1, (same _ sep.2.1).trans h.scratch.2.1,
      (same _ sep.2.2).trans h.scratch.2.2⟩

theorem DenseState.dec {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (c : Nat) (lo : 4 ≤ c) (hi : c < regs)
    (sep : separate c) : DenseState physical virtual (decS c s) :=
  h.keepRegister c lo hi sep (size_decS c s) (fun _ h => rd_decS h s)

theorem DenseState.enter {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (c n : Nat) (lo : 4 ≤ c) (hi : c < regs)
    (sep : separate c) : DenseState physical virtual ⟨entryT c n s.M, s.o⟩ :=
  h.keepRegister c lo hi sep (size_entryT c n s.M) (fun _ h => entryT_frame s.M h)

theorem denseLoop_exact (physical virtual : Array Word) (dense plain : XIR) (c : Nat)
    (lo : 4 ≤ c) (hi : c < regs) (sep : separate c) (bound : Nat)
    (eq : ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
      semXIR physical dense s = semXIR virtual plain s)
    (keep : ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
      DenseState physical virtual (semXIR virtual plain s)) :
    ∀ s : St, DenseState physical virtual s → chEnd ≤ s.M.size →
      iterL (semXIR physical dense) c bound s = iterL (semXIR virtual plain) c bound s := by
  induction bound with
  | zero => intros; rfl
  | succ bound ih =>
    intro s good size
    simp only [iterL, eq s good size]
    apply ih
    · exact (keep s good size).dec c lo hi sep
    · simpa only [size_decS, size_sem] using size

theorem denseWords_exact (physical virtual : Array Word) (s : St) (n : Nat)
    (hn : n < 2 ^ 11) (good : DenseState physical virtual s) (size : chEnd ≤ s.M.size) :
    semXIR physical (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord n)) s =
      semXIR virtual (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (wordIR n)) s := by
  have sep : separate Lvm.X.rCC := by unfold separate; decide
  simp only [semXIR]
  apply denseLoop_exact physical virtual _ _ Lvm.X.rCC (by decide) (by decide) sep
  · exact fun s h _ => denseWord_exact physical virtual s n h
  · exact fun s h hs => h.word hs n hn
  · exact good.enter Lvm.X.rCC rCn5 (by decide) (by decide) sep
  · simpa only [size_entryT] using size

theorem keepLoop {physical virtual : Array Word} (plain : XIR) (c : Nat)
    (lo : 4 ≤ c) (hi : c < regs) (sep : separate c) (bound : Nat)
    (keep : ∀ s : St, DenseState physical virtual s → DenseState physical virtual (semXIR virtual plain s)) :
    ∀ s : St, DenseState physical virtual s →
      DenseState physical virtual (iterL (semXIR virtual plain) c bound s) := by
  induction bound with
  | zero => intro s h; exact h
  | succ n ih => intro s h; exact ih _ ((keep s h).dec c lo hi sep)

theorem DenseState.readAt {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (d pos : Nat) (hd : separate d)
    (lo : 4 ≤ d) (hi : d < regs) :
    DenseState physical virtual (semXIR virtual (Lvm.X.readAt d pos) s) := by
  unfold Lvm.X.readAt
  rw [semXIR_seq]
  have next := h.block [.const rA (toWord pos)] (by
    simp +decide [Prim.dst, separate, rA, regs, rDensePos, rDenseTmp, rDenseAux])
  exact next.frame lo hi (Ne.symm hd.1) (Ne.symm hd.2.1) (Ne.symm hd.2.2)

theorem denseCntBody_exact (physical virtual : Array Word) (s : St) (h : DenseState physical virtual s) :
    semXIR physical denseCntBody s = semXIR virtual cntBody s := by
  rw [denseCntBody, cntBody, semXIR_seq, semXIR_seq,
    denseInput_exact physical virtual s rQL rP h.inv h.tape h.scratch
      (by unfold separate; decide) (by unfold separate; decide)]
  let b : XIR := .blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5, .op .add rP rP rKc])
  exact congrFun (sem_other_tape physical virtual b trivial) _

theorem DenseState.cntBody {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) : DenseState physical virtual (semXIR virtual Lvm.X.cntBody s) := by
  unfold Lvm.X.cntBody
  rw [semXIR_seq]
  have next : DenseState physical virtual (semXIR virtual (.input rQL rP) s) := h.frame
    (by simp +decide [WF]) (by simp +decide [Lo])
    (by simp +decide [Writes]) (by simp +decide [Writes])
    (by simp +decide [Writes])
  apply next.block
  simp +decide [ceil8Ps, Prim.dst, separate, rT1, rT2, rP, rKc, regs, rDensePos, rDenseTmp, rDenseAux]

theorem DenseState.stores {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (tab : List Word) (cap : tab.length ≤ 8192)
    (size : chEnd ≤ s.M.size) : DenseState physical virtual (semXIR virtual (storesIR chB tab) s) := by
  have hs : chB + tab.length ≤ s.M.size := by unfold chB chEnd at *; omega
  have hw : chB + tab.length < 2 ^ 64 := by unfold chB; omega
  obtain ⟨_, preserves, inv, _⟩ := storesIR_sem virtual tab chB s h.inv (by decide) hs hw
  refine ⟨inv, h.tape.transfer ?_, ?_⟩
  · intro j _
    apply preserves
    · unfold denseBase cTmp; omega
    · unfold denseBase rAd4; omega
    · unfold denseBase rKd; omega
    · right; unfold denseBase chB; omega
  · exact ⟨(preserves _ (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h.scratch.1,
      (preserves _ (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h.scratch.2.1,
      (preserves _ (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h.scratch.2.2⟩

theorem DenseState.seed {physical virtual : Array Word} {s : St}
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size) :
    DenseState physical virtual (semXIR virtual Lvm6.X.sd6 s) := by
  have preserve := ((Lvm6.X.seedOK_sd6 virtual).2.2 s h.inv size).2.2
  have eq (r : Nat) (hlo : r < regs) (h1 : r ≠ rAd4) (h2 : r ≠ rKd) (h3 : r ≠ cTmp) :=
    Lvm.X.frame virtual Lvm6.X.sd6 s Lvm6.X.wf_sd6 h.inv r hlo (Lvm6.X.nw_sd6 r h1 h2 h3)
  refine ⟨inv_sem _ Lvm6.X.wf_sd6 h.inv, h.tape.transfer ?_, ?_⟩
  · intro j _
    apply preserve _ (denseRegion_high j)
    right; unfold hB denseBase; omega
  · exact ⟨(eq _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch.1,
      (eq _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch.2.1,
      (eq _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch.2.2⟩

private theorem pack_word_at (bytes : List UInt8) {w : Nat} (hw : w < (bytes.length + 7) / 8) :
    (packBytes bytes).getD w 0 = toWord (ofLE ((bytes.drop (8 * w)).take 8)) := by
  rw [List.getD_eq_getElem _ _ (by simpa [packBytes_length] using hw)]
  simp [packBytes]

private theorem probe_shared_suffix (c : Digest) (p v : Proof) (L : Log)
    (hs : v.size = p.size) (tail : v.data.toList.drop logicalFrontB = p.data.toList.drop logicalFrontB)
    (j : Nat) (hstart : denseWordsB ≤ j) (hstop : j < (p.size + 7) / 8) :
    (extractorInput c v L).getD (5 + j) 0 = (extractorInput c p L).getD (5 + j) 0 := by
  have hvirt : j < (v.size + 7) / 8 := by rw [hs]; exact hstop
  have ha := tape_getD_proof c v L hvirt
  have hr := tape_getD_proof c p L hstop
  rw [ha, hr, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
    pack_word_at _ (by rw [Array.length_toList, ByteArray.size_data]; exact hvirt),
    pack_word_at _ (by rw [Array.length_toList, ByteArray.size_data]; exact hstop)]
  have cut : logicalFrontB + (8 * j - logicalFrontB) = 8 * j := by
    unfold logicalFrontB denseWordsB at *; omega
  rw [← cut, ← List.drop_drop, tail, List.drop_drop]

theorem tape_outside_prefix (c : Digest) (p v : Proof) (L : Log)
    (hv : v.size = p.size) (tail : v.data.toList.drop logicalFrontB = p.data.toList.drop logicalFrontB)
    (index : Nat) (hout : ¬ (5 ≤ index ∧ index < 5 + denseWordsB)) :
    (extractorInput c v L).toArray.getD index 0 =
      (extractorInput c p L).toArray.getD index 0 := by
  rw [getD_toArray, getD_toArray]
  by_cases low : index < 5
  · have headV := tape_len5 c v
    have headP := tape_len5 c p
    rw [tape_eq c v L, tape_eq c p L,
      List.append_assoc (packBytes c.toList ++ [toWord v.size]) (packBytes v.data.toList) (logWords L),
      List.append_assoc (packBytes c.toList ++ [toWord p.size]) (packBytes p.data.toList) (logWords L)]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show index < (packBytes c.toList ++ [toWord p.size]).length by rwa [headP]), hv]
  · let j := index - 5
    have eq : index = 5 + j := by dsimp [j]; omega
    by_cases beforeLog : j < (p.size + 7) / 8
    · rw [eq]
      exact probe_shared_suffix c p v L hv tail j (by omega) beforeLog
    · let pv := (packBytes c.toList ++ [toWord v.size]) ++ packBytes v.data.toList
      let pp := (packBytes c.toList ++ [toWord p.size]) ++ packBytes p.data.toList
      have hV : pv.length = 5 + (p.size + 7) / 8 := by
        unfold pv
        rw [List.length_append, tape_len5, packBytes_length, Array.length_toList, ByteArray.size_data, hv]
      have hP : pp.length = 5 + (p.size + 7) / 8 := by
        unfold pp
        rw [List.length_append, tape_len5, packBytes_length, Array.length_toList, ByteArray.size_data]
      have left : extractorInput c v L = pv ++ logWords L := tape_eq c v L
      have right : extractorInput c p L = pp ++ logWords L := tape_eq c p L
      rw [left, right]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : pv.length ≤ index),
        List.getElem?_append_right (by omega : pp.length ≤ index), hV, hP]

def prefixWords (s : St) : List Word :=
  (List.range denseWordsB).map fun j => rd s.M (denseBase + j)

def virtualOf (p : Proof) (s : St) : Proof :=
  bArr (wordsBytes (prefixWords s) ++ p.data.toList.drop logicalFrontB)

theorem prefixWords_length (s : St) : (prefixWords s).length = denseWordsB := by
  simp [prefixWords]

theorem virtualOf_size {p : Proof} (s : St) (h : logicalFrontB ≤ p.size) :
    (virtualOf p s).size = p.size := by
  simp only [virtualOf, bArr, ByteArray.size, List.size_toArray, List.length_append,
    wordsBytes_length, prefixWords_length, List.length_drop, Array.length_toList] at h ⊢
  unfold logicalFrontB denseWordsB at *
  omega

theorem virtualOf_tail (p : Proof) (s : St) :
    (virtualOf p s).data.toList.drop logicalFrontB = p.data.toList.drop logicalFrontB := by
  simp only [virtualOf, bArr, List.toList_toArray]
  have h : (wordsBytes (prefixWords s)).length = logicalFrontB := by
    rw [wordsBytes_length, prefixWords_length]; decide
  rw [← h, List.drop_append_of_le_length (by omega)]
  simp [h]

theorem virtualOf_word {p : Proof} {s : St} (_h : logicalFrontB ≤ p.size) {j : Nat} (hj : j < denseWordsB) :
    (packBytes (virtualOf p s).data.toList).getD j 0 = rd s.M (denseBase + j) := by
  change (packBytes (wordsBytes (prefixWords s) ++ p.data.toList.drop logicalFrontB)).getD j 0 = _
  rw [packBytes_appendK _ _ (k := denseWordsB) (by rw [wordsBytes_length, prefixWords_length]),
    packBytes_wordsBytes, ite_eq_left hj]
  simp only [prefixWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

theorem virtualOf_model (c : Digest) (p : Proof) (L : Log) (s : St)
    (h : logicalFrontB ≤ p.size) (inv : Inv s.M) (scratch : DenseScratchZero s) :
    DenseState (extractorInput c p L).toArray (extractorInput c (virtualOf p s) L).toArray s := by
  refine ⟨inv, ?_, scratch⟩
  intro a
  split
  · rename_i inside
    let j := a.toNat - 5
    have eq : a.toNat = 5 + j := by unfold j; omega
    have hj : j < denseWordsB := by unfold j; omega
    have hw : j < ((virtualOf p s).size + 7) / 8 := by
      rw [virtualOf_size s h]
      unfold logicalFrontB denseWordsB at *; omega
    rw [eq, getD_toArray, tape_getD_proof c (virtualOf p s) L hw,
      ← List.getD_eq_getElem _ 0, virtualOf_word h hj, Nat.add_sub_cancel_left]
  · exact tape_outside_prefix c p _ L (virtualOf_size s h) (virtualOf_tail p s) _ (by assumption)

theorem noLoop_denseCntBody : NoLoopT denseCntBody :=
  ⟨noLoop_denseInput .., trivial⟩

theorem noLoop_denseWord (n : Nat) : NoLoopT (denseWord n) := by
  simp [denseWord, denseQuery, lenIR, ansIR, lastIR, recIR, recPre, st4IR, nextIR,
    nextPre, stNext, NoLoopT, noLoop_denseInput]

private theorem between_tapes_loop_bound (I J : Array Word) (t c n : Nat)
    (cap : Aff) (p q : XIR) (s : St) (loopBound : BoundsOk J t (.loopT c n cap q) s)
    (h : NoLoopT p) :
    BoundsOk I t (.loopT c n cap p) s :=
  ⟨loopBound.1, fun _ _ => boundsOk_of_noLoopT' h _⟩

/-- Dynamic-`pL` dense tape read at `M[pLSlot]` into `d`. -/
def denseReadAtDyn (d : Nat) : XIR :=
  .seq (loadPL rA) (denseInput d rA)

/-- Dynamic-`pL` log word counter reading `pL` from `M[pLSlot]`. -/
def denseCntDyn : XIR :=
  .seq (.seq (.seq (.seq (loadPL rP) (.blk [.op .add rP rP cOne])) (denseReadAtDyn rN))
      (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody))
    (.seq (loadPL rKd) (.blk [.op .add rKd rKd cOne, .op .sub rCn5 rP rKd]))

/-- Dynamic-`pL` dense chain scan (replaces fixed-`pL` `denseChain` with zero bucket cloning). -/
def denseChainDyn (N : Nat) (tab : List Word) (sd : XIR) : XIR :=
  .seq (.seq denseCntDyn (.seq (storesIR chB tab) (.seq sd startDyn)))
    (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord N))

theorem wf_denseReadAtDyn (d : Nat) (hd : 4 ≤ d) : WF (denseReadAtDyn d) :=
  ⟨wf_loadPL rA (by decide), wf_denseInput d rA hd⟩

theorem wf_denseCntDyn : WF denseCntDyn := by
  unfold denseCntDyn
  refine ⟨⟨⟨⟨wf_loadPL rP (by decide), by simp +decide [WF]⟩,
    wf_denseReadAtDyn rN (by decide)⟩, ⟨by decide, by decide, by decide⟩,
    by decide, ?_, wf_denseCntBody⟩, wf_loadPL rKd (by decide), by simp +decide [WF]⟩
  simp +decide [denseCntBody, denseInput, ceil8Ps, Writes, rCW,
    rP, rQL, rT1, rT2, rKc, rDensePos, rDenseTmp, rDenseAux]

theorem wf_denseChainDyn (n : Nat) (table : List Word) : WF (denseChainDyn n table sd6) :=
  ⟨⟨wf_denseCntDyn, wf_storesIR _ _, wf_sd6, wf_startDyn⟩,
    ⟨by decide, by decide, by decide⟩, by decide, not_writes_denseWord_rCC n, wf_denseWord n⟩

theorem hasOut_denseChainDyn (n : Nat) (table : List Word) : hasOut (denseChainDyn n table sd6) = false := by
  simp [denseChainDyn, denseCntDyn, denseCntBody, denseReadAtDyn, startDyn, loadPL, denseWord,
    denseInput, denseQuery, hasOut, denseStores_noOut, lenIR, ansIR, lastIR, recIR, recPre, st4IR,
    nextIR, nextPre, stNext, sd6]

theorem outs_denseChainDyn (n : Nat) (table : List Word) (t : Nat) :
    outs (denseChainDyn n table sd6) t = 0 := by
  simp [denseChainDyn, denseCntDyn, denseCntBody, denseReadAtDyn, startDyn, loadPL, denseWord,
    denseInput, denseQuery, outs, outs_storesIR, lenIR, ansIR, lastIR, recIR, recPre, st4IR,
    nextIR, nextPre, stNext, sd6]

theorem cost_denseChainDyn_le (n : Nat) (table : List Word) (t : Nat) :
    cost (denseChainDyn n table sd6) t ≤ 200 + 9 * table.length + 240 * t := by
  simp only [denseChainDyn, denseCntDyn, denseCntBody, denseReadAtDyn, startDyn, loadPL, denseWord,
    denseInput, denseQuery, lenIR, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR,
    nextIR, nextPre, nextPs, stNext, ceil8Ps, sd6, cost, cost_storesIR, blkSteps,
    List.length_cons, List.length_nil, List.length_append, Aff.eval, Nat.one_mul, Nat.div_one]
  norm_num; omega

theorem size_denseChainDyn_le (n : Nat) (table : List Word) :
    sizeIR (denseChainDyn n table sd6) ≤ 580 + 10 * table.length := by
  simp only [denseChainDyn, denseCntDyn, denseCntBody, denseReadAtDyn, startDyn, loadPL, denseWord,
    denseInput, denseQuery, lenIR, ansIR, ansPs, setSPs, lastIR, recIR, recPre, recPs, st4IR,
    nextIR, nextPre, nextPs, stNext, ceil8Ps, sd6, sizeIR, size_storesIR, blkSteps,
    List.length_cons, List.length_nil, List.length_append]
  norm_num; omega

private theorem const_add_one_eq (I J : Array Word) (s : St) (d pL : Nat) (hInv : Inv s.M)
    (hd1 : 4 ≤ d) (hd2 : d < regs) :
    semXIR I (.seq (.blk [.const d (toWord pL)]) (.blk [.op .add d d cOne])) s =
      semXIR J (.blk [.const d (toWord (pL + 1))]) s := by
  have hs := hInv.1; simp only [regs] at hs hd2
  have hc1 : rd s.M cOne = 1 := hInv.2 0 (by decide)
  have hne : d ≠ cOne := by unfold cOne; omega
  have hdlt : d < s.M.size := by omega
  simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  congr 1
  rw [rd_set_self hdlt, rd_set_ne hne, hc1, add_one_toWord]
  apply mem_eq_of_reads (by simp)
  intro i
  by_cases hid : i = d
  · subst i; rw [rd_set_self (by simpa only [size_set] using hdlt), rd_set_self hdlt]
  · rw [rd_set_ne (Ne.symm hid), rd_set_ne (Ne.symm hid), rd_set_ne (Ne.symm hid)]

private theorem loadPL_add1_blk (I J : Array Word) (s : St) (d pL : Nat) (ps : List Prim)
    (hInv : Inv s.M) (hZero : DenseScratchZero s) (hd1 : 4 ≤ d) (hd2 : d < regs)
    (hdP : d ≠ rDensePos) (hPL : rd s.M pLSlot = toWord pL) :
    semXIR I (.seq (loadPL d) (.blk (.op .add d d cOne :: ps))) s =
      semXIR J (.blk (.const d (toWord (pL + 1)) :: ps)) s := by
  have h1 : semXIR I (.seq (loadPL d) (.blk (.op .add d d cOne :: ps))) s =
      semXIR I (.blk ps) (semXIR I (.seq (loadPL d) (.blk [.op .add d d cOne])) s) := by
    simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil]
  have h2 : semXIR J (.blk (.const d (toWord (pL + 1)) :: ps)) s =
      semXIR I (.blk ps) (semXIR J (.blk [.const d (toWord (pL + 1))]) s) := by
    simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil]
  rw [h1, h2]
  congr 1
  rw [semXIR_seq, loadPL_eq_const_val I I s d pL hInv hZero hdP hPL, ← semXIR_seq]
  exact const_add_one_eq I J s d pL hInv hd1 hd2

theorem noLoop_denseReadAtDyn (d : Nat) : NoLoopT (denseReadAtDyn d) :=
  ⟨noLoop_loadPL rA, noLoop_denseInput ..⟩

theorem denseReadAtDyn_exact (physical virtual : Array Word) (s : St) (d pL : Nat)
    (h : DenseState physical virtual s) (hd : separate d) (hPL : rd s.M pLSlot = toWord pL) :
    semXIR physical (denseReadAtDyn d) s = semXIR virtual (readAt d pL) s := by
  unfold denseReadAtDyn
  rw [semXIR_seq, loadPL_eq_const_val physical virtual s rA pL h.inv h.scratch (by decide) hPL]
  have hGood : DenseState physical virtual (semXIR virtual (.blk [.const rA (toWord pL)]) s) :=
    h.block _ (by simp +decide [Prim.dst, separate, rA, regs, rDensePos, rDenseTmp, rDenseAux])
  rw [denseInput_exact physical virtual _ d rA hGood.inv hGood.tape hGood.scratch hd (by unfold separate; decide)]
  rfl

set_option maxHeartbeats 1500000 in
theorem denseCntDyn_model (physical virtual : Array Word) (s : St) (pL : Nat)
    (h : DenseState physical virtual s) (size : chEnd ≤ s.M.size)
    (hPL : rd s.M pLSlot = toWord pL) :
    semXIR physical denseCntDyn s = semXIR virtual (cntIR pL) s ∧
      DenseState physical virtual (semXIR virtual (cntIR pL) s) ∧
      rd (semXIR virtual (cntIR pL) s).M pLSlot = toWord pL := by
  let startDyn0 : XIR := .seq (loadPL rP) (.blk [.op .add rP rP cOne])
  let start : XIR := .blk [.const rP (toWord (pL + 1))]
  let lastDyn : XIR := .seq (loadPL rKd) (.blk [.op .add rKd rKd cOne, .op .sub rCn5 rP rKd])
  let last : XIR := .blk [.const rKd (toWord (pL + 1)), .op .sub rCn5 rP rKd]
  have hstartEq : semXIR physical startDyn0 s = semXIR virtual start s :=
    loadPL_add1_blk physical virtual s rP pL [] h.inv h.scratch (by decide) (by decide) (by decide) hPL
  let s0 := semXIR virtual start s
  have valid0 : DenseState physical virtual s0 := h.block _ (by
    simp +decide [Prim.dst, separate, rP, regs, rDensePos, rDenseTmp, rDenseAux])
  have hPL0 : rd s0.M pLSlot = toWord pL := by
    rw [show s0 = semXIR virtual start s from rfl,
      hframe virtual start s (by simp +decide [start, Lo, Prim.dst, regs, rP]) pLSlot (by decide), hPL]
  have rNSep : separate rN := by unfold separate; decide
  let s1 := semXIR virtual (readAt rN pL) s0
  have valid1 : DenseState physical virtual s1 := valid0.readAt rN pL rNSep (by decide) (by decide)
  have hPL1 : rd s1.M pLSlot = toWord pL := by
    rw [show s1 = semXIR virtual (readAt rN pL) s0 from rfl,
      hframe virtual (readAt rN pL) s0 (by simp +decide [readAt, Lo, Prim.dst, regs, rA, rN]) pLSlot (by decide), hPL0]
  have separateCount : separate rCW := by unfold separate; decide
  let loopStart : St := ⟨entryT rCW rN s1.M, s1.o⟩
  let count := (Lvm.X.rd loopStart.M rCW).toNat
  have validLoop : DenseState physical virtual loopStart :=
    valid1.enter rCW rN (by decide) (by decide) separateCount
  have sizeLoop : chEnd ≤ loopStart.M.size := by
    simpa only [loopStart, s1, s0, size_entryT, size_sem] using size
  have same := denseLoop_exact physical virtual denseCntBody cntBody rCW (by decide) (by decide)
    separateCount count (fun ss hh _ => denseCntBody_exact physical virtual ss hh)
    (fun ss hh _ => hh.cntBody) loopStart validLoop sizeLoop
  have keep := keepLoop cntBody rCW (by decide) (by decide) separateCount count
    (fun ss hh => hh.cntBody) loopStart validLoop
  have hloCntBody : Lo cntBody := by
    simp +decide [cntBody, ceil8Ps, Lo, rQL, rT1, rT2, rP, rKc]
  have hPLLoop : rd (iterL (semXIR virtual cntBody) rCW count loopStart).M pLSlot = toWord pL := by
    have hloIter : ∀ (m : Nat) (st : St),
        rd (iterL (semXIR virtual cntBody) rCW m st).M pLSlot = rd st.M pLSlot := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro st
        rw [iterL, ih, rd_decS (by decide), hframe virtual cntBody st hloCntBody pLSlot (by decide)]
    rw [hloIter, show rd loopStart.M pLSlot = rd s1.M pLSlot from entryT_frame s1.M (by decide), hPL1]
  have sameRead := denseReadAtDyn_exact physical virtual s0 rN pL valid0 rNSep hPL0
  have sameLoop : semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody) s1 =
      semXIR virtual (.loopT rCW rN ⟨0, 1, 5⟩ cntBody) s1 := by
    simpa only [semXIR] using same
  set s2 := semXIR virtual (.loopT rCW rN ⟨0, 1, 5⟩ cntBody) s1
  have valid2 : DenseState physical virtual s2 := keep
  have hPL2 : rd s2.M pLSlot = toWord pL := hPLLoop
  have hlastEq : semXIR physical lastDyn s2 = semXIR virtual last s2 :=
    loadPL_add1_blk physical virtual s2 rKd pL [.op .sub rCn5 rP rKd] valid2.inv valid2.scratch
      (by decide) (by decide) (by decide) hPL2
  have hceq : semXIR physical denseCntDyn s = semXIR virtual (cntIR pL) s := by
    calc semXIR physical denseCntDyn s
        = semXIR physical lastDyn (semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody)
            (semXIR physical (denseReadAtDyn rN) (semXIR physical startDyn0 s))) := by rfl
      _ = semXIR physical lastDyn (semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody)
            (semXIR physical (denseReadAtDyn rN) s0)) := by rw [hstartEq]
      _ = semXIR physical lastDyn (semXIR physical (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody) s1) := by rw [sameRead]
      _ = semXIR physical lastDyn s2 := by rw [sameLoop]
      _ = semXIR virtual last s2 := hlastEq
      _ = semXIR virtual (cntIR pL) s := rfl
  refine ⟨hceq, ?_, ?_⟩
  · change DenseState physical virtual (semXIR virtual last s2)
    exact valid2.block _ (by simp +decide [Prim.dst, separate, rKd, rCn5, regs, rDensePos, rDenseTmp, rDenseAux])
  · change rd (semXIR virtual last s2).M pLSlot = toWord pL
    rw [hframe virtual last s2 (by simp +decide [last, Lo, Prim.dst, regs, rKd, rCn5]) pLSlot (by decide), hPL2]

set_option maxHeartbeats 1500000 in
theorem denseChainDyn_exact (physical virtual : Array Word) (s : St) (pL n : Nat) (tab : List Word)
    (hn : n < 2 ^ 11) (hTab : tab.length ≤ 8192) (h : DenseState physical virtual s)
    (size : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord pL) :
    semXIR physical (denseChainDyn n tab Lvm6.X.sd6) s =
      semXIR virtual (chainIR pL n tab Lvm6.X.sd6) s := by
  obtain ⟨countEq, countState, hPL1⟩ := denseCntDyn_model physical virtual s pL h size hPL
  let afterCnt := semXIR virtual (cntIR pL) s
  let afterTable := semXIR virtual (storesIR chB tab) afterCnt
  let afterSeed := semXIR virtual Lvm6.X.sd6 afterTable
  let start := semXIR virtual (.blk (startPs pL)) afterSeed
  have hC : chEnd ≤ afterCnt.M.size := by simpa only [afterCnt, size_sem] using size
  have hT : chEnd ≤ afterTable.M.size := by simpa only [afterTable, size_sem] using hC
  have hPL2 : rd afterTable.M pLSlot = toWord pL := by
    have hs : chB + tab.length ≤ afterCnt.M.size := by unfold chB chEnd at *; omega
    have hw : chB + tab.length < 2 ^ 64 := by unfold chB; omega
    obtain ⟨_, preserves, _, _⟩ := storesIR_sem virtual tab chB afterCnt countState.inv (by decide) hs hw
    rw [preserves pLSlot (by decide) (by decide) (by decide) (Or.inr (by unfold pLSlot denseBase chB; omega)), hPL1]
  have hPL3 : rd afterSeed.M pLSlot = toWord pL := by
    have preserve := ((Lvm6.X.seedOK_sd6 virtual).2.2 afterTable (countState.stores tab hTab hC).inv hT).2.2
    rw [preserve pLSlot (by decide) (Or.inr (by unfold pLSlot denseBase hB; omega)), hPL2]
  have seed := (countState.stores tab hTab hC).seed hT
  have hstartEq : semXIR physical startDyn afterSeed = start :=
    loadPL_add1_blk physical virtual afterSeed rWp pL
      [.const rEo 0, .const rPi 0, .const rTl 7, .const rTh 1, .const rTo 0, .const rMt 0]
      seed.inv seed.scratch (by decide) (by decide) (by decide) hPL3
  have good : DenseState physical virtual start := seed.block _ (by
    simp +decide [startPs, Prim.dst, separate, rWp, rEo, rPi, rTl, rTh, rTo, rMt, regs,
      rDensePos, rDenseTmp, rDenseAux])
  have hFinal : chEnd ≤ start.M.size := by simpa only [start, afterSeed, size_sem] using hT
  unfold denseChainDyn chainIR
  have hpre : semXIR physical (.seq denseCntDyn (.seq (storesIR chB tab) (.seq Lvm6.X.sd6 startDyn))) s = start := by
    calc semXIR physical (.seq denseCntDyn (.seq (storesIR chB tab) (.seq Lvm6.X.sd6 startDyn))) s
        = semXIR physical startDyn (semXIR physical Lvm6.X.sd6 (semXIR physical (storesIR chB tab) (semXIR physical denseCntDyn s))) := by rfl
      _ = semXIR physical startDyn (semXIR physical Lvm6.X.sd6 (semXIR physical (storesIR chB tab) afterCnt)) := by rw [countEq]
      _ = semXIR physical startDyn (semXIR physical Lvm6.X.sd6 afterTable) := by rw [sem_other_tape physical virtual (storesIR chB tab) (noTape_stores chB tab)]
      _ = semXIR physical startDyn afterSeed := by rw [sem_other_tape physical virtual Lvm6.X.sd6 ⟨trivial, trivial⟩]
      _ = start := hstartEq
  rw [semXIR_seq (I := physical), hpre]
  exact denseWords_exact physical virtual start n hn good hFinal

theorem bounds_denseChainDyn (c : Digest) (p : Proof) (L : Log) (N : Nat) (tab : List Word)
    (hTab : tab.length ≤ 8192)
    (hs : logicalFrontB ≤ p.size)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c p L).length ≤ 2 ^ 64)
    (s : St)
    (h : DenseState (extractorInput c p L).toArray (extractorInput c (virtualOf p s) L).toArray s)
    (size : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL p.size)) :
    BoundsOk (extractorInput c p L).toArray (extractorInput c p L).length (denseChainDyn N tab sd6) s := by
  let I := (extractorInput c p L).toArray
  let v := virtualOf p s
  let J := (extractorInput c v L).toArray
  let t := (extractorInput c p L).length
  let pos := posL p.size
  have vt : (extractorInput c v L).length = t := tape_length_eq c p v L (virtualOf_size s hs)
  have loc : 5 + (v.size + 7) / 8 = pos := by rw [virtualOf_size s hs]; rfl
  have top : (extractorInput c v L).length ≤ 2 ^ 64 := vt.trans_le ht
  have wf : WF (chainIR pos N tab sd6) :=
    wf_chainIR pos N tab wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  have safe := safe_chainIR c v L loc hq top N tab (sd := sd6)
    ⟨trivial, trivial⟩ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))
  rw [vt] at safe
  have ref := boundsOk_of_safe safe wf s h.inv
  let startDyn0 : XIR := .seq (loadPL rP) (.blk [.op .add rP rP cOne])
  let start : XIR := .blk [.const rP (toWord (pos + 1))]
  let lastDyn : XIR := .seq (loadPL rKd) (.blk [.op .add rKd rKd cOne, .op .sub rCn5 rP rKd])
  let tailDyn : XIR := .seq (storesIR chB tab) (.seq sd6 startDyn)
  let tail : XIR := .seq (storesIR chB tab) (.seq sd6 (.blk (startPs pos)))
  have hstartEq : semXIR I startDyn0 s = semXIR J start s :=
    loadPL_add1_blk I J s rP pos [] h.inv h.scratch (by decide) (by decide) (by decide) hPL
  have startState : DenseState I J (semXIR J start s) := h.block _ (by
    simp +decide [Prim.dst, separate, rP, regs, rDensePos, rDenseTmp, rDenseAux])
  have hPL0 : rd (semXIR J start s).M pLSlot = toWord pos := by
    rw [hframe J start s (by simp +decide [start, Lo, Prim.dst, regs, rP]) pLSlot (by decide), hPL]
  have eqStart :
      semXIR I (.seq startDyn0 (denseReadAtDyn rN)) s =
        semXIR J (.seq start (readAt rN pos)) s := by
    calc semXIR I (.seq startDyn0 (denseReadAtDyn rN)) s
        = semXIR I (denseReadAtDyn rN) (semXIR I startDyn0 s) := rfl
      _ = semXIR I (denseReadAtDyn rN) (semXIR J start s) := by rw [hstartEq]
      _ = semXIR J (readAt rN pos) (semXIR J start s) :=
          denseReadAtDyn_exact I J _ rN pos startState (by unfold separate; decide) hPL0
      _ = semXIR J (.seq start (readAt rN pos)) s := rfl
  obtain ⟨countEq, countState, hPL1⟩ := denseCntDyn_model I J s pos h size hPL
  have eqPre :
      semXIR I (.seq denseCntDyn tailDyn) s = semXIR J (.seq (cntIR pos) tail) s := by
    let afterCnt := semXIR J (cntIR pos) s
    let afterTable := semXIR J (storesIR chB tab) afterCnt
    let afterSeed := semXIR J sd6 afterTable
    have hC : chEnd ≤ afterCnt.M.size := by simpa only [afterCnt, size_sem] using size
    have hT : chEnd ≤ afterTable.M.size := by simpa only [afterTable, size_sem] using hC
    have hPL2 : rd afterTable.M pLSlot = toWord pos := by
      have hs' : chB + tab.length ≤ afterCnt.M.size := by unfold chB chEnd at *; omega
      have hw : chB + tab.length < 2 ^ 64 := by unfold chB; omega
      obtain ⟨_, preserves, _, _⟩ := storesIR_sem J tab chB afterCnt countState.inv (by decide) hs' hw
      rw [preserves pLSlot (by decide) (by decide) (by decide) (Or.inr (by unfold pLSlot denseBase chB; omega)), hPL1]
    have hPL3 : rd afterSeed.M pLSlot = toWord pos := by
      have preserve := ((Lvm6.X.seedOK_sd6 J).2.2 afterTable (countState.stores tab hTab hC).inv hT).2.2
      rw [preserve pLSlot (by decide) (Or.inr (by unfold pLSlot denseBase hB; omega)), hPL2]
    have seed := (countState.stores tab hTab hC).seed hT
    have hstartTail : semXIR I startDyn afterSeed = semXIR J (.blk (startPs pos)) afterSeed :=
      loadPL_add1_blk I J afterSeed rWp pos
        [.const rEo 0, .const rPi 0, .const rTl 7, .const rTh 1, .const rTo 0, .const rMt 0]
        seed.inv seed.scratch (by decide) (by decide) (by decide) hPL3
    change semXIR I (.seq (storesIR chB tab) (.seq sd6 startDyn)) (semXIR I denseCntDyn s) =
      semXIR J (.seq (storesIR chB tab) (.seq sd6 (.blk (startPs pos)))) (semXIR J (cntIR pos) s)
    rw [countEq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq,
      sem_other_tape I J (storesIR chB tab) (noTape_stores chB tab),
      sem_other_tape I J sd6 (by exact ⟨trivial, trivial⟩), hstartTail]
  change BoundsOk J t (.seq (.seq (cntIR pos) tail) (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (wordIR N))) s at ref
  change BoundsOk I t (.seq (.seq denseCntDyn tailDyn) (.loopT Lvm.X.rCC rCn5 ⟨0, 1, 1⟩ (denseWord N))) s
  rw [boundsOk_seq, eqPre]
  refine ⟨?_, between_tapes_loop_bound I J _ _ _ _ _ _ _ ref.2 (noLoop_denseWord _)⟩
  rw [boundsOk_seq]
  refine ⟨?_, boundsOk_of_noLoopT'
    (show NoLoopT tailDyn from ⟨noLoopT_storesIR .., ⟨trivial, trivial⟩, noLoop_startDyn⟩) _⟩
  change BoundsOk I t (.seq (.seq (.seq startDyn0 (denseReadAtDyn rN))
      (.loopT rCW rN ⟨0, 1, 5⟩ denseCntBody)) lastDyn) s
  rw [boundsOk_seq, boundsOk_seq, eqStart]
  have ct : BoundsOk J t (cntIR pos) s := ref.1.1
  refine ⟨⟨boundsOk_of_noLoopT' (show NoLoopT (.seq startDyn0 (denseReadAtDyn rN)) from
    ⟨⟨noLoop_loadPL rP, trivial⟩, noLoop_denseReadAtDyn ..⟩) _, between_tapes_loop_bound I J _ _ _ _ _ _ _ ct.1.2
      noLoop_denseCntBody⟩, boundsOk_of_noLoopT' (show NoLoopT lastDyn from ⟨noLoop_loadPL rKd, trivial⟩) _⟩

end Lvm6.Balanced.Dense
