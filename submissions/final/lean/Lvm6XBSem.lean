-- New for H6 (L2, shape B): the shape-B front on the machine: the chain scan over `msgsB` realises the first-match
-- chain (`chainB_sem`), and after the three parses and `frontIRB` the four commitments' rows sit at `wBB i` and the
-- chain's answers at `ansB + 4p` (`front_semB`); with the replayed history (`front_histB`), the rows are the history's
-- commitments and the answer cells its samples (`front_heapB`). Twins of `Lvm6XChain`/`Lvm6FXFront`/`Lvm6FXGFront`.
import Lvm6XBHist

/-!
# The front at shape B on the machine

* `tabEntB_length`, `tabB_getD`, `msgB_ok`, `msgB_cap`, `fsQB_data`, `stateIn_fsQB`, `tabWB`, **`chainB_sem`**.
* `readGB_sem`; `frontStB`, `hasOut_frontIRB`, `read_stepB`, **`front_semB`**, **`front_heapB`**.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6.FD
open Lvm6.X
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E2 e2OfE)

/-- The static facts of B's chain, as one proposition. -/
abbrev ChainOKB : Prop := msgsB.all msgOkB = true ∧ nChB = 554 ∧ pzB < 2 ^ 32

theorem tabEntB_length (p : ℕ) : (tabEntB p).length = 4 := by unfold tabEntB; split <;> rfl

theorem tabB_getD {p k : ℕ} (hp : p ≤ nChB) (hk : k < 4) :
    (tabB).getD (4 * p + k) 0 = (tabEntB p).getD k 0 :=
  getD_flatMap4 (tabEntB) (tabEntB_length) _ p k (by omega) hk

theorem msgB_ok (hok : ChainOKB) {p : ℕ} (hp0 : 0 < p) (hpN : p < nChB) :
    (msgB p).1 % 8 = 0 ∧ (msgB p).2 % 8 = 0 ∧ (msgB p).1 + (msgB p).2 ≤ pzB ∧
      32 + (msgB p).2 ≤ queryCap := by
  have hl : p - 1 < (msgsB).length := by simp only [nChB] at hpN; omega
  have h := List.all_eq_true.mp hok.1 _ (List.getElem_mem hl)
  rw [msgB, List.getD_eq_getElem _ _ hl]
  simp only [msgOkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem msgB_cap (hok : ChainOKB) (p : ℕ) : 32 + (msgB p).2 ≤ queryCap := by
  rw [msgB]
  by_cases h : p - 1 < (msgsB).length
  · rw [List.getD_eq_getElem _ _ h]
    have h' := List.all_eq_true.mp hok.1 _ (List.getElem_mem h)
    simp only [msgOkB, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.2
  · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem fsQB_data {π : Proof} (p : ℕ) (hp0 : 0 < p) (d : Digest) :
    (fsQB π p d).data.toList =
      d.toList ++ (π.extract (msgB p).1 ((msgB p).1 + (msgB p).2)).data.toList := by
  rw [fsQB, if_neg (by omega), ByteArray.data_append, Array.toList_append]
  rfl

/-- Every query after `q₀` carries its state. -/
theorem stateIn_fsQB (hok : ChainOKB) (π : Proof) {p : ℕ} (hp0 : 0 < p) (d : Digest) :
    stateIn (fsQB π p d) = some d := by
  have hc := msgB_cap hok p
  have hd := fsQB_data (π := π) p hp0 d
  have hz : (fsQB π p d).size = 32 + (π.extract (msgB p).1 ((msgB p).1 + (msgB p).2)).size := by
    rw [fsQB, if_neg (by omega), ByteArray.size_append, digestBytes_size]
  generalize msgB p = m at hc hd hz
  have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by
    rw [ByteArray.size_extract]; omega
  generalize fsQB π p d = q at hd hz ⊢
  generalize π.extract m.1 (m.1 + m.2) = x at hd hz he
  have hl : q.data.toList.length = q.size := Array.length_toList
  rw [stateIn, if_pos ⟨by omega, by omega⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega), Vector.getElem_toList]

/-- **The table realises the chain's targets** on every proof of the shape's size. -/
theorem tabWB (hok : ChainOKB) (c : Digest) (π : Proof) (L : Log) (hs : π.size = pzB) :
    TabW (extractorInput c π L).toArray (fsQB π) (nChB) (tabB) := by
  have hpz := hok.2.2
  refine ⟨tabB_length, fun p hp0 hpN => ⟨?_, fun hpN' d => ?_⟩⟩
  · rw [tabB_getD hpN (by norm_num), tabEntB, if_neg (by omega)]
    show (toWord (5 + (msgB p).1 / 8)).toNat < 2 ^ 62
    have : (msgB p).1 ≤ pzB := by
      by_cases hp : p < nChB
      · have := (msgB_ok hok hp0 hp).2.2.1; omega
      · have hp' : p - 1 = (msgsB).length := by simp only [nChB] at hp hpN; omega
        rw [msgB, List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    generalize msgB p = m at this
    rw [toNat_toWord (by omega)]; omega
  · obtain ⟨ho, hl, hol, hq⟩ := msgB_ok hok hp0 hpN'
    have e0 := tabB_getD hpN (k := 0) (by norm_num)
    have e1 := tabB_getD hpN (k := 1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0, e1, tabEntB, if_neg (by omega)]
    have hz : (fsQB π p d).size = 32 + (msgB p).2 := by
      rw [fsQB, if_neg (by omega), ByteArray.size_append, extract_size π (by omega), digestBytes_size]
    refine ⟨by rw [hz]; rfl, by rw [hz]; omega, fun j hj => ?_⟩
    rw [hz] at hj
    rw [fsQB_data p hp0, packBytes_appendK _ _ (k := 4) (by simp)]
    show _ = if j < 4 then _ else (extractorInput c π L).toArray.getD
      ((toWord (5 + (msgB p).1 / 8)).toNat + (j - 4)) 0
    split_ifs with h4
    · rfl
    · generalize msgB p = m at ho hl hol hj ⊢
      obtain ⟨a, ha⟩ : ∃ a, m.1 = 8 * a := ⟨m.1 / 8, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, m.2 = 8 * n := ⟨m.2 / 8, by omega⟩
      rw [ha, hn] at hol ⊢
      rw [hn] at hj
      rw [toNat_toWord (by omega), getD_toArray,
        show 5 + 8 * a / 8 + (j - 4) = 5 + (a + (j - 4)) by omega,
        tape_getD_proof c π L (by rw [hs]; omega), ← List.getD_eq_getElem _ 0,
        extract_words π (by rw [hs]; omega) (by omega)]

/-! ## The scan at a shape -/

/-- **`chain6_sem`**: on a proof of the shape's size and a log with no state hit, the scan's answers at
`ansB + 4p` are the first-match chain's; the heap outside `[chB, chEnd)` is kept. -/
theorem chainB_sem (hok : ChainOKB) (c : Digest) (π : Proof) (L : Log)
    (hs : π.size = pzB) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (hS : ¬ StateHit L) (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size) :
    (∀ p < nChB, ∀ a, fmAns (fsQB π) zeroDL L p = some a → ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray (chainB) s).M (ansB + 4 * p + m) =
        (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (chainB) s).M y = rd s.M y) := by
  have hT : ∀ p d, 0 < p → stateIn (fsQB π p d) = some d := fun p d hp0 => stateIn_fsQB hok π hp0 d
  obtain ⟨-, hans, hheap⟩ := chainIR_sem (pL := posL (pzB)) c π L (hs_posL hs) hq ht (N := nChB)
    (by rw [hok.2.1]; norm_num) (tabWB hok c π L hs) (seedOK_sd6 _) (st₀ := zeroDL) (by rw [fsQB, if_pos rfl]; rfl) s hM hsz
  refine ⟨fun p hpN a ha m hm => ?_, hheap⟩
  have hsc := scanC_answers (N := nChB) (st₀ := zeroDL) hT hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nChB) (st₀ := zeroDL) (L := L) (T := fsQB π) hT hS).1
  have hpl : p < (scanC (fsQB π) (nChB) zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  have hg : (scanC (fsQB π) (nChB) zeroDL L).2.2.getD p default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [chainB, hans p hpl m hm, hg]


/-- **The reads of level `i` at shape B compute the committed rows** (`readG_sem`'s twin with `occB`). -/
theorem readGB_sem {i bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : bX ≤ s₂.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a))
    {capW wB : ℕ} {cap : List Digest} (hcl : cap.length = 2 ^ lvB i)
    (hcw : capW + 4 * 2 ^ lvB i < 2 ^ 62)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + occB i * 2 ^ htB i ≤ bX) :
    (∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (semXIR (extractorInput c π L).toArray (readGB i bX pL capW wB) s₂).M (wB + occB i * p + t) =
        (readRowG (htB i) (lvB i) 0 (occB i) L cap p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + occB i * 2 ^ htB i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (readGB i bX pL capW wB) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length,
      rd (semXIR (extractorInput c π L).toArray (readGB i bX pL capW wB) s₂).M (bX + a) = rd s₂.M (bX + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (readGB i bX pL capW wB) s₂).M := by
  have hlh := lvB_le_htB i
  have hh := htB_le i
  have hh2 : 2 ^ htB i ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) hh
  have hcl' : ∀ q < 2 ^ htB i, q / 2 ^ (htB i - lvB i) < cap.length := fun q hq => by
    rw [hcl, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' hlh]
    exact hq
  have r := readGIR_sem hbX hbX2 hpL c π L hs hq ht s hM hsz s₂ hM₂ hsz₂ hX₂ (ht' := htB i) (lv := lvB i) (z := 0)
    (occ := occB i) (capW := capW) (wB := wB) hcl' (by rw [hcl]; exact hcw) (by omega) (by omega)
    (by have := occB_le i; omega) hcap hwB (by simpa using hwB2)
  simp only [Nat.zero_add] at r
  exact r

/-! ## The machine -/

/-- **The state after the three parses and the shape-B front** (`preOutB frontIRB descB inp` runs `descB` from it). -/
def frontStB (inp : List Word) : St :=
  semXIR inp.toArray frontIRB (semXIR inp.toArray (parseIR pzB) (semXIR inp.toArray (parseIR pzG)
    (semXIR inp.toArray (parseIR pz6) (initSt (mem6 + mpwX * inp.length)))))

theorem preOutB_eq (descB : XIR) (inp : List Word) :
    preOutB frontIRB descB inp = semXIR inp.toArray descB (frontStB inp) := rfl

theorem hasOut_frontIRB : hasOut frontIRB = false := by
  simp only [frontIRB, readsIRB, readGB, chainB, chainIR, hasOut, hasOut_storesIR]
  decide

section Machine

variable {c : Digest} {π : Proof} {L : Log}

/-- One level's reads at shape B from a state that holds the index. -/
theorem read_stepB (hs : π.size = pzB) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (s : St) (hM : Inv s.M)
    (hsz : bXB + L.length + L.length ≤ s.M.size) {i : ℕ} (hi : i < 4) (s₂ : St) (hM₂ : Inv s₂.M)
    (hsz₂ : s₂.M.size = s.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bXB + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLB) s).M (bXB + a)) :
    (∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (semXIR (extractorInput c π L).toArray (readGB i bXB pLB (capWB i) (wBB i)) s₂).M
        (wBB i + occB i * p + t) = (rowsB i L (capB π i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wBB i ∨ wBB i + occB i * 2 ^ htB i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (readGB i bXB pLB (capWB i) (wBB i)) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (readGB i bXB pLB (capWB i) (wBB i)) s₂).M
      (bXB + a) = rd (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLB) s).M (bXB + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (readGB i bXB pLB (capWB i) (wBB i)) s₂).M ∧
    (semXIR (extractorInput c π L).toArray (readGB i bXB pLB (capWB i) (wBB i)) s₂).M.size = s.M.size := by
  have h5 := (levDB hi).2.2
  have hnum : 8 * (capWB i - 5) + 32 * 2 ^ lvB i ≤ pzB ∧ capWB i + 4 * 2 ^ lvB i < 2 ^ 62 ∧ regs ≤ wBB i ∧
      wBB i + occB i * 2 ^ htB i ≤ bXB := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [capWB, lvB, htB, occB, lanesB, wBB, bXB, pzB, regs] <;> norm_num
  obtain ⟨n1, n2, n3, n4⟩ := hnum
  have hcap : ∀ e (he : e < (capB π i).length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capWB i + 4 * e + m) 0 = (packBytes (capB π i)[e].toList).getD m 0 := by
    intro e he m hm
    have := capOf6_tape c π L (a := capWB i - 5) (lv := lvB i) (by rw [hs]; exact n1) e he m hm
    rw [show capWB i = 5 + (capWB i - 5) by omega]
    exact this
  obtain ⟨r1, r2, r3, r4⟩ := readGB_sem (i := i) (bX := bXB) (pL := pLB) (by simp [regs, bXB])
    (by simp [bXB]) (by simp [pLB]) c π L (by rw [hs]; rfl) hq ht s hM hsz s₂ hM₂ (by rw [hsz₂]; omega) hX₂
    (capOf6_length _ _ _) n2 hcap n3 n4
  exact ⟨r1, r2, fun a ha => (r3 a ha).trans (hX₂ a ha), r4, by rw [size_sem, hsz₂]⟩

/-- **The front's machine facts at shape B**: after both parses and the front, `Inv`, no output, the five levels'
rows at `wBB i`, the chain's answers at `ansB + 4p`. -/
theorem front_semB (hs : π.size = pzB) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontStB (extractorInput c π L)).M ∧ (frontStB (extractorInput c π L)).o = #[] ∧
    (∀ i < 4, ∀ p < 2 ^ htB i, ∀ t < occB i,
      rdK (frontStB (extractorInput c π L)).M (wBB i + occB i * p + t) = (rowsB i L (capB π i) p).getD t 0) ∧
    (∀ p < nChB, ∀ a, fmAns (fsQB π) zeroDL L p = some a → ∀ m < 4,
      rd (frontStB (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) := by
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hO : (frontStB (extractorInput c π L)).o = #[] := by
    rw [frontStB, sem_o _ _ _ hasOut_frontIRB, parse_o, parse_o, parse_o, initSt_o]
  suffices H : Inv (frontStB (extractorInput c π L)).M ∧
      (∀ i < 4, ∀ p < 2 ^ htB i, ∀ t < occB i,
        rdK (frontStB (extractorInput c π L)).M (wBB i + occB i * p + t) = (rowsB i L (capB π i) p).getD t 0) ∧
      (∀ p < nChB, ∀ a, fmAns (fsQB π) zeroDL L p = some a → ∀ m < 4,
        rd (frontStB (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) from
    ⟨H.1, hO, H.2.1, H.2.2⟩
  have hM₀a := inv_sem (extractorInput c π L).toArray (wf_parseIR pz6) h0
  have hM₀b := inv_sem (extractorInput c π L).toArray (wf_parseIR pzG) hM₀a
  have hM₀ := inv_sem (extractorInput c π L).toArray (wf_parseIR pzB) hM₀b
  have hz₀ : (semXIR (extractorInput c π L).toArray (parseIR pzB) (semXIR (extractorInput c π L).toArray
      (parseIR pzG) (semXIR (extractorInput c π L).toArray (parseIR pz6)
      (initSt (mem6 + mpwX * (extractorInput c π L).length))))).M.size =
      mem6 + mpwX * (extractorInput c π L).length := by
    rw [size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
  rw [frontStB, frontIRB, readsIRB]
  repeat rw [semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray (parseIR pzB) (semXIR (extractorInput c π L).toArray
    (parseIR pzG) (semXIR (extractorInput c π L).toArray (parseIR pz6)
    (initSt (mem6 + mpwX * (extractorInput c π L).length)))) = s₀ at hM₀ hz₀ ⊢
  have hlog := log_le_input c π L
  have hsz : bXB + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [mem6, bXB, mpwX]; omega
  -- the index, the chain
  have hM₁ := inv_sem (extractorInput c π L).toArray (wf_idxIR4 bXB pLB) hM₀
  have hz₁ := size_sem (extractorInput c π L).toArray (idxIR4 bXB pLB) s₀
  obtain ⟨cA, cK⟩ := chainB_sem chainOKB c π L hs hq ht hS _ hM₁
    (by rw [hz₁, hz₀]; simp only [chEnd, mem6]; omega)
  have hM₂ := inv_sem (extractorInput c π L).toArray wf_chainB hM₁
  have hz₂ : (semXIR (extractorInput c π L).toArray (chainB)
      (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLB) s₀)).M.size = s₀.M.size := by
    rw [size_sem, size_sem]
  have hX₂ : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (chainB)
      (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLB) s₀)).M (bXB + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLB) s₀).M (bXB + a) := fun a _ =>
    cK _ (by simp only [regs, bXB]; omega) (Or.inr (by simp only [chEnd, bXB]; omega))
  generalize semXIR (extractorInput c π L).toArray (chainB)
    (semXIR (extractorInput c π L).toArray (idxIR4 bXB pLB) s₀) = s₂ at cA cK hM₂ hz₂ hX₂ ⊢
  -- the four reads
  obtain ⟨a0, f0, x0, m0, z0⟩ := read_stepB hs hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hX₂
  generalize semXIR (extractorInput c π L).toArray (readGB 0 bXB pLB (capWB 0) (wBB 0)) s₂ = t0
    at a0 f0 x0 m0 z0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ := read_stepB hs hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 x0
  generalize semXIR (extractorInput c π L).toArray (readGB 1 bXB pLB (capWB 1) (wBB 1)) t0 = t1
    at a1 f1 x1 m1 z1 ⊢
  obtain ⟨a2, f2, x2, m2, z2⟩ := read_stepB hs hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 x1
  generalize semXIR (extractorInput c π L).toArray (readGB 2 bXB pLB (capWB 2) (wBB 2)) t1 = t2
    at a2 f2 x2 m2 z2 ⊢
  obtain ⟨a3, f3, -, m3, -⟩ := read_stepB hs hq ht s₀ hM₀ hsz (i := 3) (by norm_num) t2 m2 z2 x2
  generalize semXIR (extractorInput c π L).toArray (readGB 3 bXB pLB (capWB 3) (wBB 3)) t2 = t3
    at a3 f3 m3 ⊢
  -- below `wBB k`, the later reads keep the heap
  have k1 : ∀ y, regs ≤ y → y < wBB 1 → rd t3.M y = rd t0.M y := fun y hy hy' => by
    rw [f3 y hy (Or.inl (by simp only [wBB] at hy' ⊢; omega)),
      f2 y hy (Or.inl (by simp only [wBB] at hy' ⊢; omega)), f1 y hy (Or.inl hy')]
  have k2 : ∀ y, regs ≤ y → y < wBB 2 → rd t3.M y = rd t1.M y := fun y hy hy' => by
    rw [f3 y hy (Or.inl (by simp only [wBB] at hy' ⊢; omega)), f2 y hy (Or.inl hy')]
  have k3 : ∀ y, regs ≤ y → y < wBB 3 → rd t3.M y = rd t2.M y := fun y hy hy' => f3 y hy (Or.inl hy')
  refine ⟨m3, fun i hi p hp t htt => ?_, fun p hp a ha m hm => ?_⟩
  · have hy : ∀ k, i < k → k < 4 → wBB i + occB i * p + t < wBB k := by
      intro k hik hk
      have hpt : occB i * p + t < occB i * 2 ^ htB i := by
        calc occB i * p + t < occB i * p + occB i := by omega
          _ = occB i * (p + 1) := by ring
          _ ≤ occB i * 2 ^ htB i := Nat.mul_le_mul_left _ hp
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;>
        simp only [wBB, occB, lanesB, htB] at hpt ⊢ <;> omega
    have hr : regs ≤ wBB i + occB i * p + t := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp only [wBB, regs] <;> omega
    unfold rdK
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [k1 _ hr (hy 1 (by norm_num) (by norm_num))]; exact a0 p hp t htt
    · rw [k2 _ hr (hy 2 (by norm_num) (by norm_num))]; exact a1 p hp t htt
    · rw [k3 _ hr (hy 3 (by norm_num) (by norm_num))]; exact a2 p hp t htt
    · exact a3 p hp t htt
  · have hn := chainOKB.2.1
    norm_num at hn
    have hy : ansB + 4 * p + m < wBB 0 := by simp only [ansB, wBB]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wBB] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p hp a ha m hm


end Machine

/-- **The shape-B front on the history** (`front6_heap`'s twin): on a `pzB`-byte proof whose `schemeBU` replay
returns `(x, h)` for a program following B's operations: `Inv`, no output, the four commitments' rows at `wBB i`, the
history's samples at the chain's answer cells. -/
theorem front_heapB (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂ x))
    (hE : (Lvm6.Cert.schemeBU Φ vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hs : π.size = pzB)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontStB (extractorInput c π L)).M ∧ (frontStB (extractorInput c π L)).o = #[] ∧
    (commits h).length = 4 ∧
    (∀ i < 4, ((commits h).getD i default).1 = htB i ∧ ((commits h).getD i default).2.1 = zpB i + occB i ∧
      (∀ p, ∀ t < zpB i, (((commits h).getD i default).2.2 p).getD t 0 = 0) ∧
      ∀ p < 2 ^ htB i, ∀ t < occB i, rdK (frontStB (extractorInput c π L)).M (wBB i + occB i * p + t) =
        (((commits h).getD i default).2.2 p).getD (zpB i + t) 0) ∧
    (∀ j (hj : j < (samples h).length), j + 2 < nChB ∧
      Lvm6.X.rdE2 (frontStB (extractorInput c π L)).M (ansB + 4 * (j + 2)) = e2OfE (samples h)[j]) := by
  obtain ⟨hc, hcm, -⟩ := front_histB Φ vk P₂ ok₂ hF hQ hE
  obtain ⟨m1, m2, m3, m4⟩ := front_semB (c := c) hs hq ht hS
  refine ⟨m1, m2, by rw [hcm]; simp, fun i hi => ?_, fun j hj => ?_⟩
  · have hg : (commits h).getD i default =
        (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsB i L (capB π i) p) := by
      rw [hcm, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hg]
    refine ⟨rfl, rfl, fun p t htz => ?_, fun p hp t htt => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa using htz), List.getD_replicate]
      simp [htz]
    · rw [m3 i hi p hp t htt, List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
        Nat.add_sub_cancel_left]
  · obtain ⟨a, ha1, ha2, ha3⟩ := hc j hj
    refine ⟨ha3, ?_⟩
    have w0 := m4 (j + 2) ha3 a ha1 0 (by norm_num)
    have w1 := m4 (j + 2) ha3 a ha1 1 (by norm_num)
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [ha2, e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [Nat.add_zero] at w0
    rw [w0, show ansB + 4 * (j + 2) + 1 = ansB + 4 * (j + 2) + 1 from rfl, w1,
      wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
    rfl


end Lvm6.XB
