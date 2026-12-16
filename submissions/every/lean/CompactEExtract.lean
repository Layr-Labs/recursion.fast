-- Extractor realization for CompactE (`308,968 B`) and raw (`324,408 B`) unified `3L-766` proofs.
-- Reuses `Wide.descent` tail (`level 2 ;; level 1 ;; level 0 ;; finish`) and `outIR24` verbatim.
import CompactECodec
import R15Extract
import ShortFrontBridge

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Lvm6.CompactE

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6.X Lvm6.X.ScheduleChain Lvm6.X.Wide Lvm6.Whir
open ShortFrontAligned
attribute [local irreducible] layout expandFront setup
open LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open Lvm6.Node.R14 (P17T24 shV24)
open RecursionFast.WitnessSending (decode)

/-! ## Compact proof geometry and static checks -/

abbrev pzE : ℕ := compactLenE
abbrev pLE : ℕ := posL pzE

theorem pzE_value : pzE = 308968 := rfl
theorem pLE_value : pLE = 38626 := rfl

theorem msgs24_inFront_checked :
    msgs24.all (fun m =>
      inFront m.1 m.2 &&
      decide (rawToCompactFront m.1 % 8 = 0) &&
      decide (rawToCompactFront m.1 + m.2 ≤ pzE)) = true := by
  decide +kernel

theorem msg24_inFront {p : ℕ} (hp0 : 0 < p) (hpN : p < nch24) :
    inFront (msg24 p).1 (msg24 p).2 = true ∧
    rawToCompactFront (msg24 p).1 % 8 = 0 ∧
    rawToCompactFront (msg24 p).1 + (msg24 p).2 ≤ pzE := by
  have hl : p - 1 < msgs24.length := by simp only [nch24] at hpN; omega
  have h := List.all_eq_true.mp msgs24_inFront_checked _ (List.getElem_mem hl)
  rw [msg24, List.getD_eq_getElem _ _ hl]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## Compact front: FS chain + cap reads -/

def tabEnt24E (p : ℕ) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else
    [toWord (32 + (msg24 p).2), toWord (5 + rawToCompactFront (msg24 p).1 / 8), 0, 0]

def tab24E : List Word := (List.range (nch24 + 1)).flatMap tabEnt24E

def chain24E : XIR := .seq setup (denseChain pLE nch24 tab24E sd6)

theorem tabEnt24E_length (p : ℕ) : (tabEnt24E p).length = 4 := by unfold tabEnt24E; split <;> rfl

theorem tab24E_length : tab24E.length = 4 * (nch24 + 1) := by
  have h : ∀ n : ℕ, ((List.range n).flatMap tabEnt24E).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    simp only [tabEnt24E_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    ring
  exact h _

theorem tab24E_getD {p k : ℕ} (hp : p ≤ nch24) (hk : k < 4) :
    tab24E.getD (4 * p + k) 0 = (tabEnt24E p).getD k 0 :=
  getD_flatMap4 tabEnt24E tabEnt24E_length _ p k (by omega) hk

theorem tabW24E (c : Digest) {π π' : Proof} (hE : expandE π = some π') (L : Log) :
    Lvm.X.TabW (extractorInput c (virtualTape π) L).toArray (fsQ24 π') nch24 tab24E := by
  obtain ⟨hsz, -, hsz', _⟩ := expandE_spec hE
  have hv : (virtualTape π).size = compactLenE := virtualTape_size π hsz
  refine ⟨tab24E_length, fun p hp0 hpN => ⟨?_, fun hpN' d => ?_⟩⟩
  · rw [tab24E_getD hpN (by norm_num), tabEnt24E, ite_eq_right (by omega)]
    show (toWord (5 + rawToCompactFront (msg24 p).1 / 8)).toNat < 2 ^ 62
    have hle : rawToCompactFront (msg24 p).1 ≤ pzE := by
      by_cases hp : p < nch24
      · have := (msg24_inFront hp0 hp).2.2; omega
      · have hp' : p - 1 = msgs24.length := by simp only [nch24] at hp hpN; omega
        rw [msg24, List.getD_eq_default _ _ (by omega)]
        decide
    generalize rawToCompactFront (msg24 p).1 = rc at hle
    rw [toNat_toWord (by simp only [pzE, compactLenE] at hle; omega)]
    simp only [pzE, compactLenE] at hle; omega
  · obtain ⟨ho, hl, hol, hq⟩ := msg24_ok hp0 hpN'
    obtain ⟨hif, hrc8, hrcl⟩ := msg24_inFront hp0 hpN'
    have e0 := tab24E_getD hpN (k := 0) (by norm_num)
    have e1 := tab24E_getD hpN (k := 1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0, e1, tabEnt24E, ite_eq_right (by omega)]
    have hz : (fsQ24 π' p d).size = 32 + (msg24 p).2 := by
      rw [fsQ24, ite_eq_right (by omega), ByteArray.size_append,
        extract_size π' (by rw [hsz']; exact hol), digestBytes_size]
    refine ⟨by rw [hz]; rfl, by rw [hz]; simp only [queryCap] at hq; omega, fun j hj => ?_⟩
    rw [hz] at hj
    rw [fsQ24_data p hp0, expandE_extract_view hE hif (π.extract logicalFront π.size), packBytes_appendK _ _ (k := 4) (by simp)]
    show _ = if j < 4 then _ else (extractorInput c (virtualTape π) L).toArray.getD
      ((toWord (5 + rawToCompactFront (msg24 p).1 / 8)).toNat + (j - 4)) 0
    split_ifs with h4
    · rfl
    · set rc := rawToCompactFront (msg24 p).1
      set mlen := (msg24 p).2
      obtain ⟨a, ha⟩ : ∃ a, rc = 8 * a := ⟨rc / 8, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, mlen = 8 * n := ⟨mlen / 8, by omega⟩
      rw [ha, hn] at hrcl ⊢
      rw [hn] at hj
      have ha64 : 5 + 8 * a / 8 < 2 ^ 64 := by simp only [pzE, compactLenE] at hrcl; omega
      rw [toNat_toWord ha64, getD_toArray,
        show 5 + 8 * a / 8 + (j - 4) = 5 + (a + (j - 4)) by omega,
        tape_getD_proof c (virtualTape π) L (by rw [hv]; simp only [pzE, compactLenE] at hrcl ⊢; omega),
        ← List.getD_eq_getElem _ 0,
        ← virtualTape, extract_words (virtualTape π) (a := a) (n := n) (j := j - 4) (by rw [hv]; simp only [pzE, compactLenE] at hrcl ⊢; omega) (by omega)]

theorem chain24E_sem (c : Digest) {π π' : Proof} (hE : expandE π = some π') (L : Log)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (hS : ¬ StateHit L) (s : St) (hM : Inv s.M) (hsz : denseBase + denseWords ≤ s.M.size) :
    (∀ p < nch24, ∀ a, fmAns (fsQ24 π') zeroDL L p = some a → ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray chain24E s).M (ansB + 4 * p + m) =
        (packBytes a.toList).getD m 0) ∧
    (∀ y, bX6 ≤ y →
      rd (semXIR (extractorInput c π L).toArray chain24E s).M y = rd s.M y) := by
  have hs : π.size = pzE := (expandE_spec hE).1
  have hv : (virtualTape π).size = pzE := virtualTape_size π hs
  have vt := tape_length_eq c π (virtualTape π) L (hv.trans hs.symm)
  have hT : ∀ p d, 0 < p → stateIn (fsQ24 π' p d) = some d := fun p d hp0 => stateIn_fsQ24 π' hp0 d
  have init := setup_model c π L s hs hM hsz
  let s₁ := semXIR (extractorInput c π L).toArray setup s
  have room : chEnd ≤ s₁.M.size := by
    rw [show s₁.M.size = s.M.size from size_sem ..]
    exact le_trans (by decide : chEnd ≤ denseBase + denseWords) hsz
  have equiv := denseChain_exact _ _ s₁ pLE nch24 tab24E
    (by rw [nch24_exact]; decide) (by rw [tab24E_length, nch24_exact]; decide) init room
  obtain ⟨-, hans, hheap⟩ := chainIR_sem (pL := pLE) c (virtualTape π) L (hs_posL hv) hq
    (vt.trans_le ht) (N := nch24) chainStatic24.2.1 (tabW24E c hE L) (seedOK_sd6 _)
    (st₀ := zeroDL) (by rfl) s₁ init.inv room
  rw [chain24E, semXIR_seq, equiv]
  refine ⟨fun p hpN a ha m hm => ?_, fun y hy => ?_⟩
  swap
  · have heap : regs ≤ y := le_trans (by decide : regs ≤ bX6) hy
    exact (hheap y heap (Or.inr (le_trans (by decide : chEnd ≤ bX6) hy))).trans
      (setup_other _ _ hM hsz y heap (Or.inr (le_trans (by decide : denseBase+denseWords ≤ bX6) hy)))
  have hsc := scanC_answers (N := nch24) (st₀ := zeroDL) hT hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nch24) (st₀ := zeroDL) (L := L) (T := fsQ24 π') hT hS).1
  have hpl : p < (scanC (fsQ24 π') nch24 zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  have hg : (scanC (fsQ24 π') nch24 zeroDL L).2.2.getD p default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [hans p hpl m hm, hg]

def capW24E : ℕ → ℕ
  | 0 => 108
  | 1 => 9960
  | _ => 10275

def cap24E (π : Proof) (i : ℕ) : List Digest := capOf6 π (8 * (capW24E i - 5)) (lvH i)

theorem cap24E_eq {π π' : Proof} (hE : expandE π = some π') {i : ℕ} (hi : i < 3) :
    cap24E π i = cap24 π' i := by
  obtain ⟨hsz, -, hsz', hb, head, tail⟩ := expandE_spec hE
  obtain ⟨hbl, _, _, h0, h1, _⟩ := expandBody_spec hb
  have first (i : ℕ) (hi : i < directEnd) : (packedBody π).get! i = π.get! i := by
    have eq := (ByteArray.extract_eq_extract_iff_getElem (as := packedBody π) (bs := π)
      (i := 0) (j := 0) (len := directEnd) (by rw [hbl]; decide) (by rw [hsz]; decide)).mp
      (by simpa using head) i hi
    rw [get!_eq_data_getElem _ _ (hi.trans_le (by rw [hbl]; decide)),
        get!_eq_data_getElem _ _ (hi.trans_le (by rw [hsz]; decide))]
    simp only [Nat.zero_add] at eq
    exact eq
  have rest (i : ℕ) (hi : directStart ≤ i) (hi' : i < frontLenE) :
      (packedBody π).get! i = π.get! (i - spared) := by
    have eq := (ByteArray.extract_eq_extract_iff_getElem (as := packedBody π) (bs := π)
      (i := 83104) (j := 75568) (len := 11448) (by rw [hbl]; decide) (by rw [hsz]; decide)).mp
      (by exact tail) (i - 83104) (by simp only [directStart, frontLenE] at hi hi'; omega)
    change 83104 ≤ i at hi
    change i < 94552 at hi'
    rw [get!_eq_data_getElem _ _ (by rw [hbl]; unfold bodyLenE; omega),
        get!_eq_data_getElem _ _ (by rw [hsz]; unfold compactLenE; omega)]
    simp only [Nat.add_sub_of_le hi, show 75568 + (i - 83104) = i - spared by unfold spared; omega] at eq
    exact eq
  unfold cap24E cap24 capOf6
  apply List.map_congr_left
  intro e he
  have hlt : e < 2 ^ lvH i := List.mem_range.mp he
  apply Vector.ext
  intro j hj
  simp only [xWin, xDg, xQb, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hget : ∀ (b : ByteArray) (k : ℕ), k < b.size → b.data.toList[k]?.getD 0 = b.get! k := by
    intro b k hk
    rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hk), Option.getD_some,
      get!_eq_data_getElem b k hk]; rfl
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp only [capW24E, capW24, lvH] at hlt ⊢
    rw [hget π _ (by rw [hsz]; simp only [compactLenE]; omega),
      hget π' _ (by rw [hsz']; simp only [rawLenE]; omega),
      h0 _ (by simp only [f0Len]; omega), first _ (by unfold directEnd; omega)]
  · simp only [capW24E, capW24, lvH] at hlt ⊢
    rw [hget π _ (by rw [hsz]; simp only [compactLenE]; omega),
      hget π' _ (by rw [hsz']; simp only [rawLenE]; omega),
      h0 _ (by simp only [f0Len]; omega), rest _ (by unfold directStart; omega)
        (by unfold frontLenE; omega)]
    apply congrArg (fun idx => π.get! idx)
    unfold spared; omega
  · simp only [capW24E, capW24, lvH] at hlt ⊢
    rw [hget π _ (by rw [hsz]; simp only [compactLenE]; omega),
      hget π' _ (by rw [hsz']; simp only [rawLenE]; omega)]
    have e1 : 8 * (27993 - 5) + 32 * e + j = f1Start + (440 + 32 * e + j) := by
      simp only [f1Start]; omega
    rw [e1, h1 _ (by simp only [f1Len]; omega),
      rest _ (by unfold f0Len directStart; omega) (by unfold f0Len frontLenE; omega)]
    apply congrArg (fun idx => π.get! idx)
    unfold f0Len spared; omega

def read24IRE (i : ℕ) : XIR :=
  readGIR bX6 pLE (capW24E i) (wB6 i) (2 ^ htH i) (htH i - lvH i) (readPad24 i) (readOcc24 i)

def readsIR24E : XIR :=
  .seq (read24IRE 0) (.seq (read24IRE 1) (read24IRE 2))

def frontIR24E : XIR := .seq (idxIR4 bX6 pLE) (.seq chain24E readsIR24E)

theorem wf_chain24E : WF chain24E :=
  ⟨wf_setup, wf_denseChain ..⟩

theorem wf_read24IRE (i : ℕ) : WF (read24IRE i) := wf_readGIR ..

theorem wf_frontIR24E : WF frontIR24E :=
  ⟨wf_idxIR4 _ _, wf_chain24E, wf_read24IRE _, wf_read24IRE _, wf_read24IRE _⟩

theorem hasOut_frontIR24E : hasOut frontIR24E = false := by
  simp only [frontIR24E, chain24E, hasOut, hasOut_setup, hasOut_denseChain]
  decide

theorem noLoopT_reads24E : NoLoopT readsIR24E :=
  ⟨noLoopT_readGIR .., noLoopT_readGIR .., noLoopT_readGIR ..⟩

theorem cost_chain24E (t : ℕ) :
    cost chain24E t ≤ 560000 + 240 * t := by
  have a := cost_setup t
  have b := cost_denseChain_le pLE nch24 tab24E t
  rw [tab24E_length, nch24_exact] at b
  rw [chain24E, cost, nch24_exact]
  omega

theorem cost_reads24E (t : ℕ) : cost readsIR24E t ≤ 2 ^ 38 := by
  have h (i : ℕ) (hi : i < 3) : cost (read24IRE i) t =
      14 + 2 ^ htH i * (6572 + 6532 * (htH i - lvH i) + 9 * readPad24 i + 25 * readOcc24 i) := by
    unfold read24IRE
    rw [cost_readGIR _ _ _ _ _ _ _ _ t] <;> interval_cases i <;> decide
  simp only [readsIR24E, cost, h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  decide

theorem sizeIR_chain24E : sizeIR chain24E ≤ 554400 := by
  have a := size_setup
  have b := size_denseChain_le pLE nch24 tab24E
  rw [tab24E_length, nch24_exact] at b
  rw [chain24E, sizeIR_seq, nch24_exact]
  omega

theorem sizeIR_front24E : sizeIR frontIR24E ≤ 557000 := by
  rw [frontIR24E, sizeIR_seq, sizeIR_seq]
  have hidx : sizeIR (idxIR4 bX6 pLE) = 294 := by decide
  have h := sizeIR_chain24E
  have hr : sizeIR readsIR24E = 1691 := by simp only [readsIR24E, sizeIR, read24IRE, sizeIR_readGIR]
  omega

theorem bounds_front24E (c : Digest) (π : Proof) (L : Log) (hs : π.size = pzE)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hinv : Inv s.M) (room : denseBase + denseWords ≤ s.M.size) :
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length frontIR24E s := by
  let I := (extractorInput c π L).toArray
  let s₁ := semXIR I (idxIR4 bX6 pLE) s
  have inv := inv_sem I (wf_idxIR4 bX6 pLE) hinv
  have big : denseBase + denseWords ≤ s₁.M.size := by simpa only [s₁, size_sem] using room
  have a := setup_model c π L s₁ hs inv big
  have b : chEnd ≤ (semXIR I setup s₁).M.size := by
    rw [size_sem]
    exact le_trans (by decide : chEnd ≤ denseBase + denseWords) big
  have ok := bounds_layeredChain c π L hs hq ht _ a b nch24 tab24E
  rw [hs] at ok
  refine ⟨boundsOk_of_safe (safe_idxIR4 bX6 pLE (by decide)
      (tape_count_le4 c π L (hs_posL hs) ht)) (wf_idxIR4 ..) _ hinv, ?_⟩
  exact ⟨⟨boundsOk_of_noLoopT noLoop_setup _, ok⟩, boundsOk_of_noLoopT noLoopT_reads24E _⟩

theorem read24E_step {c : Digest} {π : Proof} {L : Log}
    (hs : π.size = pzE) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (s : St) (hM : Inv s.M)
    (hsz : bX6 + L.length + L.length ≤ s.M.size) {i : ℕ} (hi : i < 3) (s₂ : St) (hM₂ : Inv s₂.M)
    (hsz₂ : s₂.M.size = s.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX6 + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pLE) s).M (bX6 + a)) :
    (∀ p < 2 ^ htH i, ∀ t < occH i,
      rdK (semXIR (extractorInput c π L).toArray (read24IRE i) s₂).M
        (wB6 i + occH i * p + t) = (rows24 i L (cap24E π i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB6 i ∨ wB6 i + occH i * 2 ^ htH i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (read24IRE i) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (read24IRE i) s₂).M
      (bX6 + a) = rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pLE) s).M (bX6 + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (read24IRE i) s₂).M ∧
    (semXIR (extractorInput c π L).toArray (read24IRE i) s₂).M.size = s.M.size := by
  have hnum : 8 * (capW24E i - 5) + 32 * 2 ^ lvH i ≤ pzE ∧ capW24E i + 4 * 2 ^ lvH i < 2 ^ 62 ∧ regs ≤ wB6 i ∧
      wB6 i + occH i * 2 ^ htH i ≤ bX6 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp only [capW24E, lvH, htH, occH, wB6, bX6, pzE_value, regs] <;> norm_num
  obtain ⟨n1, n2, n3, n4⟩ := hnum
  have hc0 : 5 ≤ capW24E i := by interval_cases i <;> decide
  have hcap : ∀ e (he : e < (cap24E π i).length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capW24E i + 4 * e + m) 0 = (packBytes (cap24E π i)[e].toList).getD m 0 := by
    intro e he m hm
    have := capOf6_tape c π L (a := capW24E i - 5) (lv := lvH i) (by rw [hs]; exact n1) e he m hm
    rw [show capW24E i = 5 + (capW24E i - 5) by omega]
    exact this
  have hz : readPad24 i + readOcc24 i = occH i := padWidth24 i
  have hcapLen := capOf6_length π (8 * (capW24E i - 5)) (lvH i)
  have hcl : ∀ q < 2 ^ htH i, q / 2 ^ (htH i - lvH i) < (cap24E π i).length := by
    intro q hq
    rw [cap24E, hcapLen, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      Nat.add_sub_cancel' (lvH_le_htH i)]
    exact hq
  have hn : 2 ^ htH i < 2 ^ 62 := (Nat.pow_le_pow_right (by decide) (htH_le i)).trans_lt (by decide)
  have hd : htH i - lvH i < 64 := by have := htH_le i; omega
  have ho : readOcc24 i < 2 ^ 60 := by
    by_cases h : i = 0 <;> simp [readOcc24, h]
  obtain ⟨r1, r2, r3, r4⟩ := readGIR_sem (bX := bX6) (pL := pLE) (by simp [regs, bX6])
    (by simp [bX6]) (by decide) c π L (by rw [hs]; rfl) hq ht s hM hsz
    s₂ hM₂ (by rw [hsz₂]; omega) hX₂ (z := readPad24 i) (occ := readOcc24 i)
    hcl (by rw [cap24E, hcapLen]; exact n2) hn hd ho hcap n3 (by rw [hz]; exact n4)
  exact ⟨by simpa only [read24IRE, hz, rows24] using r1,
    by simpa only [read24IRE, hz] using r2, fun a ha => (r3 a ha).trans (hX₂ a ha),
    r4, by rw [size_sem, hsz₂]⟩

/-! ## Compact fill table (`fillIR24E`) and shared descent tail -/

def compactSrc : Src → Src
  | .rd off w => .rd (tailOffset off) w
  | s => s

def openSources24E : List Src := openSources24.map compactSrc

def fillTab24E : List (Bool × ℕ × ℕ) :=
  reqs24.flatMap fun r => cpOf (openSources24E.getD (r.1 - firstOpenEvent24) default) r.2

def fillIR24E : XIR := cpsIR fillTab24E

theorem fill24E_checked :
    reqs24.all (fun r =>
      match openSources24.getD (r.1 - firstOpenEvent24) default with
      | .rd off w => decide (w = 16 ∧ off % 8 = 0 ∧ tailOffset off % 8 = 0 ∧
          tailOffset off + 16 ≤ pzE ∧ directStart ≤ rawToCompactFront off) && inFront off 16
      | _ => true) = true ∧
    fillTab24E.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTab24E.map fun e => e.2.2) = true ∧
    fillTab24E.length = 358 := by
  decide +kernel

theorem fillIR24E_sem (I : Array Word) (s : St) (hM : Inv s.M) (hs : 67108864 ≤ s.M.size) :
    (∀ e ∈ fillTab24E, rd (semXIR I fillIR24E s).M e.2.2 = cpV I s.M e) ∧
    (∀ y, regs ≤ y → y ∉ fillTab24E.map (fun e => e.2.2) →
      rd (semXIR I fillIR24E s).M y = rd s.M y) ∧
    Inv (semXIR I fillIR24E s).M ∧ (semXIR I fillIR24E s).o = s.o ∧
    (semXIR I fillIR24E s).M.size = s.M.size :=
  cpsIR_sem I 33554432 67108864 fillTab24E s hM hs fill24E_checked.2.1
    (nodup_of_sortedLt fill24E_checked.2.2.1)

theorem fillIR24E_bound : PartOk fillIR24E 7522 ∧ sizeIR fillIR24E ≤ 7522 := by
  have h : 21 * fillTab24E.length + 4 ≤ 7522 := by rw [fill24E_checked.2.2.2]
  unfold fillIR24E
  generalize fillTab24E = tab at h ⊢
  exact ⟨⟨wf_cpsIR tab, noLoopT_cpsIR tab, fun t => outs_cpsIR t tab, fun t => (cost_cpsIR t tab).trans h⟩,
    (sizeIR_cpsIR tab).trans h⟩

theorem fill24E_preservesRows {I : Array Word} {s : St} (hM : Inv s.M) (hsz : 67108864 ≤ s.M.size)
    {i : ℕ} (hi : i < 3) (p t : ℕ) :
    rdK (semXIR I fillIR24E s).M (wB6 i + occH i * p + t) =
      rdK s.M (wB6 i + occH i * p + t) := by
  have hlo : 67108864 ≤ wB6 i + occH i * p + t := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp only [wB6] <;> omega
  have hhi : wB6 i + occH i * p + t ∉ fillTab24E.map (fun e => e.2.2) := by
    intro h
    obtain ⟨e, he, heq⟩ := List.mem_map.mp h
    have hf := List.all_eq_true.mp fill24E_checked.2.1 e he
    simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at hf
    omega
  unfold rdK
  rw [(fillIR24E_sem I s hM hsz).2.1 _ (by simp only [regs]; omega) hhi]

theorem compactSrc_getD (n : ℕ) (hn : firstOpenEvent24 ≤ n) (hlt : n - firstOpenEvent24 < openSources24.length) :
    openSources24E.getD (n - firstOpenEvent24) default =
      compactSrc (srcs24.getD n default) := by
  have hdrop : srcs24.getD n default = openSources24.getD (n - firstOpenEvent24) default := by
    rw [← openingSourceTable24.2.1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_drop, show firstOpenEvent24 + (n - firstOpenEvent24) = n by omega]
  rw [hdrop, openSources24E, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt),
    List.getElem_map, List.getD_eq_getElem _ _ hlt]

theorem reqs24_open_lt :
    reqs24.all (fun r => decide (r.1 - firstOpenEvent24 < openSources24.length)) = true := by
  decide +kernel

theorem req_smp24E {I : Array Word} {Mf M : Mem} {S : Scheme} {π' : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (ScheduleChain.EvSrc S shV24 π' L) srcs24 h)
    (hfill : ∀ e ∈ fillTab24E, rd M e.2.2 = cpV I Mf e)
    (hch : ∀ p < nch24, ∀ a, fmAns (fsQ24 π') zeroDL L p = some a → ∀ m < 4,
      rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : ℕ} (hr : (n, dst) ∈ reqs24) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    rdE2 M dst = e2OfE cc := by
  have hev := ev_at24 hf he
  have hok := List.all_eq_true.1 fill24_checked.2.2.2.1 _ hr
  unfold srcOKAt at hok
  have hge : firstOpenEvent24 ≤ n := by
    have := List.all_eq_true.1 reqs24_ge _ hr
    simpa using this
  have hlt : n - firstOpenEvent24 < openSources24.length := by
    have := List.all_eq_true.1 reqs24_open_lt _ hr
    simpa using this
  have hmem : ∀ e ∈ cpOf (compactSrc (srcs24.getD n default)) dst, e ∈ fillTab24E := fun e he' => by
    rw [fillTab24E]
    refine List.mem_flatMap.2 ⟨(n, dst), hr, ?_⟩
    rw [compactSrc_getD n hge hlt]
    exact he'
  revert hev hok hmem
  cases srcs24.getD n default with
  | smp p =>
    intro hev hok hmem
    obtain ⟨a, ha, rfl⟩ := hev
    simp only [decide_eq_true_eq] at hok
    have w0 := hfill _ (hmem (true, ansB + 4 * p, dst) (by simp [compactSrc, cpOf]))
    have w1 := hfill _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [compactSrc, cpOf]))
    simp only [cpV, ite_true] at w0 w1
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [w0, w1]
    rw [nch24_exact] at hch
    have c0 := hch p hok a ha 0 (by norm_num)
    have c1 := hch p hok a ha 1 (by norm_num)
    rw [Nat.add_zero] at c0
    rw [c0, c1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
    rfl
  | rd off w => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

theorem req_rd24E {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {π π' : Proof} {L : Log} {h : List Ev}
    (hE : expandE π = some π')
    (hI : I = (extractorInput c π L).toArray) (hS : S.decE = Lvm.FS.eOfBytes)
    (hf : List.Forall₂ (ScheduleChain.EvSrc S shV24 π' L) srcs24 h)
    (hfill : ∀ e ∈ fillTab24E, rd M e.2.2 = cpV I Mf e)
    {n dst : ℕ} (hr : (n, dst) ∈ reqs24) {x : E} (he : h[n]? = some (Ev.read x)) :
    rdE2 M dst = e2OfE x := by
  obtain ⟨hsz, -, hsz', _⟩ := expandE_spec hE
  have hev := ev_at24 hf he
  have hge : firstOpenEvent24 ≤ n := by
    have := List.all_eq_true.1 reqs24_ge _ hr; simpa using this
  have hlt : n - firstOpenEvent24 < openSources24.length := by
    have := List.all_eq_true.1 reqs24_open_lt _ hr; simpa using this
  have hdrop : openSources24.getD (n - firstOpenEvent24) default = srcs24.getD n default := by
    rw [← openingSourceTable24.2.1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_drop, show firstOpenEvent24 + (n - firstOpenEvent24) = n by omega]
  have hokE := List.all_eq_true.1 fill24E_checked.1 _ hr
  rw [hdrop] at hokE
  have hmem : ∀ e ∈ cpOf (compactSrc (srcs24.getD n default)) dst, e ∈ fillTab24E := fun e he' => by
    rw [fillTab24E]
    refine List.mem_flatMap.2 ⟨(n, dst), hr, ?_⟩
    rw [compactSrc_getD n hge hlt]
    exact he'
  revert hev hokE hmem
  cases srcs24.getD n default with
  | rd off w =>
    intro hev hokE hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hokE
    obtain ⟨⟨rfl, ho8, hrc8, hrcl, htail⟩, hif⟩ := hokE
    have hx : x = Lvm.FS.eOfBytes ((π'.data.toList.drop off).take 16) := by rw [← hS]; exact hev
    subst hx
    set rc := tailOffset off
    have w0 := hfill _ (hmem (false, 5 + rc / 8, dst) (by simp [compactSrc, cpOf, rc]))
    have w1 := hfill _ (hmem (false, 5 + rc / 8 + 1, dst + 1) (by simp [compactSrc, cpOf, rc]))
    simp only [cpV, Bool.false_eq_true, ite_false] at w0 w1
    have hpl : (packBytes π.data.toList).length = (π.size + 7) / 8 := by
      rw [packBytes_length, ← WitnessSending.size_eq_length]
    have t0 : I.getD (5 + rc / 8) 0 = (packBytes π.data.toList).getD (rc / 8) 0 := by
      rw [hI, getD_toArray, tape_getD_proof c π L (by rw [hsz]; simp only [pzE, compactLenE] at hrcl ⊢; omega),
        ← List.getD_eq_getElem _ 0]
    have t1 : I.getD (5 + rc / 8 + 1) 0 = (packBytes π.data.toList).getD (rc / 8 + 1) 0 := by
      rw [hI, getD_toArray, show 5 + rc / 8 + 1 = 5 + (rc / 8 + 1) by omega,
        tape_getD_proof c π L (by rw [hsz]; simp only [pzE, compactLenE] at hrcl ⊢; omega),
        ← List.getD_eq_getElem _ 0]
    have hex : (π'.data.toList.drop off).take 16 = (π.data.toList.drop rc).take 16 := by
      have heq := congrArg (fun b : ByteArray => b.data.toList) (expandE_extract_tail hE hif htail)
      simpa only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
        Nat.add_sub_cancel_left] using heq
    have k0 : Lvm.FS.kOfBytes ((π'.data.toList.drop off).take 16) = Lvm.FS.kOfBytes (π.data.toList.drop rc) := by
      rw [hex, kOfBytes_decLE, kOfBytes_decLE, List.take_take]; rfl
    have k1 : Lvm.FS.kOfBytes (((π'.data.toList.drop off).take 16).drop 8) =
        Lvm.FS.kOfBytes (π.data.toList.drop (rc + 8)) := by
      have hsub : (((π.data.toList.drop rc).take 16).drop 8).take 8 =
          (π.data.toList.drop (rc + 8)).take 8 := by
        simp [List.drop_take, List.take_take, List.drop_drop]
      rw [hex, kOfBytes_decLE, kOfBytes_decLE, hsub]
    unfold Lvm6.X.rdE2 rdK e2OfE
    rw [w0, w1, t0, t1,
      wK_packBytes6 _ (by rw [hpl, hsz]; simp only [pzE, compactLenE] at hrcl ⊢; omega),
      wK_packBytes6 _ (by rw [hpl, hsz]; simp only [pzE, compactLenE] at hrcl ⊢; omega),
      eOfBytes_limb0, eOfBytes_limb1, k0, k1,
      show 8 * (rc / 8) = rc by omega, show 8 * (rc / 8 + 1) = rc + 8 by omega]
  | smp p => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

/-! ## Dual-size extractor program `extIR24E` -/

def descentTail : XIR := .seq (level 2) (.seq (level 1) (.seq (level 0) finish))

theorem descent_eq_seq : descent = .seq fillIR24 descentTail := rfl

theorem part_descentTail : PartOk descentTail 3786051809064 where
  wf := part_descent.wf.2
  noLoopT := part_descent.noLoopT.2
  outs t := by
    have h := part_descent.outs t
    rw [descent_eq_seq, outs] at h
    omega
  cost t := by
    have h := part_descent.cost t
    rw [descent_eq_seq, cost] at h
    omega

theorem sizeIR_descentTail : sizeIR descentTail ≤ 164581 := by
  have h := checked_descent.2.2.2.2
  rw [descent_eq_seq, sizeIR_seq] at h
  omega

def checkSzE : XIR := .blk [.const rK (BitVec.ofNat 64 pzE), .op .eq rIsSz rLen rK]

def dec24E : XIR := .seq frontIR24E (.seq (.seq fillIR24E descentTail) outIR24)

def extIR24E : XIR :=
  .seq (parseIR pz24)
    (.ite rIsK
      (.ite rIsSz dec24
        (.seq checkSzE (.ite rIsSz dec24E (.blk []))))
      wIR)

def extX24E (mem : ℕ) : XProg := toProg mem mpwX extIR24E

theorem wf_checkSzE : WF checkSzE := by
  simp +decide [checkSzE, WF, rK, rIsSz]

theorem wf_dec24E : WF dec24E :=
  ⟨wf_frontIR24E, ⟨fillIR24E_bound.1.wf, part_descentTail.wf⟩, wf_outIR24⟩

theorem wf_extIR24E : WF extIR24E := by
  have hw := wf_extIRWith (pz := pz24) wf_dec24
  exact ⟨hw.1, ⟨wf_dec24, ⟨wf_checkSzE, ⟨wf_dec24E, by simp [WF]⟩⟩⟩, hw.2.2⟩

theorem bounds_dec24E (c : Digest) (π : Proof) (L : Log) (hs : π.size = pzE)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hinv : Inv s.M) (room : denseBase + denseWords ≤ s.M.size) :
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length dec24E s :=
  ⟨bounds_front24E c π L hs hq ht s hinv room,
    ⟨⟨boundsOk_of_noLoopT fillIR24E_bound.1.noLoopT _, boundsOk_of_noLoopT part_descentTail.noLoopT _⟩,
      boundsOk_of_noLoopT noLoopT_outIR24 _⟩⟩

theorem cost_dec24E (t : ℕ) : cost dec24E t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t := by
  have hd := part_descentTail.cost t
  have hf := fillIR24E_bound.1.cost t
  have hr := cost_reads24E t
  have ho := cost_outIR24 t
  show cost (idxIR4 bX6 pLE) t + (cost chain24E t + cost readsIR24E t + 1) + 1 +
    ((cost fillIR24E t + cost descentTail t + 1) + cost outIR24 t + 1) + 1 ≤ _
  have hc := cost_chain24E t
  rw [cost_idxIR4]
  generalize cost descentTail t = cd at hd ⊢
  generalize cost fillIR24E t = cf at hf ⊢
  omega

theorem outs_dec24E (t : ℕ) : outs dec24E t ≤ outCap := by
  have hr (i : ℕ) : outs (read24IRE i) t = 0 := by simp only [read24IRE, outs_readGIR]
  have quiet (p : XIR) (h : hasOut p = false) : outs p t = 0 := by
    induction p <;> simp_all [outs, hasOut]
  have ho := outs_nodeOut24 t
  have hdt := part_descentTail.outs t
  have hfl := fillIR24E_bound.1.outs t
  simp only [dec24E, frontIR24E, readsIR24E, chain24E, outIR24, outIRG, readAt, outs, hr, outs_idxIR4,
    outs_denseChain, quiet setup hasOut_setup, hdt, hfl,
    outs_leafOutIR nD colB6 stride6 t (by simp only [nD]; norm_num), outCap]
  norm_num [nD]
  omega

-- Keep the two large decoder programs abstract while adding their sizes.
private theorem size_dispatch24E (mem : ℕ) (parse raw check front fill tail out witness : XIR)
    (hp : sizeIR parse ≤ 30) (hd : sizeIR raw = 244045) (hc : sizeIR check ≤ 10)
    (hf : sizeIR front ≤ 557000) (hfl : sizeIR fill ≤ 7522)
    (hdt : sizeIR tail ≤ 164581) (ho : sizeIR out ≤ 62100) (hw : sizeIR witness ≤ 60) :
    (toProg mem mpwX (.seq parse
      (.ite rIsK (.ite rIsSz raw (.seq check
        (.ite rIsSz (.seq front (.seq (.seq fill tail) out)) (.blk [])))) witness))).body.size
      ≤ progCap := by
  rw [body_size_toProg]
  have hnil : sizeIR (.blk []) = 1 := rfl
  simp only [sizeIR, progCap] at *
  omega

theorem size_extX24E (mem : ℕ) : (extX24E mem).body.size ≤ progCap :=
  size_dispatch24E mem (parseIR pz24) dec24 checkSzE frontIR24E fillIR24E descentTail outIR24 wIR
    (by decide) Wide.sizeH (by decide) sizeIR_front24E fillIR24E_bound.2
    sizeIR_descentTail sizeIR_out24 (by decide)

theorem cost_extIR24E (t : ℕ) :
    cost extIR24E t ≤ 30 + max (max (cost dec24 t) (cost dec24E t + 10)) (23 + 8 * t) := by
  simp +decide only [extIR24E, parseIR, readAt, kindPs, checkSzE, wIR, wPre, wCntPs, wBody, cost, blkSteps,
    List.length_cons, List.length_nil, Aff.eval, Nat.div_one, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceSub, Nat.zero_add, Nat.one_mul]
  omega

theorem fuel_covers24E (mem : ℕ) (hm : mem ≤ 2 ^ 32) (t : ℕ) :
    mem + mpwX * t + cost extIR24E t + 8 ≤ fuel24 t := by
  have hc := cost_extIR24E t
  have h1 := cost_dec24 t
  have h2 := cost_dec24E t
  simp only [mpwX, fuel24]
  omega

theorem parse_rLen (pz : ℕ) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (parseIR pz) s).M rLen = I.getD 4 0 := by
  have hs := hM.1
  simp only [regs] at hs
  simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0,
    rIsK, rIsSz]
  simp (disch := first | decide | (clear * - s hs; omega) | (simp only [size_set]; (clear * - s hs; omega))) only [rd_set_self, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, BitVec.ofNat_eq_ofNat, Array.getD_eq_getD_getElem?, XOp.eval, rd_set_ne]

theorem checkSzE_regs (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I checkSzE s).M rIsSz =
      (if rd s.M rLen = BitVec.ofNat 64 pzE then 1 else 0) := by
  have hs := hM.1
  simp only [regs] at hs
  simp only [checkSzE, semXIR, runPrims, List.foldl, Prim.run, rK, rIsSz, rLen]
  simp (disch := first | decide | (clear * - s hs; omega) | (simp only [size_set]; (clear * - s hs; omega))) only [rd_set_self, BitVec.ofNat_eq_ofNat, XOp.eval, rd_set_ne]
  rfl

theorem checkSzE_o (I : Array Word) (s : St) : (semXIR I checkSzE s).o = s.o := rfl

theorem halts24E (mem : ℕ) (hm : mem6 ≤ mem) (hm32 : mem ≤ 2 ^ 32) (c : Digest) (π : Proof) (L : Log)
    (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (extX24E mem).run (extractorInput c π L) (fuel24 (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  set inp := extractorInput c π L
  have ha : π.size ≤ 8 * outCap := hπ
  rw [outCap] at ha
  have h4 : inp.toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ inp.length := tape_length c π L
  have hwf := wf_extIR24E
  have hreg : regs ≤ mem := (show regs ≤ mem6 by decide).trans hm
  have h0 : Inv (initSt (mem + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  generalize hs0 : initSt (mem + mpwX * inp.length) = s0 at h0
  generalize hI : inp.toArray = I at h4
  have h1 : Inv (semXIR I (parseIR pz24) s0).M := inv_sem I hwf.1 h0
  have hLen1 : rd (semXIR I (parseIR pz24) s0).M rLen = toWord π.size := by
    rw [parse_rLen pz24 I s0 h0, h4]
  have hpi : rd (semXIR I (parseIR pz24) s0).M rIsSz ≠ 0 → π.size = pz24 := by
    intro h
    rw [parse_regs pz24 I s0 h0, h4] at h
    by_contra hne
    refine h (ite_eq_right fun he => hne ?_)
    have := congrArg BitVec.toNat he
    rwa [toNat_toWord (by clear * - ha; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show pz24 < 2 ^ 64 by rw [pz24_value]; decide)] at this
  have hpo : (semXIR I (parseIR pz24) s0).o = #[] := by rw [parse_o, ← hs0, initSt_o]
  generalize hs1 : semXIR I (parseIR pz24) s0 = s1 at h1 hLen1 hpi hpo
  have h2 : Inv (semXIR I checkSzE s1).M := inv_sem I wf_checkSzE h1
  have hpiE : rd (semXIR I checkSzE s1).M rIsSz ≠ 0 → π.size = pzE := by
    intro h
    rw [checkSzE_regs I s1 h1, hLen1] at h
    by_contra hne
    refine h (ite_eq_right fun he => hne ?_)
    have := congrArg BitVec.toNat he
    rwa [toNat_toWord (by clear * - ha; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show pzE < 2 ^ 64 by rw [pzE_value]; decide)] at this
  have hroom : denseBase + denseWords ≤ (semXIR I checkSzE s1).M.size := by
    rw [size_sem, ← hs1, size_sem, ← hs0]
    simp only [initSt_M, size_runPrims, Array.size_replicate]
    exact le_trans (by decide : denseBase + denseWords ≤ mem6) (Nat.le_add_right_of_le hm)
  have bnd (e : π.size = pzE) : BoundsOk I inp.length dec24E (semXIR I checkSzE s1) := by
    rw [← hI] at h2 hroom ⊢
    exact bounds_dec24E c π L e hq ht _ h2 hroom
  have hB : BoundsOk I inp.length extIR24E s0 := by
    rw [extIR24E, boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz24 _ _) hwf.1 _ h0, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [ite_eq_left hk]
      exact boundsOk_of_safe (safe_wIR (by clear * - ha; omega) h4 (by clear * - hlen; omega)) hwf.2.2 _ h1
    · rw [ite_eq_right hk, boundsOk_ite]
      by_cases hz : rd s1.M rIsSz = 0
      · rw [ite_eq_left hz, boundsOk_seq]
        refine ⟨boundsOk_of_safe (safe_of_noLoopT (by simp [checkSzE, NoLoopT])) wf_checkSzE _ h1, ?_⟩
        rw [boundsOk_ite]
        by_cases hzE : rd (semXIR I checkSzE s1).M rIsSz = 0
        · rw [ite_eq_left hzE]; trivial
        · rw [ite_eq_right hzE]
          exact bnd (hpiE hzE)
      · rw [ite_eq_right hz, ← hI]
        exact boundsOk_of_safe (safe_dec24 c π L (hpi hz) hq ht) wf_dec24 _ h1
  have hrun := run_toProg (P := extIR24E) (input := inp) (f := fuel24 inp.length) hreg hwf
    (by rw [hs0, hI]; exact hB) (fuel_covers24E mem hm32 _)
  rw [hs0, hI] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR I extIR24E s0 = semXIR I wIR s1 := by
      rw [extIR24E, semXIR_seq, hs1, semXIR_ite, ite_eq_left hk]
    have hw : (ceil8 (I.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 (by clear * - ha; omega)]
    have := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by clear * - ha hw; omega)))
    simp only [hpo, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at this
    rw [this, outCap]
    clear * - ha hw this; omega
  · by_cases hz : rd s1.M rIsSz = 0
    · by_cases hzE : rd (semXIR I checkSzE s1).M rIsSz = 0
      · have e : semXIR I extIR24E s0 = semXIR I (.blk []) (semXIR I checkSzE s1) := by
          rw [extIR24E, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_left hz,
            semXIR_seq, semXIR_ite, ite_eq_left hzE]
        have hl : (semXIR I extIR24E s0).o.toList.length = 0 := by
          rw [e]; simp [semXIR, checkSzE_o, hpo]
        rw [hl]; exact Nat.zero_le _
      · have e : semXIR I extIR24E s0 = semXIR I dec24E (semXIR I checkSzE s1) := by
          rw [extIR24E, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_left hz,
            semXIR_seq, semXIR_ite, ite_eq_right hzE]
        have := outs_le (I := I) inp.length dec24E _ wf_dec24E h2
          (bnd (hpiE hzE))
        rw [checkSzE_o, hpo, ← e] at this
        have h2o := outs_dec24E inp.length
        simp only [Array.size_empty, Nat.zero_add] at this
        rw [Array.length_toList]; exact this.trans h2o
    · have e : semXIR I extIR24E s0 = semXIR I dec24 s1 := by
        rw [extIR24E, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_right hz]
      have := outs_le (I := I) inp.length dec24 _ wf_dec24 h1
        (boundsOk_of_safe (hI ▸ safe_dec24 c π L (hpi hz) hq ht) wf_dec24 _ h1)
      rw [hpo, ← e] at this
      have h2o := outs_dec24 inp.length
      simp only [Array.size_empty, Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h2o

theorem computes_eden24E (mem : ℕ) (hm : mem6 ≤ mem) (hm32 : mem ≤ 2 ^ 32) :
    Computes (extX24E mem) (Eden mem mpwX extIR24E) fuel24 :=
  computes_Eof _ ((show regs ≤ mem6 by decide).trans hm) wf_extIR24E (halts24E mem hm hm32)

/-! ## Semantics of `extIR24E`: `W`, raw `324,408 B`, and compact `308,968 B` -/

theorem eden24E_W (mem : ℕ) (hm : mem6 ≤ mem) (c : Digest) (π : Proof) (L : Log)
    (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden mem mpwX extIR24E c π L = decode π := by
  have hreg : regs ≤ mem := (show regs ≤ mem6 by decide).trans hm
  have h0 : Inv (initSt (mem + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by
    rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by
    rw [h4, toNat_ceil8 hπ]
  have hso := initSt_o (mem + mpwX * (extractorInput c π L).length)
  rw [Eden, den, extIR24E]
  generalize initSt (mem + mpwX * (extractorInput c π L).length) = s0 at h0 hso
  have hwp : WF (parseIR pz24) := wf_extIR24E.1
  have h1 : Inv (semXIR (extractorInput c π L).toArray (parseIR pz24) s0).M := inv_sem _ hwp h0
  have hk5 := Lvm6.W.parse_isK pz24 (extractorInput c π L).toArray s0 h0
  have hz5 := parse_regs pz24 (extractorInput c π L).toArray s0 h0
  have hL5 := parse_rLen pz24 (extractorInput c π L).toArray s0 h0
  have hpo : (semXIR (extractorInput c π L).toArray (parseIR pz24) s0).o = s0.o := parse_o _ _ _
  rw [semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray (parseIR pz24) s0 = s1 at h1 hk5 hz5 hL5 hpo
  rw [hso] at hpo
  by_cases hk : rd s1.M rIsK = 0
  · rw [ite_eq_left hk, wIR_sem _ _ h1 (by rw [hw]; clear * - hπ; omega), hpo, hw, WitnessSending.decode]
    congr 1
    refine List.ext_getElem (by
      simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
      rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
    simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
    exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)
  · rw [ite_eq_right hk, semXIR_ite]
    have he : π.data.toList = [] := by
      rcases h : π.data[0]? with _ | b
      · rw [Array.getElem?_eq_none_iff] at h
        exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
      · exfalso
        have hK : (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS := by
          by_contra hn; rw [ite_eq_right hn] at hk5; exact hk hk5
        have h2 := congrArg BitVec.toNat hK
        rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h] at h2
        have hb : b = sByte := UInt8.toNat_inj.mp h2
        have hg : π.data.getD 0 0 = b := by rw [Array.getD_eq_getD_getElem?, h]; rfl
        simp [isS, hg, hb] at hW
    have hsz : π.size = 0 := by rw [WitnessSending.size_eq_length, he]; rfl
    have hz : rd s1.M rIsSz = 0 := by
      rw [hz5, h4, hsz, ite_eq_right (by rw [pz24_value]; decide)]
    have hzE : rd (semXIR (extractorInput c π L).toArray checkSzE s1).M rIsSz = 0 := by
      rw [checkSzE_regs _ s1 h1, hL5, h4, hsz, ite_eq_right (by rw [pzE_value]; decide)]
    rw [ite_eq_left hz, semXIR_seq, semXIR_ite, ite_eq_left hzE]
    simp [semXIR, checkSzE_o, hpo, WitnessSending.decode, he, packBytes]

theorem eden24E_S_raw (prog : List UInt8 → VerifierProgram Bool)
    (hprog : ∀ x, Follows (prog x) ops24)
    (hqlen : ∀ x, QLen tPH (prog x))
    (mem : ℕ) (hm : mem6 ≤ mem) {vk c : Digest} {π : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (hp : (V.schemeP shV24 vk prog).Ex (fun _ x h => (x, h)) c π L = some (x, h))
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ StateHit L)
    (hpin : (H19.iface24 P17T24).pinned h) (hR : RG H19.iface24 H19.GWDc P17T24 h) (hS : isS π = true) :
    Eden mem mpwX extIR24E c π L = some (extract24 x h) := by
  obtain ⟨a, _, hr⟩ := ex_run24 hp
  have hlen : π.size = pz24 := replaySize24 prog hprog hqlen vk π L x a h hr
  have hraw := eden24_S prog hprog hqlen mem hm hp hq ht hB hpin hR hS
  rw [← hraw, Eden, Eden, den, den]
  set inp := extractorInput c π L
  have hreg : regs ≤ mem := (show regs ≤ mem6 by decide).trans hm
  have h0 : Inv (initSt (mem + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz24 inp.toArray _ h0
  have hz5 := parse_regs pz24 inp.toArray _ h0
  have hb0 : π.data[0]? = some sByte := by
    have hpos : 0 < π.data.size := by
      have : π.size = π.data.size := rfl
      rw [← this, hlen, pz24_value]; decide
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pz24 := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  rw [ite_eq_left hK5] at hk5
  rw [ite_eq_left hZ] at hz5
  have hL : semXIR inp.toArray extIR24E (initSt (mem + mpwX * inp.length)) =
      semXIR inp.toArray dec24 (semXIR inp.toArray (parseIR pz24) (initSt (mem + mpwX * inp.length))) := by
    rw [extIR24E, semXIR_seq, semXIR_ite, ite_eq_right (by rw [hk5]; decide),
      semXIR_ite, ite_eq_right (by rw [hz5]; decide)]
  have hR' : semXIR inp.toArray extIR24 (initSt (mem + mpwX * inp.length)) =
      semXIR inp.toArray dec24 (semXIR inp.toArray (parseIR pz24) (initSt (mem + mpwX * inp.length))) := by
    rw [extIR24, extIRWith, semXIR_seq, semXIR_ite, ite_eq_right (by rw [hk5]; decide),
      semXIR_ite, ite_eq_right (by rw [hz5]; decide)]
  rw [hL, hR']

/-! ## Compact front + descent + out semantics -/

def preSt24E (mem : ℕ) (inp : List Word) : St :=
  semXIR inp.toArray checkSzE (semXIR inp.toArray (parseIR pz24) (initSt (mem + mpwX * inp.length)))

def frontSt24E (mem : ℕ) (inp : List Word) : St :=
  semXIR inp.toArray frontIR24E (preSt24E mem inp)

def fillSt24E (mem : ℕ) (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIR24E (frontSt24E mem (extractorInput c π L))

def stageOutE (mem : ℕ) (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray descentTail (fillSt24E mem c π L)

theorem front24E_sem (mem : ℕ) (hm : mem6 ≤ mem) {c : Digest} {π π' : Proof} {L : Log}
    (hE : expandE π = some π') (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontSt24E mem (extractorInput c π L)).M ∧ (frontSt24E mem (extractorInput c π L)).o = #[] ∧
    (∀ i < 3, ∀ p < 2 ^ htH i, ∀ t < occH i,
      rdK (frontSt24E mem (extractorInput c π L)).M (wB6 i + occH i * p + t) =
        (rows24 i L (cap24 π' i) p).getD t 0) ∧
    (∀ p < nch24, ∀ a, fmAns (fsQ24 π') zeroDL L p = some a → ∀ m < 4,
      rd (frontSt24E mem (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) := by
  have hs : π.size = pzE := (expandE_spec hE).1
  have hreg : regs ≤ mem := (by decide : regs ≤ mem6).trans hm
  have h0 : Inv (initSt (mem + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hP : WF (parseIR pz24) := wf_extIR24E.1
  have hO : (frontSt24E mem (extractorInput c π L)).o = #[] := by
    rw [frontSt24E, preSt24E, sem_o _ _ _ hasOut_frontIR24E, checkSzE_o, parse_o, initSt_o]
  suffices H : Inv (frontSt24E mem (extractorInput c π L)).M ∧
      (∀ i < 3, ∀ p < 2 ^ htH i, ∀ t < occH i,
        rdK (frontSt24E mem (extractorInput c π L)).M (wB6 i + occH i * p + t) =
          (rows24 i L (cap24 π' i) p).getD t 0) ∧
      (∀ p < nch24, ∀ a, fmAns (fsQ24 π') zeroDL L p = some a → ∀ m < 4,
        rd (frontSt24E mem (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) from
    ⟨H.1, hO, H.2.1, H.2.2⟩
  have hM₀ : Inv (preSt24E mem (extractorInput c π L)).M :=
    inv_sem _ wf_checkSzE (inv_sem _ hP h0)
  have hz₀ : (preSt24E mem (extractorInput c π L)).M.size = mem + mpwX * (extractorInput c π L).length := by
    simp only [preSt24E, size_sem, initSt_M, size_runPrims, Array.size_replicate]
  rw [frontSt24E, frontIR24E, readsIR24E]
  repeat rw [semXIR_seq]
  generalize preSt24E mem (extractorInput c π L) = s₀ at hM₀ hz₀ ⊢
  have hlog := log_le_input c π L
  have hsz : bX6 + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [mem6, bX6, mpwX] at hm ⊢; omega
  have hM₁ := inv_sem (extractorInput c π L).toArray (wf_idxIR4 bX6 pLE) hM₀
  have hz₁ := size_sem (extractorInput c π L).toArray (idxIR4 bX6 pLE) s₀
  obtain ⟨cA, cK⟩ := chain24E_sem c hE L hq ht hS _ hM₁
    (by rw [hz₁, hz₀]; exact le_trans (by decide : denseBase + denseWords ≤ mem6) (Nat.le_add_right_of_le hm))
  have hM₂ := inv_sem (extractorInput c π L).toArray wf_chain24E hM₁
  have hz₂ : (semXIR (extractorInput c π L).toArray chain24E
      (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pLE) s₀)).M.size = s₀.M.size := by
    rw [size_sem, size_sem]
  have hX₂ : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray chain24E
      (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pLE) s₀)).M (bX6 + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pLE) s₀).M (bX6 + a) := fun a _ =>
    cK _ (Nat.le_add_right _ _)
  generalize semXIR (extractorInput c π L).toArray chain24E
    (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pLE) s₀) = s₂ at cA cK hM₂ hz₂ hX₂ ⊢
  obtain ⟨a0, f0, x0, m0, z0⟩ := read24E_step hs hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hX₂
  generalize semXIR (extractorInput c π L).toArray (read24IRE 0) s₂ = t0 at a0 f0 x0 m0 z0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ := read24E_step hs hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 x0
  generalize semXIR (extractorInput c π L).toArray (read24IRE 1) t0 = t1 at a1 f1 x1 m1 z1 ⊢
  obtain ⟨a2, f2, x2, m2, z2⟩ := read24E_step hs hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 x1
  generalize semXIR (extractorInput c π L).toArray (read24IRE 2) t1 = t2 at a2 f2 x2 m2 z2 ⊢
  have k1 : ∀ y, regs ≤ y → y < wB6 1 → rd t2.M y = rd t0.M y := fun y hy hy' => by
    rw [f2 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)), f1 y hy (Or.inl hy')]
  have k2 : ∀ y, regs ≤ y → y < wB6 2 → rd t2.M y = rd t1.M y := fun y hy hy' => by
    rw [f2 y hy (Or.inl hy')]
  refine ⟨m2, fun i hi p hp t htt => ?_, fun p hp a ha m hm => ?_⟩
  · have hy : ∀ k, i < k → k < 3 → wB6 i + occH i * p + t < wB6 k := by
      intro k hik hk
      have hpt : occH i * p + t < occH i * 2 ^ htH i := by
        calc occH i * p + t < occH i * p + occH i := by omega
          _ = occH i * (p + 1) := by ring
          _ ≤ occH i * 2 ^ htH i := Nat.mul_le_mul_left _ hp
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
        simp only [wB6, occH, htH] at hpt ⊢ <;> omega
    have hr : regs ≤ wB6 i + occH i * p + t := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp only [wB6, regs] <;> omega
    rw [← cap24E_eq hE hi]
    unfold rdK
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [k1 _ hr (hy 1 (by norm_num) (by norm_num))]; exact a0 p hp t htt
    · rw [k2 _ hr (hy 2 (by norm_num) (by norm_num))]; exact a1 p hp t htt
    · exact a2 p hp t htt
  · have hn := chainStatic24.2.1
    norm_num at hn
    have hy : ansB + 4 * p + m < wB6 0 := by simp only [ansB, wB6]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wB6] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p hp a ha m hm

theorem frontIn24E (prog : List UInt8 → VerifierProgram Bool)
    (hprog : ∀ x, Follows (prog x) ops24)
    (hqlen : ∀ x, QLen tPH (prog x))
    (mem : ℕ) (hm : mem6 ≤ mem) {vk c : Digest} {π π' : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (hEx : expandE π = some π')
    (hE : (V.schemeP shV24 vk prog).Ex (fun _ x h => (x, h)) c π' L = some (x, h))
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ StateHit L) :
    Inv (fillSt24E mem c π L).M ∧ (fillSt24E mem c π L).o = #[] ∧
      mem6 ≤ (fillSt24E mem c π L).M.size ∧
      commits h = (List.range 3).map (capRows π' L) ∧
      RowHeap (fillSt24E mem c π L).M π' L ∧ FillHistory (fillSt24E mem c π L).M h ∧
      (∀ cl N₀ b, (H19.whirP cl).after (h.drop N₀) = some (.ret b) → N₀ = firstOpenEvent24) := by
  obtain ⟨a, ha, hr⟩ := ex_run24 hE
  obtain ⟨_, hc, hh⟩ := frontHist24 prog hprog hqlen vk π' L x a h ha hr
  obtain ⟨i0, o0, hw, hch⟩ := front24E_sem (c := c) mem hm hEx hq ht hB
  have hsz0 : mem6 ≤ (frontSt24E mem (extractorInput c π L)).M.size := by
    simp only [frontSt24E, preSt24E, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    omega
  have hsz := (by decide : 67108864 ≤ mem6).trans hsz0
  have hf := fillIR24E_sem (extractorInput c π L).toArray _ i0 hsz
  refine ⟨hf.2.2.1, hf.2.2.2.1.trans o0, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [fillSt24E, hf.2.2.2.2]; exact hsz0
  · rw [hc, caps24_geometry, List.map_map]
    exact List.map_congr_left fun i hi => capEnt24_eq prog vk π' L (List.mem_range.mp hi)
  · intro i hi p hp t htt
    rw [fillSt24E, fill24E_preservesRows i0 hsz hi, hw i hi p hp t htt]
  · exact fun n dst hr cc he => req_smp24E hh hf.1 hch hr he
  · exact fun n dst hr x he => req_rd24E hEx rfl rfl hh hf.1 hr he
  · intro cl N₀ b hN₀
    have ha := after_length _ (H19.whirP_follows_opsD cl) hN₀
    have hl := hh.length_eq
    rw [List.length_drop] at ha
    have h0 : 0 < H19.opsD.length := by decide +kernel
    have he := fill24_checked.2.1
    have hv := openingSourceTable24.1
    omega

theorem stageOutE_eq (mem : ℕ) (c : Digest) (π : Proof) (L : Log) :
    stageOutE mem c π L = semXIR (extractorInput c π L).toArray finish
      (lvRun (extractorInput c π L).toArray (Wide.LvD F17) (fillSt24E mem c π L) 3) := by
  unfold stageOutE descentTail
  rw [semXIR_seq, semXIR_seq, semXIR_seq]
  have hsteps (I : Array Word) (s : St) : lvRun I (Wide.LvD F17) s 3 =
      semXIR I (level 0) (semXIR I (level 1) (semXIR I (level 2) s)) := by
    rw [lvRun, lvRun, lvRun, lvRun]
    change semXIR I (Wide.levelX 0 (Wide.LvD F17 0)) (semXIR I (Wide.levelX 1 (Wide.LvD F17 1))
      (semXIR I (Wide.levelX 2 (Wide.LvD F17 2)) s)) = _
    rw [actual_eq 0 (by decide), actual_eq 1 (by decide), actual_eq 2 (by decide),
      level_actual, level_actual, level_actual]
  rw [hsteps]

theorem descends24E (prog : List UInt8 → VerifierProgram Bool)
    (hprog : ∀ x, Follows (prog x) ops24)
    (hqlen : ∀ x, QLen tPH (prog x))
    (mem : ℕ) (hm : mem6 ≤ mem) {vk c : Digest} {π π' : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (hEx : expandE π = some π')
    (hp : (V.schemeP shV24 vk prog).Ex (fun _ x h => (x, h)) c π' L = some (x, h))
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ StateHit L)
    (hpin : (H19.iface24 P17T24).pinned h) (hR : RG H19.iface24 H19.GWDc P17T24 h) :
    Inv (stageOutE mem c π L).M ∧ (stageOutE mem c π L).o = #[] ∧
      HeapHoldsH (stageOutE mem c π L).M (pick6 (H19.iface24 P17T24) h) := by
  obtain ⟨cl, hma, hgw, htie⟩ := RG.mem_cands hR
  obtain ⟨N₀, -, h1, hs⟩ := hgw (openKeyAt_self P17T24)
  obtain ⟨fI, fO, fsz, fc, fR, fS, fN⟩ := frontIn24E prog hprog hqlen mem hm hEx hp hq ht hB
  rw [fN cl N₀ true h1] at hs
  have hsz : 2 ^ 30 ≤ (fillSt24E mem c π L).M.size := (by decide : 2 ^ 30 ≤ mem6).trans fsz
  have hM := mach_of (extractorInput c π L).toArray F17 cells (fillSt24E mem c π L)
    fI hsz _ _ (frontHeap fc fR fS)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := chainD _ (Wide.LvD F17) 256 bDep _ cl hma _ _ hs hM
  rw [pick6_eq_decH (cl := cl) (U := U) hpin htie ⟨hU, hA, hW⟩, stageOutE_eq]
  exact finish_stack _ _ U hRep hI' (hO'.trans fO) (by rw [lvRun_size]; exact fsz)

theorem hdrTape24E {prog : List UInt8 → VerifierProgram Bool} {vk : Digest}
    (c : Digest) {π π' : Proof} (hEx : expandE π = some π') (L : Log)
    (x : List UInt8) (h : List Ev)
    (hE : (V.schemeP shV24 vk prog).Ex (fun _ x h => (x, h)) c π' L = some (x, h)) :
    HdrTape (extractorInput c π L).toArray (hdrView P17T24 x) := by
  obtain ⟨rfl, _⟩ := ex_hdr24 hE
  have hH : V.hdrLen shV24 ≤ π.size := by
    rw [(expandE_spec hEx).1]; decide
  have htake : π'.data.toList.take (V.hdrLen shV24) = π.data.toList.take (V.hdrLen shV24) :=
    expandE_take_f0 hEx (by decide)
  rw [htake]
  have h136 : 136 ≤ V.hdrLen shV24 := by simp only [V.hdrLen]; omega
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · exact tape_u64 (o := 8) (by norm_num) (by omega) hH
  · exact tape_u64 (o := 16) (by norm_num) (by omega) hH
  · exact tape_digest (o := 24) (by norm_num) (by omega) hH hi
  · have hl : (packBytes (hdrView P17T24 (π.data.toList.take (V.hdrLen shV24))).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact tape_digest (o := 56) (by norm_num) (by omega) hH (by simpa using h1)

theorem hdrKey24_expandE {π π' : Proof} (hEx : expandE π = some π') :
    hdrKey24 π = hdrKey24 π' := by
  unfold hdrKey24
  rw [expandE_take_f0 hEx (by decide)]

theorem eden24E_S_compact (prog : List UInt8 → VerifierProgram Bool)
    (hprog : ∀ x, Follows (prog x) ops24)
    (hqlen : ∀ x, QLen tPH (prog x))
    (mem : ℕ) (hm : mem6 ≤ mem) {vk c : Digest} {π π' : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (hEx : expandE π = some π')
    (hp : (V.schemeP shV24 vk prog).Ex (fun _ x h => (x, h)) c π' L = some (x, h))
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ StateHit L)
    (hpin : (H19.iface24 P17T24).pinned h) (hR : RG H19.iface24 H19.GWDc P17T24 h) :
    Eden mem mpwX extIR24E c π L = some (extract24 x h) := by
  obtain ⟨hlen, hb0_get, _⟩ := expandE_spec hEx
  obtain ⟨hI, hO, hH⟩ := descends24E prog hprog hqlen mem hm hEx hp hq ht hB hpin hR
  obtain ⟨t6, t7, t8, t12⟩ := hdrTape24E c hEx L x h hp
  rw [Eden, den, extIR24E]
  set inp := extractorInput c π L
  have hreg : regs ≤ mem := (show regs ≤ mem6 by decide).trans hm
  have h0 : Inv (initSt (mem + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have h1 : Inv (semXIR inp.toArray (parseIR pz24) (initSt (mem + mpwX * inp.length))).M :=
    inv_sem _ wf_extIR24E.1 h0
  have hk5 := Lvm6.W.parse_isK pz24 inp.toArray _ h0
  have hz5 := parse_regs pz24 inp.toArray _ h0
  have hL5 := parse_rLen pz24 inp.toArray _ h0
  have hb0 : π.data[0]? = some sByte := by
    have hpos : 0 < π.data.size := by
      change 0 < π.size; rw [hlen]; decide
    have hg : π.data[0]'hpos = sByte := by
      rw [← get!_eq_data_getElem π 0 hpos]; exact hb0_get
    rw [Array.getElem?_eq_getElem hpos, hg]
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZne : inp.toArray.getD 4 0 ≠ BitVec.ofNat 64 pz24 := by
    rw [getD_toArray, tape_getD4, hlen]
    decide
  have hZE : inp.toArray.getD 4 0 = BitVec.ofNat 64 pzE := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  rw [ite_eq_left hK5] at hk5
  rw [ite_eq_right hZne] at hz5
  have hzE : rd (preSt24E mem inp).M rIsSz = 1 := by
    rw [preSt24E, checkSzE_regs _ _ h1, hL5, ite_eq_left hZE]
  rw [semXIR_seq, semXIR_ite, ite_eq_right (by rw [hk5]; decide),
    semXIR_ite, ite_eq_left hz5, semXIR_seq,
    show semXIR inp.toArray checkSzE (semXIR inp.toArray (parseIR pz24)
      (initSt (mem + mpwX * inp.length))) = preSt24E mem inp from rfl,
    semXIR_ite, ite_eq_right (by rw [hzE]; decide),
    dec24E, semXIR_seq, semXIR_seq, semXIR_seq]
  have hpre : semXIR inp.toArray descentTail (semXIR inp.toArray fillIR24E
      (semXIR inp.toArray frontIR24E (preSt24E mem inp))) = stageOutE mem c π L := rfl
  rw [hpre]
  rw [outIR24_sem inp.toArray _ hI t6 (UInt64.toNat_lt _) (hdrView P17T24 x).c' (hdrView P17T24 x).h
    (hdrView P17T24 x).n.toNat t12 t8 t7 (UInt64.toNat_lt _), hO, Array.toList_empty, List.nil_append,
    out_witOf24 hH, witness_phys]
  exact decodeWit_witWords _ (fits_witOf24 _ _)

#print axioms size_extX24E
#print axioms computes_eden24E
#print axioms eden24E_W
#print axioms eden24E_S_raw
#print axioms eden24E_S_compact

end Lvm6.CompactE
