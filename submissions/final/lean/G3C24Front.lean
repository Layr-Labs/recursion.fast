import G3R24ChainMachine
import G3R24TraceReplay
import Lvm6XFront6

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X
open Lvm6.X.ScheduleChain
open Lvm6.V.T24 (P17T24)

abbrev pz24 : ℕ := P17T24.piLen
abbrev pL24 : ℕ := posL pz24

theorem pz24_value : pz24 = 244472 := rfl

def capW24 : ℕ → ℕ
  | 0 => 108
  | 1 => 10891
  | 2 => 19385
  | 3 => 24169
  | _ => 26713

def cap24 (π : Proof) (i : ℕ) : List Digest := capOf6 π (8 * (capW24 i - 5)) (lv6 i)

def readOcc24 (i : ℕ) : ℕ := if i = 0 then 18 else 32

/-- Materialize the missing 28 zeros in the 46-word buffer consumed by the parent's descent. -/
def readPad24 (i : ℕ) : ℕ := if i = 0 then 28 else 0

theorem padWidth24 (i : ℕ) : readPad24 i + readOcc24 i = occ6 i := by
  cases i <;> rfl

theorem caps24_geometry :
    caps24 = (List.range 5).map (fun i => (ht6 i, zp6 i + occ6 i, 8 * (capW24 i - 5))) := by
  rw [checkedReplay24.2.2.2]
  decide +kernel

def rows24 (i : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List BF64 :=
  readRowG (ht6 i) (lv6 i) (readPad24 i) (readOcc24 i) L cap p

def read24IR (i : ℕ) : XIR :=
  readGIR bX6 pL24 (capW24 i) (wB6 i) (2 ^ ht6 i) (ht6 i - lv6 i) (readPad24 i) (readOcc24 i)

def readsIR24 : XIR :=
  .seq (read24IR 0) (.seq (read24IR 1) (.seq (read24IR 2) (.seq (read24IR 3) (read24IR 4))))

def frontIR24 : XIR := .seq (idxIR4 bX6 pL24) (.seq chain24 readsIR24)

def frontSt24 (mem : ℕ) (inp : List Word) : St :=
  semXIR inp.toArray frontIR24 (semXIR inp.toArray (parseIR pz24) (initSt (mem + mpwX * inp.length)))

theorem wf_chain24 : WF chain24 :=
  wf_chainIR _ _ _ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide))

theorem wf_read24IR (i : ℕ) : WF (read24IR i) := wf_readGIR ..

theorem wf_frontIR24 : WF frontIR24 :=
  ⟨wf_idxIR4 _ _, wf_chain24, wf_read24IR _, wf_read24IR _, wf_read24IR _, wf_read24IR _, wf_read24IR _⟩

theorem hasOut_frontIR24 : hasOut frontIR24 = false := by
  simp only [frontIR24, chain24, chainIR, hasOut, hasOut_storesIR]
  decide

section Machine
variable {c : Digest} {π : Proof} {L : Log}
theorem read24_step (hs : π.size = pz24) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (s : St) (hM : Inv s.M)
    (hsz : bX6 + L.length + L.length ≤ s.M.size) {i : ℕ} (hi : i < 5) (s₂ : St) (hM₂ : Inv s₂.M)
    (hsz₂ : s₂.M.size = s.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX6 + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL24) s).M (bX6 + a)) :
    (∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK (semXIR (extractorInput c π L).toArray (read24IR i) s₂).M
        (wB6 i + occ6 i * p + t) = (rows24 i L (cap24 π i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB6 i ∨ wB6 i + occ6 i * 2 ^ ht6 i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (read24IR i) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (read24IR i) s₂).M
      (bX6 + a) = rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL24) s).M (bX6 + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (read24IR i) s₂).M ∧
    (semXIR (extractorInput c π L).toArray (read24IR i) s₂).M.size = s.M.size := by
  have hnum : 8 * (capW24 i - 5) + 32 * 2 ^ lv6 i ≤ pz24 ∧ capW24 i + 4 * 2 ^ lv6 i < 2 ^ 62 ∧ regs ≤ wB6 i ∧
      wB6 i + occ6 i * 2 ^ ht6 i ≤ bX6 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp only [capW24, lv6, ht6, occ6, wB6, bX6, pz24_value, regs] <;> norm_num
  obtain ⟨n1, n2, n3, n4⟩ := hnum
  have hc0 : 5 ≤ capW24 i := by interval_cases i <;> decide
  have hcap : ∀ e (he : e < (cap24 π i).length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capW24 i + 4 * e + m) 0 = (packBytes (cap24 π i)[e].toList).getD m 0 := by
    intro e he m hm
    have := capOf6_tape c π L (a := capW24 i - 5) (lv := lv6 i) (by rw [hs]; exact n1) e he m hm
    rw [show capW24 i = 5 + (capW24 i - 5) by omega]
    exact this
  have hz : readPad24 i + readOcc24 i = occ6 i := padWidth24 i
  have hcapLen := capOf6_length π (8 * (capW24 i - 5)) (lv6 i)
  have hcl : ∀ q < 2 ^ ht6 i, q / 2 ^ (ht6 i - lv6 i) < (cap24 π i).length := by
    intro q hq
    rw [cap24, hcapLen, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      Nat.add_sub_cancel' (lv6_le_ht6 i)]
    exact hq
  have hn : 2 ^ ht6 i < 2 ^ 62 := (Nat.pow_le_pow_right (by decide) (ht6_le i)).trans_lt (by decide)
  have hd : ht6 i - lv6 i < 64 := by have := ht6_le i; omega
  have ho : readOcc24 i < 2 ^ 60 := by
    by_cases h : i = 0 <;> simp [readOcc24, h]
  obtain ⟨r1, r2, r3, r4⟩ := readGIR_sem (bX := bX6) (pL := pL24) (by simp [regs, bX6])
    (by simp [bX6]) (by decide) c π L (by rw [hs]; rfl) hq ht s hM hsz
    s₂ hM₂ (by rw [hsz₂]; omega) hX₂ (z := readPad24 i) (occ := readOcc24 i)
    hcl (by rw [cap24, hcapLen]; exact n2) hn hd ho hcap n3 (by rw [hz]; exact n4)
  exact ⟨by simpa only [read24IR, hz, rows24] using r1,
    by simpa only [read24IR, hz] using r2, fun a ha => (r3 a ha).trans (hX₂ a ha),
    r4, by rw [size_sem, hsz₂]⟩

/-- **The front's machine facts**: after the parse and the front, `Inv`, no output, the five levels' rows at
`wB6 i`, the chain's answers at `ansB + 4p`. -/
theorem front24_sem (mem : ℕ) (hm : mem6 ≤ mem) (hs : π.size = pz24) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontSt24 mem (extractorInput c π L)).M ∧ (frontSt24 mem (extractorInput c π L)).o = #[] ∧
    (∀ i < 5, ∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK (frontSt24 mem (extractorInput c π L)).M (wB6 i + occ6 i * p + t) = (rows24 i L (cap24 π i) p).getD t 0) ∧
    (∀ p < nch24, ∀ a, fmAns (fsQ24 π) zeroDL L p = some a → ∀ m < 4,
      rd (frontSt24 mem (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) := by
  have hreg : regs ≤ mem := (by decide : regs ≤ mem6).trans hm
  have h0 : Inv (initSt (mem + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hP : WF (parseIR pz24) := (wf_extIRWith (pz := pz24) (dec := .blk []) (by simp [WF])).1
  have hO : (frontSt24 mem (extractorInput c π L)).o = #[] := by
    rw [frontSt24, sem_o _ _ _ hasOut_frontIR24, parse_o, initSt_o]
  suffices H : Inv (frontSt24 mem (extractorInput c π L)).M ∧
      (∀ i < 5, ∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
        rdK (frontSt24 mem (extractorInput c π L)).M (wB6 i + occ6 i * p + t) = (rows24 i L (cap24 π i) p).getD t 0) ∧
      (∀ p < nch24, ∀ a, fmAns (fsQ24 π) zeroDL L p = some a → ∀ m < 4,
        rd (frontSt24 mem (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) from
    ⟨H.1, hO, H.2.1, H.2.2⟩
  have hM₀ := inv_sem (extractorInput c π L).toArray hP h0
  have hz₀ := size_sem (extractorInput c π L).toArray (parseIR pz24)
    (initSt (mem + mpwX * (extractorInput c π L).length))
  rw [initSt_M, size_runPrims, Array.size_replicate] at hz₀
  rw [frontSt24, frontIR24, readsIR24]
  repeat rw [semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray (parseIR pz24)
    (initSt (mem + mpwX * (extractorInput c π L).length)) = s₀ at hM₀ hz₀ ⊢
  have hlog := log_le_input c π L
  have hsz : bX6 + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [mem6, bX6, mpwX] at hm ⊢; omega
  -- the index, the chain
  have hM₁ := inv_sem (extractorInput c π L).toArray (wf_idxIR4 bX6 pL24) hM₀
  have hz₁ := size_sem (extractorInput c π L).toArray (idxIR4 bX6 pL24) s₀
  obtain ⟨cA, cK⟩ := chain24_sem c π L hs hq ht hS _ hM₁
    (by rw [hz₁, hz₀]; simp only [chEnd, mem6] at hm ⊢; omega)
  have hM₂ := inv_sem (extractorInput c π L).toArray wf_chain24 hM₁
  have hz₂ : (semXIR (extractorInput c π L).toArray (chain24)
      (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL24) s₀)).M.size = s₀.M.size := by
    rw [size_sem, size_sem]
  have hX₂ : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (chain24)
      (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL24) s₀)).M (bX6 + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL24) s₀).M (bX6 + a) := fun a _ =>
    cK _ (by simp only [regs, bX6]; omega) (Or.inr (by simp only [chEnd, bX6]; omega))
  generalize semXIR (extractorInput c π L).toArray (chain24)
    (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL24) s₀) = s₂ at cA cK hM₂ hz₂ hX₂ ⊢
  -- the five reads
  obtain ⟨a0, f0, x0, m0, z0⟩ := read24_step hs hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hX₂
  generalize semXIR (extractorInput c π L).toArray (read24IR 0) s₂ = t0
    at a0 f0 x0 m0 z0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ := read24_step hs hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 x0
  generalize semXIR (extractorInput c π L).toArray (read24IR 1) t0 = t1
    at a1 f1 x1 m1 z1 ⊢
  obtain ⟨a2, f2, x2, m2, z2⟩ := read24_step hs hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 x1
  generalize semXIR (extractorInput c π L).toArray (read24IR 2) t1 = t2
    at a2 f2 x2 m2 z2 ⊢
  obtain ⟨a3, f3, x3, m3, z3⟩ := read24_step hs hq ht s₀ hM₀ hsz (i := 3) (by norm_num) t2 m2 z2 x2
  generalize semXIR (extractorInput c π L).toArray (read24IR 3) t2 = t3
    at a3 f3 x3 m3 z3 ⊢
  obtain ⟨a4, f4, -, m4, -⟩ := read24_step hs hq ht s₀ hM₀ hsz (i := 4) (by norm_num) t3 m3 z3 x3
  generalize semXIR (extractorInput c π L).toArray (read24IR 4) t3 = t4
    at a4 f4 m4 ⊢
  -- below `wB6 k`, the later reads keep the heap
  have k1 : ∀ y, regs ≤ y → y < wB6 1 → rd t4.M y = rd t0.M y := fun y hy hy' => by
    rw [f4 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)), f3 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)),
      f2 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)), f1 y hy (Or.inl hy')]
  have k2 : ∀ y, regs ≤ y → y < wB6 2 → rd t4.M y = rd t1.M y := fun y hy hy' => by
    rw [f4 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)), f3 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)),
      f2 y hy (Or.inl hy')]
  have k3 : ∀ y, regs ≤ y → y < wB6 3 → rd t4.M y = rd t2.M y := fun y hy hy' => by
    rw [f4 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)), f3 y hy (Or.inl hy')]
  have k4 : ∀ y, regs ≤ y → y < wB6 4 → rd t4.M y = rd t3.M y := fun y hy hy' => f4 y hy (Or.inl hy')
  refine ⟨m4, fun i hi p hp t htt => ?_, fun p hp a ha m hm => ?_⟩
  · have hy : ∀ k, i < k → k < 5 → wB6 i + occ6 i * p + t < wB6 k := by
      intro k hik hk
      have hpt : occ6 i * p + t < occ6 i * 2 ^ ht6 i := by
        calc occ6 i * p + t < occ6 i * p + occ6 i := by omega
          _ = occ6 i * (p + 1) := by ring
          _ ≤ occ6 i * 2 ^ ht6 i := Nat.mul_le_mul_left _ hp
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;>
        simp only [wB6, occ6, ht6] at hpt ⊢ <;> omega
    have hr : regs ≤ wB6 i + occ6 i * p + t := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp only [wB6, regs] <;> omega
    unfold rdK
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [k1 _ hr (hy 1 (by norm_num) (by norm_num))]; exact a0 p hp t htt
    · rw [k2 _ hr (hy 2 (by norm_num) (by norm_num))]; exact a1 p hp t htt
    · rw [k3 _ hr (hy 3 (by norm_num) (by norm_num))]; exact a2 p hp t htt
    · rw [k4 _ hr (hy 4 (by norm_num) (by norm_num))]; exact a3 p hp t htt
    · exact a4 p hp t htt
  · have hn := chainStatic24.2.1
    norm_num at hn
    have hy : ansB + 4 * p + m < wB6 0 := by simp only [ansB, wB6]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wB6] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p hp a ha m hm


end Machine

#print axioms front24_sem

end Lvm6.X
