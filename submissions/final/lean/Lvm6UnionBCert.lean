-- Shape B (B1, 3-level rate-jump WHIR): the certificate of the three-shape submission
-- `XB.submissionOfB (VScU3 VSB) EX extX` against `XB.declared6B` (`fuel_base = 2^48`), including the `P17`
-- descent/extraction lemmas at heap size `XB.mem6B = 2^32` (zero edits to any `P17` module).
import Lvm6UnionBSnd
import Lvm6XBFront

/-!
# The three-shape certificate (B1, `mem6B = 2^32`, `fuel6B = 2^48 + 8192 * t`)

* **`frontSt6B`**, **`front6_sem_memB`**, **`fillSt6B`**, **`fill_front6_memB`**, **`descendsD_memB`**,
  **`ex6_some_memB`**: `P17`'s front, fill, descent and extraction at heap size `XB.mem6B = 2^32`.
* **`extA3B`**, **`sSoundU3_onB`**: `P17` extraction and three-shape soundness against `XB.EX6DB`.
* **`certified_ofS_B`**, **`certifiedU3_of`**, **`hEA_U3`**, **`certifiedU3X`**: `CertificateR XB.declared6B`.
-/

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (ExtSpec6 EX6D EXU extXU decGOf frontIRG DescOkG)
open Lvm6.XB (EXU3 extXU3 decBOf frontIRB pzB)
open scoped NNReal ENNReal

/-! ## `P17` front, descent and extraction at heap size `XB.mem6B = 2^32` -/

section P17MemB

open Lvm Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner

/-- The `P17` front state at heap size `XB.mem6B = 2^32`. -/
def frontSt6B (inp : List Word) : St :=
  semXIR inp.toArray frontIR6 (semXIR inp.toArray (parseIR pz6) (initSt (XB.mem6B + mpwX * inp.length)))

/-- `front6_sem` at heap size `XB.mem6B = 2^32`. -/
theorem front6_sem_memB {c : Digest} {π : Proof} {L : Log} (hs : π.size = pz6)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontSt6B (extractorInput c π L)).M ∧ (frontSt6B (extractorInput c π L)).o = #[] ∧
    (∀ i < 5, ∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK (frontSt6B (extractorInput c π L)).M (wB6 i + occ6 i * p + t) = (rows6 i L (cap6 π i) p).getD t 0) ∧
    (∀ p < nCh6 P17, ∀ a, fmAns (fsQ6 P17 π) zeroDL L p = some a → ∀ m < 4,
      rd (frontSt6B (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hP : WF (parseIR pz6) := (wf_extIRWith (pz := pz6) (dec := .blk []) (by simp [WF])).1
  have hO : (frontSt6B (extractorInput c π L)).o = #[] := by
    rw [frontSt6B, sem_o _ _ _ hasOut_frontIR6, parse_o, initSt_o]
  suffices H : Inv (frontSt6B (extractorInput c π L)).M ∧
      (∀ i < 5, ∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
        rdK (frontSt6B (extractorInput c π L)).M (wB6 i + occ6 i * p + t) = (rows6 i L (cap6 π i) p).getD t 0) ∧
      (∀ p < nCh6 P17, ∀ a, fmAns (fsQ6 P17 π) zeroDL L p = some a → ∀ m < 4,
        rd (frontSt6B (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) from
    ⟨H.1, hO, H.2.1, H.2.2⟩
  have hM₀ := inv_sem (extractorInput c π L).toArray hP h0
  have hz₀ := size_sem (extractorInput c π L).toArray (parseIR pz6)
    (initSt (XB.mem6B + mpwX * (extractorInput c π L).length))
  rw [initSt_M, size_runPrims, Array.size_replicate] at hz₀
  rw [frontSt6B, frontIR6, readsIR6]
  repeat rw [semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray (parseIR pz6)
    (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)) = s₀ at hM₀ hz₀ ⊢
  have hlog := log_le_input c π L
  have hsz : bX6 + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [XB.mem6B, bX6, mpwX]; omega
  have hM₁ := inv_sem (extractorInput c π L).toArray (wf_idxIR4 bX6 pL6) hM₀
  have hz₁ := size_sem (extractorInput c π L).toArray (idxIR4 bX6 pL6) s₀
  obtain ⟨cA, cK⟩ := chain6_sem P17 chainOK6_P17 c π L (hs.trans pz6_eq) hq ht hS _ hM₁
    (by rw [hz₁, hz₀]; simp only [chEnd, XB.mem6B]; omega)
  have hM₂ := inv_sem (extractorInput c π L).toArray wf_chain6 hM₁
  have hz₂ : (semXIR (extractorInput c π L).toArray (chain6 P17)
      (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL6) s₀)).M.size = s₀.M.size := by
    rw [size_sem, size_sem]
  have hX₂ : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (chain6 P17)
      (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL6) s₀)).M (bX6 + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL6) s₀).M (bX6 + a) := fun a _ =>
    cK _ (by simp only [regs, bX6]; omega) (Or.inr (by simp only [chEnd, bX6]; omega))
  generalize semXIR (extractorInput c π L).toArray (chain6 P17)
    (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL6) s₀) = s₂ at cA cK hM₂ hz₂ hX₂ ⊢
  obtain ⟨a0, f0, x0, m0, z0⟩ := read6_step hs hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hX₂
  generalize semXIR (extractorInput c π L).toArray (read6IR 0 bX6 pL6 (capW6 0) (wB6 0)) s₂ = t0
    at a0 f0 x0 m0 z0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ := read6_step hs hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 x0
  generalize semXIR (extractorInput c π L).toArray (read6IR 1 bX6 pL6 (capW6 1) (wB6 1)) t0 = t1
    at a1 f1 x1 m1 z1 ⊢
  obtain ⟨a2, f2, x2, m2, z2⟩ := read6_step hs hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 x1
  generalize semXIR (extractorInput c π L).toArray (read6IR 2 bX6 pL6 (capW6 2) (wB6 2)) t1 = t2
    at a2 f2 x2 m2 z2 ⊢
  obtain ⟨a3, f3, x3, m3, z3⟩ := read6_step hs hq ht s₀ hM₀ hsz (i := 3) (by norm_num) t2 m2 z2 x2
  generalize semXIR (extractorInput c π L).toArray (read6IR 3 bX6 pL6 (capW6 3) (wB6 3)) t2 = t3
    at a3 f3 x3 m3 z3 ⊢
  obtain ⟨a4, f4, -, m4, -⟩ := read6_step hs hq ht s₀ hM₀ hsz (i := 4) (by norm_num) t3 m3 z3 x3
  generalize semXIR (extractorInput c π L).toArray (read6IR 4 bX6 pL6 (capW6 4) (wB6 4)) t3 = t4
    at a4 f4 m4 ⊢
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
  · have hn := chainOK6_P17.nCh
    norm_num at hn
    have hy : ansB + 4 * p + m < wB6 0 := by simp only [ansB, wB6]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wB6] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p hp a ha m hm

/-- `front6_heap` at heap size `XB.mem6B = 2^32`. -/
theorem front6_heap_memB {Φ : Phases} (hF : PhasesFollow Φ P17) (hW : ∀ cl, QLen tPD (Φ.whir P17 cl))
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hs : π.size = pz6)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontSt6B (extractorInput c π L)).M ∧ (frontSt6B (extractorInput c π L)).o = #[] ∧
    (commits h).length = 5 ∧
    (∀ i < 5, ((commits h).getD i default).1 = ht6 i ∧ ((commits h).getD i default).2.1 = zp6 i + occ6 i ∧
      (∀ p, (((commits h).getD i default).2.2 p).length = zp6 i + occ6 i) ∧
      (∀ p, ∀ t < zp6 i, (((commits h).getD i default).2.2 p).getD t 0 = 0) ∧
      ∀ p < 2 ^ ht6 i, ∀ t < occ6 i, rdK (frontSt6B (extractorInput c π L)).M (wB6 i + occ6 i * p + t) =
        (((commits h).getD i default).2.2 p).getD (zp6 i + t) 0) ∧
    (∀ j (hj : j < (samples h).length), j + 2 < nCh6 P17 ∧
      rdE2 (frontSt6B (extractorInput c π L)).M (ansB + 4 * (j + 2)) = e2OfE (samples h)[j]) := by
  obtain ⟨hc, hcm, -⟩ := front6_hist hF hW hE
  obtain ⟨m1, m2, m3, m4⟩ := front6_sem_memB (c := c) hs hq ht hS
  refine ⟨m1, m2, by rw [hcm]; simp, fun i hi => ?_, fun j hj => ?_⟩
  · have hg : (commits h).getD i default =
        (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap6 π i) p) := by
      rw [hcm, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hg]
    refine ⟨rfl, rfl, fun p => by simp [rows6], fun p t htz => ?_, fun p hp t htt => ?_⟩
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

/-- The `P17` state after parse, front, and fill at heap size `XB.mem6B = 2^32`. -/
def fillSt6B (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIR (frontSt6B (extractorInput c π L))

/-- `fill_front` at heap size `XB.mem6B = 2^32`. -/
theorem fill_front6_memB {Φ : Phases} (hF : PhasesFollow Φ P17) (hW : ∀ cl, QLen tPD (Φ.whir P17 cl))
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hs : π.size = pz6)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hSt : ¬ StateHit L) :
    Inv (fillSt6B c π L).M ∧ (fillSt6B c π L).o = #[] ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (fillSt6B c π L).M y = rd (frontSt6B (extractorInput c π L)).M y) ∧
    RowsD (fillSt6B c π L).M h ∧ FrontSeg (fillSt6B c π L).M h ∧
    ∀ (cl : StackClaim6) (N₀ : ℕ) (b : Bool), (whirP cl).after (h.drop N₀) = some (.ret b) → N₀ = ND := by
  obtain ⟨-, -, hfor⟩ := front6_hist hF hW hE
  obtain ⟨m1, m2, -, m4⟩ := front6_sem_memB (c := c) hs hq ht hSt
  obtain ⟨-, -, r1, r2, -⟩ := front6_heap_memB hF hW hE hs hq ht hSt
  have hsz : 67108864 ≤ (frontSt6B (extractorInput c π L)).M.size := by
    rw [frontSt6B, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    simp only [XB.mem6B]; omega
  have hfi : fillIR = cpsIR fillTab := rfl
  have hfs : fillSt6B c π L = semXIR (extractorInput c π L).toArray (cpsIR fillTab)
      (frontSt6B (extractorInput c π L)) := by rw [fillSt6B, hfi]
  obtain ⟨f1, f2, f3, f4, -⟩ := cpsIR_sem (extractorInput c π L).toArray 33554432 67108864 fillTab _ m1 hsz
    fill_ok.1 fill_ok.2.1
  rw [hfs]
  have hfr : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (cpsIR fillTab) (frontSt6B (extractorInput c π L))).M y =
        rd (frontSt6B (extractorInput c π L)).M y := fun y hy hy' => f2 y hy (notin_dsts hy')
  refine ⟨f3, f4.trans m2, hfr, ⟨r1, fun i hi => ?_⟩, ?_, fun cl N₀ b hN => n0_eq hfor hN⟩
  · obtain ⟨a1, a2, alen, a3, a4⟩ := r2 i hi
    refine ⟨a1, a2, alen, a3, fun p hp t htt => ?_⟩
    rw [← a4 p hp t htt]
    unfold rdK
    have hw : 134217728 ≤ wB6 i := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp only [wB6] <;> omega
    rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
  · exact frontSeg_of (fun n dst hr cc he => req_smp rfl hfor f1 m4 hr he)
      (fun n dst hr x he => req_rd rfl rfl hs hfor f1 hr he)

/-- `frontIn` at heap size `XB.mem6B = 2^32`. -/
theorem frontIn6_memB {Φ : Phases} (hF : PhasesFollow Φ P17) (hw : Φ.whir = whirAt Whir.whirP)
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hs : π.size = pz6)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ Lvm.FS.Bad L) :
    Inv (fillSt6B c π L).M ∧ (fillSt6B c π L).o = #[] ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (fillSt6B c π L).M y = rd (frontSt6B (extractorInput c π L)).M y) ∧
    RowsD (fillSt6B c π L).M h ∧ FrontSeg (fillSt6B c π L).M h ∧
    ∀ (cl : StackClaim6) (N₀ : ℕ) (b : Bool), (whirP cl).after (h.drop N₀) = some (.ret b) → N₀ = ND :=
  fill_front6_memB hF (qlen_whirAt hw) hE hs hq ht (notStateHit_of_notBad6 hB)

/-- The `P17` state before the output at heap size `XB.mem6B = 2^32`. -/
def preOut6B (descX : XIR) (inp : List Word) : St :=
  semXIR inp.toArray descX (frontSt6B inp)

/-- **`descendsD` at heap size `XB.mem6B = 2^32`.** -/
theorem descendsD_memB {Φ : Phases} (hPF : PhasesFollow Φ P17) (hw : Φ.whir = whirAt Whir.whirP)
    {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hl : π.size = pz6)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ Lvm.FS.Bad L)
    (hG : G6 SGood TGood x h) :
    Inv (preOut6B (.seq fillIR (descX6 (LvD FDep) finX)) (extractorInput c π L)).M ∧
      (preOut6B (.seq fillIR (descX6 (LvD FDep) finX)) (extractorInput c π L)).o = #[] ∧
      HeapHolds (preOut6B (.seq fillIR (descX6 (LvD FDep) finX)) (extractorInput c π L)).M
        (pick6 (Whir.I6 P17) h) := by
  obtain ⟨hX, hR⟩ := hG
  obtain ⟨cl, hma, hgw, htie⟩ := RG.mem_cands hR
  obtain ⟨N₀, -, h1, hs⟩ := hgw openKey_P17
  obtain ⟨fI, fO, -, fR, fS, fN⟩ := frontIn6_memB hPF hw hE hl hq ht hB
  have hN := fN cl N₀ true h1
  rw [hN] at hs
  have hsz : 2 ^ 30 ≤ (fillSt6B c π L).M.size := by
    simp only [fillSt6B, frontSt6B, size_sem, initSt, size_runPrims, Array.size_replicate, XB.mem6B]
    omega
  have hM := mach_of (extractorInput c π L).toArray FDep cellsOK (fillSt6B c π L) fI hsz _ _ (frontHeap fR fS)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := chainD _ (LvD FDep) 67 bDep _ cl hma _ _ hs hM
  obtain ⟨y1, y2, y3⟩ := finOut FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans fO)
    (by rw [lvRun_size]; exact hsz)
  rw [pick6_eq_decD hX.1 htie ⟨hU, hA, hW⟩, preOut6B, semXIR_seq, semXIR_descX6]
  exact ⟨y1, y2, y3⟩

/-- **`ex6_some` at heap size `XB.mem6B = 2^32`.** -/
theorem ex6_some_memB {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool}
    {vk : Digest} (I : OpeningIface) {descX : XIR} {c : Digest} {π : Proof} {L : Log} {x : List UInt8}
    {h : List Ev} (hS : isS π = true) (hlen : π.size = pz6)
    (hp : (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h))
    (hI : Inv (preOut6B descX (extractorInput c π L)).M) (hO : (preOut6B descX (extractorInput c π L)).o = #[])
    (hH : HeapHolds (preOut6B descX (extractorInput c π L)).M (pick6 I h)) :
    Eden XB.mem6B mpwX (extIR6 descX) c π L = some (ExtSpec6 I c x h) := by
  obtain ⟨t6, t7, t8, t12⟩ := hdrTape6 c π L x h hp
  rw [Eden, den, extIR6]
  set inp := extractorInput c π L
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz6 inp.toArray _ h0
  have hz5 := parse_regs pz6 inp.toArray _ h0
  have hb0 : π.data[0]? = some sByte := by
    have hpos : 0 < π.data.size := by
      have : π.size = π.data.size := rfl
      rw [← this, hlen]; simp only [pz6]; norm_num
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6 := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  rw [if_pos hK5] at hk5
  rw [if_pos hZ] at hz5
  rw [extIRWith, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), semXIR_ite,
    if_neg (by rw [hz5]; decide), dec6, semXIR_seq, semXIR_seq]
  rw [show semXIR inp.toArray descX (semXIR inp.toArray frontIR6 (semXIR inp.toArray (parseIR pz6)
    (initSt (XB.mem6B + mpwX * inp.length)))) = preOut6B descX inp from rfl]
  rw [outIR6_sem inp.toArray _ hI t6 (UInt64.toNat_lt _) (hdrView P17 x).c' (hdrView P17 x).h
    (hdrView P17 x).n.toNat t12 t8 t7 (UInt64.toNat_lt _), hO, Array.toList_empty, List.nil_append,
    out_witOf6 hH]
  exact decodeWit_witWords _ (fits_witOf6 childFits6 _ _)

end P17MemB

/-! ## Soundness and certificate at `mem6B = 2^32`, `fuel6B = 2^48 + 8192 * t` -/

/-- **Extraction off versions 2 and 3** at the final certificate, against `XB.EX6DB`. -/
theorem extA3B (hB : V.staticOk6 V.base6 = true) (VSB : SProg) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (vk : Digest)
    (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    (EX : Digest → Proof → Log → Option Wit)
    (hEA : ∀ c π L, π.size = X.pz6 → EX c π L = XB.EX6DB (accV (VScU3 VSB)) DD c π L)
    (L : Log) (c : Digest) (π : Proof) (hS : isS π = true) (hb : isB π = false) (hf : V.isF π = false)
    (hμ : Scheme.μ (K3 hB VSB P₂ ok₂ vk KB) L < 1)
    (hacc3 : ((scheme3 (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true) :
    (∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VSB) vk) c w) ∨
      EX c π L = (scheme3 (ΦU hB) vk P₂ ok₂).Ex (K3 hB VSB P₂ ok₂ vk KB).ext c π L := by
  have hacc : ((schemeU (ΦU hB) vk).V c π).runLog L = some true := by
    rwa [V3_off (ΦU hB) (V.phasesFollowWU17 _) vk P₂ ok₂ c π hb hf] at hacc3
  have hlen : π.size = X.pz6 :=
    len6_whirAt (V.phasesFollow6 V.base6 hB) (V.Φ6_whir V.base6 hB) vk c π L hS (accA hB vk L c π hf hacc)
  rw [hEA c π L hlen]
  obtain ⟨w, hw, hR⟩ := Scheme.final_law (K3 hB VSB P₂ ok₂ vk KB) L c π hμ hacc3
  have hw' := hw
  rw [X.Ex_map] at hw'
  obtain ⟨⟨x, h⟩, hp3, rfl⟩ := Option.map_eq_some_iff.mp hw'
  have hp : (schemeU (ΦU hB) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) :=
    (Ex3_off (ΦU hB) (V.phasesFollowWU17 _) vk P₂ ok₂
      (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb hf).symm.trans hp3
  have hpA : (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) :=
    (exA hB vk c π hf L).symm.trans hp
  have hxb : isBH x = false := by rw [(Ex_hdrU hp).1, isBH_take π 824 (by norm_num)]; exact hb
  by_cases hD : W.InDomW c π L
  · right
    rw [XB.EX6DB_dom _ _ hS hD, hw]
    have hx : shOf x = P17 := by rw [(Ex_hdrU hp).1, shOf_take, hf]; rfl
    have hG := G6_of_ExtU hB hx (ext_of_avail3 hB VSB P₂ ok₂ vk KB hb hf hμ hacc3 hp)
    obtain ⟨hI, hO, hH⟩ := descendsD_memB (V.phasesFollow6 V.base6 hB) (V.Φ6_whir V.base6 hB) hpA hlen
      hD.2.1 hD.2.2 (Scheme.mu_lt_one hμ).1 hG
    rw [ex6_some_memB (Whir.I6 P17) hS hlen hpA hI hO hH, K3_ext_off hB VSB P₂ ok₂ vk KB c x h hxb]
    show some (ExtSpec6 (Whir.I6 P17) c x h) = some (ExtSpec6 (Whir.I6U (shOf x)) c x h)
    rw [hx, Whir.I6U_key openKey_P17, X.I6_P]
  · left
    have hk : X.hdrKey6 π = vk := hdrKey6_of_ExU hp
    rw [XB.EX6DB_out _ _ hS hD, hk]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩

/-- **Soundness of the final `S` branch with the guard on**, against `XB.EX6DB`. -/
theorem sSoundU3_onB (hB : V.staticOk6 V.base6 = true) (VSB : SProg) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (vk : Digest) (EX : Digest → Proof → Log → Option Wit)
    (hEA : ∀ c π L, π.size = X.pz6 → EX c π L = XB.EX6DB (accV (VScU3 VSB)) DD c π L)
    (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    (hKB1 : KB.ε ≤ (K0 hB VSB vk).ε) (hKB2 : KB.εB ≤ (K0 hB VSB vk).εB)
    (followsB : ∀ x, isBH x = true →
      CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    (refB : ∀ L c π, isS π = true → isB π = true → (VSB vk c π).runLog L = some true →
      ((schemeBU (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true)
    (extB : ∀ L c π, isS π = true → isB π = true → L.length ≤ logCap →
      Scheme.μ (K3 hB VSB P₂ ok₂ vk KB) L < 1 → ((scheme3 (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true →
      (∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VSB) vk) c w) ∨
        EX c π L = (scheme3 (ΦU hB) vk P₂ ok₂).Ex (K3 hB VSB P₂ ok₂ vk KB).ext c π L) :
    SSound (VScU3 VSB) EX vk := by
  refine ⟨scheme3 (ΦU hB) vk P₂ ok₂, K3 hB VSB P₂ ok₂ vk KB, εFS_K3 hB VSB P₂ ok₂ vk KB hKB1 hKB2,
    fun L c π hS h => ?_, fun L c π hS hl hμ hacc => ?_⟩
  · cases hb : isB π
    · rw [VScU3_not_isB VSB vk c π hb] at h
      cases hf : V.isF π
      · rw [V3_off (ΦU hB) (V.phasesFollowWU17 _) vk P₂ ok₂ c π hb hf]
        exact refA hB vk L c π hS hf (by rw [VScU_not_isF vk c π hf]; exact h)
      · rw [VSc6_isF vk c π hf] at h
        cases L <;> simp [OProg.runLog] at h
    · rw [VScU3_isB VSB vk c π hb] at h
      rw [V3_on (ΦU hB) vk P₂ ok₂ followsB c π hb]
      exact refB L c π hS hb h
  · cases hb : isB π
    · cases hf : V.isF π
      · exact extA3B hB VSB P₂ ok₂ vk KB EX hEA L c π hS hb hf hμ hacc
      · rw [V3_v2 (ΦU hB) vk P₂ ok₂ c π hf] at hacc
        cases L <;> simp [OProg.runLog] at hacc
    · exact extB L c π hS hb hl hμ hacc

/-- **The certificate against `XB.declared6B` from `SSound`** (`certified_ofS` at `XB.fuel6B`). -/
theorem certified_ofS_B {VS : SProg} {EX : Digest → Proof → Log → Option Wit} {extX : XProg}
    (hq : ∀ H vk c π, isS π = true → ((VS vk c π).queries H).length ≤ qVlvm)
    (hc : Computes extX EX XB.fuel6B) (hsz : extX.body.size ≤ progCap)
    (hEW : ∀ c π L, isS π = false → EX c π L = decode π) (hS : ∀ vk, SSound VS EX vk) :
    CertificateR XB.declared6B (XB.submissionOfB VS EX extX) := by
  refine ⟨⟨fun vk => ks_subWith VS EX extX hq hEW vk (hS vk), fun vk => ?_, hc, ?_⟩, ?_⟩
  · rw [show (XB.submissionOfB VS EX extX).δ = 0 from submissionOf_δ VS EX extX]
    exact complete VS _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB VS EX extX).ε = (2 : ℝ≥0)⁻¹ ^ 128 from submissionOf_ε VS EX extX]; rfl,
      by rw [show (XB.submissionOfB VS EX extX).δ = 0 from submissionOf_δ VS EX extX]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

/-- **Shape B's obligations** at a guard witness `hB` and key `vk`. -/
def ObligB (hB : V.staticOk6 V.base6 = true) (VSB : SProg) (EX : Digest → Proof → Log → Option Wit)
    (vk : Digest) : Prop :=
  ∃ (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk))),
    KB.ε ≤ (K0 hB VSB vk).ε ∧ KB.εB ≤ (K0 hB VSB vk).εB ∧
    (∀ x, isBH x = true → Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) ∧ QLen XB.tPB (P₂ x)) ∧
    (∀ L c π, isS π = true → isB π = true → (VSB vk c π).runLog L = some true →
      ((schemeBU (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true) ∧
    (∀ L c π, isS π = true → isB π = true → L.length ≤ logCap →
      Scheme.μ (K3 hB VSB P₂ ok₂ vk KB) L < 1 → ((scheme3 (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true →
      (∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VSB) vk) c w) ∨
        EX c π L = (scheme3 (ΦU hB) vk P₂ ok₂).Ex (K3 hB VSB P₂ ok₂ vk KB).ext c π L)

/-- With the guard off and `VSB` off, the three-shape branch rejects everything. -/
theorem VScU3_off (VSB : SProg) (h : ¬ V.guard6 = true) (hBoff : VSB = W.VSoff) : VScU3 VSB = W.VSoff := by
  funext vk c π
  have h6 : VSc6 = W.VSoff := by rw [VSc6_eq]; exact VSF6_off h
  rw [VScU3, h6, hBoff]
  split <;> rfl

/-- **The three-shape branch asks at most `qVlvm` queries** when `VSB` does. -/
theorem queries_VScU3 (VSB : SProg) (hq : ∀ H vk c π, ((VSB vk c π).queries H).length ≤ qVlvm)
    (H : ByteArray → Digest) (vk c : Digest) (π : Proof) : ((VScU3 VSB vk c π).queries H).length ≤ qVlvm := by
  unfold VScU3
  split
  · exact hq H vk c π
  · rw [VSc6_eq]
    exact (V.queries_VSF6 V.base6 vk c π H).trans (by decide)

/-- **The certificate of the three-shape submission** against `XB.declared6B`. -/
theorem certifiedU3_of (VSB : SProg) (hBoff : ¬ V.guard6 = true → VSB = W.VSoff)
    (hqB : ∀ H vk c π, ((VSB vk c π).queries H).length ≤ qVlvm)
    {EX : Digest → Proof → Log → Option Wit} {extX : XProg}
    (hc : Computes extX EX XB.fuel6B) (hsz : extX.body.size ≤ progCap)
    (hEW : ∀ c π L, isS π = false → EX c π L = decode π)
    (hEA : ∀ c π L, π.size = X.pz6 → EX c π L = XB.EX6DB (accV (VScU3 VSB)) DD c π L)
    (hO : ∀ (hB : V.staticOk6 V.base6 = true) vk, ObligB hB VSB EX vk) :
    CertificateR XB.declared6B (XB.submissionOfB (VScU3 VSB) EX extX) := by
  refine certified_ofS_B (fun H vk c π _ => queries_VScU3 VSB hqB H vk c π) hc hsz hEW fun vk => ?_
  by_cases hg : V.guard6 = true
  · obtain ⟨P₂, ok₂, KB, h1, h2, hF, hR, hE⟩ := hO hg vk
    exact sSoundU3_onB hg VSB P₂ ok₂ vk EX hEA KB h1 h2
      (fun x hx => commitsIn_of_follows _ _ (hF x hx).1 fun _ _ h => h) hR hE
  · rw [VScU3_off VSB hg (hBoff hg)]
    exact W.sSound_off EX vk

/-! ## The two-shape obligations for `EXU3` -/

/-- **The `P17` side of the three-shape extractor** (`XB.EXU3_P17`). -/
theorem hEA_U3 (VSB : SProg) (decG decB : XIR) :
    ∀ c π L, π.size = X.pz6 → EXU3 (accV (VScU3 VSB)) DD decG decB c π L = XB.EX6DB (accV (VScU3 VSB)) DD c π L :=
  fun _ _ _ hs => XB.EXU3_P17 _ _ _ _ hs

/-- **The three-shape submission over the deployed descents is certified** against `XB.declared6B`. -/
theorem certifiedU3X (VSB : SProg) (hBoff : ¬ V.guard6 = true → VSB = W.VSoff)
    (hqB : ∀ H vk c π, ((VSB vk c π).queries H).length ≤ qVlvm) {descB : XIR} (hDB : XB.DescOkGB descB)
    (hszB : sizeIR descB ≤ 300000)
    (hO : ∀ (hB : V.staticOk6 V.base6 = true) vk, ObligB hB VSB
      (EXU3 (accV (VScU3 VSB)) DD (decGOf frontIRG XG.descG) (decBOf frontIRB descB)) vk) :
    CertificateR XB.declared6B (XB.submissionOfB (VScU3 VSB)
      (EXU3 (accV (VScU3 VSB)) DD (decGOf frontIRG XG.descG) (decBOf frontIRB descB))
      (extXU3 DD (decGOf frontIRG XG.descG) (decBOf frontIRB descB))) :=
  certifiedU3_of VSB hBoff hqB (XB.computesU3B _ X.descOk6_FDep (X.decOkG_of XG.descOkG) hDB)
    (XB.sizeU3B hszB) (XB.wBranchU3 _ _ _ _) (hEA_U3 VSB _ _) hO

end Lvm6.Cert
