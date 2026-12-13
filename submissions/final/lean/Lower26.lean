import Union26
set_option autoImplicit false
set_option maxRecDepth 150000
set_option maxHeartbeats 8000000
namespace Lvm6.Cert.B26
open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (ExtSpec6 EX6D EXU extXU decGOf frontIRG DescOkG)
open Lvm6.XB (EXU3 extXU3 decBOf frontIRB pzB)
open scoped NNReal ENNReal

def mem17 : ℕ := 2^35
section P17MemB

open Lvm Lvm.Nb Lvm6.FD Lvm6.X Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner

def frontSt6B (inp : List Word) : St :=
  semXIR inp.toArray frontIR6 (semXIR inp.toArray (parseIR pz6) (initSt (mem17 + mpwX * inp.length)))

theorem front6_sem_memB {c : Digest} {π : Proof} {L : Log} (hs : π.size = pz6)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontSt6B (extractorInput c π L)).M ∧ (frontSt6B (extractorInput c π L)).o = #[] ∧
    (∀ i < 5, ∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK (frontSt6B (extractorInput c π L)).M (wB6 i + occ6 i * p + t) = (rows6 i L (cap6 π i) p).getD t 0) ∧
    (∀ p < nCh6 P17, ∀ a, fmAns (fsQ6 P17 π) zeroDL L p = some a → ∀ m < 4,
      rd (frontSt6B (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) := by
  have hreg : regs ≤ mem17 := by simp only [regs, mem17]; norm_num
  have h0 : Inv (initSt (mem17 + mpwX * (extractorInput c π L).length)).M :=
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
    (initSt (mem17 + mpwX * (extractorInput c π L).length))
  rw [initSt_M, size_runPrims, Array.size_replicate] at hz₀
  rw [frontSt6B, frontIR6, readsIR6]
  repeat rw [semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray (parseIR pz6)
    (initSt (mem17 + mpwX * (extractorInput c π L).length)) = s₀ at hM₀ hz₀ ⊢
  have hlog := log_le_input c π L
  have hsz : bX6 + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [mem17, bX6, mpwX]; omega
  have hM₁ := inv_sem (extractorInput c π L).toArray (wf_idxIR4 bX6 pL6) hM₀
  have hz₁ := size_sem (extractorInput c π L).toArray (idxIR4 bX6 pL6) s₀
  obtain ⟨cA, cK⟩ := chain6_sem P17 chainOK6_P17 c π L (hs.trans pz6_eq) hq ht hS _ hM₁
    (by rw [hz₁, hz₀]; simp only [chEnd, mem17]; omega)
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

theorem front6_heap_memB {Φ : Phases} (hF : PhasesFollow Φ P17) (hW : ∀ cl, QLen tPD (Φ.whir P17 cl))
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hs : π.size = pz6)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontSt6B (extractorInput c π L)).M ∧ (frontSt6B (extractorInput c π L)).o = #[] ∧
    (commits h).length = 5 ∧
    (∀ i < 5, ((commits h).getD i default).1 = ht6 i ∧ ((commits h).getD i default).2.1 = zp6 i + occ6 i ∧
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

def fillSt6B (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIR (frontSt6B (extractorInput c π L))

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
    simp only [mem17]; omega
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
  · obtain ⟨a1, a2, a3, a4⟩ := r2 i hi
    refine ⟨a1, a2, a3, fun p hp t htt => ?_⟩
    rw [← a4 p hp t htt]
    unfold rdK
    have hw : 134217728 ≤ wB6 i := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp only [wB6] <;> omega
    rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
  · exact frontSeg_of (fun n dst hr cc he => req_smp rfl hfor f1 m4 hr he)
      (fun n dst hr x he => req_rd rfl rfl hs hfor f1 hr he)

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

def preOut6B (descX : XIR) (inp : List Word) : St :=
  semXIR inp.toArray descX (frontSt6B inp)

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
    simp only [fillSt6B, frontSt6B, size_sem, initSt, size_runPrims, Array.size_replicate, mem17]
    omega
  have hM := mach_of (extractorInput c π L).toArray FDep cellsOK (fillSt6B c π L) fI hsz _ _ (frontHeap fR fS)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := chainD _ (LvD FDep) 67 bDep _ cl hma _ _ hs hM
  obtain ⟨y1, y2, y3⟩ := finOut FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans fO)
    (by rw [lvRun_size]; exact hsz)
  rw [pick6_eq_decD hX.1 htie ⟨hU, hA, hW⟩, preOut6B, semXIR_seq, semXIR_descX6]
  exact ⟨y1, y2, y3⟩

theorem ex6_some_memB {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool}
    {vk : Digest} (I : OpeningIface) {descX : XIR} {c : Digest} {π : Proof} {L : Log} {x : List UInt8}
    {h : List Ev} (hS : isS π = true) (hlen : π.size = pz6)
    (hp : (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h))
    (hI : Inv (preOut6B descX (extractorInput c π L)).M) (hO : (preOut6B descX (extractorInput c π L)).o = #[])
    (hH : HeapHolds (preOut6B descX (extractorInput c π L)).M (pick6 I h)) :
    Eden mem17 mpwX (extIR6 descX) c π L = some (ExtSpec6 I c x h) := by
  obtain ⟨t6, t7, t8, t12⟩ := hdrTape6 c π L x h hp
  rw [Eden, den, extIR6]
  set inp := extractorInput c π L
  have hreg : regs ≤ mem17 := by simp only [regs, mem17]; norm_num
  have h0 : Inv (initSt (mem17 + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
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
    (initSt (mem17 + mpwX * inp.length)))) = preOut6B descX inp from rfl]
  rw [outIR6_sem inp.toArray _ hI t6 (UInt64.toNat_lt _) (hdrView P17 x).c' (hdrView P17 x).h
    (hdrView P17 x).n.toNat t12 t8 t7 (UInt64.toNat_lt _), hO, Array.toList_empty, List.nil_append,
    out_witOf6 hH]
  exact decodeWit_witWords _ (fits_witOf6 childFits6 _ _)

end P17MemB

end Lvm6.Cert.B26
