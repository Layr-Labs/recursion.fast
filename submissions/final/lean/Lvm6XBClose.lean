-- Shape B (B1, 3-level rate-jump WHIR): the shape-B descent, closed (`rows0_bridgeB`, `holdsW_rowsB`,
-- `frontHeapB`, `BackB`, `back_holdsB`, `pick6_eq_decDB`, `descBc`, `descOkGBc`, `sizeIR_descBc`, `descendsB`).
import Lvm6XBFill

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev VerifierProgram)
open Lvm6.X

/-! ## The front's facts as the 3-level descent reads them -/

/-- **Level 0's rows at B1** (`ht = 25`, 46 occupied lanes after 18 zeros). -/
theorem rows0_bridgeB {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} (h0 : 0 < cs.length)
    (hc1 : (cs.getD 0 default).1 = 25) (hz : ∀ p, ∀ t < 18, ((cs.getD 0 default).2.2 p).getD t 0 = 0)
    (hrow : ∀ p < 2 ^ 25, ∀ t < 46, rdK M (XGB.wB6 0 + 46 * p + t) = ((cs.getD 0 default).2.2 p).getD (18 + t) 0) :
    ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 25 ∧
      (∀ p < 2 ^ 25, c.2.2 p = List.replicate 18 0 ++ row p) ∧
      wordE true 0 (0 + 6) 25 [c] = wordE true 0 (0 + 6) 25 cs ∧
      ∀ p < 2 ^ 25, ∀ t < 46, rdK M (XGB.wB6 0 + 46 * p + t) = (row p).getD t 0 := by
  let row : ℕ → List BF64 := fun p ↦ ((cs.getD 0 default).2.2 p).drop 18
  have hrow' : ∀ p, ∀ t < 46, (row p).getD t 0 = ((cs.getD 0 default).2.2 p).getD (18 + t) 0 := fun p t _ ↦ by
    simp only [row, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have key : ∀ q, ∀ k < 64, (List.replicate 18 (0 : BF64) ++ row q).getD k 0 =
      ((cs.getD 0 default).2.2 q).getD k 0 := by
    intro q k hk
    by_cases h14 : k < 18
    · rw [hz q k h14, List.getD_append _ _ _ _ (by simp [h14]), List.getD_eq_getElem?_getD,
        List.getElem?_replicate, if_pos h14]
      rfl
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate, List.getD_eq_getElem?_getD,
        show row q = ((cs.getD 0 default).2.2 q).drop 18 from rfl, List.getElem?_drop,
        show 18 + (k - 18) = k by omega, ← List.getD_eq_getElem?_getD]
  refine ⟨row, (25, (cs.getD 0 default).2.1, fun p ↦ List.replicate 18 0 ++ row p), rfl, fun _ _ ↦ rfl, ?_,
    fun p hp t ht ↦ by rw [hrow p hp t ht, hrow' p t ht]⟩
  have e : cs[0]? = some (cs.getD 0 default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]; rfl
  funext u p
  have hs : bitsToNat u < 64 := bitsToNat_lt u
  simp only [wordE, List.getElem?_cons_zero, e, laneVal, ↓reduceIte, hc1]
  rw [key _ _ (by omega)]

/-- **A level-`i ≥ 1` word from its committed rows** at B1: `2 * 2^ℓ` words a position (`2^ℓ` E2 lanes, fold `ℓ`). -/
theorem holdsW_rowsB {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {i h ℓ : ℕ}
    (hi : i < cs.length) (hc1 : (cs.getD i default).1 = h) (hz : zpB i = 0) (ho : occB i = 2 * 2 ^ ℓ)
    (hrow : ∀ p < 2 ^ h, ∀ t < occB i, rdK M (XGB.wB6 i + occB i * p + t) =
      ((cs.getD i default).2.2 p).getD (zpB i + t) 0) :
    HoldsW M (XGB.wB6 i) h (0 + ℓ) (wordE false i (0 + ℓ) h (cs.take (i + 1))) := by
  intro p u
  have hu : bitsToNat u < 2 ^ ℓ := by simpa using bitsToNat_lt u
  have e : (cs.take (i + 1))[i]? = some (cs.getD i default) := by
    rw [List.getElem?_take, if_pos (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hp := p.isLt
  have a0 := hrow p hp (2 * bitsToNat u) (by rw [ho]; omega)
  have a1 := hrow p hp (2 * bitsToNat u + 1) (by rw [ho]; omega)
  rw [ho, hz] at a0 a1
  rw [Nat.zero_add (2 * bitsToNat u)] at a0
  rw [Nat.zero_add (2 * bitsToNat u + 1)] at a1
  simp only [wordE, e, laneVal, Bool.false_eq_true, ↓reduceIte, hc1, Nat.mod_eq_of_lt hp]
  rw [show XGB.wB6 i + 2 * (↑p * 2 ^ (0 + ℓ) + bitsToNat u) = XGB.wB6 i + 2 * 2 ^ ℓ * ↑p + 2 * bitsToNat u by
      simp only [Nat.zero_add]; ring,
    ← a0, ← a1,
    show XGB.wB6 i + 2 * 2 ^ ℓ * ↑p + (2 * bitsToNat u + 1) = XGB.wB6 i + 2 * 2 ^ ℓ * ↑p + 2 * bitsToNat u + 1 by omega]
  rfl

/-- **The B1 front's rows and cells are the descent's `FrontHeapB`** on every decomposition of the opening's log. -/
theorem frontHeapB {M : Mem} {h : List Ev} (hR : RowsDB M h) (hS : FrontSegB M h) :
    ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
      XGB.RunMidS midB0 (h.drop NDB) rs0 o0 l1 → XGB.RunMidS Lvm6.midB1 l1 rs1 o1 l2 →
      XGB.RunFinS Lvm6.finB l2 rs2 sc →
      FrontHeapB FDep M (LeanVM.Protocol.Compile.commits h) rs0 o0 rs1 o1 rs2 sc := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨c0, c1, c2, i0, i1, s0⟩ := hS rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨hlen, hrows⟩ := hR
  obtain ⟨a1, -, a3, a4⟩ := hrows 0 (by norm_num)
  obtain ⟨b1, -, -, b4⟩ := hrows 1 (by norm_num)
  obtain ⟨d1, -, -, d4⟩ := hrows 2 (by norm_num)
  exact ⟨rows0_bridgeB (by omega) a1 a3 a4,
    holdsW_rowsB (i := 1) (h := 24) (ℓ := 4) (by omega) b1 rfl rfl b4,
    holdsW_rowsB (i := 2) (h := 23) (ℓ := 5) (by omega) d1 rfl rfl d4,
    c0, c1, c2, i0, i1, s0⟩

/-! ## The pinned candidate at B1 -/

def BackB (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 6)) : Prop :=
  DegLE (2 ^ 17 - 1 + 6) U ∧
    2112196 - 6 ≤ (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 (LeanVM.Protocol.Compile.commits h))).card ∧
    WtE.den (w₀B cl) U = cl.2

theorem back_holdsB (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 6)) (hU : DegLE (2 ^ 17 - 1 + 6) U)
    (hA : 2112196 - 6 ≤
      (agree (domE 25 (by norm_num)) U (wordE true 0 (0 + 6) 25 (LeanVM.Protocol.Compile.commits h))).card)
    (hW : WtE.den (w₀B cl) U = cl.2) : decDB U ∈ ballDB h ∧ cl.Holds 23 (decDB U) := by
  refine ⟨?_, hholdDB cl (LeanVM.Protocol.Compile.commits h) U hU hA hW⟩
  rw [ballDB_eq]
  exact ⟨U, (mem_tupleList _ _ _ _ _).mpr ⟨hU, hA⟩, rfl⟩

theorem pick6_eq_decDB {h : List Ev} {cl : StackClaim6} {U : Tup E2 (0 + 6)} (hp : IDB.pinned h)
    (ht : ∀ q ∈ IDB.ball h, cl.Holds 23 q → q ∈ IDB.cands h) (hU : BackB cl h U) :
    pick6 IDB h = decDB U := by
  obtain ⟨hb, hcl⟩ := back_holdsB cl h U hU.1 hU.2.1 hU.2.2
  have hc : decDB U ∈ IDB.cands h := ht _ hb hcl
  exact IDB.pinned_sub h hp (pick6_mem ⟨_, hc⟩) hc

/-! ## The descent -/

/-- **The shape-B descent**: the fill block, the three levels, the level-0 map (23 slots). -/
def descBc : XIR := .seq fillIRB (descB FDep)

/-- **The shape-B descent meets `DescOkGB`.** -/
theorem descOkGBc : DescOkGB descBc := by
  have hp : PartOk fillIRB 12646 := by
    have hl := fill_okB.2.2.2.2.2.2
    unfold fillIRB
    generalize fillTabB = tab at hl ⊢
    have h := partOk_cpsIR tab
    rw [hl] at h
    exact h
  exact descOkGB FDep hp (by norm_num)

/-- The shape-B levels and map's statements (`~202,000 ≤ 250,000`, kernel evaluation). -/
theorem sizeIR_descB_FDep : sizeIR (descB FDep) ≤ 277000 := by decide +kernel

/-- **The shape-B descent fits `300,000` statements.** -/
theorem sizeIR_descBc : sizeIR descBc ≤ 300000 := by
  have h1 := sizeIR_fillIRB
  have h2 := sizeIR_descB_FDep
  rw [descBc, sizeIR_seq]
  generalize sizeIR fillIRB = a at h1 ⊢
  generalize sizeIR (descB FDep) = b at h2 ⊢
  omega

theorem descendsB (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂ x))
    (hE : (Lvm6.Cert.schemeBU Φ vk P₂ ok₂).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hl : π.size = pzB)
    (hDom : W.InDomW c π L) (hBad : ¬ Lvm.FS.Bad L) (hp : IDB.pinned h) {cl : StackClaim6}
    (hma : cl.Multiaffine 23) (ht : ∀ q ∈ IDB.ball h, cl.Holds 23 q → q ∈ IDB.cands h) (hgw : GWB cl h) :
    Inv (preOutB frontIRB descBc (extractorInput c π L)).M ∧ (preOutB frontIRB descBc (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (preOutB frontIRB descBc (extractorInput c π L)).M (pick6 IDB h) := by
  obtain ⟨N₀, -, h1, hs⟩ := hgw
  obtain ⟨fI, fO, -, fR, fS, fN⟩ := frontInB Φ vk P₂ ok₂ hF hQ hE hl hDom.2.1 hDom.2.2 hBad
  have hN := fN cl N₀ true h1
  rw [hN] at hs
  have hsz : 15032385536 ≤ (fillStB c π L).M.size := by
    simp only [fillStB, frontStB, size_sem, initSt, size_runPrims, Array.size_replicate, mem6B]
    omega
  have hM := mach_ofB (extractorInput c π L).toArray FDep XGB.cellsOK (fillStB c π L) fI hsz _ _ (frontHeapB fR fS)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := chainDB _ (LvB FDep) 92 XGB.bDep _ cl hma _ _ hs hM
  obtain ⟨y1, y2, y3⟩ := finOutB FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans fO)
    (by rw [XGB.lvRun_size]; exact hsz)
  rw [pick6_eq_decDB hp ht ⟨hU, hA, hW⟩, preOutB_eq, descBc, semXIR_seq, descB, XGB.semXIR_descX6]
  exact ⟨y1, y2, y3⟩

end Lvm6.XB
