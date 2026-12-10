-- New for H6 (L2, shape B): the shape-B descent, closed (twin of `Lvm6FXGClose`): the front's rows and cells are the
-- descent's `FrontHeapB`; a level-0 tuple of the shape-B list satisfying a claim tied to the candidates decodes to
-- the pinned candidate `pick6 IDB h`; the concrete descent `descBc = fillIRB ; descB FDep` and its heap fact
-- `descendsB`: on a `schemeBU` replay of a `pzB`-byte `S` proof on the domain, with no `Bad`, the B opening's facts
-- (`GWB`) at a multiaffine claim tied to `IDB`'s candidates on a pinned history, the state before the output holds the
-- slots 0–15 of `pick6 IDB h` (the two stream windows).
import Lvm6XBFill

/-!
# The shape-B descent, closed

* `rows0_bridgeB`, **`frontHeapB`**, `semXIR_descX6`.
* **`BackB`**, **`back_holdsB`**, **`pick6_eq_decDB`**.
* **`descBc`** `= fillIRB ; descB FDep`, **`descOkGBc`** (`DescOkG`), **`sizeIR_descBc`** (`≤ 300,000`),
  **`descendsB`**.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev VerifierProgram)
open Lvm6.X

/-! ## The front's facts as the descent reads them -/

/-- **Level 0's rows at shape B**: the committed 64-word row with its `64 − lanesB` zero words made explicit. -/
theorem rows0_bridgeB {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} (h0 : 0 < cs.length)
    (hc1 : (cs.getD 0 default).1 = 23) (hz : ∀ p, ∀ t < 64 - lanesB, ((cs.getD 0 default).2.2 p).getD t 0 = 0)
    (hrow : ∀ p < 2 ^ 23, ∀ t < lanesB, rdK M (XGB.wB6 0 + lanesB * p + t) =
      ((cs.getD 0 default).2.2 p).getD (64 - lanesB + t) 0) :
    ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 23 ∧
      (∀ p < 2 ^ 23, c.2.2 p = List.replicate (64 - lanesB) 0 ++ row p) ∧
      wordE true 0 (0 + 5) 23 [c] = wordE true 0 (0 + 5) 23 cs ∧
      ∀ p < 2 ^ 23, ∀ t < lanesB, rdK M (XGB.wB6 0 + lanesB * p + t) = (row p).getD t 0 := by
  let row : ℕ → List BF64 := fun p ↦ ((cs.getD 0 default).2.2 p).drop (64 - lanesB)
  have hrow' : ∀ p, ∀ t < lanesB, (row p).getD t 0 = ((cs.getD 0 default).2.2 p).getD (64 - lanesB + t) 0 :=
    fun p t _ ↦ by simp only [row, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have key : ∀ q, ∀ k < 64, (List.replicate (64 - lanesB) (0 : BF64) ++ row q).getD k 0 =
      ((cs.getD 0 default).2.2 q).getD k 0 := by
    intro q k hk
    by_cases hz' : k < 64 - lanesB
    · rw [hz q k hz', List.getD_append _ _ _ _ (by simp [hz']), List.getD_eq_getElem?_getD,
        List.getElem?_replicate, if_pos hz']
      rfl
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate, List.getD_eq_getElem?_getD,
        show row q = ((cs.getD 0 default).2.2 q).drop (64 - lanesB) from rfl, List.getElem?_drop,
        show 64 - lanesB + (k - (64 - lanesB)) = k by omega, ← List.getD_eq_getElem?_getD]
  refine ⟨row, (23, (cs.getD 0 default).2.1, fun p ↦ List.replicate (64 - lanesB) 0 ++ row p), rfl, fun _ _ ↦ rfl,
    ?_, fun p hp t ht ↦ by rw [hrow p hp t ht, hrow' p t ht]⟩
  have e : cs[0]? = some (cs.getD 0 default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]; rfl
  funext u p
  have hs : bitsToNat u < 32 := bitsToNat_lt u
  simp only [wordE, List.getElem?_cons_zero, e, laneVal, ↓reduceIte, hc1]
  rw [key _ _ (by omega)]

/-- **A level-`i ≥ 1` word from its committed rows** at shape B: 32 words a position, lane `s` = words `2s, 2s + 1`. -/
theorem holdsW_rowsB {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {i h : ℕ}
    (hi : i < cs.length) (hc1 : (cs.getD i default).1 = h) (hz : zpB i = 0) (ho : occB i = 32)
    (hrow : ∀ p < 2 ^ h, ∀ t < occB i, rdK M (XGB.wB6 i + occB i * p + t) =
      ((cs.getD i default).2.2 p).getD (zpB i + t) 0) :
    HoldsW M (XGB.wB6 i) h (0 + 4) (wordE false i (0 + 4) h (cs.take (i + 1))) := by
  intro p u
  have hu : bitsToNat u < 16 := bitsToNat_lt u
  have e : (cs.take (i + 1))[i]? = some (cs.getD i default) := by
    rw [List.getElem?_take, if_pos (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hp := p.isLt
  have a0 := hrow p hp (2 * bitsToNat u) (by rw [ho]; omega)
  have a1 := hrow p hp (2 * bitsToNat u + 1) (by rw [ho]; omega)
  rw [ho, hz] at a0 a1
  rw [Nat.zero_add (2 * bitsToNat u)] at a0
  rw [Nat.zero_add (2 * bitsToNat u + 1)] at a1
  have e16 : (2 : ℕ) ^ (0 + 4) = 16 := by norm_num
  simp only [wordE, e, laneVal, Bool.false_eq_true, ↓reduceIte, hc1, Nat.mod_eq_of_lt hp]
  rw [show XGB.wB6 i + 2 * (↑p * 2 ^ (0 + 4) + bitsToNat u) = XGB.wB6 i + 32 * ↑p + 2 * bitsToNat u by rw [e16]; ring,
    ← a0, ← a1, show XGB.wB6 i + 32 * ↑p + (2 * bitsToNat u + 1) = XGB.wB6 i + 32 * ↑p + 2 * bitsToNat u + 1 by omega]
  rfl

/-- **The B front's rows and cells are the descent's `FrontHeapB`** on every decomposition of the opening's log. -/
theorem frontHeapB {M : Mem} {h : List Ev} (hR : RowsDB M h) (hS : FrontSegB M h) :
    ∀ rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc,
      RunMid midB0 (h.drop NDB) rs0 o0 l1 → RunMid Lvm6.midB1 l1 rs1 o1 l2 → RunMid Lvm6.midB2 l2 rs2 o2 l3 →
      RunFin Lvm6.finB l3 rs3 sc →
      FrontHeapB FDep M (LeanVM.Protocol.Compile.commits h) rs0 o0 rs1 o1 rs2 o2 rs3 sc := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc r0 r1 r2 r3
  obtain ⟨c0, c1, c2, c3, i0, i1, i2, s0⟩ := hS rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc r0 r1 r2 r3
  obtain ⟨hlen, hrows⟩ := hR
  obtain ⟨a1, -, a3, a4⟩ := hrows 0 (by norm_num)
  obtain ⟨b1, -, -, b4⟩ := hrows 1 (by norm_num)
  obtain ⟨d1, -, -, d4⟩ := hrows 2 (by norm_num)
  obtain ⟨f1, -, -, f4⟩ := hrows 3 (by norm_num)
  exact ⟨rows0_bridgeB (by omega) a1 a3 a4,
    holdsW_rowsB (i := 1) (h := 22) (by omega) b1 rfl rfl b4,
    holdsW_rowsB (i := 2) (h := 21) (by omega) d1 rfl rfl d4,
    holdsW_rowsB (i := 3) (h := 20) (by omega) f1 rfl rfl f4,
    c0, c1, c2, c3, i0, i1, i2, s0⟩

/-! ## The pinned candidate at shape B -/

/-- **A level-0 tuple of the shape-B list satisfying the claim `cl`** (the history's commitment 0). -/
def BackB (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 5)) : Prop :=
  DegLE (2 ^ 18 - 1 + 5) U ∧
    1507529 - 5 ≤ (agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 5) 23 (LeanVM.Protocol.Compile.commits h))).card ∧
    WtE.den (w₀B cl) U = cl.2

/-- **The tuple's stack is in the shape-B ball and satisfies the claim.** -/
theorem back_holdsB (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 5)) (hU : DegLE (2 ^ 18 - 1 + 5) U)
    (hA : 1507529 - 5 ≤
      (agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 5) 23 (LeanVM.Protocol.Compile.commits h))).card)
    (hW : WtE.den (w₀B cl) U = cl.2) : decDB U ∈ ballDB h ∧ cl.Holds 23 (decDB U) := by
  refine ⟨?_, hholdDB cl (LeanVM.Protocol.Compile.commits h) U hU hA hW⟩
  rw [ballDB_eq]
  exact ⟨U, (mem_tupleList _ _ _ _ _).mpr ⟨hU, hA⟩, rfl⟩

/-- **The decoded tuple's stack is `pick6 IDB`**: on a pinned history, a level-0 tuple of the shape-B list satisfying a
claim tied to the candidates decodes to the pinned candidate. -/
theorem pick6_eq_decDB {h : List Ev} {cl : StackClaim6} {U : Tup E2 (0 + 5)} (hp : IDB.pinned h)
    (ht : ∀ q ∈ IDB.ball h, cl.Holds 23 q → q ∈ IDB.cands h) (hU : BackB cl h U) :
    pick6 IDB h = decDB U := by
  obtain ⟨hb, hcl⟩ := back_holdsB cl h U hU.1 hU.2.1 hU.2.2
  have hc : decDB U ∈ IDB.cands h := ht _ hb hcl
  exact IDB.pinned_sub h hp (pick6_mem ⟨_, hc⟩) hc

/-! ## The descent -/

/-- **The shape-B descent**: the fill block, the four levels, the level-0 map (16 slots). -/
def descBc : XIR := .seq fillIRB (descB FDep)

/-- **The shape-B descent meets `DescOkGB`.** -/
theorem descOkGBc : DescOkGB descBc := by
  have hp : PartOk fillIRB 4834 := by
    have hl := fill_okB.2.2.2.2.2.2
    unfold fillIRB
    generalize fillTabB = tab at hl ⊢
    have h := partOk_cpsIR tab
    rw [hl] at h
    exact h
  exact descOkGB FDep hp (by norm_num)

/-- The shape-B levels and map's statements (kernel evaluation). -/
theorem sizeIR_descB_FDep : sizeIR (descB FDep) ≤ 290000 := by decide +kernel

/-- **The shape-B descent fits the size budget** of `sizeU3B` (`≤ 300,000`). -/
theorem sizeIR_descBc : sizeIR descBc ≤ 300000 := by
  have h1 := sizeIR_fillIRB
  have h2 := sizeIR_descB_FDep
  rw [descBc, sizeIR_seq]
  generalize sizeIR fillIRB = a at h1 ⊢
  generalize sizeIR (descB FDep) = b at h2 ⊢
  omega

/-- **The shape-B heap fact**: on a `schemeBU` replay `(x, h)` of a `pzB`-byte `S` proof on the domain, with no `Bad`,
for a program following B's operations, on a pinned history whose B opening ran on a claim multiaffine in 23
variables tied to the candidates (`GWB`), the state before the output holds the slots 0–15 of `pick6 IDB h`. -/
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
  have hsz : 2 ^ 31 ≤ (fillStB c π L).M.size := by
    simp only [fillStB, frontStB, size_sem, initSt, size_runPrims, Array.size_replicate, mem6]
    omega
  have hM := mach_ofB (extractorInput c π L).toArray FDep XG.cellsOK (fillStB c π L) fI hsz _ _ (frontHeapB fR fS)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := chainDB _ (LvB FDep) 32 XGB.bDep _ cl hma _ _ hs hM
  obtain ⟨y1, y2, y3⟩ := finOutB FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans fO)
    (by rw [XGB.lvRun_size]; exact hsz)
  rw [pick6_eq_decDB hp ht ⟨hU, hA, hW⟩, preOutB_eq, descBc, semXIR_seq, descB, XGB.semXIR_descX6]
  exact ⟨y1, y2, y3⟩

end Lvm6.XB
