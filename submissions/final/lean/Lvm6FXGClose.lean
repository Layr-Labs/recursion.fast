-- New for P17F (LEAN stream, X): the union extractor's final-shape obligations closed. The concrete `P17H` descent
-- `descG = fillIR ; descX6 (LvD FDep) finX` (namespace `Lvm6.XG`) meets `DescOkG`, fits the size budget, and its heap
-- fact `DescendsG` holds on every final-magic replay; `certifiedU_closed`: the union submission is certified.
import Lvm6FXGFill
import Lvm6FXOblig

/-!
# The final shape's descent, closed

* `holdsW_rows`, `rows0_bridge`, **`frontHeap`** (the front's rows and cells are the descent's `FrontHeap` at
  `P17H`), **`cellsOK`**, `semXIR_descX6`.
* **`BackG`**, **`back_holdsG`**, **`pick6_eq_decDG`**: a level-0 tuple of the `P17H` list satisfying a claim tied to
  the candidates decodes to `pick6 IDG`.
* **`isFH_of_okGM`**: a final-magic header is a version-2 statement (`shOf x = P17H`).
* **`descG`**, **`descendsG`** (`Cert.DescendsG hB descG`), **`descOkG`** (`DescOkG descG`), **`sizeIR_descG`**
  (`≤ 287,715`; it is `207,037`).
* **`certifiedU_closed`**: `CertificateR declared6 (submissionOf VScU (EXU (accV VScU) DD (decGOf frontIRG descG))
  (extXU DD (decGOf frontIRG descG)))`.
-/

set_option autoImplicit false

namespace Lvm6.XG

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm6.X

/-! ## The front's facts as the descent reads them -/

/-- **A level-`i ≥ 1` word from its committed rows**: 32 words a position, lane `s` = words `2s, 2s + 1`. -/
theorem holdsW_rows {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {i h : ℕ}
    (hi : i < cs.length) (hc1 : (cs.getD i default).1 = h) (hz : zp6 i = 0) (ho : occ6 i = 32)
    (hrow : ∀ p < 2 ^ h, ∀ t < occ6 i, rdK M (wB6 i + occ6 i * p + t) =
      ((cs.getD i default).2.2 p).getD (zp6 i + t) 0) :
    HoldsW M (wB6 i) h (0 + 4) (wordE false i (0 + 4) h (cs.take (i + 1))) := by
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
  rw [show wB6 i + 2 * (↑p * 2 ^ (0 + 4) + bitsToNat u) = wB6 i + 32 * ↑p + 2 * bitsToNat u by rw [e16]; ring,
    ← a0, ← a1, show wB6 i + 32 * ↑p + (2 * bitsToNat u + 1) = wB6 i + 32 * ↑p + 2 * bitsToNat u + 1 by omega]
  rfl

/-- **Level 0's rows**: the committed row with its 18 zero words made explicit (`tr0IR_sem`'s form). -/
theorem rows0_bridge {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} (h0 : 0 < cs.length)
    (hc1 : (cs.getD 0 default).1 = 22) (hlen : ∀ p, ((cs.getD 0 default).2.2 p).length = 64)
    (hz : ∀ p, ∀ t < 18, ((cs.getD 0 default).2.2 p).getD t 0 = 0)
    (hrow : ∀ p < 2 ^ 22, ∀ t < 46, rdK M (wB6 0 + 46 * p + t) = ((cs.getD 0 default).2.2 p).getD (18 + t) 0) :
    ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 22 ∧
      (∀ p < 2 ^ 22, (row p).length = 46) ∧
      (∀ p < 2 ^ 22, c.2.2 p = List.replicate 18 0 ++ row p) ∧
      wordE true 0 (0 + 6) 22 [c] = wordE true 0 (0 + 6) 22 cs ∧
      ∀ p < 2 ^ 22, ∀ t < 46, rdK M (wB6 0 + 46 * p + t) = (row p).getD t 0 := by
  let row : ℕ → List BF64 := fun p ↦ ((cs.getD 0 default).2.2 p).drop 18
  have hrowL : ∀ p, (row p).length = 46 := fun p ↦ by simp only [row, List.length_drop, hlen p]
  have hrow' : ∀ p, ∀ t < 46, (row p).getD t 0 = ((cs.getD 0 default).2.2 p).getD (18 + t) 0 := fun p t _ ↦ by
    simp only [row, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have key : ∀ q, ∀ k < 64, (List.replicate 18 (0 : BF64) ++ row q).getD k 0 =
      ((cs.getD 0 default).2.2 q).getD k 0 := by
    intro q k hk
    by_cases h18 : k < 18
    · rw [hz q k h18, List.getD_append _ _ _ _ (by simp [h18]), List.getD_eq_getElem?_getD,
        List.getElem?_replicate, if_pos h18]
      rfl
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate, hrow' q _ (by omega),
        show 18 + (k - 18) = k by omega]
  refine ⟨row, (22, (cs.getD 0 default).2.1, fun p ↦ List.replicate 18 0 ++ row p), rfl, fun p _ ↦ hrowL p, fun _ _ ↦ rfl, ?_,
    fun p hp t ht ↦ by rw [hrow p hp t ht, hrow' p t ht]⟩
  have e : cs[0]? = some (cs.getD 0 default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]; rfl
  funext u p
  have hs : bitsToNat u < 64 := bitsToNat_lt u
  have hl1 : (List.replicate 18 (0 : BF64) ++ row (↑p % 2 ^ 22)).length = 64 := by simp [hrowL]
  have hl2 : ((cs.getD 0 default).2.2 (↑p % 2 ^ 22)).length = 64 := hlen _
  simp only [wordE, List.getElem?_cons_zero, e, laneVal, ↓reduceIte, hc1, hl1, hl2,
    show (64 : ℕ) ≠ 46 by decide]
  rw [key _ _ (by omega)]

/-- **EXF's rows and cells are the descent's `FrontHeap`** on every decomposition of the opening's log. -/
theorem frontHeap {M : Mem} {h : List Ev} (hR : RowsD M h) (hS : FrontSeg M h) :
    ∀ rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc,
      RunMid midG0 (h.drop ND) rs0 o0 l1 → RunMid midG1 l1 rs1 o1 l2 → RunMid midG2 l2 rs2 o2 l3 →
      RunFin finG l3 rs3 sc →
      FrontHeap FDep M (LeanVM.Protocol.Compile.commits h) rs0 o0 rs1 o1 rs2 o2 rs3 sc := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc r0 r1 r2 r3
  obtain ⟨c0, c1, c2, c3, i0, i1, i2, s0⟩ := hS rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc r0 r1 r2 r3
  obtain ⟨hlen, hrows⟩ := hR
  obtain ⟨a1, -, alen, a3, a4⟩ := hrows 0 (by norm_num)
  obtain ⟨b1, -, -, -, b4⟩ := hrows 1 (by norm_num)
  obtain ⟨d1, -, -, -, d4⟩ := hrows 2 (by norm_num)
  obtain ⟨f1, -, -, -, f4⟩ := hrows 3 (by norm_num)
  exact ⟨rows0_bridge (by omega) a1 alen a3 a4,
    holdsW_rows (i := 1) (h := 21) (by omega) b1 rfl rfl b4,
    holdsW_rows (i := 2) (h := 20) (by omega) d1 rfl rfl d4,
    holdsW_rows (i := 3) (h := 19) (by omega) f1 rfl rfl f4,
    c0, c1, c2, c3, i0, i1, i2, s0⟩

/-- **`FDep`'s cells** lie in `[2^25, 2^26)`, below the rows of commitment 0. -/
theorem cellsOK : CellsOK FDep := by
  have hw0 : wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hr : ∀ i, rndD i ≤ 6 := fun i ↦ by unfold rndD; split <;> omega
  refine ⟨fun i hi k hk ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
  · have := hr i; simp only [FDep, F17]; omega
  · have := hr i; simp only [FDep, F17]; omega
  · simp only [FDep, F17]; omega
  · simp only [FDep, F17, hw0]; norm_num

/-- **The descent's cost at `P17H`**, at every `t`: the four levels' `lvB` and `finCap`. -/
theorem cost_desc_le (F : FrontA) (t : ℕ) : cost (descX6 (LvD F) finX) t ≤
    lvB 0 6 191 6 + lvB 1 4 128 1 + lvB 2 4 128 1 + lvB 3 4 128 1 + finCap + 4 := by
  have hg : ∀ i < 4, ∀ g ∈ (LvD F i).gs, GroupOk i g := fun i hi ↦ by
    have := groupOk hi; interval_cases i <;> exact this
  have hn : ∀ i < 4, ∀ g ∈ (LvD F i).gs, g.nr ≤ rds i := fun i hi ↦ by
    have := nrD hi; interval_cases i <;> exact this
  have hf := finIR_part34 (fun m ↦ colBD 0 + strD 0 * (2 * m))
  have c0 : cost (levelX 0 (LvD F 0)) t ≤ lvB 0 6 191 6 := by
    have h := cost_levelX_le' (trPart F (i := 0) (by norm_num)) (hg 0 (by norm_num)) (hn 0 (by norm_num)) t
    have e1 : ((LvD F 0).gs.map GroupX.nr).sum = 6 := by simp [LvD, gsD, grpD]
    have e2 : ((LvD F 0).gs.map fun g ↦ g.nr * g.n).sum = 191 := by simp [LvD, gsD, grpD]
    have e3 : (LvD F 0).gs.length = 6 := by simp [LvD, gsD]
    rw [e1, e2, e3] at h
    exact h
  have c1 : cost (levelX 1 (LvD F 1)) t ≤ lvB 1 4 128 1 := by
    have h := cost_levelX_le' (trPart F (i := 1) (by norm_num)) (hg 1 (by norm_num)) (hn 1 (by norm_num)) t
    have e1 : ((LvD F 1).gs.map GroupX.nr).sum = 4 := by simp [LvD, gsD, grpD]
    have e2 : ((LvD F 1).gs.map fun g ↦ g.nr * g.n).sum = 128 := by simp [LvD, gsD, grpD]
    have e3 : (LvD F 1).gs.length = 1 := by simp [LvD, gsD]
    rw [e1, e2, e3] at h
    exact h
  have c2 : cost (levelX 2 (LvD F 2)) t ≤ lvB 2 4 128 1 := by
    have h := cost_levelX_le' (trPart F (i := 2) (by norm_num)) (hg 2 (by norm_num)) (hn 2 (by norm_num)) t
    have e1 : ((LvD F 2).gs.map GroupX.nr).sum = 4 := by simp [LvD, gsD, grpD]
    have e2 : ((LvD F 2).gs.map fun g ↦ g.nr * g.n).sum = 128 := by simp [LvD, gsD, grpD]
    have e3 : (LvD F 2).gs.length = 1 := by simp [LvD, gsD]
    rw [e1, e2, e3] at h
    exact h
  have c3 : cost (levelX 3 (LvD F 3)) t ≤ lvB 3 4 128 1 := by
    have h := cost_levelX_le' (trPart F (i := 3) (by norm_num)) (hg 3 (by norm_num)) (hn 3 (by norm_num)) t
    have e1 : ((LvD F 3).gs.map GroupX.nr).sum = 4 := by simp [LvD, gsD, grpD]
    have e2 : ((LvD F 3).gs.map fun g ↦ g.nr * g.n).sum = 128 := by simp [LvD, gsD, grpD]
    have e3 : (LvD F 3).gs.length = 1 := by simp [LvD, gsD]
    rw [e1, e2, e3] at h
    exact h
  have cf : cost finX t ≤ finCap := hf.cost t
  rw [cost_descX6]
  generalize lvB 0 6 191 6 = b0 at c0 ⊢
  generalize lvB 1 4 128 1 = b1 at c1 ⊢
  generalize lvB 2 4 128 1 = b2 at c2 ⊢
  generalize lvB 3 4 128 1 = b3 at c3 ⊢
  generalize finCap = bf at cf ⊢
  omega


/-- The descent's run is the four levels (`lvRun`), then the output map (at `P17H`). -/
theorem semXIR_descX6 (I : Array Word) (Lv : ℕ → LevelX) (fin : XIR) (s : St) :
    semXIR I (descX6 Lv fin) s = semXIR I fin (lvRun I Lv s 4) := by
  simp only [descX6, semXIR_seq, lvRun]

/-! ## The pinned candidate at `P17H` -/

/-- **A level-0 tuple of the `P17H` list satisfying the claim `cl`** (the history's commitment 0). -/
def BackG (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 6)) : Prop :=
  DegLE (2 ^ 18 - 1 + 6) U ∧
    1060198 - 6 ≤ (agree (domE 22 (by norm_num)) U (wordE true 0 (0 + 6) 22 (LeanVM.Protocol.Compile.commits h))).card ∧
    WtE.den (w₀ cl) U = cl.2

/-- **The tuple's stack is in the `P17H` ball and satisfies the claim.** -/
theorem back_holdsG (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 6)) (hU : DegLE (2 ^ 18 - 1 + 6) U)
    (hA : 1060198 - 6 ≤
      (agree (domE 22 (by norm_num)) U (wordE true 0 (0 + 6) 22 (LeanVM.Protocol.Compile.commits h))).card)
    (hW : WtE.den (w₀ cl) U = cl.2) : decD U ∈ ballDG h ∧ cl.Holds 24 (decD U) := by
  refine ⟨?_, hholdDG cl (LeanVM.Protocol.Compile.commits h) U hU hA hW⟩
  rw [ballDG_eq]
  exact ⟨U, (mem_tupleList _ _ _ _ _).mpr ⟨hU, hA⟩, rfl⟩

/-- **The decoded tuple's stack is `pick6 IDG`**: on a pinned history, a level-0 tuple of the `P17H` list satisfying a
claim tied to the candidates decodes to the pinned candidate. -/
theorem pick6_eq_decDG {h : List Ev} {cl : StackClaim6} {U : Tup E2 (0 + 6)}
    (hp : (I6U P17H).pinned h)
    (ht : ∀ q ∈ (I6U P17H).ball h, cl.Holds P17H.M q → q ∈ (I6U P17H).cands h) (hU : BackG cl h U) :
    pick6 IDG h = decD U := by
  have hI : I6U P17H = IDG := I6U_keyG (by rw [openKey_P17H]; decide) openKeyG_P17H
  rw [hI] at hp ht
  obtain ⟨hb, hcl⟩ := back_holdsG cl h U hU.1 hU.2.1 hU.2.2
  have hc : decD U ∈ IDG.cands h := ht _ hb hcl
  exact IDG.pinned_sub h hp (pick6_mem ⟨_, hc⟩) hc

/-! ## The statement's shape -/

/-- **A final-magic header is a version-2 statement.** -/
theorem isFH_of_okGM {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool}
    {vk c : Digest} {x : List UInt8} (h : (Cert.schemeGM prog vk).ok c x = true) : V.isFH x = true := by
  have h' : V.hdrOkWithM V.magicF leafStmt nodeStmt (toV P17H).nStar vk c ⟨x.toArray⟩ = true := h
  unfold V.hdrOkWithM at h'
  simp only [Bool.and_eq_true] at h'
  have h7 := List.all_eq_true.1 h'.1.1.1.1.1 7 (by simp)
  unfold V.isFH
  revert h7
  rcases x.length.lt_or_ge 8 with hl | hl
  · intro h7
    exfalso
    have e : (⟨x.toArray⟩ : ByteArray).get! 7 = default := by
      simp only [ByteArray.get!]
      simp [List.getElem?_eq_none (show x.length ≤ 7 by omega)]
    rw [e] at h7
    revert h7
    decide
  · intro h7
    have e : (⟨x.toArray⟩ : ByteArray).get! 7 = x.getD 7 0 := by
      simp [ByteArray.get!, List.getD_eq_getElem?_getD, show 7 < x.length by omega]
    rw [e] at h7
    revert h7
    simp [V.magicF]

/-! ## The descent -/

/-- **The final shape's descent**: the fill block, the four levels at `P17H`, the level-0 map. -/
def descG : XIR := .seq fillIR (descX6 (LvD FDep) finX)

/-- **The final shape's heap fact** (`Cert.DescendsG`): on a final-magic replay of a `pzG`-byte `S` proof on the
domain, with no `Bad` and the good-history fact `ExtU` at `P17H`, the state before the output holds `pick6 IDG h`. -/
theorem descendsG (hB : V.staticOk6 V.base6 = true) : Cert.DescendsG hB descG := by
  intro vk c π L x h hS hl hDom hBad hE hU
  have hok := Ex_ok hE
  have hx : shOf x = P17H := by
    show (if V.isFH x = true then P17H else P17) = P17H
    rw [if_pos (isFH_of_okGM hok)]
  obtain ⟨hX, hR⟩ := hU
  rw [hx] at hX hR
  obtain ⟨cl, hma, hgw, htie⟩ := RG.mem_cands hR
  obtain ⟨N₀, -, h1, hs⟩ := (GWDcU_P17H cl h).1 hgw
  obtain ⟨fI, fO, -, fR, fS, fN⟩ := frontIn (V.phasesFollowWU _) rfl hE hl hDom.2.1 hDom.2.2 hBad
  have hN := fN cl N₀ true h1
  rw [hN] at hs
  have hsz : 2 ^ 31 ≤ (fillSt c π L).M.size := by
    simp only [fillSt, frontStG, size_sem, initSt, size_runPrims, Array.size_replicate, mem6]
    omega
  have hM := mach_of (extractorInput c π L).toArray FDep cellsOK (fillSt c π L) fI hsz _ _ (frontHeap fR fS)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := chainD _ (LvD FDep) 67 bDep _ cl hma _ _ hs hM
  obtain ⟨y1, y2, y3⟩ := finOut FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans fO)
    (by rw [lvRun_size]; exact hsz)
  rw [pick6_eq_decDG hX.1 htie ⟨hU, hA, hW⟩, preOutG_eq, descG, semXIR_seq, semXIR_descX6]
  exact ⟨y1, y2, y3⟩

/-- `descCost6` at `P17H` (four levels) is at most `descCostAt htG` (which also counts a fifth level). -/
theorem descCost6_leG : descCost6 ≤ descCostAt htG := by
  simp only [descCost6, descCostAt, descLvl, descLvlAt, ht6, htG]
  omega

/-- **The final shape's descent meets `DescOkG`**: the fill's `4,960 + 1` steps fit `2^44 − 2^43`. -/
theorem descOkG : DescOkG descG := by
  have hD := descOk6 FDep
  have hp : PartOk fillIR 4960 := by
    have hl := fill_ok.2.2.2.2.2.2
    unfold fillIR
    generalize fillTab = tab at hl ⊢
    have h := partOk_cpsIR tab
    rw [hl] at h
    exact h
  show DescOkG (.seq fillIR (descX6 (LvD FDep) finX))
  generalize fillIR = F at hp ⊢
  refine ⟨⟨hp.wf, hD.wf⟩, ⟨hp.noLoopT, hD.noLoopT⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · show outs F t + outs (descX6 (LvD FDep) finX) t = 0
    rw [hp.outs t, hD.outs t]
  · show cost F t + cost (descX6 (LvD FDep) finX) t + 1 ≤ _
    have h1 := cost_desc_le FDep t
    have h2 := budgetD
    have h3 := hp.cost t
    have h4 := descCost6_leG
    generalize lvB 0 6 191 6 = b0 at h1 h2
    generalize lvB 1 4 128 1 = b1 at h1 h2
    generalize lvB 2 4 128 1 = b2 at h1 h2
    generalize lvB 3 4 128 1 = b3 at h1 h2
    generalize finCap = bf at h1 h2
    generalize descCost6 = dc at h2 h4
    generalize descCostAt htG = dA at h4 ⊢
    have e44 : (2 : ℕ) ^ 44 = 17592186044416 := by norm_num
    rw [e44]
    generalize cost (descX6 (LvD FDep) finX) t = C at h1 ⊢
    generalize cost F t = f at h3 ⊢
    omega

/-- The descent's statements (kernel evaluation: `204,092`). -/
theorem sizeIR_descX6G : sizeIR (descX6 (LvD FDep) finX) ≤ 210000 := by decide +kernel

/-- **The final shape's descent fits the size budget** (`≤ 4,960 + 210,000 + 1 ≤ 287,715`). -/
theorem sizeIR_descG : sizeIR descG ≤ 287715 := by
  have h1 := sizeIR_fillIR
  have h2 := sizeIR_descX6G
  rw [descG, sizeIR_seq]
  generalize sizeIR fillIR = a at h1 ⊢
  generalize sizeIR (descX6 (LvD FDep) finX) = b at h2 ⊢
  omega

end Lvm6.XG

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X
open Lvm6.X (EXU extXU decGOf frontIRG)

/-- **The union submission is certified**: the union extractor with the deployed `P17` descent `DD` and the final
shape's descent `XG.descG` (both shapes' extractor obligations, closed). -/
theorem certifiedU_closed :
    CertificateR declared6 (submissionOf VScU (EXU (accV VScU) DD (decGOf frontIRG XG.descG))
      (extXU DD (decGOf frontIRG XG.descG))) :=
  certifiedUX XG.descOkG XG.sizeIR_descG XG.descendsG

end Lvm6.Cert
