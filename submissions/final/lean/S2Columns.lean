import S2Install

/-! ## S2Columns: Complete 2-layer rational column decoder (`columns2L`, `width2L = 64` K-words =
`32` E2 lanes, `degree2L = ![11182, 354]`, `rounds2L = 5`, `quota2L = ![11193, 365]`) with full
static resource bounds (`columns2L_static`, `columns2L_budget`) and end-to-end semantic proof
(`columns2L_sem`). Reuses all generic solver/quotient/copy primitives from `PackedBundle0315`/`0318`. -/
namespace Packed674.S2.Decoder2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial Finset
open Lvm6.Balanced Lvm6.Balanced.Solver Lvm6.Balanced.Decoder
open Packed674.S2.RowFold2L (degree2L rounds2L quota2L width2L quota2L_bound)
open Packed674.S2.Install2L (destination2L dest2L_mono dest2L_step)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-! ### 1. Exact cost & Writes bounds for `solveDynamic2L`, `quotient2L`, `copyResult2L` -/

def levelSteps2L (l : Fin 2) : Nat :=
  37 + 28 * span2L l + quota2L l * (113 + 244 * capacity2L l)

def quotientSteps2L (l : Fin 2) : Nat :=
  3 + (1046 + (degree2L l + 1) * (29 + 28 * rounds2L l)) + 5 * (rounds2L l + 1)

theorem walk2L_static_full (l : Fin 2) (i : Pivot) :
    WF (walk2L l i) ∧ NoLoopT (walk2L l i) ∧ hasOut (walk2L l i) = false ∧
    sizeIR (walk2L l i) ≤ 99 ∧ (∀ t, cost (walk2L l i) t ≤ 19 + 156 * capacity2L l) ∧
    ∀ k, 52 < k → ¬ Writes (walk2L l i) k := by
  obtain ⟨hw, hl, ho, hz, hc, hf⟩ := updateCell_static i
  have hb : 2 * capacity2L l < 2^64 := by fin_cases l <;> decide
  have bf : ∀ k, 50 < k → ¬ Writes bump k := by intro k hk; simp [bump, Writes, Prim.dst]; omega
  refine ⟨⟨by simp [startWalk2L, WF, Prim.dst],
      by simp +decide [WF, body, hw, bump, Writes, hf 52 (by decide)]⟩,
    ⟨by simp [startWalk2L, NoLoopT], ⟨hl, by simp [bump, NoLoopT]⟩⟩,
    by simp [walk2L, startWalk2L, body, bump, hasOut, ho],
    by simp [walk2L, startWalk2L, body, bump, sizeIR, blkSteps]; omega,
    fun t => by
      have hbody : cost (body i) t + 3 ≤ 78 := by
        have := hc t; simp [body, bump, cost, blkSteps]; omega
      have hmul := Nat.mul_le_mul_left (2 * capacity2L l) hbody
      simp [walk2L, startWalk2L, cost, blkSteps, toNat_toWord hb]; omega,
    fun k hk => by
      simp [walk2L, startWalk2L, body, bump, Writes, Prim.dst, hf k (by omega), cTmp]
      omega⟩

theorem advance2L_static_full (l : Fin 2) (i : Pivot) :
    WF (advance2L l i) ∧ NoLoopT (advance2L l i) ∧ hasOut (advance2L l i) = false ∧
    sizeIR (advance2L l i) ≤ 11 ∧ (∀ t, cost (advance2L l i) t ≤ 11) ∧
    ∀ k, 191 < k → ¬ Writes (advance2L l i) k := by
  cases i <;> simp [advance2L, weights, WF, Prim.dst, NoLoopT, hasOut, sizeIR, cost, blkSteps, Writes] <;> omega

theorem branch2L_static_full (l : Fin 2) (i : Pivot) :
    WF (branch2L l i) ∧ NoLoopT (branch2L l i) ∧ hasOut (branch2L l i) = false ∧
    sizeIR (branch2L l i) ≤ 111 ∧ (∀ t, cost (branch2L l i) t ≤ 31 + 156 * capacity2L l) ∧
    ∀ k, 191 < k → ¬ Writes (branch2L l i) k := by
  obtain ⟨w1, l1, o1, z1, c1, f1⟩ := walk2L_static_full l i
  obtain ⟨w2, l2, o2, z2, c2, f2⟩ := advance2L_static_full l i
  refine ⟨⟨w1, w2⟩, ⟨l1, l2⟩, by simp [branch2L, hasOut, o1, o2],
    by simp [branch2L, sizeIR]; omega,
    fun t => by have := c1 t; have := c2 t; simp [branch2L, cost]; omega,
    fun k hk => not_or.mpr ⟨f1 k (by omega), f2 k hk⟩⟩

theorem transition2L_static_full (l : Fin 2) :
    WF (transition2L l) ∧ NoLoopT (transition2L l) ∧ hasOut (transition2L l) = false ∧
    sizeIR (transition2L l) ≤ 725 ∧ (∀ t, cost (transition2L l) t ≤ 110 + 244 * capacity2L l) ∧
    ∀ k, 194 < k → ¬ Writes (transition2L l) k := by
  obtain ⟨ow, ol, oo, oz, oc, of⟩ := observe2L_static l
  obtain ⟨dw, dl, do_, dz, dc, df⟩ := dispatch_static (branch2L l)
    (fun i => ⟨(branch2L_static_full l i).1, (branch2L_static_full l i).2.1, (branch2L_static_full l i).2.2.1⟩)
  refine ⟨⟨ow, dw⟩, ⟨ol, dl⟩, by simp [transition2L, iteration2L, hasOut, oo, do_], ?_, ?_, ?_⟩
  · have b1 := (branch2L_static_full l .skip).2.2.2.1
    have b2 := (branch2L_static_full l .leftOnly).2.2.2.1
    have b3 := (branch2L_static_full l .rightOnly).2.2.2.1
    have b4 := (branch2L_static_full l .leftMix).2.2.2.1
    have b5 := (branch2L_static_full l .rightMix).2.2.2.1
    simp [transition2L, iteration2L, sizeIR]; omega
  · intro t
    have h1 := oc t
    have hdisp := dc t (31 + 156 * capacity2L l) (fun i => (branch2L_static_full l i).2.2.2.2.1 t)
    simp [transition2L, iteration2L, cost]; omega
  · intro k hk
    exact not_or.mpr ⟨of k (by omega) (by omega) (by omega) (by omega) (by omega),
      df k (by omega) (fun i => (branch2L_static_full l i).2.2.2.2.2 k (by omega))⟩

theorem seed2L_static_full (l : Fin 2) :
    WF (seedBanks2L l) ∧ NoLoopT (seedBanks2L l) ∧ hasOut (seedBanks2L l) = false ∧
    sizeIR (seedBanks2L l) = 52 ∧ (∀ t, cost (seedBanks2L l) t = 22 + 28 * span2L l) ∧
    ∀ z, 189 < z → ¬ Writes (seedBanks2L l) z := by
  have hb : span2L l < 2^64 := by fin_cases l <;> decide
  simp [seedBanks2L, startSeed2L, seedBody2L, flags2L, bump, writeOps, WF, NoLoopT, hasOut,
    sizeIR, cost, blkSteps, Prim.dst, Writes, cTmp, regs, toNat_toWord hb]
  constructor
  · omega
  · intro z hz; omega

theorem solveDynamic2L_static_full (l : Fin 2) :
    WF (solveDynamic2L l) ∧ NoLoopT (solveDynamic2L l) ∧ hasOut (solveDynamic2L l) = false ∧
    sizeIR (solveDynamic2L l) ≤ 805 ∧ (∀ t, cost (solveDynamic2L l) t ≤ levelSteps2L l + 2) ∧
    ∀ z, 196 < z → ¬ Writes (solveDynamic2L l) z := by
  obtain ⟨hw, hl, ho, hz, hc, hf⟩ := seed2L_static_full l
  obtain ⟨aw, al, ao, az, ac, af⟩ := transition2L_static_full l
  have hb : quota2L l < 2^64 := by fin_cases l <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [solveDynamic2L, beginDynamic2L, WF, Prim.dst, hw, aw, af 196 (by decide), cTmp, regs]
  · simp [solveDynamic2L, beginDynamic2L, NoLoopT, hl, al]
  · simp [solveDynamic2L, beginDynamic2L, hasOut, ho, ao]
  · simp [solveDynamic2L, beginDynamic2L, sizeIR, blkSteps, hz]; omega
  · intro t
    have := Nat.mul_le_mul_left (quota2L l)
      (show cost (transition2L l) t + 3 ≤ 113 + 244 * capacity2L l by have := ac t; omega)
    simp [solveDynamic2L, beginDynamic2L, cost, blkSteps, toNat_toWord hb, hc, levelSteps2L]; omega
  · intro z hz'
    simp [solveDynamic2L, beginDynamic2L, Writes, Prim.dst, hf z (by omega), af z (by omega), cTmp]
    omega

theorem quotient2L_writes (l : Fin 2) : ∀ z, 194 < z → ¬ Writes (quotient2L l) z := by
  have hd : degree2L l + 1 < 2^64 := by fin_cases l <;> decide
  have branch (side : Bool) (e : Nat) (he : e ≤ rounds2L l) :
      Limits (divisionBranch2L l side e) (1076 + 28 * rounds2L l)
        (1046 + (degree2L l + 1) * (29 + 28 * rounds2L l)) := by
    obtain ⟨hw, hl, ho, hz, hc, hf⟩ := divide_static (bank side) (capacity2L l) (degree2L l) e hd
    exact ⟨hw, hl, ho, hz.trans (by omega),
      fun t => (hc t).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _), hf⟩
  have hsf := (scan_static (bank false) (capacity2L l) (divisionBranch2L l false) (rounds2L l)
    (1076 + 28 * rounds2L l) (1046 + (degree2L l + 1) * (29 + 28 * rounds2L l)) (branch false)).2.2.2.2.2
  have hst := (scan_static (bank true) (capacity2L l) (divisionBranch2L l true) (rounds2L l)
    (1076 + 28 * rounds2L l) (1046 + (degree2L l + 1) * (29 + 28 * rounds2L l)) (branch true)).2.2.2.2.2
  intro z hz
  simp [quotient2L, chooseDen2L, compareWeights, Writes, Prim.dst, hsf z hz, hst z hz]; omega

theorem copyResult2L_writes (l : Fin 2) : ∀ z, z = 197 ∨ 200 < z → ¬ Writes (copyResult2L l) z := by
  obtain ⟨_, _, _, _, _, cf⟩ := copyCell_static
  intro z hz
  simp [copyResult2L, startCopy2L, Writes, Prim.dst, cTmp, cf z (by omega)]; omega

/-! ### 2. `columns2L` XIR program, static bounds, and 2-layer total budget -/

def openColumns2L (l : Fin 2) : XIR := .blk [
  .const 197 (toWord 0), .const 198 (toWord outputBase), .const 201 (toWord (width2L l))]

def oneColumn2L (l : Fin 2) : XIR :=
  .seq (solveDynamic2L l) (.seq (quotient2L l) (.seq (copyResult2L l) (Samples.inc 197)))

def columns2L (l : Fin 2) : XIR :=
  .seq (openColumns2L l) (.loopK 202 201 (toWord (width2L l)) (oneColumn2L l))

theorem oneColumn2L_static (l : Fin 2) :
    WF (oneColumn2L l) ∧ NoLoopT (oneColumn2L l) ∧ hasOut (oneColumn2L l) = false ∧
    sizeIR (oneColumn2L l) ≤ 17000 ∧
    (∀ t, cost (oneColumn2L l) t ≤ levelSteps2L l + quotientSteps2L l + 18 + 16 * (degree2L l + 1)) ∧
    ∀ z, 200 < z → ¬ Writes (oneColumn2L l) z := by
  obtain ⟨hw, hl, ho, hz, hc, hf⟩ := solveDynamic2L_static_full l
  obtain ⟨aw, al, ao, az, ac⟩ := quotient2L_static l
  have af := quotient2L_writes l
  obtain ⟨bw, bl, bo, bz, bc⟩ := copyResult2L_static l
  have bf := copyResult2L_writes l
  refine ⟨⟨hw, aw, bw, by simp [Samples.inc, WF, Prim.dst]⟩,
    ⟨hl, al, bl, by simp [Samples.inc, NoLoopT]⟩, ?_, ?_, ?_, ?_⟩
  · simp [oneColumn2L, Samples.inc, hasOut, ho, ao, bo]
  · simp [oneColumn2L, Samples.inc, sizeIR, blkSteps]; omega
  · intro t
    have := hc t; have := ac t; have := bc t
    simp [oneColumn2L, Samples.inc, cost, blkSteps, quotientSteps2L]; omega
  · intro z hz'
    simp [oneColumn2L, Samples.inc, Writes, Prim.dst, hf z (by omega), af z (by omega), bf z (.inr hz')]
    omega

def columnSteps2L (l : Fin 2) : Nat :=
  14 + width2L l * (levelSteps2L l + quotientSteps2L l + 21 + 16 * (degree2L l + 1))

theorem columns2L_static (l : Fin 2) :
    WF (columns2L l) ∧ NoLoopT (columns2L l) ∧ hasOut (columns2L l) = false ∧
    sizeIR (columns2L l) ≤ 17020 ∧
    (∀ t, cost (columns2L l) t ≤ columnSteps2L l) ∧
    ∀ z, 202 < z → ¬ Writes (columns2L l) z := by
  obtain ⟨hw, hl, ho, hz, hc, hf⟩ := oneColumn2L_static l
  have hb : width2L l < 2^64 := by unfold width2L; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [columns2L, openColumns2L, WF, Prim.dst, hw, hf 202 (by decide), cTmp, regs]
  · simp [columns2L, openColumns2L, NoLoopT, hl]
  · simp [columns2L, openColumns2L, hasOut, ho]
  · simp [columns2L, openColumns2L, sizeIR, blkSteps]; omega
  · intro t
    have := Nat.mul_le_mul_left (width2L l)
      (show cost (oneColumn2L l) t + 3 ≤ levelSteps2L l + quotientSteps2L l + 21 + 16 * (degree2L l + 1) by
        have := hc t; omega)
    simp [columns2L, openColumns2L, cost, blkSteps, toNat_toWord hb, columnSteps2L]; omega
  · intro z hz'
    simp [columns2L, openColumns2L, Writes, Prim.dst, hf z (by omega), cTmp]; omega

theorem columns2L_budget (t : Nat) :
    cost (columns2L 0) t + cost (columns2L 1) t ≤ 2000000000000 ∧
    sizeIR (columns2L 0) + sizeIR (columns2L 1) ≤ 34040 := by
  obtain ⟨_, _, _, a, b, _⟩ := columns2L_static 0
  obtain ⟨_, _, _, c, d, _⟩ := columns2L_static 1
  exact ⟨(Nat.add_le_add (b t) (d t)).trans (by decide),
    (Nat.add_le_add a c).trans (by decide)⟩

/-! ### 3. Full semantic correctness of `columns2L` (`columns2L_sem`) -/

noncomputable section

private def seedValue2L (l : Fin 2) (side : Bool) (j : Nat) : K :=
  if j = unitIndex2L l side then 1 else 0

private def Seeded2L (l : Fin 2) (M : Mem) (side : Bool) (j : Nat) : Prop :=
  ∀ k < j, rdK M (bank side + k) = seedValue2L l side k

private theorem seeded_banks2L (l : Fin 2) (M : Mem)
    (a : Seeded2L l M false (span2L l)) (b : Seeded2L l M true (span2L l)) :
    Banks2L l M (Solver.initialPair (degree2L l)) := by
  have pad (s : Bool) (h : Seeded2L l M s (span2L l)) :
      rdK M (bank s + 2 * capacity2L l) = 0 ∧ rdK M (bank s + 2 * capacity2L l + 1) = 0 := by
    rw [Nat.add_assoc (bank s), h _ (by unfold span2L; omega), h _ (by unfold span2L; omega)]
    have e : unitIndex2L l s < 2 * capacity2L l := by cases s <;> simp [unitIndex2L, capacity2L]; omega
    simp [seedValue2L, show 2 * capacity2L l ≠ unitIndex2L l s by omega,
      show 2 * capacity2L l + 1 ≠ unitIndex2L l s by omega]
  refine ⟨⟨⟨by simp [Solver.initialPair, Fits, capacity2L], ?_⟩, pad false a⟩,
    ⟨⟨by simp [Solver.initialPair, Fits, capacity2L], ?_⟩, pad true b⟩⟩
  · intro j hj
    unfold capacity2L at hj
    unfold Lvm6.X.rdE2
    rw [Nat.add_assoc (bank false), a _ (by unfold span2L capacity2L; omega), a _ (by unfold span2L capacity2L; omega)]
    simp [Solver.initialPair, capacity2L, seedValue2L, unitIndex2L, coeff_one]
    split_ifs <;> first | rfl | omega
  · intro j hj
    unfold capacity2L at hj
    unfold Lvm6.X.rdE2
    rw [Nat.add_assoc (bank true), b _ (by unfold span2L capacity2L; omega), b _ (by unfold span2L capacity2L; omega)]
    simp [Solver.initialPair, capacity2L, seedValue2L, unitIndex2L, coeff_one]
    simp [show 2 * j ≠ 2 * quota2L l + 1 by omega, show quota2L l - j = 0 ↔ j = quota2L l by omega]

private theorem seed2L_eq (l : Fin 2) (side : Bool) (j : Nat) (hj : j < span2L l) :
    toWord (bank side + j) = toWord (bank side + unitIndex2L l side) ↔ j = unitIndex2L l side := by
  have hb : bank side + span2L l < 2^64 ∧ unitIndex2L l side < span2L l := by
    fin_cases l <;> cases side <;> decide
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have he := congrArg BitVec.toNat h
  rw [toNat_toWord (by omega), toNat_toWord (by omega)] at he
  omega

private theorem flags2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hj : j < span2L l) (h : Addresses s.M (bank false + j) (bank true + j)) :
    let t := semXIR I (flags2L l) s
    Inv t.M ∧ rdK t.M 44 = seedValue2L l false j ∧ rdK t.M 45 = seedValue2L l true j ∧
    ∀ k, 46 < k → rd t.M k = rd s.M k := by
  refine ⟨inv_sem I (by simp [flags2L, WF, Prim.dst]) hs, ?_⟩
  unfold Lvm.X.rdK
  rw [flags2L, kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  simp [kcEval, kcStep, upd, h.1, h.2.1, XOp.eval, seed2L_eq l _ j hj, seedValue2L, apply_ite wK]
  refine ⟨rfl, rfl, ?_⟩
  intro k hk; simp [show k ≠ 44 by omega, show k ≠ 45 by omega]

private structure Seeding2L (l : Fin 2) (M : Mem) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  addr : Addresses s.M (bank false + j) (bank true + j)
  left : Seeded2L l s.M false j
  right : Seeded2L l s.M true j
  keep : ∀ k, Outside j k → rd s.M k = rd M k

private theorem seed2L_step (l : Fin 2) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (j : Nat) (u : St) (hj : j < span2L l) (h : Seeding2L l M j u) :
    Seeding2L l M (j + 1) (decS 52 (semXIR I (seedBody2L l) u)) := by
  have hlim := limits2L l
  have hb64 : XB.mem6B < 2^64 := by decide
  have size_u : XB.mem6B ≤ u.M.size := by rw [h.size]; exact hz
  let a := semXIR I (flags2L l) u
  let v := semXIR I writeOps a
  obtain ⟨hi, ea, eb, fa⟩ := flags2L_sem l I u h.inv hj h.addr
  have sa : a.M.size = u.M.size := size_sem ..
  unfold span2L at hj
  obtain ⟨hv, ep', eq', fv'⟩ := write_sem I a hi ((fa 47 (by decide)).trans h.addr.1)
    ((fa 48 (by decide)).trans h.addr.2.1) (by omega) (by omega) (by omega) (by omega)
  have ep := ep'.trans ea; have eq := eq'.trans eb
  have fv (k : Nat) (hk : 46 < k) (p : k ≠ bank false + j) (q : k ≠ bank true + j) :
      rd v.M k = rd u.M k := (fv' k hk p q).trans (fa k hk)
  have hl_reg : regs ≤ bank false := hlim.2.1
  unfold regs at hl_reg
  have addr : Addresses v.M (bank false + j) (bank true + j) :=
    ⟨(fv 47 (by decide) (by omega) (by omega)).trans h.addr.1,
     (fv 48 (by decide) (by omega) (by omega)).trans h.addr.2.1,
     (fv 49 (by decide) (by omega) (by omega)).trans h.addr.2.2.1,
     (fv 50 (by decide) (by omega) (by omega)).trans h.addr.2.2.2⟩
  obtain ⟨hw, ha, fw⟩ := bump_sem I v hv addr
  let w := decS 52 (semXIR I bump v)
  have keep (k : Nat) (hk : 52 < k) : rd w.M k = rd v.M k := (rd_decS (by omega) _).trans (fw k (by omega))
  have same (k : Nat) (hk : 52 < k) (p : k ≠ bank false + j) (q : k ≠ bank true + j) :
      rd w.M k = rd u.M k := (keep k hk).trans (fv k (by omega) p q)
  rw [seedBody2L, semXIR_seq, semXIR_seq]
  refine ⟨inv_decS hw (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [size_decS, size_sem, h.size]
  · dsimp only [Addresses]
    rw [rd_decS (by decide), rd_decS (by decide), rd_decS (by decide), rd_decS (by decide),
      ← Nat.add_assoc (bank false) j 1, ← Nat.add_assoc (bank true) j 1]
    exact ha
  · intro k hk
    by_cases e : k = j
    · subst k; exact (congrArg wK (keep _ (by omega))).trans ep
    · exact (congrArg wK (same _ (by omega) (by omega) (by omega))).trans (h.left k (by omega))
  · intro k hk
    by_cases e : k = j
    · subst k; exact (congrArg wK (keep _ (by omega))).trans eq
    · exact (congrArg wK (same _ (by omega) (by omega) (by omega))).trans (h.right k (by omega))
  · intro k hk
    unfold Outside at hk
    exact (same k hk.1 (by omega) (by omega)).trans (h.keep k (by unfold Outside; omega))

private theorem seed2L_entry (l : Fin 2) (t : St) (ht : Inv t.M)
    (ha : Addresses t.M (bank false) (bank true)) :
    Seeding2L l t.M 0 ⟨entryK 52 51 (toWord (span2L l)) t.M, t.o⟩ := by
  refine ⟨inv_entryK ht (by decide), by simp only [size_entryK], ?_,
    fun _ hj => False.elim (by omega), fun _ hj => False.elim (by omega), ?_⟩
  · dsimp only [Addresses]
    rw [entryK_frame _ (by decide) (by decide), entryK_frame _ (by decide) (by decide),
      entryK_frame _ (by decide) (by decide), entryK_frame _ (by decide) (by decide)]
    exact ha
  · intro k hk
    have := hk.1
    exact entryK_frame _ (by omega) (by unfold cTmp; omega)

private theorem seed2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let v := semXIR I (seedBanks2L l) s
    Inv v.M ∧ Banks2L l v.M (Solver.initialPair (degree2L l)) ∧
    Weights v.M (Solver.initialPair (degree2L l)) ∧
    ∀ z, 189 < z → Outside (span2L l) z → rd v.M z = rd s.M z := by
  let t := semXIR I (startSeed2L l) s
  have ht : Inv t.M := inv_sem I (by simp [startSeed2L, WF, Prim.dst]) hs
  have he : Addresses t.M (bank false) (bank true) ∧ rd t.M 51 = toWord (span2L l) ∧
      Weights t.M (Solver.initialPair (degree2L l)) ∧ ∀ z, 189 < z → rd t.M z = rd s.M z := by
    unfold Weights Addresses t startSeed2L
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval, kcStep, upd, Solver.initialPair]
    intro z hz'; simp [show z ≠ 47 by omega, show z ≠ 48 by omega, show z ≠ 49 by omega,
      show z ≠ 50 by omega, show z ≠ 51 by omega, show z ≠ 188 by omega, show z ≠ 189 by omega]
  have hsp : span2L l < 2^64 := by fin_cases l <;> decide
  have size_t : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
  have h := loopK_run I (c := 52) (n := 51) (seedBody2L l) (Seeding2L l t.M)
    t ht (by decide) (by decide) (by decide) he.2.1 hsp (seed2L_entry l t ht he.1) (seed2L_step l I t.M size_t)
  dsimp only; rw [seedBanks2L, semXIR_seq]
  refine ⟨h.inv, seeded_banks2L l _ h.left h.right, ?_, fun z hz' ho => (h.keep z ho).trans (he.2.2.2 z hz')⟩
  exact ⟨(h.keep 188 ⟨by decide, .inl (by decide), .inl (by decide)⟩).trans he.2.2.1.1,
    (h.keep 189 ⟨by decide, .inl (by decide), .inl (by decide)⟩).trans he.2.2.1.2⟩

private structure Walking2L (l : Fin 2) (M : Mem) (r : Solver.Pair K) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  addr : Addresses s.M (bank false + j) (bank true + j)
  left : Prefix s.M (bank false) (capacity2L l) j r.1
  right : Prefix s.M (bank true) (capacity2L l) j r.2
  keep : ∀ k, Outside j k → rd s.M k = rd M k

private theorem Walking2L.unread {l : Fin 2} {M : Mem} {r : Solver.Pair K} {j : Nat} {s : St}
    (h : Walking2L l M r j s) (side : Bool) (k : Nat) (hj : j ≤ k) (hk : k < 2 * capacity2L l + 2) :
    rd s.M (bank side + k) = rd M (bank side + k) := by
  have hlim := limits2L l
  have hl : regs ≤ bank false := hlim.2.1
  unfold regs at hl
  apply h.keep
  unfold Outside
  cases side <;> omega

private theorem walk2L_step (l : Fin 2) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (u v : Row K) (hu : Padded M (bank false) (capacity2L l) u)
    (hv : Padded M (bank true) (capacity2L l) v) (i : Pivot)
    (j : Nat) (st : St) (hj : j < 2 * capacity2L l)
    (h : Walking2L l M (next u v (rdK M 186) (rdK M 192) (rdK M 193) i) j st) :
    Walking2L l M (next u v (rdK M 186) (rdK M 192) (rdK M 193) i) (j + 1)
      (decS 52 (semXIR I (body i) st)) := by
  have hlim := limits2L l
  have hb64 : XB.mem6B < 2^64 := by decide
  have hl_reg : regs ≤ bank false := hlim.2.1
  unfold regs at hl_reg
  have unread (side : Bool) (k : Nat) (hjk : j ≤ k) (hkb : k < 2 * capacity2L l + 2) :
      rd st.M (bank side + k) = rd M (bank side + k) := by
    apply h.keep; unfold Outside; cases side <;> omega
  have hx : rdK st.M 186 = rdK M 186 := congrArg wK (h.keep 186 ⟨by decide, .inl (by decide), .inl (by decide)⟩)
  have ha' : rdK st.M 192 = rdK M 192 := congrArg wK (h.keep 192 ⟨by decide, .inl (by decide), .inl (by decide)⟩)
  have hb' : rdK st.M 193 = rdK M 193 := congrArg wK (h.keep 193 ⟨by decide, .inl (by decide), .inl (by decide)⟩)
  let a := semXIR I (updateCell i) st
  have size_st : XB.mem6B ≤ st.M.size := by rw [h.size]; exact hz
  have hru0 : rdK st.M (bank false + j) = (limb (oddWord j) u).coeff (capacity2L l - 1 - j / 2) :=
    (congrArg wK (unread false j le_rfl (by omega))).trans (hu.read j hj)
  have hrv0 : rdK st.M (bank true + j) = (limb (oddWord j) v).coeff (capacity2L l - 1 - j / 2) :=
    (congrArg wK (unread true j le_rfl (by omega))).trans (hv.read j hj)
  have hru2 : rdK st.M (bank false + j + 2) = lower (limb (oddWord j) u) (capacity2L l - 1 - j / 2) := by
    rw [Nat.add_assoc]; exact (congrArg wK (unread false (j + 2) (by omega) (by omega))).trans (hu.look j hj)
  have hrv2 : rdK st.M (bank true + j + 2) = lower (limb (oddWord j) v) (capacity2L l - 1 - j / 2) := by
    rw [Nat.add_assoc]; exact (congrArg wK (unread true (j + 2) (by omega) (by omega))).trans (hv.look j hj)
  obtain ⟨ha_inv, ep, eq, fa⟩ := updateCell_sem I st h.inv h.addr (by omega) (by omega)
    (by omega) (by omega) u v (oddWord j) (capacity2L l - 1 - j / 2) i hru0 hrv0 hru2 hrv2
  rw [hx, ha', hb'] at ep eq
  have addr_a : Addresses a.M (bank false + j) (bank true + j) :=
    ⟨(fa 47 (by decide) (by omega) (by omega)).trans h.addr.1,
     (fa 48 (by decide) (by omega) (by omega)).trans h.addr.2.1,
     (fa 49 (by decide) (by omega) (by omega)).trans h.addr.2.2.1,
     (fa 50 (by decide) (by omega) (by omega)).trans h.addr.2.2.2⟩
  obtain ⟨hw, ha_b, fw⟩ := bump_sem I a ha_inv addr_a
  let w := decS 52 (semXIR I bump a)
  have keep (k : Nat) (hk : 52 < k) : rd w.M k = rd a.M k := (rd_decS (by omega) _).trans (fw k (by omega))
  have same (k : Nat) (hk : 52 < k) (p : k ≠ bank false + j) (q : k ≠ bank true + j) :
      rd w.M k = rd st.M k := (keep k hk).trans (fa k (by omega) p q)
  rw [body, semXIR_seq]
  refine ⟨inv_decS hw (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [size_decS, size_sem, h.size]
  · dsimp only [Addresses]
    rw [rd_decS (by decide), rd_decS (by decide), rd_decS (by decide), rd_decS (by decide),
      ← Nat.add_assoc (bank false) j 1, ← Nat.add_assoc (bank true) j 1]
    exact ha_b
  · exact h.left.more ((congrArg wK (keep _ (by omega))).trans ep)
      (fun k hk => same _ (by omega) (by omega) (by omega))
  · exact h.right.more ((congrArg wK (keep _ (by omega))).trans eq)
      (fun k hk => same _ (by omega) (by omega) (by omega))
  · intro k hk
    unfold Outside at hk
    exact (same k hk.1 (by omega) (by omega)).trans (h.keep k (by unfold Outside; omega))

private theorem walk2L_entry (l : Fin 2) (M : Mem) (r : Solver.Pair K) (t : St)
    (ht : Inv t.M) (hsz : t.M.size = M.size) (ha : Addresses t.M (bank false) (bank true))
    (hf : ∀ k, 52 < k → rd t.M k = rd M k) :
    Walking2L l M r 0 ⟨entryK 52 51 (toWord (2 * capacity2L l)) t.M, t.o⟩ := by
  refine ⟨inv_entryK ht (by decide), by simp only [size_entryK, hsz], ?_,
    fun _ hj => False.elim (by omega), fun _ hj => False.elim (by omega), ?_⟩
  · dsimp only [Addresses]
    rw [entryK_frame _ (by decide) (by decide), entryK_frame _ (by decide) (by decide),
      entryK_frame _ (by decide) (by decide), entryK_frame _ (by decide) (by decide)]
    exact ha
  · intro k hk
    have := hk.1
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hf k this

private theorem walk2L_finish (l : Fin 2) (M : Mem) (u v : Row K) (r : Solver.Pair K)
    (hu : Padded M (bank false) (capacity2L l) u) (hv : Padded M (bank true) (capacity2L l) v)
    (fits : Fits (capacity2L l) r.1 ∧ Fits (capacity2L l) r.2)
    (st : St) (he_run : Walking2L l M r (2 * capacity2L l) st) :
    Inv st.M ∧ Banks2L l st.M r ∧ ∀ k, Outside (2 * capacity2L l) k → rd st.M k = rd M k := by
  refine ⟨he_run.inv, ⟨?_, ?_⟩, he_run.keep⟩
  · apply padded_of_prefix he_run.left fits.1 _ _ hu
    · exact congrArg wK (he_run.unread false (2 * capacity2L l) le_rfl (by omega))
    · rw [Nat.add_assoc]; exact congrArg wK (he_run.unread false (2 * capacity2L l + 1) (by omega) (by omega))
  · apply padded_of_prefix he_run.right fits.2 _ _ hv
    · exact congrArg wK (he_run.unread true (2 * capacity2L l) le_rfl (by omega))
    · rw [Nat.add_assoc]; exact congrArg wK (he_run.unread true (2 * capacity2L l + 1) (by omega) (by omega))

private theorem walk2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (u v : Row K) (hu : Padded s.M (bank false) (capacity2L l) u)
    (hv : Padded s.M (bank true) (capacity2L l) v) (i : Pivot)
    (fits : let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
            Fits (capacity2L l) r.1 ∧ Fits (capacity2L l) r.2) :
    let t := semXIR I (walk2L l i) s
    let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
    Inv t.M ∧ Banks2L l t.M r ∧ ∀ k, Outside (2 * capacity2L l) k → rd t.M k = rd s.M k := by
  let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
  let t := semXIR I (startWalk2L l) s
  have ht : Inv t.M := inv_sem I (by simp [startWalk2L, WF, Prim.dst]) hs
  have he : Addresses t.M (bank false) (bank true) ∧ rd t.M 51 = toWord (2 * capacity2L l) ∧
      ∀ k, 52 < k → rd t.M k = rd s.M k := by
    unfold t startWalk2L Addresses
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval, kcStep, upd]
    intro k hk; simp [show k ≠ 47 by omega, show k ≠ 48 by omega, show k ≠ 49 by omega,
      show k ≠ 50 by omega, show k ≠ 51 by omega]
  have h0 := walk2L_entry l s.M r t ht (size_sem ..) he.1 he.2.2
  have hc2 : 2 * capacity2L l < 2^64 := by fin_cases l <;> decide
  have he_run := loopK_run I (c := 52) (n := 51) (body i) (Walking2L l s.M r)
    t ht (by decide) (by decide) (by decide) he.2.1 hc2 h0 (walk2L_step l I s.M hz u v hu hv i)
  dsimp only; rw [walk2L, semXIR_seq]
  exact walk2L_finish l s.M u v r hu hv fits _ he_run

private def Cursors2L (l : Fin 2) (M : Mem) (j k : Nat) : Prop :=
  rd M 190 = toWord (Rows.coords + j) ∧ rd M 191 = toWord (sampleStart2L l j + k)

private theorem advance2L_sem (l : Fin 2) (i : Pivot) (I : Array Word) (s : St) (hs : Inv s.M)
    (u v : Row K) (x a b : K) (hw : Weights s.M (u, v))
    {j k : Nat} (hc : Cursors2L l s.M j k) :
    let t := semXIR I (advance2L l i) s
    Inv t.M ∧ Weights t.M (next u v x a b i) ∧ Cursors2L l t.M (j + 1) k ∧
    ∀ z, 191 < z → rd t.M z = rd s.M z := by
  obtain ⟨hm, hn⟩ := hw; obtain ⟨hp, hq⟩ := hc
  change rd s.M 188 = toWord u.w at hm; change rd s.M 189 = toWord v.w at hn
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  have he : sampleStart2L l j + k + width2L l = sampleStart2L l (j + 1) + k := by
    unfold sampleStart2L; rw [Nat.succ_mul]; omega
  have add (p q : Nat) : XOp.add.eval (toWord p) (toWord q) = toWord (p + q) := add_toWord p q
  refine ⟨inv_sem I (advance2L_static_full l i).1 hs, ?_, ?_, ?_⟩
  · rw [Weights, advance2L, kc_blk_rd (by cases i <;> simp [weights, Prim.dst]) I s hs.1]
    cases i <;> simp [weights, kcEval, kcStep, upd, hm, hn, hone, add, next, Solver.shift, Solver.combine,
      show cOne ≠ 50 by decide]
  · rw [Cursors2L, advance2L, kc_blk_rd (by cases i <;> simp [weights, Prim.dst]) I s hs.1]
    cases i <;> simp [weights, kcEval, kcStep, upd, hp, hq, hone, add, he, Nat.add_assoc,
      show cOne ≠ 50 by decide, show cOne ≠ 188 by decide, show cOne ≠ 189 by decide]
  · intro z hz
    by_cases hr : z < regs
    · exact frame I _ s (advance2L_static_full l i).1 hs z hr ((advance2L_static_full l i).2.2.2.2.2 z hz)
    · exact hframe I (advance2L l i) s (by cases i <;> simp [advance2L, weights, Lo, Prim.dst, regs]) z (by omega)

private theorem transition2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (r : Solver.Pair K) (hr : Banks2L l s.M r) (hw : Weights s.M r)
    (bm : r.1.w < 2^64) (bn : r.2.w < 2^64) {j k : Nat} (hj : j < quota2L l) (hk : k < width2L l)
    (hc : Cursors2L l s.M j k)
    (fits : let nextR := Solver.step r.1 r.2 (rdK s.M (Rows.coords + j)) (sample2L l s.M k j)
            Fits (capacity2L l) nextR.1 ∧ Fits (capacity2L l) nextR.2) :
    let t := semXIR I (transition2L l) s
    let nextR := Solver.step r.1 r.2 (rdK s.M (Rows.coords + j)) (sample2L l s.M k j)
    Inv t.M ∧ Banks2L l t.M nextR ∧ Weights t.M nextR ∧ Cursors2L l t.M (j + 1) k ∧
    ∀ z, 194 < z → Outside (2 * capacity2L l) z → rd t.M z = rd s.M z := by
  have hlim := limits2L l
  have hb64 : XB.mem6B < 2^64 := by decide
  have hj_lt : Rows.coords + j < 2^64 := by
    have := (quota2L_bound l).1
    have : Rows.coords + 65554 < 2^64 := by decide
    omega
  have hstart_lt : sampleStart2L l j + k < bank false := by
    have h1 := start2L_mono l (Nat.succ_le_of_lt hj); rw [start2L_step] at h1
    have h2 : sampleStop2L l ≤ bank false := hlim.2.2.2.2.1
    unfold sampleStop2L at h2; omega
  have hstart_reg : regs ≤ sampleStart2L l j + k := by
    have := hlim.1; unfold sampleStart2L; omega
  let u := semXIR I fetch s
  obtain ⟨hu, hx, hy, hfu⟩ := fetch_sem I s hs hc.1 hc.2 hj_lt (by omega) hstart_reg
  have hba : Stored u.M (bank false) (capacity2L l) r.1 := hr.1.1.frame hlim.2.1 hfu
  have hbb : Stored u.M (bank true) (capacity2L l) r.2 := hr.2.1.frame hlim.2.2.1 hfu
  let v := semXIR I (discrepancies2L l) u
  obtain ⟨hv, hd1, hd2, hfv⟩ := discrepancies2L_sem l I u hu hba hbb
  have hobs_f : ∀ z, 38 < z → z ≠ 186 → z ≠ 187 → z ≠ 192 → z ≠ 193 →
      rd v.M z = rd s.M z := by
    intro z hz' h1 h2 h3 h4
    by_cases hreg : z < regs
    · exact frame I (observe2L l) s (observe2L_static l).1 hs z hreg ((observe2L_static l).2.2.2.2.2 z hz' h1 h2 h3 h4)
    · exact (hfv z (by omega)).trans (hfu z (by omega))
  have hm_v : rd v.M 188 = toWord r.1.w := (hobs_f 188 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.1
  have hn_v : rd v.M 189 = toWord r.2.w := (hobs_f 189 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.2
  have hdisp := dispatch_sem I v hv (branch2L l) hm_v hn_v bm bn
  let w := semXIR I compareWeights v
  obtain ⟨hw_inv, _, hfw⟩ := compare_sem I v hv hm_v hn_v bm bn
  have hkeep_w : ∀ z, 194 < z → rd w.M z = rd s.M z := fun z hz' =>
    (hfw z (by omega)).trans (hobs_f z (by omega) (by omega) (by omega) (by omega) (by omega))
  have hkeep_reg (z : Nat) (h1 : z ≠ 194) (h2 : 38 < z) (h3 : z ≠ 186) (h4 : z ≠ 187) (h5 : z ≠ 192) (h6 : z ≠ 193) :
      rd w.M z = rd s.M z := (hfw z h1).trans (hobs_f z h2 h3 h4 h5 h6)
  have hx_w : rdK w.M 186 = rdK s.M (Rows.coords + j) := by
    have h186 : rd v.M 186 = rd u.M 186 :=
      frame I (discrepancies2L l) u (discrepancies2L_static l).1 hu 186 (by decide)
        ((discrepancies2L_static l).2.2.2.2.2 186 (by decide) (by decide) (by decide))
    exact (congrArg wK ((hfw 186 (by decide)).trans h186)).trans hx
  have hd1_w : rdK w.M 192 = Solver.residual r.1 (rdK s.M (Rows.coords + j)) (sample2L l s.M k j) := by
    have := (congrArg wK (hfw 192 (by decide))).trans hd1
    rw [hx, hy] at this; exact this
  have hd2_w : rdK w.M 193 = Solver.residual r.2 (rdK s.M (Rows.coords + j)) (sample2L l s.M k j) := by
    have := (congrArg wK (hfw 193 (by decide))).trans hd2
    rw [hx, hy] at this; exact this
  let i := Decoder.choose (rdK v.M 192) (rdK v.M 193) r.1.w r.2.w
  have hi_eq : next r.1 r.2 (rdK w.M 186) (rdK w.M 192) (rdK w.M 193) i =
      Solver.step r.1 r.2 (rdK s.M (Rows.coords + j)) (sample2L l s.M k j) := by
    have h1 : rdK v.M 192 = rdK w.M 192 := (congrArg wK (hfw 192 (by decide))).symm
    have h2 : rdK v.M 193 = rdK w.M 193 := (congrArg wK (hfw 193 (by decide))).symm
    rw [show i = Decoder.choose (rdK w.M 192) (rdK w.M 193) r.1.w r.2.w by simp [i, h1, h2],
      hx_w, hd1_w, hd2_w]
    dsimp only [next, Decoder.choose, Solver.step]
    split_ifs <;> simp_all
  have hbanks_w : Banks2L l w.M r := hr.frame (fun z hz' => hkeep_w z (by unfold regs at hz'; omega))
  have hsz_w : XB.mem6B ≤ w.M.size := by unfold w v u; rw [size_sem, size_sem, size_sem]; exact hz
  let b_st := semXIR I (walk2L l i) w
  obtain ⟨hb_inv, hb_banks, hfb⟩ := walk2L_sem l I w hw_inv hsz_w r.1 r.2 hbanks_w.1 hbanks_w.2 i (by rw [hi_eq]; exact fits)
  have hwt_b : Weights b_st.M r :=
    ⟨(hfb 188 ⟨by decide, .inl (by decide), .inl (by decide)⟩).trans ((hkeep_reg 188 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.1),
     (hfb 189 ⟨by decide, .inl (by decide), .inl (by decide)⟩).trans ((hkeep_reg 189 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw.2)⟩
  have hcur_b : Cursors2L l b_st.M j k :=
    ⟨(hfb 190 ⟨by decide, .inl (by decide), .inl (by decide)⟩).trans ((hkeep_reg 190 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.1),
     (hfb 191 ⟨by decide, .inl (by decide), .inl (by decide)⟩).trans ((hkeep_reg 191 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.2)⟩
  obtain ⟨ha_inv, ha_wt, ha_cur, hfa⟩ := advance2L_sem l i I b_st hb_inv r.1 r.2 (rdK w.M 186) (rdK w.M 192) (rdK w.M 193) hwt_b hcur_b
  have heq_tr : semXIR I (transition2L l) s = semXIR I (advance2L l i) b_st := by
    rw [transition2L, iteration2L, semXIR_seq,
      show semXIR I (observe2L l) s = v from by rw [observe2L, semXIR_seq],
      hdisp, branch2L, semXIR_seq]
  rw [heq_tr, ← hi_eq]
  refine ⟨ha_inv, hb_banks.frame (fun z hz' => hfa z (by unfold regs at hz'; omega)), ha_wt, ha_cur, ?_⟩
  intro z hz' ho
  exact (hfa z (by omega)).trans ((hfb z ho).trans (hkeep_w z hz'))

private def beginSamples2L (l : Fin 2) (k : Nat) : XIR := .blk [
  .const 190 (toWord Rows.coords), .const 191 (toWord (sampleBase2L + k)),
  .const 195 (toWord (quota2L l))]

private def interpolate2L (l : Fin 2) (k : Nat) : XIR :=
  .seq (beginSamples2L l k) (.loopK 196 195 (toWord (quota2L l)) (transition2L l))

private def solveRows2L (l : Fin 2) (k : Nat) : XIR :=
  .seq (seedBanks2L l) (interpolate2L l k)

private theorem beginDynamic2L_eq (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    {k : Nat} (hk : rd s.M 197 = toWord k) :
    semXIR I (beginDynamic2L l) s = semXIR I (beginSamples2L l k) s := by
  have he : ∀ j, rd (semXIR I (beginDynamic2L l) s).M j = rd (semXIR I (beginSamples2L l k) s).M j := by
    intro j
    rw [beginDynamic2L, beginSamples2L, kc_blk_rd (by simp [Prim.dst]) I s hs.1,
      kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    by_cases h195 : j = 195
    · subst j; simp [kcEval, kcStep, upd]
    · by_cases h191 : j = 191
      · subst j; simp [kcEval, kcStep, upd, hk, add_toWord]
      · by_cases h190 : j = 190
        · subst j; simp [kcEval, kcStep, upd]
        · simp [kcEval, kcStep, upd, h195, h191, h190]
  have hm : (semXIR I (beginDynamic2L l) s).M = (semXIR I (beginSamples2L l k) s).M := by
    apply Array.ext (by rw [size_sem, size_sem])
    intro j ha hb
    simpa only [Lvm.X.rd, Array.getD_eq_getD_getElem?, getElem?_pos, ha, hb, Option.getD_some] using he j
  have ho : (semXIR I (beginDynamic2L l) s).o = (semXIR I (beginSamples2L l k) s).o := by
    simp [beginDynamic2L, beginSamples2L, semXIR]
  cases ha : semXIR I (beginDynamic2L l) s
  cases hb : semXIR I (beginSamples2L l k) s
  rw [ha, hb] at hm ho
  dsimp at hm ho; rw [hm, ho]

theorem solveDynamic2L_eq (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    {k : Nat} (hk : rd s.M 197 = toWord k) :
    semXIR I (solveDynamic2L l) s = semXIR I (solveRows2L l k) s := by
  obtain ⟨hw, _, _, _, _, hf⟩ := seed2L_static_full l
  have ht := inv_sem I hw hs
  have he := (frame I _ s hw hs 197 (by decide) (hf 197 (by decide))).trans hk
  simp only [solveDynamic2L, solveRows2L, interpolate2L, semXIR_seq, beginDynamic2L_eq l I _ ht he]

private def afterRows2L (l : Fin 2) {m : Nat} (dom : Fin m ↪ K) (q : Fin m → K) (j : Nat) : Solver.Pair K :=
  Solver.run dom q (degree2L l) ((List.finRange m).take j)

private theorem after2L_bounds (l : Fin 2) {m : Nat} (dom : Fin m ↪ K) (q : Fin m → K)
    (j : Nat) (hj : j ≤ quota2L l) :
    let r := afterRows2L l dom q j
    r.1.w < 2^64 ∧ r.2.w < 2^64 ∧ Fits (capacity2L l) r.1 ∧ Fits (capacity2L l) r.2 := by
  let xs := (List.finRange m).take j
  have hw := (Solver.run_spec dom q (degree2L l) xs).1.weight
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := run_fits dom q (degree2L l) xs
  have hb : xs.length ≤ quota2L l := (List.length_take_le _ _).trans hj
  have hd : degree2L l ≤ 65541 := by fin_cases l <;> decide
  have := (quota2L_bound l).1
  dsimp only [afterRows2L, Fits, capacity2L]
  unfold xs at *
  exact ⟨by omega, by omega, ⟨by omega, by omega⟩, by omega, by omega⟩

private structure Running2L (l : Fin 2) (M : Mem) (k : Nat) {m : Nat} (dom : Fin m ↪ K) (q : Fin m → K)
    (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  banks : Banks2L l s.M (afterRows2L l dom q j)
  weights : Weights s.M (afterRows2L l dom q j)
  cursors : Cursors2L l s.M j k
  keep : ∀ z, 196 < z → Outside (2 * capacity2L l) z → rd s.M z = rd M z

private theorem solve2L_step (l : Fin 2) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    {m : Nat} (dom : Fin m ↪ K) (q : Fin m → K) (hm : m = quota2L l)
    (k : Nat) (hk : k < width2L l)
    (hx : ∀ i : Fin m, dom i = rdK M (Rows.coords + i.val))
    (hy : ∀ i : Fin m, q i = sample2L l M k i.val)
    (j : Nat) (st : St) (hj : j < quota2L l) (h : Running2L l M k dom q j st) :
    Running2L l M k dom q (j + 1) (decS 196 (semXIR I (transition2L l) st)) := by
  have hlim := limits2L l
  have hcoord_lt : Rows.coords + 65554 < bank false := by decide
  have hcoord_reg : regs ≤ Rows.coords := by decide
  have hjm : j < m := by omega
  have htake : (List.finRange m).take (j + 1) = (List.finRange m).take j ++ [⟨j, hjm⟩] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hjm)]; simp [List.getElem_finRange]
  have hstep_eq : afterRows2L l dom q (j + 1) =
      Solver.step (afterRows2L l dom q j).1 (afterRows2L l dom q j).2 (dom ⟨j, hjm⟩) (q ⟨j, hjm⟩) := by
    unfold afterRows2L Solver.run; rw [htake, List.foldl_append]; rfl
  have hbd := after2L_bounds l dom q j (by omega)
  have hbd1 := after2L_bounds l dom q (j + 1) (by omega)
  have hxj : rdK st.M (Rows.coords + j) = dom ⟨j, hjm⟩ := by
    have hqt := (quota2L_bound l).1
    have hk1 : rd st.M (Rows.coords + j) = rd M (Rows.coords + j) :=
      h.keep _ (by unfold regs at hcoord_reg; omega) (by unfold regs at hcoord_reg; unfold Outside; omega)
    rw [rdK, hk1, ← rdK, hx ⟨j, hjm⟩]
  have hyj : sample2L l st.M k j = q ⟨j, hjm⟩ := by
    have h1 := start2L_mono l (Nat.succ_le_of_lt hj); rw [start2L_step] at h1
    have hstop : sampleStop2L l ≤ bank false := hlim.2.2.2.2.1
    unfold sampleStop2L at hstop
    have hreg_s : regs ≤ sampleStart2L l j + k := by have := hlim.1; unfold sampleStart2L; omega
    have hk1 : rd st.M (sampleStart2L l j + k) = rd M (sampleStart2L l j + k) :=
      h.keep _ (by unfold regs at hreg_s; omega) (by unfold regs at hreg_s; unfold Outside; omega)
    rw [hy ⟨j, hjm⟩]; unfold sample2L; rw [rdK, hk1, ← rdK]
  have hfits :
      let nr := Solver.step (afterRows2L l dom q j).1 (afterRows2L l dom q j).2 (rdK st.M (Rows.coords + j)) (sample2L l st.M k j)
      Fits (capacity2L l) nr.1 ∧ Fits (capacity2L l) nr.2 := by
    dsimp only; rw [hxj, hyj, ← hstep_eq]; exact ⟨hbd1.2.2.1, hbd1.2.2.2⟩
  obtain ⟨hi, hbk, hwt, hcu, hfr⟩ := transition2L_sem l I st h.inv (h.size.symm ▸ hz)
    (afterRows2L l dom q j) h.banks h.weights hbd.1 hbd.2.1 hj hk h.cursors hfits
  rw [hxj, hyj, ← hstep_eq] at hbk hwt
  refine ⟨inv_decS hi (by decide), by simp only [size_decS, size_sem, h.size],
    hbk.frame (fun z hz' => rd_decS (by unfold regs at hz'; omega) _),
    ⟨(rd_decS (by decide) _).trans hwt.1, (rd_decS (by decide) _).trans hwt.2⟩,
    ⟨(rd_decS (by decide) _).trans hcu.1, (rd_decS (by decide) _).trans hcu.2⟩,
    fun z hz' ho => (rd_decS (by omega) _).trans ((hfr z (by omega) ho).trans (h.keep z hz' ho))⟩

private theorem solve2L_entry (l : Fin 2) (M : Mem) (k : Nat) {m : Nat} (dom : Fin m ↪ K) (q : Fin m → K)
    (v : St) (hv : Inv v.M) (hsz : v.M.size = M.size)
    (ha : Banks2L l M (Solver.initialPair (degree2L l))) (hw : Weights M (Solver.initialPair (degree2L l)))
    (hc : Cursors2L l v.M 0 k) (hf : ∀ z, z ≠ 190 → z ≠ 191 → z ≠ 195 → rd v.M z = rd M z) :
    Running2L l M k dom q 0 ⟨entryK 196 195 (toWord (quota2L l)) v.M, v.o⟩ := by
  refine ⟨inv_entryK hv (by decide), by simp only [size_entryK, hsz], ?_, ?_, ?_, ?_⟩
  · refine ha.frame fun z hz' => ?_
    rw [entryK_frame _ (by unfold regs at hz'; omega) (by unfold regs at hz'; unfold cTmp; omega)]
    exact hf z (by unfold regs at hz'; omega) (by unfold regs at hz'; omega) (by unfold regs at hz'; omega)
  · dsimp only [Weights]
    rw [entryK_frame _ (by decide) (by decide), entryK_frame _ (by decide) (by decide)]
    exact ⟨(hf 188 (by decide) (by decide) (by decide)).trans hw.1,
      (hf 189 (by decide) (by decide) (by decide)).trans hw.2⟩
  · dsimp only [Cursors2L]
    rw [entryK_frame _ (by decide) (by decide), entryK_frame _ (by decide) (by decide)]
    exact hc
  · intro z hz' _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hf z (by omega) (by omega) (by omega)

private theorem solve2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {m : Nat} (dom : Fin m ↪ K) (hm : m = quota2L l)
    (hx : ∀ i : Fin m, dom i = rdK s.M (Rows.coords + i.val))
    (k : Nat) (hk : k < width2L l) :
    let t := semXIR I (solveRows2L l k) s
    let r := Solver.run dom (fun i => sample2L l s.M k i.val) (degree2L l) (List.finRange m)
    Inv t.M ∧ Banks2L l t.M r ∧ Weights t.M r ∧
    ∀ z, 196 < z → Outside (span2L l) z → rd t.M z = rd s.M z := by
  let q := fun i : Fin m => sample2L l s.M k i.val
  let u := semXIR I (seedBanks2L l) s
  obtain ⟨hu, ha, hw, hf⟩ := seed2L_sem l I s hs hz
  have size_u : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have hlim := limits2L l
  have hcoord_lt : Rows.coords + 65554 < bank false := by decide
  have hcoord_reg : regs ≤ Rows.coords := by decide
  have heq_u (z : Nat) (hl : 196 < z) (ho : z < bank false) : rdK u.M z = rdK s.M z :=
    congrArg wK (hf z (by omega) (by unfold Outside; omega))
  have hx_u (i : Fin m) : dom i = rdK u.M (Rows.coords + i.val) := by
    have hqt := (quota2L_bound l).1
    rw [heq_u _ (by unfold regs at hcoord_reg; omega) (by omega), hx i]
  have hy_u (i : Fin m) : q i = sample2L l u.M k i.val := by
    have h1 := start2L_mono l (Nat.succ_le_of_lt (i.isLt.trans_eq hm)); rw [start2L_step] at h1
    have hstop : sampleStop2L l ≤ bank false := hlim.2.2.2.2.1
    unfold sampleStop2L at hstop
    have hreg_s : regs ≤ sampleStart2L l i.val + k := by have := hlim.1; unfold sampleStart2L; omega
    unfold q sample2L; exact (heq_u _ (by unfold regs at hreg_s; omega) (by omega)).symm
  let v := semXIR I (beginSamples2L l k) u
  have hv : Inv v.M := inv_sem I (by simp [beginSamples2L, WF, Prim.dst]) hu
  have hbv : Cursors2L l v.M 0 k ∧ rd v.M 195 = toWord (quota2L l) ∧
      ∀ z, z ≠ 190 → z ≠ 191 → z ≠ 195 → rd v.M z = rd u.M z := by
    unfold v beginSamples2L Cursors2L sampleStart2L
    rw [kc_blk_rd (by simp [Prim.dst]) I u hu.1]
    simp [kcEval, kcStep, upd]
    intro z h1 h2 h3; simp [h1, h2, h3]
  have h0 := solve2L_entry l u.M k dom q v hv (size_sem ..) ha hw hbv.1 hbv.2.2
  have hqb : quota2L l < 2^64 := by fin_cases l <;> decide
  have he_run := loopK_run I (c := 196) (n := 195) (transition2L l) (Running2L l u.M k dom q)
    v hv (by decide) (by decide) (by decide) hbv.2.1 hqb h0
    (solve2L_step l I u.M size_u dom q hm k hk hx_u hy_u)
  have hfull : afterRows2L l dom q (quota2L l) = Solver.run dom q (degree2L l) (List.finRange m) := by
    unfold afterRows2L; rw [List.take_of_length_le (by simp [hm])]
  dsimp only; rw [solveRows2L, interpolate2L, semXIR_seq, semXIR_seq]
  refine ⟨he_run.inv, ?_, ?_, fun z hl ho => ?_⟩
  · rw [← hfull]; exact he_run.banks
  · rw [← hfull]; exact he_run.weights
  · have ho' : Outside (2 * capacity2L l) z := by unfold Outside span2L at ho; unfold Outside; omega
    exact (he_run.keep z hl ho').trans (hf z (by omega) ho)

def Result2L (l : Fin 2) (M : Mem) (Q : K[X]) : Prop :=
  ∃ base : Nat, regs ≤ base ∧ base + 2 * (degree2L l + 1) < outputBase ∧
    rd M 62 = toWord (base + 2 * (degree2L l + 1)) ∧
    ∀ j ≤ degree2L l, rdK M (base + 2 * (degree2L l - j)) = Q.coeff j

private theorem chooseDen2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    (r : Solver.Pair K) (h : Banks2L l s.M r) (hw : Weights s.M r)
    (bm : r.1.w < 2^64) (bn : r.2.w < 2^64) (hd : (Solver.pick r).den.natDegree ≤ rounds2L l)
    (hn : (Solver.pick r).den ≠ 0) (f : Bool → Nat → XIR) :
    let a := Solver.pick r
    ∃ side t, Inv t.M ∧ rdK t.M 60 = a.den.leadingCoeff ∧
      Stored t.M (bank side) (capacity2L l) a ∧
      (∀ z, 194 < z → rd t.M z = rd s.M z) ∧
      semXIR I (chooseDen2L l f) s = semXIR I (f side a.den.natDegree) t := by
  let v := semXIR I compareWeights s
  obtain ⟨hi, he, hf⟩ := compare_sem I s hs hw.1 hw.2 bm bn
  have ha : Banks2L l v.M r := h.frame (fun z hz => hf z (by unfold regs at hz; omega))
  have hb : rounds2L l < capacity2L l := by fin_cases l <;> decide
  have hlim := limits2L l
  let side := decide (r.2.w < r.1.w)
  have st : Stored v.M (bank side) (capacity2L l) (Solver.pick r) := by
    unfold Solver.pick side
    by_cases hle : r.1.w ≤ r.2.w
    · simp [hle, not_lt.mpr hle]; exact ha.1.1
    · simp [hle, lt_of_not_ge hle]; exact ha.2.1
  have bounds : regs ≤ bank side ∧ bank side + 2 * capacity2L l < 2^64 := by
    cases side <;> refine ⟨by omega, by omega⟩
  obtain ⟨t, ht, eq, hg, run⟩ := scan_sem I v hi st bounds.2 bounds.1 (f side) _ hb hd hn
  refine ⟨side, t, ht, eq, st.frame bounds.1 (fun z hz => hg z (by unfold regs at hz; omega)),
    fun z hz => (hg z (by omega)).trans (hf z (by omega)), ?_⟩
  rw [chooseDen2L, semXIR_seq, semXIR_ite]; simp only [he]
  by_cases hle : r.1.w ≤ r.2.w
  · have hs_eq : side = false := by simp [side, not_lt.mpr hle]
    simp only [hle, ite_true]
    rw [hs_eq] at run ⊢; exact run
  · have hs_eq : side = true := by simp [side, lt_of_not_ge hle]
    simp only [hle, ite_false]
    rw [hs_eq] at run ⊢; exact run

theorem quotient2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (r : Solver.Pair K) (h : Banks2L l s.M r) (hw : Weights s.M r)
    (bm : r.1.w < 2^64) (bn : r.2.w < 2^64) (Q : K[X])
    (hn : (Solver.pick r).den ≠ 0) (hd : (Solver.pick r).den.natDegree ≤ rounds2L l)
    (hq : Q.natDegree ≤ degree2L l) (prod : (Solver.pick r).num = (Solver.pick r).den * Q) :
    let t := semXIR I (quotient2L l) s
    Inv t.M ∧ Result2L l t.M Q ∧
    ∀ z, 194 < z → Outside (span2L l) z → rd t.M z = rd s.M z := by
  let u := Solver.pick r
  let e := u.den.natDegree
  obtain ⟨side, v, hi, lead, st, hf, eq⟩ := chooseDen2L_sem l I s hs r h hw bm bn hd hn (divisionBranch2L l)
  have size : v.M.size = s.M.size := by
    have := congrArg (fun t : St => t.M.size) eq; simpa only [size_sem] using this.symm
  have bound : regs ≤ bank side ∧ bank side + 2 * capacity2L l < outputBase ∧ bank side + 2 * capacity2L l < XB.mem6B := by
    fin_cases l <;> cases side <;> decide
  have hi64 : XB.mem6B < 2^64 := by decide
  have small : degree2L l + 2 * e < capacity2L l := by
    change e ≤ rounds2L l at hd
    unfold capacity2L quota2L; omega
  let p := bank side; let n := capacity2L l; let d := degree2L l
  obtain ⟨ht, pref, frame', keep, ptr⟩ := divideLoop_sem p n d e (quotientBody p n e) I v hi
    bound.1 (by omega) (by omega) small st prod hn rfl hq lead
    (quotient_step I bound.1 (by omega) (by omega) small st prod hn rfl hq)
  dsimp only; rw [quotient2L, eq]
  refine ⟨ht, ⟨quotientAddr p n e d, by unfold quotientAddr p; omega, by unfold quotientAddr p n d; omega, ptr, ?_⟩, ?_⟩
  · intro j hj
    have addr : quotientAddr p n e d + 2 * (degree2L l - j) = p + 2 * (n - 1 - (j + e)) := by
      unfold quotientAddr p n d; omega
    rw [addr]; exact pref.read j hj
  · intro z hz'' ho
    refine Eq.trans ?_ (hf z hz'')
    by_cases hr : z < regs
    · exact keep z (by omega) hr
    · apply frame' z (by omega)
      intro j hj _
      unfold quotientAddr p n; unfold Outside span2L at ho
      cases side <;> omega

private structure Copying2L (l : Fin 2) (M : Mem) (base q : Nat) (Q : K[X]) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  src : rd s.M 62 = toWord (base + 2 * (degree2L l + 1 - j))
  dst : rd s.M 198 = toWord (q + j)
  out : ∀ i < j, rdK s.M (q + i) = Q.coeff i
  keep : ∀ z, 65 < z → z ≠ 198 → z ≠ 199 → z ≠ 200 → (z < q ∨ q + j ≤ z) → rd s.M z = rd M z

private theorem copy2L_step (l : Fin 2) (I : Array Word) (M : Mem) {base q : Nat} {Q : K[X]}
    (ha : regs ≤ base) (ha' : base + 2 * (degree2L l + 1) < outputBase)
    (read : ∀ j ≤ degree2L l, rdK M (base + 2 * (degree2L l - j)) = Q.coeff j)
    (hl : outputBase ≤ q) (hb : q + degree2L l + 1 < 2^64) (hz : q + degree2L l + 1 ≤ M.size)
    (j : Nat) (st : St) (hj : j < degree2L l + 1) (h : Copying2L l M base q Q j st) :
    Copying2L l M base q Q (j + 1) (decS 200 (semXIR I copyCell st)) := by
  let p := base + 2 * (degree2L l - j)
  have h62 : rd st.M 62 = toWord (p + 2) := by rw [h.src, show base + 2 * (degree2L l + 1 - j) = p + 2 by unfold p; omega]
  have hp_reg : regs ≤ p := by unfold p; omega
  have hpm : p + 2 < q + j := by unfold p; omega
  have hsz := h.size
  obtain ⟨hi', hs', hd', hq', hf'⟩ := copyCell_sem I st h.inv h62 h.dst hp_reg hpm (by omega) (by omega)
  unfold regs at hp_reg
  have old : rdK st.M p = Q.coeff j :=
    (congrArg wK (h.keep p (by omega) (by omega) (by omega) (by omega) (.inl (by unfold p; omega)))).trans (read j (by omega))
  refine ⟨inv_decS hi' (by decide), by simp only [size_decS, size_sem, hsz],
    (rd_decS (by decide) _).trans (hs'.trans (by rw [show degree2L l + 1 - (j + 1) = degree2L l - j by omega])),
    (rd_decS (by decide) _).trans (hd'.trans (by rw [Nat.add_assoc])), ?_, ?_⟩
  · intro i hi_lt
    have hdec : rdK (decS 200 (semXIR I copyCell st)).M (q + i) = rdK (semXIR I copyCell st).M (q + i) :=
      congrArg wK (rd_decS (by omega) _)
    rw [hdec]
    by_cases e : i = j
    · subst i; exact hq'.trans old
    · exact (congrArg wK (hf' _ (by omega) (by omega) (by omega))).trans (h.out i (by omega))
  · intro z hz' h1 h2 h3 ho
    exact (rd_decS h3.symm _).trans ((hf' z hz' h1 (by omega)).trans (h.keep z hz' h1 h2 h3 (by omega)))

private theorem copy2L_entry (l : Fin 2) (M : Mem) (base q : Nat) (Q : K[X]) (u : St)
    (hu : Inv u.M) (hsz : u.M.size = M.size) (hp : rd u.M 62 = toWord (base + 2 * (degree2L l + 1)))
    (hq : rd u.M 198 = toWord q) (hf : ∀ z, z ≠ 199 → rd u.M z = rd M z) :
    Copying2L l M base q Q 0 ⟨entryK 200 199 (toWord (degree2L l + 1)) u.M, u.o⟩ := by
  refine ⟨inv_entryK hu (by decide), by simp only [size_entryK, hsz], ?_, ?_,
    fun _ hi => False.elim (by omega), ?_⟩
  · rw [entryK_frame _ (by decide) (by decide)]; exact hp
  · rw [entryK_frame _ (by decide) (by decide)]; exact hq
  · intro z hz' _ h1 h2 _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]; exact hf z h1

private theorem copyResult2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    {Q : K[X]} (h : Result2L l s.M Q) {q : Nat} (hq : rd s.M 198 = toWord q)
    (hl : outputBase ≤ q) (hb : q + degree2L l + 1 < 2^64) (hz : q + degree2L l + 1 ≤ s.M.size) :
    let t := semXIR I (copyResult2L l) s
    Inv t.M ∧ rd t.M 198 = toWord (q + (degree2L l + 1)) ∧
    (∀ j ≤ degree2L l, rdK t.M (q + j) = Q.coeff j) ∧
    ∀ z, 65 < z → z ≠ 198 → z ≠ 199 → z ≠ 200 →
      (z < q ∨ q + (degree2L l + 1) ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨base, ha, ha', hp, read⟩ := h
  let u := semXIR I (startCopy2L l) s
  have hu : Inv u.M := inv_sem I (by simp [startCopy2L, WF, Prim.dst]) hs
  have heu : rd u.M 199 = toWord (degree2L l + 1) ∧ ∀ z, z ≠ 199 → rd u.M z = rd s.M z := by
    unfold u startCopy2L
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval, kcStep, upd]; intro z hz'; simp [hz']
  have h0 := copy2L_entry l s.M base q Q u hu (size_sem ..) ((heu.2 62 (by decide)).trans hp) ((heu.2 198 (by decide)).trans hq) heu.2
  have he := loopK_run I (c := 200) (n := 199) copyCell (Copying2L l s.M base q Q)
    u hu (by decide) (by decide) (by decide) heu.1 (by omega) h0
    (copy2L_step l I s.M ha ha' read hl hb hz)
  dsimp only; rw [copyResult2L, semXIR_seq]
  exact ⟨he.inv, he.dst, fun j hj => he.out j (by omega), he.keep⟩

structure Inputs2L (l : Fin 2) (M : Mem) (P : Nat → K[X]) : Prop where
  data : ∃ dom : Fin (quota2L l) ↪ K,
    (∀ i, dom i = rdK M (Rows.coords + i.val)) ∧
    ∀ k < width2L l, (P k).natDegree ≤ degree2L l ∧
      (univ.filter fun i => (P k).eval (dom i) ≠ sample2L l M k i.val).card ≤ rounds2L l

def Recovered2L (l : Fin 2) (P : Nat → K[X]) (M : Mem) (k : Nat) : Prop :=
  ∀ i, i < k → ∀ _hi : i < width2L l, ∀ j ≤ degree2L l,
    rdK M (destination2L l i + j) = (P i).coeff j

def Preserved2L (l : Fin 2) (k z : Nat) : Prop :=
  202 < z ∧ (z < bank false ∨ (bank false + span2L l ≤ z ∧ z < bank true) ∨
    (bank true + span2L l ≤ z ∧ z < outputBase) ∨ destination2L l k ≤ z)

private structure Collecting2L (l : Fin 2) (P : Nat → K[X]) (M : Mem) (k : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  index : rd s.M 197 = toWord k
  dest : rd s.M 198 = toWord (destination2L l k)
  output : Recovered2L l P s.M k
  keep : ∀ z, Preserved2L l k z → rd s.M z = rd M z

private theorem oneColumn2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (P : Nat → K[X]) (h : Inputs2L l s.M P)
    (k : Nat) (hk : k < width2L l) (hc : rd s.M 197 = toWord k)
    (hp : rd s.M 198 = toWord (destination2L l k)) :
    let t := semXIR I (oneColumn2L l) s
    Inv t.M ∧ rd t.M 197 = toWord (k + 1) ∧ rd t.M 198 = toWord (destination2L l (k + 1)) ∧
    (∀ j ≤ degree2L l, rdK t.M (destination2L l k + j) = (P k).coeff j) ∧
    ∀ z, 202 < z → Outside (span2L l) z → (z < destination2L l k ∨ destination2L l (k + 1) ≤ z) →
      rd t.M z = rd s.M z := by
  have hdest_lim : regs ≤ bank false ∧ bank false + span2L l ≤ bank true ∧
      bank true + span2L l ≤ outputBase ∧ destination2L l (width2L l) < XB.mem6B := by
    fin_cases l <;> decide
  have hlim64 : XB.mem6B < 2^64 := by decide
  obtain ⟨dom, hx, hP⟩ := h.data
  let q := fun i : Fin (quota2L l) => sample2L l s.M k i.val
  let xs := List.finRange (quota2L l)
  let r := Solver.run dom q (degree2L l) xs
  let a := semXIR I (solveRows2L l k) s
  obtain ⟨ha_inv, ha_bk, ha_wt, hfa⟩ := solve2L_sem l I s hs hz dom rfl hx k hk
  have hlen : xs.length = degree2L l + 2 * rounds2L l + 1 := by
    rw [show xs = List.finRange (quota2L l) from rfl, List.length_finRange]; rfl
  have hfit := Solver.solves dom q xs (List.nodup_finRange _) hlen
  have hmany : degree2L l + 2 * rounds2L l < xs.toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_finRange _), hlen]; omega
  have hprod := exact_product hfit (hP k hk).1 hmany
    (le_trans (card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) (hP k hk).2)
  have hbd := after2L_bounds l dom q (quota2L l) le_rfl
  have hfull : afterRows2L l dom q (quota2L l) = r := by
    unfold afterRows2L; rw [List.take_of_length_le (by simp)]
  rw [hfull] at hbd
  let b := semXIR I (quotient2L l) a
  obtain ⟨hb_inv, hb_res, hfb⟩ := quotient2L_sem l I a ha_inv (by unfold a; rw [size_sem]; exact hz)
    r ha_bk ha_wt hbd.1 hbd.2.1 (P k) hfit.nz hfit.deg (hP k hk).1 hprod
  have hkeep_b (z : Nat) (hl : 196 < z) (ho : Outside (span2L l) z) : rd b.M z = rd s.M z :=
    (hfb z (by omega) ho).trans (hfa z hl ho)
  have hlow : outputBase ≤ destination2L l k := Nat.le_add_right _ _
  have hsmall : 198 < bank false ∧ 198 < bank true ∧ 198 < outputBase := by decide
  have hbound := (dest2L_mono l (Nat.succ_le_of_lt hk)).trans_lt hdest_lim.2.2.2
  rw [dest2L_step] at hbound
  have hsz_b : destination2L l k + degree2L l + 1 ≤ b.M.size := by
    unfold b a; rw [size_sem, size_sem]; omega
  let c := semXIR I (copyResult2L l) b
  obtain ⟨hc_inv, hc_198, hc_out, hfc⟩ := copyResult2L_sem l I b hb_inv hb_res
    ((hkeep_b 198 (by decide) ⟨by decide, .inl (by omega), .inl (by omega)⟩).trans hp)
    hlow (by omega) hsz_b
  have h197_c : rd c.M 197 = toWord k :=
    (hfc 197 (by decide) (by decide) (by decide) (by decide) (.inl (by omega))).trans
      ((hkeep_b 197 (by decide) ⟨by decide, .inl (by omega), .inl (by omega)⟩).trans hc)
  obtain ⟨hd_inv, hd_197, hfd⟩ := Samples.inc_sem I c hc_inv (by decide) (by decide) h197_c
  dsimp only [oneColumn2L, semXIR_seq]
  rw [solveDynamic2L_eq l I s hs hc, dest2L_step]
  refine ⟨hd_inv, hd_197, (hfd 198 (by decide)).trans hc_198, ?_, ?_⟩
  · intro j hj; exact (congrArg wK (hfd (destination2L l k + j) (by omega))).trans (hc_out j hj)
  · intro z hz' ho hu
    exact (hfd z (by omega)).trans ((hfc z (by omega) (by omega) (by omega) (by omega) hu).trans
      (hkeep_b z (by omega) ho))

private theorem columns2L_step (l : Fin 2) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (P : Nat → K[X]) (h : Inputs2L l M P)
    (k : Nat) (st : St) (hk : k < width2L l) (g : Collecting2L l P M k st) :
    Collecting2L l P M (k + 1) (decS 202 (semXIR I (oneColumn2L l) st)) := by
  have hbatch : Inputs2L l st.M P := by
    obtain ⟨dom, hx, hs⟩ := h.data
    have hcoord_lt : Rows.coords + 65554 < bank false := by decide
    have hcoord_reg : 202 < Rows.coords := by decide
    have hqt := (quota2L_bound l).1
    refine ⟨dom, fun i => ?_, fun k' hk' => ?_⟩
    · rw [hx i, rdK, rdK, g.keep _ ⟨by omega, .inl (by omega)⟩]
    · have heq (i : Fin (quota2L l)) : sample2L l st.M k' i.val = sample2L l M k' i.val := by
        have h1 := start2L_mono l (Nat.succ_le_of_lt i.isLt); rw [start2L_step] at h1
        have hreg_s : 202 < sampleStart2L l i.val + k' := by
          have := (limits2L l).1; unfold sampleStart2L regs at *; omega
        have hlt_b : sampleStart2L l i.val + k' < bank false := by
          have := (limits2L l).2.2.2.2.1; unfold sampleStop2L at this; omega
        unfold sample2L rdK; rw [g.keep _ ⟨hreg_s, .inl hlt_b⟩]
      simp_rw [heq]; exact hs k' hk'
  obtain ⟨hi, hc, hp, he, hf⟩ := oneColumn2L_sem l I st g.inv (g.size.symm ▸ hz) P hbatch k hk g.index g.dest
  have hdest_lim : regs ≤ bank false ∧ bank false + span2L l ≤ bank true ∧
      bank true + span2L l ≤ outputBase ∧ destination2L l (width2L l) < XB.mem6B := by
    fin_cases l <;> decide
  have hbase : 202 < outputBase := by decide
  have hlow (i : Nat) : outputBase ≤ destination2L l i := Nat.le_add_right _ _
  refine ⟨inv_decS hi (by decide), by simp only [size_decS, size_sem, g.size],
    (rd_decS (by decide) _).trans hc, (rd_decS (by decide) _).trans hp, ?_, ?_⟩
  · intro i hi' hik j hj
    have hn := hlow i
    unfold Lvm.X.rdK; rw [rd_decS (by omega)]
    by_cases eq : i = k
    · subst i; exact he j hj
    · have hprior := dest2L_mono l (show i + 1 ≤ k by omega); rw [dest2L_step] at hprior
      rw [hf (destination2L l i + j) (by omega) (by unfold Outside; omega) (.inl (by omega))]
      exact g.output i (by omega) hik j hj
  · intro z hz'
    have hstep : destination2L l k ≤ destination2L l (k + 1) := dest2L_mono l (Nat.le_succ k)
    have ha := hlow k
    unfold Preserved2L at hz'
    rw [rd_decS (by omega)]
    exact (hf z hz'.1 (by unfold Outside; omega) (by omega)).trans
      (g.keep z (by unfold Preserved2L; omega))

private theorem columns2L_entry (l : Fin 2) (P : Nat → K[X]) (M : Mem) (u : St)
    (hu : Inv u.M) (hsz : u.M.size = M.size) (h1 : rd u.M 197 = toWord 0)
    (h2 : rd u.M 198 = toWord (destination2L l 0)) (hf : ∀ z, 202 < z → rd u.M z = rd M z) :
    Collecting2L l P M 0 ⟨entryK 202 201 (toWord (width2L l)) u.M, u.o⟩ := by
  refine ⟨inv_entryK hu (by decide), by simp only [size_entryK, hsz], ?_, ?_,
    fun _ hi => False.elim (by omega), ?_⟩
  · rw [entryK_frame _ (by decide) (by decide)]; exact h1
  · rw [entryK_frame _ (by decide) (by decide)]; exact h2
  · intro z hz'
    have := hz'.1
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]; exact hf z this

theorem columns2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (P : Nat → K[X]) (h : Inputs2L l s.M P) :
    let t := semXIR I (columns2L l) s
    Inv t.M ∧ Recovered2L l P t.M (width2L l) ∧
    ∀ z, Preserved2L l (width2L l) z → rd t.M z = rd s.M z := by
  let u := semXIR I (openColumns2L l) s
  have hu : Inv u.M := inv_sem I (by simp [openColumns2L, WF, Prim.dst]) hs
  have heu : rd u.M 197 = toWord 0 ∧ rd u.M 198 = toWord (destination2L l 0) ∧
      rd u.M 201 = toWord (width2L l) ∧ ∀ z, 202 < z → rd u.M z = rd s.M z := by
    unfold u openColumns2L destination2L
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval, kcStep, upd]
    intro z hz'; simp [show z ≠ 197 by omega, show z ≠ 198 by omega, show z ≠ 201 by omega]
  have h0 := columns2L_entry l P s.M u hu (size_sem ..) heu.1 heu.2.1 heu.2.2.2
  have hwb : width2L l < 2^64 := by unfold width2L; decide
  have he := loopK_run I (c := 202) (n := 201) (oneColumn2L l) (Collecting2L l P s.M)
    u hu (by decide) (by decide) (by decide) heu.2.2.1 hwb h0 (columns2L_step l I s.M hz P h)
  dsimp only; rw [columns2L, semXIR_seq]
  exact ⟨he.inv, he.output, he.keep⟩

end
end Packed674.S2.Decoder2L
