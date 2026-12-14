-- Shape B (B1, 3-level rate-jump WHIR): the concrete 3-level descent layout inside `mem6B = 30,064,771,072`,
-- groups (`[grpD i 3 16 8, grpD i 2 64 32]` on levels 1–2), `LvD`, part obligations, layout facts,
-- and start representations (`rep_start_1`, `rep_start_2`) against `midB1` and `finB`.
import Lvm6FXBDesc
import Lvm6FXBParts
import Lvm6VBWhirS

/-!
# The 3-level descent layout at Shape B (B1)

* Layout inside `30,064,771,072` (C32: level 0 at height 25): rows `wB6` (`[2^27, 2,483,027,968)`), log index
  `[2,483,027,968, bDep)`, levels 2–1 above `bDep = 2,600,000,000`, level 0's buffers from `1,677,721,600` and
  columns up to `14,055,443,200 ≤ 30,064,771,072`.
* `strD`, `grpD`, `gsD` (2-group split `[3×16, 2×64]` on levels 1–2), `LvD`, `dD_le`, `sbPart`,
  `grpOk`, `groupOk`, `trPart`, `levelOk`, `levelSz`, `lvB`, `nrD`, `cost_descX6`, `layoutD`,
  `glueLay`, `grpsOK`, `rep_start_1`, `rep_start_2`.
-/

set_option autoImplicit false

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm6.X

/-! ## Rows and layout inside `30,064,771,072` -/

/-- Level `i`'s committed rows at B1: `occ6 i · 2^ht6 i` words from `wB6 i`. -/
def wB6 : ℕ → ℕ
  | 0 => 134217728
  | 1 => 3355443200
  | _ => 4429185024

/-- Buffer `k` of level `i` at B1 (`bsz (ht6 i) 0 (rndD i) k` words; levels 1–2 buffer `0` is the rows). -/
def bfD : ℕ → ℕ → ℕ
  | 0, k => [3355443200, 11945377792, 16240345088, 18387828736, 19461570560, 19998441472, 20266876928].getD k 0
  | 1, k => [3355443200, 5800000000, 6336870912, 6605306368, 6739524096].getD k 0
  | _, k => [4429185024, 8000000000, 8536870912, 8805306368, 8939524096, 9006632960].getD k 0

/-- The loaders' table at B1. -/
def tbD : ℕ → ℕ
  | 0 => 20401094656
  | 1 => 6806632960
  | _ => 9040187392

/-- The builder's table at B1. -/
def tSD (i : ℕ) : ℕ := tbD i + 16

/-- The decoder's scratch at B1. -/
def BD : ℕ → ℕ
  | 0 => 20401094736
  | 1 => 6806633040
  | _ => 9040187472

/-- The columns at B1. -/
def colBD : ℕ → ℕ
  | 0 => 21400000000
  | 1 => 7200000000
  | _ => 9400000000

/-- The column stride (`2^ht6 i`). -/
def strD (i : ℕ) : ℕ := 2 ^ ht6 i

/-- A group of level `i`: `nr` rounds of `n` columns, the builder's lane bound `K`. -/
def grpD (i nr n K : ℕ) : GroupX :=
  ⟨sbIR (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K, ldF (tbD i) (BD i) (ht6 i), nr, n,
    dD i + 3⟩

/-- Level `i`'s groups: level 0 has 6 groups (`4..92` = `216` lanes), level 1 has `[2×8, 2×32]` (`80` lanes), level 2 has `[3×16, 2×64]` (`176` lanes). -/
def gsD : ℕ → List GroupX
  | 0 => [grpD 0 1 4 2, grpD 0 1 8 4, grpD 0 1 16 8, grpD 0 1 32 16, grpD 0 1 64 32, grpD 0 1 92 64]
  | 1 => [grpD 1 2 8 4, grpD 1 2 32 16]
  | _ => [grpD 2 3 16 8, grpD 2 2 64 32]

/-- **The levels** (B1): level 1 (fold 4) glues level 2's 64 columns; level 2 (final, residual 8, fold 5) starts from `F.s`. -/
def LvD (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0M (kapD 1) 4 (colBD 1) (strD 1) (F.hi 0) (colBD 0) (strD 0) (ht6 0) (wB6 0) (bfD 0) (F.ch 0)
      (tbD 0) (tSD 0), gsD 0, BD 0, colBD 0, strD 0⟩
  | 1 => ⟨trM (kapD 2) 5 4 (colBD 2) (strD 2) (F.hi 1) (colBD 1) (strD 1) (ht6 1) (bfD 1)
      (F.ch 1) (tbD 1) (tSD 1), gsD 1, BD 1, colBD 1, strD 1⟩
  | _ => ⟨trF (kapD 2) 5 F.s (colBD 2) (strD 2) (ht6 2) (bfD 2) (F.ch 2) (tbD 2) (tSD 2), gsD 2, BD 2,
      colBD 2, strD 2⟩

theorem dD_le {i : ℕ} (hi : i < 3) : dD i + 3 ≤ 2 ^ ht6 i := by
  interval_cases i <;> decide +kernel

theorem sbPart {i : ℕ} (hi : i < 3) (B colB str tS K n : ℕ) (hK : K ≤ sbK i n) (hK64 : K < 2 ^ 64) :
    LoopPart (sbIR (ht6 i + 1) (ht6 i) B colB str (dD i) tS K) (sbCap i (sbK i n)) where
  wf := wf_sbIR ..
  noLoopT := noLoopT_sbIR ..
  outs t := outs_sbIR _ _ _ _ _ _ _ _ t
  cost t := by
    have hd := dD_le hi
    have h24 := ht6_le i
    have hp : 2 ^ ht6 i ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) h24
    rw [cost_sbIR _ _ _ _ _ _ _ _ t (by omega) (lt_of_le_of_lt hp (by norm_num)) (by omega) hK64]
    have h1 := sbCost_le24 (K := K) h24 (by unfold ht6; split <;> omega) (show dD i + 1 ≤ 2 ^ ht6 i by omega)
    have h2 := Nat.mul_le_mul_right (1500 * 2 ^ ht6 i) hK
    simp only [sbCap]
    omega
  low := allBelow_sbIR ..

theorem grpOk {i : ℕ} (hi : i < 3) (nr n K : ℕ) (hK : K ≤ sbK i n) (hK64 : K < 2 ^ 64) (hn : n ≤ lns i) :
    GroupOk i (grpD i nr n K) :=
  ⟨sbPart hi _ _ _ _ K n hK hK64, ⟨ldF_part24 _ _ (ht6_le i), allBelow_ldF ..⟩, dD_le hi, hn⟩

theorem groupOk {i : ℕ} (hi : i < 3) : ∀ g ∈ gsD i, GroupOk i g := by
  intro g hg
  interval_cases i
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact grpOk hi _ _ _ (by decide) (by norm_num) (by simp [lns])
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;>
      exact grpOk hi _ _ _ (by decide) (by norm_num) (by simp [lns])
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;>
      exact grpOk hi _ _ _ (by decide) (by norm_num) (by simp [lns])

/-- At height 23, the five final folds fit the same transition budget as the middle level. -/
theorem trF_part28 (κ ℓ sA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ ≤ 20) (hℓ : ℓ ≤ 6)
    (hc : h + ℓ ≤ 29) : PartOk (trF κ ℓ sA colB str h bf ch tb tS) trCap := by
  have hn : 2 ^ κ ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hg := pairG_part (2 ^ κ + ℓ) sA colB str (by omega)
  have tw := part_tabsIR ℓ 0 tb tS bf 0 ℓ
  refine ⟨⟨hg.wf, wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [trF, startIR, trIR, outs, hg.outs, outs_foldsIR, (part_tabsIR ℓ 0 tb tS bf t ℓ).2.2.1, Nat.add_zero]
  · have c1 := cost_foldsIR_le h t 0 ℓ bf ch (by omega)
    have c2 := (part_tabsIR ℓ 0 tb tS bf t ℓ).2.2.2
    have cg := hg.cost t
    have hp : 2 ^ (h + (0 + ℓ)) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 := Nat.mul_le_mul hℓ (show 43 + 152 * 2 ^ (h + (0 + ℓ)) ≤ 43 + 152 * 2 ^ 29 by omega)
    simp only [trF, startIR, trIR, cost, trCap]
    norm_num at h1 c1 cg hn ⊢
    omega

theorem trPart (F : FrontA) {i : ℕ} (h1 : 1 ≤ i) (hi : i < 3) : PartOk (LvD F i).tr trCap := by
  interval_cases i
  · exact trM_part28 _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num) (by decide)
  · exact trF_part28 _ _ _ _ _ _ _ _ _ _ (by decide) (by norm_num) (by decide)

theorem levelOk (F : FrontA) {i : ℕ} (h1 : 1 ≤ i) (hi : i < 3) : LevelOk i (LvD F i) := by
  refine ⟨trPart F h1 hi, ?_, ?_, ?_, ?_⟩
  · have := groupOk hi
    interval_cases i <;> exact this
  all_goals interval_cases i <;> simp [LvD, gsD, grpD, rds, lns]

theorem levelSz (F : FrontA) {i : ℕ} (hi : i < 3) : LevelSz i (LvD F i) := by
  have hsb : ∀ g ∈ gsD i, sizeIR g.sb ≤ sbSz := by
    intro g hg
    have e1 : sizeIR (wtabNIR (ht6 i + 1) (tbA' (BD i) (ht6 i))) ≤ 8000 := by
      interval_cases i <;> decide +kernel
    have e2 : sizeIR (fwdNIR (ht6 i + 1) (ht6 i) (tbA' (BD i) (ht6 i))) ≤ 7000 := by
      interval_cases i <;> decide +kernel
    have key : ∀ K, sizeIR (sbIR (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K) ≤ sbSz :=
      fun K ↦ by
        have := sizeIR_sbIR_le (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K
        simp only [sbSz]; omega
    interval_cases i
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact key _
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact key _
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact key _
  have hld : ∀ g ∈ gsD i, sizeIR g.ld ≤ ldSz := by
    intro g hg
    have key : sizeIR (ldF (tbD i) (BD i) (ht6 i)) ≤ ldSz := by rw [sizeIR_ldF]; simp only [ldSz]; norm_num
    interval_cases i
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact key
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact key
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact key
  interval_cases i
  · exact ⟨sizeIR_tr0M_le _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num), hsb, hld, by simp [LvD, gsD, gCap]⟩
  · exact ⟨sizeIR_trM_le _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num), hsb, hld, by simp [LvD, gsD, gCap]⟩
  · exact ⟨sizeIR_trF_le _ _ _ _ _ _ _ _ _ _ (by norm_num), hsb, hld, by simp [LvD, gsD, gCap]⟩

theorem levelX_struct' {i : ℕ} {L : LevelX} (htr : PartOk L.tr trCap) (hg : ∀ g ∈ L.gs, GroupOk i g) :
    WF (levelX i L) ∧ NoLoopT (levelX i L) ∧ ∀ t, outs (levelX i L) t = 0 := by
  obtain ⟨a, b, c⟩ := groupsX_struct i L.B L.colB L.str L.gs hg
  exact ⟨⟨htr.wf, by simp +decide [WF], a⟩, ⟨htr.noLoopT, trivial, b⟩,
    fun t ↦ by simp only [levelX, outs, htr.outs, c, Nat.add_zero]⟩

theorem cost_levelX_le' {i : ℕ} {L : LevelX} (htr : PartOk L.tr trCap) (hg : ∀ g ∈ L.gs, GroupOk i g)
    (hnr : ∀ g ∈ L.gs, g.nr ≤ rds i) (t : ℕ) :
    cost (levelX i L) t ≤ trCap + 4 +
      (L.gs.map GroupX.nr).sum * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 32 + 23) +
        (L.gs.map fun g ↦ g.nr * g.n).sum * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 +
          13 * 2 ^ ht6 i) +
        (L.gs.map fun g ↦ g.nr * sbK i g.n).sum * (1500 * 2 ^ ht6 i) + 11 * L.gs.length := by
  have h1 := cost_groupsX_le i L.B L.colB L.str t L.gs fun g hg' ↦ ⟨hg g hg', hnr g hg'⟩
  have h4 := htr.cost t
  have e : cost (.blk [.const rRd 0]) t = 1 := rfl
  simp only [levelX, cost] at e ⊢
  omega

/-- A level's bound at its actual rounds `R`, columns `Ln`, builder lanes `Ks` and groups `G` (`cost_levelX_le'`). -/
def lvB (i R Ln Ks G : ℕ) : ℕ :=
  trCap + 4 + R * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 32 + 23) +
    Ln * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i) +
    Ks * (1500 * 2 ^ ht6 i) + 11 * G

theorem nrD {i : ℕ} (hi : i < 3) : ∀ g ∈ gsD i, g.nr ≤ rds i := by
  intro g hg
  interval_cases i
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [grpD, rds]
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [grpD, rds]
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [grpD, rds]

theorem cost_descX6 (L : ℕ → LevelX) (fin : XIR) (t : ℕ) : cost (descX6 L fin) t =
    cost (levelX 2 (L 2)) t + (cost (levelX 1 (L 1)) t + (cost (levelX 0 (L 0)) t + cost fin t + 1) + 1) + 1 := rfl

/-- **The layout facts** `levelX_cols` and `groupSem_L` need, at every level (inside `30,064,771,072`). -/
theorem layoutD {i : ℕ} (hi : i < 3) :
    ht6 i + 1 ≤ 64 ∧ regs ≤ BD i ∧ fdEnd (BD i) (ht6 i) < 2 ^ 64 ∧
      (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i ∧ dD i + 3 ≤ 2 ^ ht6 i ∧ fdEnd (BD i) (ht6 i) ≤ colBD i ∧
      2 ^ ht6 i ≤ strD i ∧ regs ≤ tbD i ∧ regs ≤ tSD i ∧ tbD i + 2 * rndD i ≤ tSD i ∧
      tSD i + 2 * rndD i + 1 < BD i ∧ colBD i + strD i * 64 ≤ 30064771072 := by
  interval_cases i <;> decide +kernel

/-- **The glue's layout facts** at levels 0–1 (from level `i + 1`'s `2 * 2^(rndD (i+1))` columns): `κ_i = rndD(i+1) + κ_{i+1}`,
the start columns' two rows hold `2^κ + rndD i` coefficients, the regions are disjoint and inside `30,064,771,072`. -/
theorem glueLay {i : ℕ} (hi : i < 2) :
    kapD i = rndD (i + 1) + kapD (i + 1) ∧ regs ≤ colBD i ∧ regs ≤ colBD (i + 1) ∧
      2 ^ (rndD (i + 1) + kapD (i + 1)) + rndD i ≤ strD i ∧ 2 ^ kapD (i + 1) ≤ strD (i + 1) ∧
      colBD i + 3 * strD i < 2 ^ 64 ∧ colBD (i + 1) + strD (i + 1) * (2 * 2 ^ rndD (i + 1)) < 2 ^ 64 ∧
      colBD i + 2 * strD i ≤ 30064771072 ∧
      (colBD i + 2 * strD i ≤ colBD (i + 1) ∨ colBD (i + 1) + strD (i + 1) * (2 * 2 ^ rndD (i + 1)) ≤ colBD i) := by
  interval_cases i <;> decide +kernel

/-- **`GrpsOK` at levels 1–2** (2 groups: `3×16` then `2×64`), from `TabW`, a heap of `≥ 2^32` words, and agreement. -/
theorem grpsOK {i : ℕ} (h1 : 1 ≤ i) (hi : i < 3) {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 30064771072 ≤ sz)
    (hT : TabW M₀ (rndD i) 0 (tbD i) (tSD i) (bfD i) (rndD i))
    (hL : ∀ r < rndD i, (sbList M₀ (ht6 i + 1) (ht6 i) (dD i) (tSD i) r
      (colsL M₀ (ht6 i + 1) (ht6 i) (dD i) (tbD i) (tSD i) C₀ r)).length = dD i + 3) :
    GrpsOK M₀ (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tbD i) (tSD i) C₀ (ncD i) sz
      (gsD i) 0 := by
  have hbf : ∀ k ≤ rndD i, bfD i k < 2 ^ 64 := fun k hk ↦ by
    interval_cases i <;> simp only [rndD] at hk <;> interval_cases k <;> decide +kernel
  have hR : rndD i < 63 := by interval_cases i <;> decide +kernel
  have hL' : ∀ r j, r + j < rndD i → (sbList M₀ (ht6 i + 1) (ht6 i) (dD i) (tSD i) (r + j)
      (colsL M₀ (ht6 i + 1) (ht6 i) (dD i) (tbD i) (tSD i) C₀ (r + j))).length = dD i + 3 :=
    fun r j h ↦ hL (r + j) h
  interval_cases i
  all_goals
    simp only [gsD, GrpsOK]
    refine ⟨?_, ?_, trivial⟩ <;>
      refine grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpD, rndD] at hj ⊢; omega)) <;>
      simp only [grpD] at hj <;> interval_cases j <;> decide +kernel

/-! ## The starts are the ladder's (`ladB`) -/

section W1

open LeanVM.Parameters LeanVM.Protocol.Whir

/-- Level 1 starts from `midB1`'s candidate (`κ' = 8, ℓ' = 5`, fold 4). -/
theorem rep_start_1 {Tc : CT E2 (0 + 5)} {U : Lvm6.Whir.Tup E2 (0 + 5)} (hR : RepT (2 ^ 8 - 1 + 5) Tc U)
    (hi : List E2) : RepT (dD 1) (candC (kapD 1) Tc hi) (Lvm6.midB1.L.cand hi U) :=
  rep_cand (ko := 12) (ℓ := 4) (h := 25) (κ' := 8) (ℓ' := 5) (h' := 24) (kq := 3) (t := 17) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

/-- **Level 2 starts from `finB`'s final polynomial** (residual 8, fold 5): its coefficients are `s`. -/
theorem rep_start_2 (s : List E2) : RepT (dD 2) (fun _ x ↦ s.getD x 0) (Lvm6.finB.Fv.fpoly s) := by
  have e : dD 2 = 2 ^ 8 - 1 + 5 := by decide
  rw [e]
  exact rep_fpoly (κ := 8) (ℓ := 5) (by norm_num) (by norm_num) s

end W1

end Lvm6.XGB
