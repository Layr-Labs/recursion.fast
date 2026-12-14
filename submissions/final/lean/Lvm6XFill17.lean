-- lvm6 X1 (PORT17): the fill block at `P17` (`Lvm6XFill18` at `P17`, KDX's memo pattern): the opening's operations
-- read off the schedule (`ops17`, checked against `opsP17`), the requests (`reqsOf` at `fg17`), the sources of the
-- opening and the 358 copies are derived directly from this schedule.
import Lvm6XFillG
import Lvm6XLv18
import Lvm6XFront17
import Lvm6XCostG
import Lvm6P17MemoX

/-!
# The fill block at `P17`

* **`ops17`** contains three mid levels, 36 final coefficients and five residual rounds.
  The proof of `srcs17_facts` identifies the opening by its start position,
  `(opsOf P17.levs (sched6 P17)).drop 4983 = ops17`. W1’s
  `P17` opening follows exactly these: **`opsD_eq_ops17`** (W1's `opsD` at `P17`, `rfl`).
* **`srcs17`** (`= srcsP17`, L1), **`N17 = 4983`**, **`fg17 = ⟨rndD, |tails17 ·|, 133, N17⟩`**, **`F17`** (`FDep`'s cells,
  in `[2^25, 2^26)`), **`reqs17`**, **`fillTab17`**, **`fillIR17 := cpsIR fillTab17`**.
* **`fill17_ok`** (`fill_ok`'s statement at `P17`): the copies' ranges, distinct destinations (`sortedLt`), every
  request's source a chain draw or a 16-byte word-aligned read of π (`srcOKAt 301,832 1,043`), the sources' count,
  the opening inside the history, **358** copies. `cost_fillIR17`, `sizeIR_fillIR17`: at most 7,522.
* **`budget17F`**: `budget17` with the fill's `7,522 + 1` steps.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm6.Whir Lvm6.FD

/-! ## The opening's operations -/

/-- **The tails at `P17`**: `(nh, ht, ko, kq)` per level (the next tree's height, `ko + 1` OOD draws, `kq + 1`
position draws). -/
def tails17 : ℕ → List Op
  | 0 => tailOps 6 15 128 17 19 0
  | _ => tailOps 6 13 64 11 9 1

/-- **The opening's operations at `P17`.** -/
def ops17 : List Op := openOpsOf rndD tails17 133 4 7

/-- **W1's opening (`Lvm6WhirFollow.opsD`, at `P17`) is `ops17`**: derived independently, equal by `rfl`. -/
theorem opsD_eq_ops17 : opsD = ops17 := rfl

/-! ## The cells and the requests -/

/-- **The sources of the `P17` replay's events**, from π offset `hdrLen` and chain position 1. -/
def srcs17 : List Src :=
  srcsOp (V.capOfL P17.levs) (V.occL P17.levs) tP17 [] (V.widths (sched6 P17)) (hdrLen P17) 1
    (opsOf P17.levs (sched6 P17))

theorem srcs17_eq : srcs17 = srcsP17 := srcsOp_P17

/-- The opening's first event in the history. -/
def N17 : ℕ := (opsOf P17.levs (sched6 P17)).length - ops17.length

/-- **The request geometry at `P17`.** -/
def fg17 : FillGeo := ⟨rndD, fun i ↦ (tails17 i).length, 133, N17⟩

/-- **The cells the front fills at `P17`**: `FDep`'s, in `[2^25, 2^26)`. -/
def F17 : FrontA := ⟨fun i k ↦ 33554432 + 32 * i + 4 * k, fun i ↦ 33554688 + 16 * i, 33554944⟩

/-- **The requests at `P17`.** -/
def reqs17 : List (ℕ × ℕ) := reqsOf fg17 F17.ch F17.hi F17.s

/-- **The copies at `P17`.** -/
def fillTab17 : List (Bool × ℕ × ℕ) := fillTabOf srcs17 fg17 F17.ch F17.hi F17.s

/-- **The fill block at `P17`.** -/
@[irreducible] def fillIR17 : XIR := cpsIR fillTab17

/-! ## The static facts, one evaluation of the sources -/

/-- The opening's sources at `P17`: `srcs17` from event `N17 = 4983` on (`srcs17_facts`). -/
def srcsO17 : List Src := srcs17.drop 4983

/-- The deployed fill table, derived directly from the replay. -/
def fillTabL17 : List (Bool × ℕ × ℕ) := fillTab17

/-- The replay's facts at `P17`, from the deployed schedule: the opening starts at event 4,983, its sources are
`srcsO17` and its operations are `ops17`. -/
theorem srcs17_facts : N17 = 4983 ∧ srcs17.drop 4983 = srcsO17 ∧
    (opsOf P17.levs (sched6 P17)).drop 4983 = ops17 ∧ 0 < ops17.length ∧
    ops17.length ≤ (opsOf P17.levs (sched6 P17)).length := by
  unfold N17
  rw [srcs17_eq, opsOf_P17]
  decide +kernel

/-- The requests' events lie in the opening. -/
theorem reqs17_ge : reqs17.all (fun r => decide (4983 ≤ r.1)) = true := by
  unfold reqs17 fg17; rw [srcs17_facts.1]; decide +kernel

/-- **`fillTab17` is `fillTabL17`**, its lookups read from `srcsO17`. -/
theorem fillTab17_eq : fillTab17 = fillTabL17 := rfl

/-- The computed table's facts: the copies' ranges, increasing destinations, the count. -/
theorem fillTabL17_ok : fillTabL17.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTabL17.map fun e ↦ e.2.2) = true ∧ fillTabL17.length = 358 := by
  decide +kernel

set_option maxRecDepth 16000 in
/-- **The fill block's static facts at `P17`** (`fill_ok`'s statement). -/
theorem fill17_ok : fillTab17.all (cpOK 33554432 67108864) = true ∧ (fillTab17.map fun e ↦ e.2.2).Nodup ∧
    reqs17.all (fun r => srcOKAt xg17.pz (nCh6 P17) (srcs17.getD r.1 default)) = true ∧
    srcs17.length = (opsOf P17.levs (sched6 P17)).length ∧
    0 < ops17.length ∧ ops17.length ≤ (opsOf P17.levs (sched6 P17)).length ∧ fillTab17.length = 358 := by
  have hL : srcs17.length = (opsOf P17.levs (sched6 P17)).length := by
    unfold srcs17; exact length_srcsOp _ _ _ _ _ _ _ _
  have hR : reqs17.all (fun r => srcOKAt xg17.pz (nCh6 P17) (srcs17.getD r.1 default)) = true := by
    rw [nCh6_P17, all_getD_drop srcs17 default 4983 (srcOKAt xg17.pz 1026) reqs17 reqs17_ge, srcs17_facts.2.1]
    unfold reqs17 fg17; rw [srcs17_facts.1]; decide +kernel
  rw [fillTab17_eq]
  exact ⟨fillTabL17_ok.1, nodup_of_sortedLt fillTabL17_ok.2.1, hR, hL, srcs17_facts.2.2.2.1,
    srcs17_facts.2.2.2.2, fillTabL17_ok.2.2⟩

theorem wf_fillIR17 : WF fillIR17 := by unfold fillIR17; generalize fillTab17 = tab; exact wf_cpsIR tab
theorem noLoopT_fillIR17 : NoLoopT fillIR17 := by unfold fillIR17; generalize fillTab17 = tab; exact noLoopT_cpsIR tab
theorem outs_fillIR17 (t : ℕ) : outs fillIR17 t = 0 := by unfold fillIR17; exact outs_cpsIR t fillTab17
theorem hasOut_fillIR17 : hasOut fillIR17 = false := by unfold fillIR17; exact hasOut_cpsIR fillTab17

/-- **The fill block's cost at `P17`**: at most `7,522` steps. -/
theorem cost_fillIR17 (t : ℕ) : cost fillIR17 t ≤ 7522 := by
  have h := cost_cpsIR t fillTab17
  rw [fill17_ok.2.2.2.2.2.2] at h
  unfold fillIR17
  exact h

/-- **The fill block's size at `P17`**: at most `7,522` statements. -/
theorem sizeIR_fillIR17 : sizeIR fillIR17 ≤ 7522 := by
  have h := sizeIR_cpsIR fillTab17
  rw [fill17_ok.2.2.2.2.2.2] at h
  unfold fillIR17
  exact h

/-- **`budget17` with the fill's `7,522 + 1` steps.** -/
theorem budget17F :
    lvBAt ht17 0 6 191 6 + lvBAt ht17 1 6 768 1 + lvBAt ht17 2 5 320 1 +
      finCap + 3 + 7523 ≤ descCostAt ht17 + 2 ^ 43 := by
  simp only [lvBAt, descCostAt, descLvlAt, rds, lns, ht17, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC,
    wtabC, trCap, ldCap, finCap]
  norm_num

end Lvm6.X
