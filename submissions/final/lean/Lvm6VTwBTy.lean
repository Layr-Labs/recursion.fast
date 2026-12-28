-- Computable twin of Step-16 `1-SP` typed phase (`Pure4` Copy 0 + `Leaf4` Copy 1, folded 21-rd wiring,
-- 44-var `Φ_both` accumulator check, `O(1)` dyadic `ksConstSumF`, `W` `E(1)` merged, algebraic `rv0`).
import PackedBundle0212
import PackedBundle0266
import Lvm6Inner4Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 wGE virtE gTau gZero gGamma gWire regSumW regSumT)
open Lvm6.QD (TyLayOk)
open Lvm6.Inner4Ary.Ty2 (phiBothE)
open Finset

/-! ## `O(1)` dyadic `ksConstSumF` (`32` total pieces across both copies) -/

/-- Check if all words in a `.ks` piece have the same `ksConstB` value as its first word. -/
def ksConstPieceOk (Ti : TInst6) (p : YReg) : Bool :=
  let c0 := NodeB.jointConst (Ti.ksW p.base)
  (List.range (2 ^ p.log)).all fun i => NodeB.jointConst (Ti.ksW (p.base + i)) == c0

/-- Dyadically split a `.ks` region down to `log = 1` (`54 = 27 * 2`, `60 = 30 * 2`), stopping on constant pieces. -/
def splitKsConstB (Ti : TInst6) : ℕ → YReg → List YReg
  | 0, reg => [reg]
  | fuel + 1, reg =>
    if reg.log ≤ 1 ∨ ksConstPieceOk Ti reg then [reg]
    else
      splitKsConstB Ti fuel ⟨reg.base, reg.log - 1, reg.src⟩ ++
      splitKsConstB Ti fuel ⟨reg.base + 2 ^ (reg.log - 1), reg.log - 1, reg.src⟩

/-- Start-up guard: every dyadic `.ks` piece is constant and aligned (`reg.base % 2^reg.log = 0`, `reg.log ≤ yVars`). -/
def ksConstChkB (Ti : TInst6) : Bool :=
  Ti.lay.yregs.all fun reg =>
    reg.src != .ks ||
      (splitKsConstB Ti 12 reg).all fun p =>
        decide (p.log ≤ yVars ∧ p.base % 2 ^ p.log = 0) && ksConstPieceOk Ti p

/-! ## Public/virtual term `virtBF` and `fAccProgBoth` -/

/-- `PUB` + `noQlt` layout facts needed by `virtF`. -/
structure PubLayOk (Ti : TInst6) : Prop where
  sflat : ∃ bs, Ti.lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨bs, Lvm6.Ty.relayRounds, .sflat⟩]
  sigma : ∃ bg, Ti.lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨bg, Lvm6.QD.sigLog, .sigma⟩]
  pub : Ti.lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨Lvm6.QD.pubBase Ti, 10, .pub⟩]
  noQlt : ∀ r ∈ Ti.lay.yregs, r.src ≠ .qlt

/-- Fast `PhB.accProgBoth` using 2-circuit `(ev0, ev1)`: checks `(1 + s)·ev0(r) + s·ev1(r) = yA`. -/
def fAccProgBoth (ev0 ev1 : List FE2 → FE2) (acc : List FE2 × FE2) : VF Unit :=
  let s := acc.1.getD 0 0
  let r := acc.1.drop 1
  VF.guard (decide ((1 + s) * ev0 r + s * ev1 r = acc.2)) (VF.pure ())

theorem tw_accProgBoth {Q0 : Program} {lay0 : Lvm.Typed.Lay} {Q1 : Program} {lay1 : Lvm.Typed.Lay}
    {ev0 ev1 : List FE2 → FE2} (htab0 : PhiOk ev0 Q0 lay0) (htab1 : PhiOk ev1 Q1 lay1)
    (acc : List FE2 × FE2) :
    TwinF id (PhB.accProgBoth Q0 lay0 Q1 lay1 (acc.1.map FE2.toE2, FE2.toE2 acc.2))
      (fAccProgBoth ev0 ev1 acc) := by
  unfold PhB.accProgBoth fAccProgBoth
  refine tw_guard _ _ ?_ (tw_pure rfl)
  unfold phiBothE
  have hs : (acc.1.map FE2.toE2).getD 0 0 = FE2.toE2 (acc.1.getD 0 0) := (toE2_getD acc.1 0).symm
  have h0 : Lvm6.Ty.PhiQE Q0 lay0 ((acc.1.map FE2.toE2).drop 1) = FE2.toE2 (ev0 (acc.1.drop 1)) := by
    rw [← List.map_drop, htab0, Lvm6.Ty.PhiQE, map_tofE2_toE2]
  have h1 : Lvm6.Ty.PhiQE Q1 lay1 ((acc.1.map FE2.toE2).drop 1) = FE2.toE2 (ev1 (acc.1.drop 1)) := by
    rw [← List.map_drop, htab1, Lvm6.Ty.PhiQE, map_tofE2_toE2]
  dsimp only
  rw [hs, h0, h1, ← toE2_one', ← toE2_add', ← toE2_mul', ← toE2_mul', ← toE2_add']
  exact toE2_eq_iff _ _

/-! ## Direct `γ`-batched four-matrix evaluation (`phiG4F`) and wiring sumcheck (`fWireSumQ2B`) -/

/-- `PhB.phiG4E` in the word field: `ev([0,0]++rxy) + γ·ev([1,0]++rxy) + γ²·(ev([0,1]++rxy) + ev([1,1]++rxy))`. -/
def phiG4F (ev : List FE2 → FE2) (γ : FE2) (rxy : List FE2) : FE2 :=
  ev ([0, 0] ++ rxy) + γ * ev ([1, 0] ++ rxy) +
    (γ * γ) * (ev ([0, 1] ++ rxy) + ev ([1, 1] ++ rxy))

abbrev WireOutF : Type := FE2 × (List FE2 × FE2) × FE2

def woD (r : WireOutF) : E2 × (List E2 × E2) × E2 :=
  (FE2.toE2 r.1, scD r.2.1, FE2.toE2 r.2.2)

/-- **Fast `PhB.wireSumQ2B v`** (folded 21 rounds, `E(1)` merged `wEval`). -/
def fWireSumQ2B (v : List FE2) : VF WireOutF :=
  VF.bind (fE2Sample gGamma) fun γ =>
  VF.bind (fSumcheck gWire (wBatchF γ v) 3 (List.replicate yVars none)) fun rf =>
  VF.bind fReadF fun wEval =>
  VF.pure (γ, rf, wEval)

theorem tw_wireSumQ2B (v : List FE2) (v' : List E2) (hv : v' = v.map FE2.toE2) :
    TwinP (fun r => r.2.1.1.length = yVars) woD (PhB.wireSumQ2B v') (fWireSumQ2B v) := by
  subst hv
  unfold PhB.wireSumQ2B fWireSumQ2B
  refine tw_bindG (tw_e2Sample gGamma) fun γ => ?_
  beta_reduce
  rw [← toE2_wBatchF]
  exact twP_bind (tw_sumcheckPlainL _ _ _ _) fun rf hrf =>
    tw_bindG tw_e2Read fun wEval => twP_pure (by simp only [woD, scD]) hrf

/-! ## The typed phase -/

structure OutBF where
  ry : List FE2
  c0 : FE2
  c1 : FE2
  rv : List FE2
  wEval : FE2

end Lvm6.V
