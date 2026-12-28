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

/-! ## Zerocheck over `Q_two` -/

/-- **Fast `PhB.zeroProgQ2`.** -/
def fZeroQ2 : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau PhB.xVars2) fun τ => VF.bind (fSumcheck gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 2) fun v2 =>
  let v : List FE2 := [v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0]
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))

theorem tw_zeroQ2 : TwinF l2D PhB.zeroProgQ2 fZeroQ2 := by
  unfold PhB.zeroProgQ2 fZeroQ2
  refine tw_bind (tw_e2Samples _ _) fun τ => ?_
  have h := tw_sumcheck gZero 3 (τ.map some) 0
  rw [toE2_zero', List.map_map, show (Option.map FE2.toE2 ∘ some) = (some ∘ FE2.toE2) from rfl,
    ← List.map_map] at h
  refine tw_bind h fun rf => tw_bind (tw_e2Reads 2) fun v2 => ?_
  have hv : PhB.abc3 (scD rf).2 (v2.map FE2.toE2) =
      ([v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0] : List FE2).map FE2.toE2 := by
    simp only [scD, PhB.abc3, List.map_cons, List.map_nil, toE2_getD, toE2_mul', toE2_add']
  rw [hv]
  generalize ([v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0] : List FE2) = v
  refine tw_guard _ _ ?_ (tw_pure rfl)
  simp only [scD, ← toE2_getD, ← toE2_mul', ← toE2_add']
  exact toE2_eq_iff _ _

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

/-- `O(1)` evaluation of a constant `.ks` piece (0 when `c0 = 0`, else `eqAtF (ry.drop p.log) (p.base / 2^p.log) * c0`). -/
def ksConstPieceF (Ti : TInst6) (ry : List FE2) (p : YReg) : FE2 :=
  let c0 := NodeB.jointConst (Ti.ksW p.base)
  if c0 == 0 then 0 else eqAtF (ry.drop p.log) (p.base / 2 ^ p.log) * FE2.ofK (FK.ofBF64 c0)

/-- Fast `O(1)` twin of `PhB.ksConstSumE`. -/
def ksConstSumF (Ti : TInst6) (ry : List FE2) : FE2 :=
  (Ti.lay.yregs.map fun reg =>
    if (reg.src == .ks) = true then ((splitKsConstB Ti 12 reg).map (ksConstPieceF Ti ry)).sum else 0).sum

private theorem sum_splitKsConstB {M : Type} [AddCommMonoid M] (Ti : TInst6) (g : ℕ → M) :
    ∀ (fuel : ℕ) (reg : YReg),
      ((List.range (2 ^ reg.log)).map fun i => g (reg.base + i)).sum =
        ((splitKsConstB Ti fuel reg).map fun p => ((List.range (2 ^ p.log)).map fun i => g (p.base + i)).sum).sum
  | 0, reg => by simp [splitKsConstB]
  | fuel + 1, reg => by
    unfold splitKsConstB
    split_ifs with h1
    · simp
    · have hpow : 2 ^ reg.log = 2 ^ (reg.log - 1) + 2 ^ (reg.log - 1) := by
        generalize hk : reg.log - 1 = k
        have hsub : reg.log = k + 1 := by omega
        rw [hsub, pow_succ]; ring
      have ih1 := sum_splitKsConstB Ti g fuel ⟨reg.base, reg.log - 1, reg.src⟩
      have ih2 := sum_splitKsConstB Ti g fuel ⟨reg.base + 2 ^ (reg.log - 1), reg.log - 1, reg.src⟩
      dsimp only at ih1 ih2
      rw [List.map_append, List.sum_append, ← ih1, ← ih2, hpow, List.range_add, List.map_append,
        List.sum_append, List.map_map]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp_apply]
      exact congrArg g (by omega)

theorem toE2_ksConstSumF {Ti : TInst6} (hchk : ksConstChkB Ti = true) (ry : List FE2) (hry : ry.length = yVars) :
    FE2.toE2 (ksConstSumF Ti ry) = PhB.ksConstSumE Ti (ry.map FE2.toE2) := by
  have hsumMap : ∀ {α : Type} (l : List α) (f : α → FE2), FE2.toE2 (l.map f).sum = (l.map fun x => FE2.toE2 (f x)).sum := by
    intro α l f; induction l with
    | nil => exact toE2_zero'
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, toE2_add', ih]
  unfold ksConstSumF PhB.ksConstSumE regSumT regSumW
  rw [hsumMap]
  simp only [ksConstChkB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true,
    decide_eq_true_eq] at hchk
  refine congrArg List.sum (List.map_congr_left fun reg hreg => ?_)
  split
  · rename_i hs
    have hs' : reg.src = .ks := by simpa using hs
    have hp := (hchk reg hreg).resolve_left (not_not.mpr hs')
    rw [hsumMap, sum_splitKsConstB Ti (fun y => eqAtF (ry.map FE2.toE2) y * algebraMap K E2 (NodeB.jointConst (Ti.ksW y))) 12 reg]
    refine congrArg List.sum (List.map_congr_left fun p hpMem => ?_)
    obtain ⟨⟨hlog, hal⟩, hpc⟩ := hp p hpMem
    simp only [ksConstPieceOk, List.all_eq_true, List.mem_range, beq_iff_eq] at hpc
    have hpcE : ((List.range (2 ^ p.log)).map fun i =>
          eqAtF (ry.map FE2.toE2) (p.base + i) * algebraMap K E2 (NodeB.jointConst (Ti.ksW (p.base + i)))).sum =
        eqAtF ((ry.map FE2.toE2).drop p.log) (p.base / 2 ^ p.log) * algebraMap K E2 (NodeB.jointConst (Ti.ksW p.base)) := by
      have hconst : ((List.range (2 ^ p.log)).map fun i =>
            eqAtF (ry.map FE2.toE2) (p.base + i) * algebraMap K E2 (NodeB.jointConst (Ti.ksW (p.base + i)))).sum =
          ((List.range (2 ^ p.log)).map fun i =>
            eqAtF (ry.map FE2.toE2) (p.base + i) * algebraMap K E2 (NodeB.jointConst (Ti.ksW p.base))).sum :=
        congrArg List.sum (List.map_congr_left fun i hi => by rw [hpc i (List.mem_range.mp hi)])
      rw [hconst]
      have hreg := Lvm6.QD.region_sum (ry.map FE2.toE2) (by simp [hry]) p.base p.log
        hal hlog (fun _ => algebraMap K E2 (NodeB.jointConst (Ti.ksW p.base)))
      rw [hreg, ← Finset.sum_mul]
      have hl : ((ry.map FE2.toE2).take p.log).length = p.log := by simp [hry, hlog]
      have h1 : ∑ j ∈ range (2 ^ p.log), eqAtF ((ry.map FE2.toE2).take p.log) j = 1 := by
        have := sum_eqAtF ((ry.map FE2.toE2).take p.log); rwa [hl] at this
      rw [h1, one_mul]
    rw [hpcE]
    unfold ksConstPieceF
    dsimp only
    by_cases hz : NodeB.jointConst (Ti.ksW p.base) = 0
    · simp [hz, toE2_zero']
    · have hbn : (NodeB.jointConst (Ti.ksW p.base) == 0) = false := beq_false_of_ne hz
      have hofK : FE2.toE2 (FE2.ofK (FK.ofBF64 (NodeB.jointConst (Ti.ksW p.base)))) =
          algebraMap K E2 (NodeB.jointConst (Ti.ksW p.base)) := by
        rw [FE2.toE2_ofK, FK.toBF64_ofBF64]; apply QuadraticAlgebra.ext <;> rfl
      simp only [hbn, Bool.false_eq_true, ↓reduceIte, toE2_mul', toE2_eqAtF, List.map_drop, hofK]
  · exact toE2_zero'

/-! ## Public/virtual term `virtBF` and `fAccProgBoth` -/

/-- `PUB` + `noQlt` layout facts needed by `virtF`. -/
structure PubLayOk (Ti : TInst6) : Prop where
  sflat : ∃ bs, Ti.lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨bs, Lvm6.Ty.relayRounds, .sflat⟩]
  sigma : ∃ bg, Ti.lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨bg, Lvm6.QD.sigLog, .sigma⟩]
  pub : Ti.lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨Lvm6.QD.pubBase Ti, 10, .pub⟩]
  noQlt : ∀ r ∈ Ti.lay.yregs, r.src ≠ .qlt

theorem toE2_virtF_pub {Ti : TInst6} (hok : Ti.Ok) (hp : PubLayOk Ti) (pw : ℕ → FK) (ry : List FE2)
    (hry : ry.length = yVars) : FE2.toE2 (virtF Ti pw ry) = virtE Ti pw (ry.map FE2.toE2) := by
  obtain ⟨⟨bs, hsf⟩, ⟨bg, hsg⟩, hpub, hnq⟩ := hp
  let Ti' : TInst6 := { Ti with sflatW := fun y => y - bs, sigmaW := fun y => Lvm6.QD.sB + (y - bg) }
  have hlay' : TyLayOk Ti' := ⟨⟨bs, bg, hsf, hsg, fun p _ => Nat.add_sub_cancel_left bs p,
    fun j _ => by simp only [Ti', Nat.add_sub_cancel_left]⟩, hpub, hnq⟩
  exact toE2_virtF (Ti := Ti') hok hlay' pw ry hry

/-- `PhB.virtB` in the word field: `c0·(virtF Ti0 + ksConstSumF Ti0) + c1·(virtF Ti1 + ksConstSumF Ti1)`. -/
def virtBF (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (ry : List FE2) (c0 c1 : FE2) : FE2 :=
  c0 * (virtF Ti0 pwA ry + ksConstSumF Ti0 ry) +
  c1 * (virtF Ti1 pwB ry + ksConstSumF Ti1 ry)

theorem toE2_virtBF {Ti0 Ti1 : TInst6} (hok0 : Ti0.Ok) (hlay0 : PubLayOk Ti0) (hkc0 : ksConstChkB Ti0 = true)
    (hok1 : Ti1.Ok) (hlay1 : PubLayOk Ti1) (hkc1 : ksConstChkB Ti1 = true)
    (pwA pwB : ℕ → FK) (ry : List FE2) (hry : ry.length = yVars) (c0 c1 : FE2) :
    FE2.toE2 (virtBF Ti0 Ti1 pwA pwB ry c0 c1) =
      PhB.virtB Ti0 Ti1 pwA pwB (ry.map FE2.toE2) (FE2.toE2 c0) (FE2.toE2 c1) := by
  simp only [virtBF, PhB.virtB, toE2_add', toE2_mul',
    toE2_virtF_pub hok0 hlay0 _ _ hry, toE2_virtF_pub hok1 hlay1 _ _ hry,
    toE2_ksConstSumF hkc0 _ hry, toE2_ksConstSumF hkc1 _ hry]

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

theorem toE2_phiG4F {Q : Program} {lay : Lvm.Typed.Lay} {ev : List FE2 → FE2} (htab : PhiOk ev Q lay)
    (γ : FE2) (rxy : List FE2) :
    FE2.toE2 (phiG4F ev γ rxy) = PhB.phiG4E Q lay (FE2.toE2 γ) (rxy.map FE2.toE2) := by
  have hphi : ∀ a0 a1 : FE2, FE2.toE2 (ev ([a0, a1] ++ rxy)) =
      Lvm6.Ty.PhiQE Q lay ([FE2.toE2 a0, FE2.toE2 a1] ++ rxy.map FE2.toE2) := fun a0 a1 => by
    rw [htab, Lvm6.Ty.PhiQE, show ([FE2.toE2 a0, FE2.toE2 a1] ++ rxy.map FE2.toE2) =
      ([a0, a1] ++ rxy).map FE2.toE2 from by simp, map_tofE2_toE2]
  unfold phiG4F PhB.phiG4E
  rw [toE2_add', toE2_add', toE2_mul', toE2_mul', toE2_mul', toE2_add',
    hphi 0 0, hphi 1 0, hphi 0 1, hphi 1 1, toE2_zero', toE2_one']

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

def outBD (o : OutBF) : PhB.OutB :=
  ⟨o.ry.map FE2.toE2, FE2.toE2 o.c0, FE2.toE2 o.c1, o.rv.map FE2.toE2, FE2.toE2 o.wEval⟩

/-- **Fast `PhB.typedProgB`** (`ev0` evaluates `Φ_{Pure4}`, `ev1` evaluates `Φ_{Leaf4}`, 21-rd wiring, 44-var `Φ_both`). -/
def fTypedProgB (Ti0 Ti1 : TInst6) (ev0 ev1 : List FE2 → FE2) (pwA pwB : ℕ → FK)
    (acc : List FE2 × FE2) : VF OutBF :=
  VF.bind fZeroQ2 fun z =>
  VF.bind (fWireSumQ2B z.2) fun w =>
  VF.bind (fAccProgBoth ev0 ev1 acc) fun _ =>
  let rx := z.1.take xVars
  let tx := z.1.getD xVars 0
  let ry := w.2.1.1
  let c0 := eqAtF [tx] 0 * phiG4F ev0 w.1 (rx ++ ry)
  let c1 := eqAtF [tx] 1 * phiG4F ev1 w.1 (rx ++ ry)
  let virt := virtBF Ti0 Ti1 pwA pwB ry c0 c1
  let wEval := w.2.2
  let rv0 := w.2.1.2 + virt + wEval
  VF.pure ⟨ry, c0, c1, [rv0], wEval⟩

theorem tw_typedProgB {Ti0 Ti1 : TInst6} (hok0 : Ti0.Ok) (hlay0 : PubLayOk Ti0) (hkc0 : ksConstChkB Ti0 = true)
    (hok1 : Ti1.Ok) (hlay1 : PubLayOk Ti1) (hkc1 : ksConstChkB Ti1 = true)
    {ev0 ev1 : List FE2 → FE2} (htab0 : PhiOk ev0 Ti0.Q Ti0.lay) (htab1 : PhiOk ev1 Ti1.Q Ti1.lay)
    (pwA pwB : ℕ → FK) (acc : List FE2 × FE2) (acc' : List E2 × E2)
    (hacc : acc' = (acc.1.map FE2.toE2, FE2.toE2 acc.2)) :
    TwinF outBD (PhB.typedProgB Ti0 Ti1 pwA pwB acc') (fTypedProgB Ti0 Ti1 ev0 ev1 pwA pwB acc) := by
  subst hacc
  unfold PhB.typedProgB fTypedProgB
  refine tw_bind tw_zeroQ2 fun z => ?_
  refine twP_bind (tw_wireSumQ2B z.2 _ rfl) fun w hw => ?_
  refine tw_bind (tw_accProgBoth htab0 htab1 acc) fun _ => ?_
  simp only [l2D, woD, scD]
  have hc0 : FE2.toE2 (eqAtF [z.1.getD xVars 0] 0 * phiG4F ev0 w.1 (z.1.take xVars ++ w.2.1.1)) =
      eqAtF [(z.1.map FE2.toE2).getD xVars 0] 0 *
        PhB.phiG4E Ti0.Q Ti0.lay (FE2.toE2 w.1) ((z.1.map FE2.toE2).take xVars ++ w.2.1.1.map FE2.toE2) := by
    rw [toE2_mul', toE2_eqAtF, toE2_phiG4F htab0, ← toE2_getD, List.map_append, List.map_take]
    simp only [List.map_cons, List.map_nil]
  have hc1 : FE2.toE2 (eqAtF [z.1.getD xVars 0] 1 * phiG4F ev1 w.1 (z.1.take xVars ++ w.2.1.1)) =
      eqAtF [(z.1.map FE2.toE2).getD xVars 0] 1 *
        PhB.phiG4E Ti1.Q Ti1.lay (FE2.toE2 w.1) ((z.1.map FE2.toE2).take xVars ++ w.2.1.1.map FE2.toE2) := by
    rw [toE2_mul', toE2_eqAtF, toE2_phiG4F htab1, ← toE2_getD, List.map_append, List.map_take]
    simp only [List.map_cons, List.map_nil]
  set c0F := eqAtF [z.1.getD xVars 0] 0 * phiG4F ev0 w.1 (z.1.take xVars ++ w.2.1.1)
  set c1F := eqAtF [z.1.getD xVars 0] 1 * phiG4F ev1 w.1 (z.1.take xVars ++ w.2.1.1)
  have hvirt : FE2.toE2 (virtBF Ti0 Ti1 pwA pwB w.2.1.1 c0F c1F) =
      PhB.virtB Ti0 Ti1 pwA pwB (w.2.1.1.map FE2.toE2) (FE2.toE2 c0F) (FE2.toE2 c1F) :=
    toE2_virtBF hok0 hlay0 hkc0 hok1 hlay1 hkc1 pwA pwB _ hw _ _
  refine tw_pure ?_
  simp only [outBD, List.map_cons, List.map_nil, toE2_add', hvirt, hc0, hc1]

end Lvm6.V
