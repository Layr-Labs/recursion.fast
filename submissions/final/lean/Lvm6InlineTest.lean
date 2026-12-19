-- New for v4c R2 (2026-12-16): the old definitions restated with their proved relation to the new ones, and the
-- non-vacuity controls of the inline plan and its guard (kernel-checked). Test module: nothing imports it.
import Lvm6NodeWire
import Lvm6VPhiChkQ
import Lvm6InlGuard
import Lvm6VPhiChkG
import Lvm6VPhiLoad
import Lvm6InlineR
import Lvm6NodeLay
import LvmTypedLay
import Lvm6InlineHonest

/-!
# Inlining (v4c R2): the old definitions and the controls

**Part 1, the old definitions** (base `70b7b4b8`), restated verbatim under `Old.*`, and how each relates to the new:
* `Old.entsE` is `Ty.entsE0` (`rfl`); the new `Ty.entsE` is `entsR` inlined, `entsR` a permutation of it.
* `Old.relE`/`Old.WiringRelE` are `Ty.relE0`/`Ty.WiringRelE0` (`rfl`).
* `Old.TGoodE` (the relation on the committed words) and the new `TGoodE` (the inlined relation on the committed
  words): the new one gives the old relation on the extended words `zX` (`tgoodE_old_zX`); without an inline set the
  two are equivalent (`tgoodE_iff_old`).
* `Old.memTi` (`memOf` of `zOf`) and the new `memTi` (`memOf` of `zX`): equal without an inline set
  (`memTi_eq_old`), and on every cell whose word is not committed (`memTi_k_eq_old`).
* `Old.phiChk` (rows against `P`) and the new `phiChk` (inlined rows against `P`): equal without an inline set
  (`phiChk_eq_old`).

**Part 2, the controls** (`decide +kernel`): the plan rejects a non-linear defining row, a cycle, a non-committed
word, a non-unit coefficient, the wrong limb, a word defined twice, a row with an undefined nonzero limb and a second
writer; it accepts a linear row and substitutes it as expected; the empty set changes nothing. `inlGuardB` rejects a
`readd` operand word, an auxiliary operand word and word `0`, and accepts a free word.

**Round 1** (v4c R2 review): accepted limb-1 items, a row defined on both limbs, a chain (and its rejection out of
order); the value story (garbage at a defined word passes the inlined relation and fails the original; an honest
witness passes the inlined one); a checked toy `(Q, lay)` whose start-up inlining accepts a nonempty set
(`inlKO` gives the inlined keys) and fails the start-up check on a wrong item for every table; the single-writer
check in `inlKO`; one `inlGuardB` control per protected class; the packed set's decoder.

**Round 2**: the malformed-data fallback (an item repeated) fails start-up on the toy; the decoder rejects a
negative position. The theorems true only of the shipped data (`layQ6.inl = []`) are in `Lvm6DataInlChk`, which is
swapped with the data; this module does not depend on the data.
-/

set_option autoImplicit false

namespace Lvm6.InlTest

open Lvm Lvm.Loop Lvm.Typed LeanVM.Protocol Lvm6.Inl
open Lvm6.Ty (TInst6 entsE0 entsR entsR_perm relE0 relE0_eq_relL WiringRelE0 extE matZE)

/-! ## Part 1: the old definitions -/

namespace Old

/-- Base `entsE`: the coordinate-`0` entries of `entsT`. -/
def entsE (Q : Program) (lay : Lay) : List EntT := (entsT Q lay).filter fun e ↦ decide (e.o < 4)

/-- Base `relE`. -/
def relE (Q : Program) (lay : Lay) (z : ℕ → FK) (x : ℕ) : FE2 :=
  matZT Q lay 0 z x * matZT Q lay 1 z x + (matZT Q lay 2 z x + matZT Q lay 3 z x)

/-- Base `WiringRelE`. -/
def WiringRelE (Q : Program) (lay : Lay) (z : ℕ → FK) : Prop := ∀ x, Old.relE Q lay z x = 0

/-- Base `TGoodE`. -/
def TGoodE (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec) : Prop :=
  Old.WiringRelE Ti.Q Ti.lay (Ti.zOf L pw p.1 p.2)

/-- Base `memTi`. -/
noncomputable def memTi (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec) : Mem :=
  memOf Ti.lay (Ti.zOf L pw p.1 p.2)

/-- Base `phiChk`. -/
def phiChk (Q : Program) (lay : Lay) (P : V.PT) : Bool :=
  let ka := V.rowsK Q lay
  let pe := P.ents
  P.okB && pe.all (fun q => decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20)) &&
    V.cancelChk ka (V.mkIx ka) (pe.map V.toIdx)

end Old

theorem entsE0_eq_old (Q : Program) (lay : Lay) : entsE0 Q lay = Old.entsE Q lay := rfl

theorem relE0_eq_old (Q : Program) (lay : Lay) (z : ℕ → FK) (x : ℕ) : relE0 Q lay z x = Old.relE Q lay z x := rfl

theorem wiringRelE0_iff_old (Q : Program) (lay : Lay) (z : ℕ → FK) : WiringRelE0 Q lay z ↔ Old.WiringRelE Q lay z :=
  Iff.rfl

/-- The new entries are a permutation of the old without an inline set. -/
theorem entsE_perm_old (Q : Program) (lay : Lay) (h : lay.inl = []) : (Lvm6.Ty.entsE Q lay).Perm (Old.entsE Q lay) := by
  rw [Lvm6.Ty.entsE, h, inlineEnts_nil]
  exact entsR_perm Q lay

/-- **The new typed relation gives the old one on the extended words** (any inline set). -/
theorem tgoodE_old_zX (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)
    (h : Lvm6.Ty.TGoodE Ti L pw p) : Old.WiringRelE Ti.Q Ti.lay (Ti.zX L pw p.1 p.2) :=
  Ti.wiringRelE0_zX L pw p h

/-- Without an inline set the extended words are the committed ones. -/
theorem zX_eq_zOf_nil (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (qm : Column L.nuMain) (qr : Column L.nuRec)
    (h : Ti.lay.inl = []) : Ti.zX L pw qm qr = Ti.zOf L pw qm qr := by
  unfold TInst6.zX extE
  rw [h]
  rfl

/-- **Without an inline set the new relation is the old one.** -/
theorem relE_eq_old (Q : Program) (lay : Lay) (h : lay.inl = []) (z : ℕ → FK) (x : ℕ) :
    Lvm6.Ty.relE Q lay z x = Old.relE Q lay z x := by
  rw [← relE0_eq_old, relE0_eq_relL]
  unfold Lvm6.Ty.relE matZE Inl.relL
  rw [Lvm6.Ty.entsE, h, inlineEnts_nil]

/-- **Without an inline set the new `Lvm6.Ty.TGoodE` is the old one.** -/
theorem tgoodE_iff_old (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)
    (h : Ti.lay.inl = []) : Lvm6.Ty.TGoodE Ti L pw p ↔ Old.TGoodE Ti L pw p := by
  unfold Lvm6.Ty.TGoodE Old.TGoodE Lvm6.Ty.WiringRelE Old.WiringRelE
  simp only [relE_eq_old Ti.Q Ti.lay h]

/-- **Without an inline set the new `memTi` is the old one.** -/
theorem memTi_eq_old (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)
    (h : Ti.lay.inl = []) : Node.memTi Ti L pw p = Old.memTi Ti L pw p := by
  unfold Node.memTi Old.memTi
  rw [zX_eq_zOf_nil Ti L pw p.1 p.2 h]

/-- **On a cell whose word is not committed, the new `memTi` is the old one** (any inline set). -/
theorem memTi_k_eq_old (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)
    {n : ℕ} (hy : Ti.src? (Ti.lay.wordK n) ≠ some .com) :
    (Node.memTi Ti L pw p).k n = (Old.memTi Ti L pw p).k n := by
  show (Ti.lay.cst? n).getD (Ti.zX L pw p.1 p.2 _) = (Ti.lay.cst? n).getD (Ti.zOf L pw p.1 p.2 _)
  rw [Ti.zX_eq_zOf L pw p.1 p.2 hy]

/-- **Without an inline set the new start-up check is the old one.** -/
theorem phiChk_eq_old (Q : Program) (lay : Lay) (P : V.PT) (h : lay.inl = []) :
    V.phiChk Q lay P = Old.phiChk Q lay P := by
  unfold V.phiChk Old.phiChk V.inlKO V.phiBody
  rw [h]

/-- Base `PhiQFE` (`Φ_Q` at `FE2` over the base entry list). -/
def Old.PhiQFE (Q : Program) (lay : Lay) (pt : List FE2) : FE2 :=
  (Old.entsE Q lay).foldr (fun e acc ↦ e.c * eqWT pt (Lvm6.Ty.EntT.idxE e) + acc) 0

/-- **Without an inline set the new `PhiQFE` is the old one** (the lists are permutations; `Φ` is a sum). -/
theorem phiQFE_eq_old (Q : Program) (lay : Lay) (h : lay.inl = []) (pt : List FE2) :
    Lvm6.Ty.PhiQFE Q lay pt = Old.PhiQFE Q lay pt := by
  unfold Lvm6.Ty.PhiQFE Old.PhiQFE
  rw [V.foldr_add_eq, V.foldr_add_eq, Lvm6.Ty.entsE, h, inlineEnts_nil]
  exact ((entsR_perm Q lay).map _).sum_eq

/-! ## Part 2: the controls -/

/-- Word `0` is the constant `1`; every other word is committed. -/
def tS : ℕ → Option YSrc := fun y ↦ if y = 0 then some .one else some .com

def mk (o x y : ℕ) (c : FE2) : EntT := ⟨o, x, y, c⟩
def k5 : FK := ⟨5⟩
def tup (l : List EntT) : List (ℕ × ℕ × ℕ × FE2) := l.map fun e ↦ (e.o, e.x, e.y, e.c)

/-- Slot 0: `z1 + 5·z2 + z3 = 0` (`D` and `W`, defines `z1`); slot 1: `z1·z2 + z3 = 0`. -/
def es1 : List EntT := [mk 2 0 1 1, mk 2 0 2 ⟨k5, 0⟩, mk 3 0 3 1, mk 0 1 1 1, mk 1 1 2 1, mk 2 1 3 1]

/-- Accepted: slot 0 defines `z1` on limb 0. -/
example : (plan es1 tS [(0, 1, false)]).isSome = true := by decide +kernel
/-- The substitution: slot 0 deleted, `z1` in slot 1's `A` replaced by `z3 + 5·z2`. -/
example : tup (inlineEnts es1 tS [(0, 1, false)]) =
    [(0, 1, 3, 1), (0, 1, 2, ⟨k5, 0⟩), (1, 1, 2, 1), (2, 1, 3, 1)] := by decide +kernel
/-- The extension: `z1 := z3 + 5·z2`. -/
example : extendE es1 tS [(0, 1, false)] (fun y ↦ ⟨UInt64.ofNat (10 * y)⟩) 1 = ⟨30⟩ + ⟨5⟩ * ⟨20⟩ := by
  decide +kernel
/-- Rejected: a non-linear row (slot 1 has `A`, `B` entries). -/
example : (plan es1 tS [(1, 1, false)]).isNone = true := by decide +kernel
/-- Rejected: a non-unit coefficient (`z2` has `5`). -/
example : (plan es1 tS [(0, 2, false)]).isNone = true := by decide +kernel
/-- Rejected: the wrong limb (`z1`'s coefficient is the unit of limb 0). -/
example : (plan es1 tS [(0, 1, true)]).isNone = true := by decide +kernel
/-- Rejected: a word defined twice. -/
example : (plan (es1 ++ [mk 2 2 1 1, mk 2 2 3 1]) tS [(0, 1, false), (2, 1, false)]).isNone = true := by
  decide +kernel
/-- Rejected: slot 0's limb 1 is nonzero (`X·z2`) and defines nothing. -/
example : (plan (es1 ++ [mk 2 0 2 ⟨0, 1⟩]) tS [(0, 1, false)]).isNone = true := by decide +kernel

/-- A cycle: `z1 = z2 + z3`, `z2 = z1 + z4`. -/
def es2 : List EntT := [mk 2 0 1 1, mk 2 0 2 1, mk 2 0 3 1, mk 2 1 2 1, mk 2 1 1 1, mk 2 1 4 1]
example : (plan es2 tS [(0, 1, false)]).isSome = true := by decide +kernel
/-- Rejected: the cycle. -/
example : (plan es2 tS [(0, 1, false), (1, 2, false)]).isNone = true := by decide +kernel

/-- A row on the constant word: `z0 + z2 = 0`. -/
def es3 : List EntT := [mk 2 0 0 1, mk 2 0 2 1]
/-- Rejected: word `0` is not committed. -/
example : (plan es3 tS [(0, 0, false)]).isNone = true := by decide +kernel
example : (plan es3 tS [(0, 2, false)]).isSome = true := by decide +kernel

/-- The empty set changes nothing (any list): the entries, and the words. -/
example (es : List EntT) (src : ℕ → Option YSrc) : inlineEnts es src [] = es := rfl
example (es : List EntT) (src : ℕ → Option YSrc) (z : ℕ → FK) : extendE es src [] z = z := rfl
/-- A rejected set changes nothing either. -/
example : inlineEnts es2 tS [(0, 1, false), (1, 2, false)] = es2 := by
  unfold inlineEnts
  rw [show plan es2 tS [(0, 1, false), (1, 2, false)] = none by decide +kernel]

/-! ### `inlGuardB` -/

/-- A layout: input `K` cells `0..3` at words `10..13`; one auxiliary block with operand word `5`. -/
def gLay (inl : List (ℕ × ℕ × Bool)) : Lay :=
  { nInK := 4, nInE := 0, inp := [⟨.K, 0, 4, [10], 1, []⟩], dense := [], blocks := [],
    aux := [⟨0, [⟨[(2, .word 5 1, 1)]⟩]⟩], xs := [], one := 0, yregs := [], inl := inl }

/-- A program: one block, one `readd` row whose address operand is cell `2` (word `12`). -/
def gQ : Program := ⟨4, 0, [⟨[], [⟨.readd 0 0, .K, [⟨.K, 2, []⟩]⟩]⟩], []⟩

/-- Rejected: word `12` is a `readd` address word. -/
example : inlGuardB gQ (gLay [(0, 12, false)]) = false := by decide +kernel
/-- Rejected: word `5` is an auxiliary operand word. -/
example : inlGuardB gQ (gLay [(0, 5, false)]) = false := by decide +kernel
/-- Rejected: word `0`. -/
example : inlGuardB gQ (gLay [(0, 0, false)]) = false := by decide +kernel
/-- Accepted: word `11` is read by no protected reader. -/
example : inlGuardB gQ (gLay [(0, 11, false)]) = true := by decide +kernel
/-- The empty set passes without work. -/
example (Q : Program) (lay : Lay) (h : lay.inl = []) : inlGuardB Q lay = true := by
  unfold inlGuardB; rw [h]


/-! ## Round 1 (v4c R2 review): the paths the shipping set uses, the value story, a toy `(Q, lay)` end to end -/

/-! ### Limb 1, two words in one row, chains (reviewer A's `PB.lean`, B-R1) -/

def k7 : FK := ⟨7⟩
/-- Slot 0 defines `z1` on limb 0 and `z2` on limb 1: `z1 + X·z2 + (5 + 7X)·z3 = 0`. -/
def esB : List EntT := [mk 2 0 1 ⟨1, 0⟩, mk 2 0 2 ⟨0, 1⟩, mk 3 0 3 ⟨k5, k7⟩, mk 0 1 1 1, mk 1 1 2 1, mk 2 1 3 1]
/-- Accepted: both limbs of one row, one of them limb 1. -/
example : (plan esB tS [(0, 1, false), (0, 2, true)]).isSome = true := by decide +kernel
/-- Rejected: one limb alone (the other limb's nonzero coefficients define nothing). -/
example : (plan esB tS [(0, 1, false)]).isNone = true := by decide +kernel
example : (plan esB tS [(0, 2, true)]).isNone = true := by decide +kernel
/-- The substitution: `z1 := 5·z3`, `z2 := 7·z3` (limb 1 of `5 + 7X`). -/
example : tup (inlineEnts esB tS [(0, 1, false), (0, 2, true)]) =
    [(0, 1, 3, ⟨k5, 0⟩), (1, 1, 3, ⟨k7, 0⟩), (2, 1, 3, 1)] := by decide +kernel

/-- A chain: slot 0 `z1 = z2 + z3`, slot 1 `z2 = z4 + z5`; slot 2 reads `z1`. -/
def esC : List EntT := [mk 2 0 1 1, mk 2 0 2 1, mk 2 0 3 1, mk 2 1 2 1, mk 2 1 4 1, mk 2 1 5 1,
  mk 0 2 1 1, mk 1 2 1 1, mk 2 2 6 1]
/-- Accepted in dependency order (`z2` first, so `z1`'s form is expanded through it). -/
example : (plan esC tS [(1, 2, false), (0, 1, false)]).isSome = true := by decide +kernel
/-- Rejected out of dependency order (`z1`'s form would keep the later-defined `z2`). -/
example : (plan esC tS [(0, 1, false), (1, 2, false)]).isSome = false := by decide +kernel
/-- The expanded form: `z1 = z3 + (z5 + z4)` (the terms follow the rows read last entry first), substituted into
slot 2's `A` and `B`. -/
example : tup (inlineEnts esC tS [(1, 2, false), (0, 1, false)]) =
    [(0, 2, 3, 1), (0, 2, 5, 1), (0, 2, 4, 1), (1, 2, 3, 1), (1, 2, 5, 1), (1, 2, 4, 1), (2, 2, 6, 1)] := by
  decide +kernel
/-- The plan's extension on a chain: `z1 := z4 + z5 + z3`. -/
example : extendE esC tS [(1, 2, false), (0, 1, false)] (fun y ↦ ⟨UInt64.ofNat y⟩) 1 = ⟨4⟩ + ⟨5⟩ + ⟨3⟩ := by
  decide +kernel

/-! ### The value story (A-R2; reviewer A's `PD.lean`) -/

/-- Garbage `9` at the defined word `z1`. -/
def zG : ℕ → FK := fun y ↦ if y = 1 then ⟨9⟩ else 0
/-- The inlined relation holds with garbage at the defined word; the original fails there; the original holds on the
extension; no inlined entry is on the defined word. -/
example : relL (inlineEnts es1 tS [(0, 1, false)]) zG 0 = 0 ∧ relL (inlineEnts es1 tS [(0, 1, false)]) zG 1 = 0 := by
  decide +kernel
example : relL es1 zG 0 ≠ 0 := by decide +kernel
example : relL es1 (extendE es1 tS [(0, 1, false)] zG) 0 = 0 := by decide +kernel
example : (inlineEnts es1 tS [(0, 1, false)]).all (fun e ↦ e.y != 1) = true := by decide +kernel
example : defW es1 tS [(0, 1, false)] 1 = true ∧ defW es1 tS [(0, 1, false)] 2 = false := by decide +kernel
/-- An honest witness of the original (`z1 + 5·z2 + z3 = 0`, `z1·z2 + z3 = 0` in `GF(2^64)`: `z2 = X`, `z1 = X² + X`,
`z3 = X³ + X²`, i.e. `2, 6, 12`) satisfies the inlined relation, with its own value or with garbage `9` at `z1`
(A-R2 (iii), as a control). -/
def zH (g : Bool) : ℕ → FK := fun y ↦
  if y = 1 then (if g then ⟨9⟩ else ⟨6⟩) else if y = 2 then ⟨2⟩ else if y = 3 then ⟨12⟩ else 0
example : relL es1 (zH false) 0 = 0 ∧ relL es1 (zH false) 1 = 0 := by decide +kernel
example : ∀ g : Bool, relL (inlineEnts es1 tS [(0, 1, false)]) (zH g) 0 = 0 ∧
    relL (inlineEnts es1 tS [(0, 1, false)]) (zH g) 1 = 0 := by decide +kernel

/-- **The general statements** (any list, any set): the inlined relation and the extension do not read `z` at a
defined word. -/
example (es : List EntT) (src : ℕ → Option YSrc) (inl : List InlIt) (z z' : ℕ → FK)
    (h : ∀ y, defW es src inl y = false → z y = z' y) :
    (∀ x, relL (inlineEnts es src inl) z x = relL (inlineEnts es src inl) z' x) ∧
      extendE es src inl z = extendE es src inl z' :=
  ⟨relL_inline_congr h, extendE_congr h⟩

/-! ### A toy `(Q, lay)` end to end (A-R1, B-R1): the start-up inlining accepts a nonempty set

`tQ`: inputs `c0 c1` (words `2 3`); block rows `c2 = c0 + c1` (slot 0, word 0), `c3 = c2 + c0` (slot 1, word 1),
`c4 = c3·c0 + c1` (slot 2, word 4); the layout is `mkLay tQ` (with the input region `c0 c1` committed), written out
(the kernel does not run `mkLay`'s loops). The item `(1, 1, false)` inlines `c3 = c2 + c0`. -/

def tQ : Program := ⟨2, 0, [⟨[], [⟨.lin 1 0, .K, [⟨.K, 0, []⟩, ⟨.K, 1, []⟩]⟩,
  ⟨.lin 1 0, .K, [⟨.K, 2, []⟩, ⟨.K, 0, []⟩]⟩,
  ⟨.muladd, .K, [⟨.K, 3, []⟩, ⟨.K, 0, []⟩, ⟨.K, 1, []⟩]⟩]⟩], []⟩
def tL : Lay :=
  { nInK := 2, nInE := 0, inp := [⟨.K, 0, 2, [2], 1, []⟩], dense := [],
    blocks := [⟨[], 2, 0, 3, 0, [.slot 0, .slot 1, .slot 2], [], [⟨0, 2, [0]⟩, ⟨2, 1, [4]⟩], [],
      [some 0, some 1, some 2]⟩],
    aux := [], xs := [⟨0, 0, 0, 2, 0⟩, ⟨0, 0, 2, 1, 2⟩], one := 8,
    yregs := [⟨0, 3, .com⟩, ⟨8, 0, .one⟩], cst := [], inl := [] }
def tLi (inl : List (ℕ × ℕ × Bool)) : Lay := { tL with inl := inl }

/-- The entries before inlining (`o x y c`). -/
def tEnts0 : List EntT := [mk 2 0 2 1, mk 2 0 3 1, mk 3 0 0 1, mk 2 1 0 1, mk 2 1 2 1, mk 3 1 1 1, mk 0 2 1 1,
  mk 1 2 2 1, mk 2 2 3 1, mk 3 2 4 1]
/-- The entries after inlining `c3` (slot 1 deleted; `c3` in slot 2's `A` replaced by `c2 + c0`). -/
def tEnts1 : List EntT := [mk 2 0 2 1, mk 2 0 3 1, mk 3 0 0 1, mk 0 2 2 1, mk 0 2 0 1, mk 1 2 2 1, mk 2 2 3 1,
  mk 3 2 4 1]

example : tup (entsR tQ tL) = tup tEnts0 := by decide +kernel
example : tup (Lvm6.Ty.entsE tQ (tLi [(1, 1, false)])) = tup tEnts1 := by decide +kernel
example : (plan (entsR tQ tL) (ysrcL tL.yregs) [(1, 1, false)]).isSome = true := by decide +kernel
example : inlGuardB tQ (tLi [(1, 1, false)]) = true := by decide +kernel

/-! The kernel runs the inlining of the start-up check on the toy's own keys (`rowsK`), not the table check
itself (`mkIx` allocates one bucket per slot of the `2^20`-slot cube). The table check on the toy, accepting and
rejecting, is run in a compiled executable outside the entry (defence, evidence). -/

/-- **The toy layout is a checked layout of `tQ`** (`inlKO_rowsK`, `phiChk_ok` need `lay.Ok Q`; round 2, B-N5). -/
example : tL.okB tQ = true := by decide +kernel

/-- **The start-up inlining on the toy's keys**: the inlined keys are `tEnts1`'s. -/
example : (V.inlKO (tLi [(1, 1, false)]) (V.rowsK tQ (tLi [(1, 1, false)]))).map (·.toList) =
    some (tEnts1.map V.keyE) := by decide +kernel
/-- Without the set: the keys are `tEnts0`'s. -/
example : (V.inlKO tL (V.rowsK tQ tL)).map (·.toList) = some (tEnts0.map V.keyE) := by decide +kernel
/-- **A rejected nonempty set fails the start-up check for every table** (word `4` is not in row `1`; A-N2/B-N4). -/
theorem toy_reject (P : V.PT) : V.phiChkG tQ (tLi [(1, 4, false)]) P = false := by
  rw [V.phiChkG_eq]
  unfold V.phiChk
  rw [show V.inlKO (tLi [(1, 4, false)]) (V.rowsK tQ (tLi [(1, 4, false)])) = none by decide +kernel]

/-- **The malformed-data fallback fails start-up** for every table (round 2): the repeated item `(0, 0, false)`.
The single item alone would be accepted on the toy (word `0` is committed there and slot `0` defines it). -/
example (P : V.PT) : V.phiChkG tQ (tLi [(0, 0, false), (0, 0, false)]) P = false := by
  rw [V.phiChkG_eq]; exact V.phiChk_dup rfl
example : (V.inlKO (tLi [(0, 0, false)]) (V.rowsK tQ (tLi [(0, 0, false)]))).isSome = true := by decide +kernel

/-- **Rejected**: a second `W` writer of the inlined word (the single-writer hygiene check in `inlKO`, outside the plan).
The plan alone accepts the list; `inlKO` rejects it. -/
example : (plan (es1 ++ [mk 3 2 1 1]) tS [(0, 1, false)]).isSome = true := by decide +kernel
example : (V.inlKO (tLi [(1, 1, false)]) ((tEnts0 ++ [mk 3 2 1 1]).map V.keyE).toArray).isNone = true := by
  decide +kernel
example : (V.inlKO (tLi [(1, 1, false)]) (tEnts0.map V.keyE).toArray).map (·.toList) =
    some (tEnts1.map V.keyE) := by decide +kernel

/-! ### `inlGuardB`, one control per protected class (B-R1, A-N1(c))

`gLay2`: input `K` cells `0..5` at words `10..15`; one block whose `K` writer is an alias of cell `1` (word `11`)
and whose `E` writer loads cell `3` (word `13`); `gQ`'s `readd` reads cell `2` (word `12`); an auxiliary row reads
word `5` and cell `4` (word `14`). Word `15` (cell `5`) is read by no protected reader. -/

def gLay2 (inl : List (ℕ × ℕ × Bool)) : Lay :=
  { nInK := 6, nInE := 0, inp := [⟨.K, 0, 6, [10], 1, []⟩], dense := [],
    blocks := [⟨[], 100, 100, 1, 1, [.alias [1]], [.load [⟨.K, 3, []⟩, ⟨.K, 3, []⟩, ⟨.K, 3, []⟩]], [], [], []⟩],
    aux := [⟨0, [⟨[(2, .word 5 1, 1), (2, .cell ⟨.K, 4, []⟩, 1)]⟩]⟩], xs := [], one := 0, yregs := [], inl := inl }

example : inlGuardB gQ (gLay2 [(0, 11, false)]) = false := by decide +kernel  -- alias target
example : inlGuardB gQ (gLay2 [(0, 12, false)]) = false := by decide +kernel  -- readd operand
example : inlGuardB gQ (gLay2 [(0, 13, false)]) = false := by decide +kernel  -- load operand
example : inlGuardB gQ (gLay2 [(0, 14, false)]) = false := by decide +kernel  -- aux cell operand
example : inlGuardB gQ (gLay2 [(0, 5, false)]) = false := by decide +kernel   -- aux word operand
example : inlGuardB gQ (gLay2 [(0, 0, false)]) = false := by decide +kernel   -- word 0
example : inlGuardB gQ (gLay2 [(0, 15, false)]) = true := by decide +kernel   -- free word
example : inlGuardB gQ (gLay2 [(0, 15, false), (1, 16, true)]) = true := by decide +kernel

/-! ### The packed inline set (`Lvm6InlData`): round trip on a toy string (`tools/inlpack.py`) -/

/-- `inlpack.py`'s encoding of `[(5, 10, 0), (3, 12, 1), (300, 7, 0)]`. -/
example : Lvm6.LayData.inlOfHex "030a280309d20412" = some [(5, 10, false), (3, 12, true), (300, 7, false)] := by
  decide +kernel
example : Lvm6.LayData.inlOfHex "00" = some [] := by decide +kernel
/-- Malformed: odd length, short, trailing bytes, not hex. -/
example : Lvm6.LayData.inlOfHex "030" = none := by decide +kernel
example : Lvm6.LayData.inlOfHex "030a28" = none := by decide +kernel
example : Lvm6.LayData.inlOfHex "0000" = none := by decide +kernel
example : Lvm6.LayData.inlOfHex "zz" = none := by decide +kernel
/-- Malformed: a negative running position (one item, first slot delta `−1`; round 2, B-N3). -/
example : Lvm6.LayData.inlOfHex "010100" = none := by decide +kernel
/-- Malformed: a negative running word position (slot delta `0`, word delta `−1`; review-F N6). -/
example : Lvm6.LayData.inlOfHex "010002" = none := by decide +kernel

/-! ### `inlGuardB` at a second iteration (review-F N6)

`gLay3`: input `K` cells `0..7` at words `10..17`. `gQ3`'s block has two iterations (`dims = [1]`) and a `readd`
on cell `0 + j` (words `10`, `11`); the layout's block loads cell `2 + j` (words `12`, `13`); an auxiliary block
of two iterations (`l = 1`) reads word `5 + j` and cell `4 + j` (words `14`, `15`). Each protected word at
iteration `1` is rejected; word `16` is free. -/

def gQ3 : Program := ⟨8, 0, [⟨[1], [⟨.readd 0 0, .K, [⟨.K, 0, [1]⟩]⟩]⟩], []⟩

def gLay3 (inl : List (ℕ × ℕ × Bool)) : Lay :=
  { nInK := 8, nInE := 0, inp := [⟨.K, 0, 8, [10], 1, []⟩], dense := [],
    blocks := [⟨[1], 100, 100, 1, 1, [.slot 0], [.load [⟨.K, 2, [1]⟩]], [], [], []⟩],
    aux := [⟨1, [⟨[(2, .word 5 1, 1), (2, .cell ⟨.K, 4, [1]⟩, 1)]⟩]⟩], xs := [], one := 0, yregs := [], inl := inl }

example : inlGuardB gQ3 (gLay3 [(0, 11, false)]) = false := by decide +kernel  -- readd operand, iteration 1
example : inlGuardB gQ3 (gLay3 [(0, 13, false)]) = false := by decide +kernel  -- load operand, iteration 1
example : inlGuardB gQ3 (gLay3 [(0, 6, false)]) = false := by decide +kernel   -- aux word, iteration 1
example : inlGuardB gQ3 (gLay3 [(0, 15, false)]) = false := by decide +kernel  -- aux cell, iteration 1
example : inlGuardB gQ3 (gLay3 [(0, 16, false)]) = true := by decide +kernel   -- free word

/-! ### Plan rejections that only proofs covered (review-F N11) -/

/-- Rejected: the word occurs twice in its row (`defLimb` needs one occurrence). -/
example : (plan [mk 2 0 1 1, mk 3 0 1 1, mk 2 0 2 1] tS [(0, 1, false)]).isNone = true := by decide +kernel
/-- Rejected: the row has a `B` entry (`rowOk`: `D`/`W` entries only). -/
example : (plan [mk 2 0 1 1, mk 1 0 2 1] tS [(0, 1, false)]).isNone = true := by decide +kernel

/-! ### Honest-witness completeness (review-F N8, `Lvm6InlineHonest`) on `es1` -/

/-- The honest witness `zH false` satisfies `es1`'s relation at every slot. -/
theorem es1_zH : RelL es1 (zH false) := by
  intro x
  rcases x with _ | _ | x
  · decide +kernel
  · decide +kernel
  · simp [relL, matL, es1, mk]

/-- So it satisfies the inlined relation, and its extension is itself. -/
example : RelL (inlineEnts es1 tS [(0, 1, false)]) (zH false) := inlineEnts_honest _ _ _ _ es1_zH
example : extendE es1 tS [(0, 1, false)] (zH false) = zH false := extendE_honest _ _ _ _ es1_zH
/-- The garbage vector is not honest (the theorem does not apply to it; it passes the inlined relation anyway). -/
example : relL es1 (zH true) 0 ≠ 0 := by decide +kernel

end Lvm6.InlTest
