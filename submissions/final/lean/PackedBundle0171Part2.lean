import PackedBundle0160Part2
import LvmFrontMech
import PackedBundle0136Part1
import Std.Data.HashMap
import Std.Data.HashSet

section ScopeLvm6NodeYRegs
-- New for lvm6 (WP NODE3, STARTUP ST-2). An interval lemma for the word sources: on pairwise disjoint regions,
-- a word inside a listed region has that region's source (`TInst6.src?`), checked once per pair of regions.

/-!
# Word sources by region (WP NODE3, STARTUP ST-2)

* **`yDisjB rs`**: every two listed regions are equal or disjoint (`|rs|²` comparisons, no word loop).
* **`src?_of_mem`**: with `yDisjB Ti.lay.yregs`, a word `y` inside a listed region `r` has `Ti.src? y = some r.src`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm.Typed
open Lvm6.Ty (TInst6)

/-- Word `y` lies in region `r`. -/
def yMem (r : YReg) (y : ℕ) : Bool := decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)

/-- Two regions are disjoint. -/
def yDisj (a b : YReg) : Bool := decide (a.base + 2 ^ a.log ≤ b.base ∨ b.base + 2 ^ b.log ≤ a.base)

/-- **Every two listed regions are equal or disjoint.** -/
def yDisjB (rs : List YReg) : Bool := rs.all fun a ↦ rs.all fun b ↦ decide (a = b) || yDisj a b

theorem yDisj_not {a b : YReg} (h : yDisj a b = true) {y : ℕ} (ha : yMem a y = true) (hb : yMem b y = true) :
    False := by
  simp only [yDisj, yMem, decide_eq_true_eq] at h ha hb
  omega

/-- **A word inside a listed region has the region's source**, on pairwise disjoint regions. -/
theorem src?_of_mem {Ti : TInst6} (hd : yDisjB Ti.lay.yregs = true) {r : YReg} (hr : r ∈ Ti.lay.yregs) {y : ℕ}
    (hy : r.base ≤ y ∧ y < r.base + 2 ^ r.log) : Ti.src? y = some r.src := by
  have hp : (fun r : YReg ↦ decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)) r = true := decide_eq_true hy
  obtain ⟨r', hr'⟩ : ∃ r', Ti.lay.yregs.find? (fun r ↦ decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)) = some r' := by
    cases h : Ti.lay.yregs.find? (fun r ↦ decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)) with
    | none => exact absurd (List.find?_eq_none.mp h r hr) (by simp [hp])
    | some r' => exact ⟨r', rfl⟩
  have hm' := List.mem_of_find?_eq_some hr'
  have hp' := List.find?_some hr'
  have he : r' = r := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hd r' hm') r hr
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with e | e
    · exact e
    · exact (yDisj_not e (a := r') (b := r) (y := y) (by simpa [yMem] using hp')
        (by simpa [yMem] using hy)).elim
  unfold TInst6.src?
  rw [hr', he]
  rfl

end Lvm6.Node.Dep

end ScopeLvm6NodeYRegs

section ScopeLvm6PhiCls
-- New for lvm6 (WP LAY): `Φ_Q`'s class table (PHI-decision R3), its start-up guard, and the cost model `phiCost`
-- that CD-8 v2 (`PhiBudget`) bounded (v4 bounds the entries only).

/-!
# The class table of `Φ_Q` and its cost

`Φ_Q(pt) = Σ_e c_e·eq(pt, o + 4(x + 2^20·y))` (`PhiQFE`). With the instance layout (`Lvm6LayI`) the entries of a
class's instances repeat: instance `j` of a class with geometry `g` holds the entries
`(o, g.xb + j·2^a + i, y, c)` of one **template** `(o, i, d, w, c)`, where `y` is
* `d = 0`: `g.yb + j·2^b + w` (a word of the same instance),
* `d = 1`: `g.yb + (j − 1)·2^b + w` (a word of the previous instance; no entry at `j = 0`),
* `d = 2`: `w` (a fixed word: the constant `1`, the gate).

Since `xb`, `yb` are aligned (`CGeom.okB`), `eq(pt, idx)` factors into the low bits (`i`, `w`), the instance bits
(`j`) and the high bits, so a class costs one pass over its template plus `O(n)` for `Σ_j eq(x_j)·eq(y_j)`.

* **`PhiCls`**: the classes (geometry and template) and the remaining entries `rest`; `PhiCls.ents` the expansion.
* **`mkCls es geo wb`**: the table of the entries `es` (merged by `(o, x, y)`): per class the template is every key
  present in a majority of its instances, the instances lacking a template key get a correcting entry in `rest`
  (characteristic 2: `c + c = 0`), every other entry is in `rest`.
* **`clsOkB T es`** (the start-up guard, untimed): the geometries are aligned, the templates fit, and the
  expansion equals `es` entry by entry after merging. Then the class evaluator's value is `PhiQFE`'s (the
  evaluator's theorem; owner TWT).
* **`phiCost T`**: the products of the class evaluator on `T` (PHI-decision §1–§2: R1's cover form with twin
  merging, R2's affine `W` rule, R3's templates); CD-8 bounds it. Calibrated against the Python model of the
  same rules on the exported table (LAY.md).

**LAY3 (PHI-decision v2, levers A2 and A3).**
* **Aligned externals** (`d = 3`): a template entry reading the word `w + j·2^s` of instance `j` (`w`'s bits
  `[s, s + ⌈log₂ n⌉)` zero), so `Σ_j eq(x_mid, j)·eq(y_[s, s+⌈log₂ n⌉), j)` is one more sum per class and stride
  and the entry is `O(1)`. `mkCls` finds them among the external entries (a majority of the instances).
* **Loop classes** (`LCls`, season 1's loop blocks, `Lvm6LayI.LGeom`): a template entry `⟨o, r, w, ss, c⟩` is the
  entries `(o, xb + r·2^l + jf, w + Σ_d ss_d·i_d, c)` for every iteration `jf` (`i = unflat dims jf`). Its kind
  (`LEnt.kind`, PHIV's encoding: the loop is a class of `2^l` one-slot instances `jf`, word `w + f·jf` for a flat
  stride `f`): **0 own** (`f = 1`, `w` aligned to `2^l`: `Σ_j eq(x_lo, j)·eq(y_lo, j) = Π_{b<l} eq(x_b, y_b)`,
  `l` products shared by all loops), **2 fixed** (`f = 0`: `Σ_j eq(x_lo, j) = 1`), **3 aligned** (`f = 2^e`,
  `e ≥ 1`, bits `[e, e + l)` of `w` clear: `Π_b eq(x_b, y_{e+b})`, `l` products per distinct `(e, l)`),
  **4 strided** (any other stride, e.g. `Q_link`'s stream reads at stride 13, or strides that are not one flat
  stride: per iteration until WP STR's carry kind; exported as `REST` lines).
  `mkCls … loops` finds the templates (an entry at iteration 0, its strides from the unit steps of each
  dimension, every iteration present with the same coefficient); every other entry of a loop's slots is `rest`.
-/

set_option autoImplicit false

namespace Lvm6.Phi

open Lvm Lvm.Loop Lvm.Typed Lvm6.LayI

/-- A template entry: matrix `o`, slot offset `i`, word kind `d` (`0` same instance, `1` previous, `2` fixed),
word `w` (offset, or the word itself at `d = 2`), coefficient `c`. -/
structure CEnt where
  o : ℕ
  i : ℕ
  d : ℕ
  w : ℕ
  c : FE2
  /-- LAY3: `log₂` of the word stride of an aligned external (`d = 3`). -/
  s : ℕ := 0
  deriving Inhabited

/-- A class: its geometry and its template. -/
structure PCls where
  g : CGeom
  tpl : List CEnt
  deriving Inhabited

end Lvm6.Phi

end ScopeLvm6PhiCls
