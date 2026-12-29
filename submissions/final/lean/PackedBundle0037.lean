import LvmSchedule

section ScopeLvmFieldE
-- Ported from `rf-pcs` `submissions/spartan-srom/lean/SpartanSromFieldExt.lean` (branch v4/flock-pcs, last changed at
-- f07d028c), renamed `SpartanSrom.F` → `Lvm.FK`, `SpartanSrom.EF` → `Lvm.FE`. Spartan-srom's file was ported from
-- v3 `spartan-chain` to the v4 contract.

/-!
# `GF(2^192)` as a cubic extension of `FK`

`FE` is `FK[y] / (y^3 + y + 1)` with coefficients `c₀ + c₁ y + c₂ y^2`: the modulus, the
coefficient order and the byte layout of CompPoly's `BF64.Ext3` (`ext3Params`, lower
coefficients `#v[1, 1, 0]`, CompPoly `572f997`). The operations are written out for degree three:

* addition is coefficientwise;
* multiplication is three-term Karatsuba (six `FK` products) followed by the reduction
  `y^3 = y + 1`, `y^4 = y^2 + y`;
* squaring is three `FK` squarings, since squaring is additive in characteristic two;
* inversion is the adjugate of the multiplication matrix: `x * w = det` for an explicit `w`
  quadratic in the coefficients, so `x⁻¹ = w * det⁻¹`, one inversion in `FK`;
* bytes are the three coefficient encodings concatenated (CompPoly's `ByteCodec (Ext P)`).

The agreement with `Ext3` is in `LvmFieldCorrect`.
-/

namespace Lvm

/-- An element `c₀ + c₁ y + c₂ y^2` of `FK[y] / (y^3 + y + 1)`. -/
structure FE where
  /-- The constant coefficient. -/
  c₀ : FK
  /-- The coefficient of `y`. -/
  c₁ : FK
  /-- The coefficient of `y^2`. -/
  c₂ : FK
  deriving DecidableEq, Inhabited, Hashable

namespace FE

instance : Zero FE := ⟨⟨0, 0, 0⟩⟩
instance : One FE := ⟨⟨1, 0, 0⟩⟩

/-- The base field element `c` as `c + 0 y + 0 y^2`. -/
@[inline] def ofK (c : FK) : FE := ⟨c, 0, 0⟩

/-- Coefficientwise addition; it is also subtraction and negation is the identity. -/
@[inline] def add (x y : FE) : FE := ⟨x.c₀ + y.c₀, x.c₁ + y.c₁, x.c₂ + y.c₂⟩

instance : Add FE := ⟨add⟩
instance : Sub FE := ⟨add⟩
instance : Neg FE := ⟨fun x => x⟩

/-- Multiplication: Karatsuba over the three coefficients, then `y^3 = y + 1`. With
`d_k = ∑_{i + j = k} x_i y_j` the unreduced product, the result is
`(d0 + d3) + (d1 + d3 + d4) y + (d2 + d4) y^2`. -/
def mul (x y : FE) : FE :=
  let m0 := x.c₀ * y.c₀
  let m1 := x.c₁ * y.c₁
  let m2 := x.c₂ * y.c₂
  let m01 := (x.c₀ + x.c₁) * (y.c₀ + y.c₁)
  let m02 := (x.c₀ + x.c₂) * (y.c₀ + y.c₂)
  let m12 := (x.c₁ + x.c₂) * (y.c₁ + y.c₂)
  ⟨m0 + m12 + m1 + m2, m01 + m0 + m12, m02 + m0 + m1⟩

instance : Mul FE := ⟨mul⟩

/-- Multiplication by a base field element: three `FK` products. -/
@[inline] def smulBase (c : FK) (x : FE) : FE := ⟨c * x.c₀, c * x.c₁, c * x.c₂⟩

/-- Squaring: `(c₀ + c₁ y + c₂ y^2)^2 = c₀^2 + c₁^2 y^2 + c₂^2 (y^2 + y)`. -/
def sq (x : FE) : FE :=
  let s2 := FK.sq x.c₂
  ⟨FK.sq x.c₀, s2, FK.sq x.c₁ + s2⟩

/-- The adjugate column `w` of `x`: `x * w` is the base field element `normOf x`. -/
@[inline] def adj (x : FE) : FE :=
  let s1 := FK.sq x.c₁
  let s2 := FK.sq x.c₂
  ⟨FK.sq x.c₀ + s1 + s2 + x.c₁ * x.c₂, x.c₀ * x.c₁ + s2, s1 + x.c₀ * x.c₂ + s2⟩

/-- The determinant of multiplication by `x`, its norm to `FK`. -/
@[inline] def normOf (x : FE) (w : FE) : FK := x.c₀ * w.c₀ + x.c₂ * w.c₁ + x.c₁ * w.c₂

/-- The inverse, `adj x * (normOf x)⁻¹`, with `0⁻¹ = 0`. -/
def inv (x : FE) : FE :=
  let w := adj x
  smulBase (normOf x w)⁻¹ w

instance : Inv FE := ⟨inv⟩

/-- Square-and-multiply: `powGo k b e acc = acc * b ^ e` whenever `e ≤ k`. The fuel `k` makes the
recursion structural on a natural number, so the kernel evaluates powers by peeling literals
(Mathlib's `npowBinRec` recurses through `Nat.binaryRec`, which the kernel unfolds slowly). -/
def powGo : Nat → FE → Nat → FE → FE
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    if e = 0 then acc else powGo k (sq b) (e / 2) (if e % 2 = 1 then acc * b else acc)

/-- Powers by repeated squaring. -/
instance : Pow FE Nat := ⟨fun a n => powGo n a n 1⟩

/-- The generator `y` of `FE` over `FK`, a root of `y^3 + y + 1`. -/
def y : FE := ⟨0, 1, 0⟩

end FE

end Lvm

end ScopeLvmFieldE

section ScopeLvmFieldE2Fast
-- New for lvm2 S1 (E2-F, E2F-V): `E2 = K[X]/(X² + xX + 1)` on two machine words, the fast twin of
-- `LvmFieldE2`'s `E2` for V_S (the prover's `gf2_64x2.rs` `F128`). Its agreement is `LvmFieldE2Correct`.

/-!
# `E2` on machine words

`FE2` is `re + im·X` with `re, im : FK` and `X² = 1 + xX` (`x = FK.x`), the coordinates `c0`, `c1` of
the prover's `F128` (16 bytes, `re` first).

* Addition is coordinatewise `xor`.
* Multiplication is Karatsuba with three `FK` products `p0 = a0 b0`, `p1 = a1 b1`,
  `m = (a0 + a1)(b0 + b1)`: `re = p0 + p1`, `im = m + p0 + p1 + x·p1` (`gf2_64x2.rs` `mul_unreduced`
  then `reduce`, here with reduced products).
* `mulK`: the mixed product by `k ∈ K`, two products.
* Squaring: `(a0² + a1²) + x·a1²·X`. Inversion through the norm `a0² + x a0 a1 + a1²`, `0⁻¹ = 0`.
* Powers by square-and-multiply (`powGo`).
-/

namespace Lvm

/-- An element of `E2`: `re + im·X`. -/
structure FE2 where
  /-- The constant coordinate (`c0`). -/
  re : FK
  /-- The `X` coordinate (`c1`). -/
  im : FK
  deriving DecidableEq, Inhabited

namespace FE2

instance : Zero FE2 := ⟨⟨0, 0⟩⟩
instance : One FE2 := ⟨⟨1, 0⟩⟩

/-- Coordinatewise `xor`. -/
@[inline] def add (a b : FE2) : FE2 := ⟨a.re + b.re, a.im + b.im⟩

instance : Add FE2 := ⟨add⟩
instance : Sub FE2 := ⟨add⟩
instance : Neg FE2 := ⟨fun a => a⟩

/-- **Karatsuba**: three products. -/
@[inline] def mul (a b : FE2) : FE2 :=
  let p0 := a.re * b.re
  let p1 := a.im * b.im
  let m := (a.re + a.im) * (b.re + b.im)
  ⟨p0 + p1, m + p0 + p1 + FK.x * p1⟩

instance : Mul FE2 := ⟨mul⟩

/-- The mixed product by `k ∈ K`. -/
@[inline] def mulK (a : FE2) (k : FK) : FE2 := ⟨a.re * k, a.im * k⟩

/-- `K ↪ E2`. -/
@[inline] def ofK (k : FK) : FE2 := ⟨k, 0⟩

/-- Squaring: `(a0² + a1²) + x·a1²·X`. -/
@[inline] def sq (a : FE2) : FE2 :=
  let s0 := FK.sq a.re
  let s1 := FK.sq a.im
  ⟨s0 + s1, FK.x * s1⟩

/-- The inverse through the norm `N = a0² + x a0 a1 + a1²`: `(a0 + x a1)/N + (a1/N)·X`; `0⁻¹ = 0`. -/
def inv (a : FE2) : FE2 :=
  let n := (a.re * a.re + FK.x * a.re * a.im + a.im * a.im)⁻¹
  ⟨(a.re + FK.x * a.im) * n, a.im * n⟩

instance : Inv FE2 := ⟨inv⟩

/-- Square-and-multiply: `powGo k b e acc = acc * b ^ e` whenever `e ≤ k`, the fuel `k` making the
recursion structural (as `FK.powGo`). -/
def powGo : Nat → FE2 → Nat → FE2 → FE2
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    if e = 0 then acc else powGo k (sq b) (e / 2) (if e % 2 = 1 then acc * b else acc)

/-- Powers by repeated squaring. -/
instance : Pow FE2 Nat := ⟨fun a n => powGo n a n 1⟩

end FE2

end Lvm

end ScopeLvmFieldE2Fast

section ScopeLvmM3Tab
-- new for lvm (WP-9): the lvm M3 tables as computable data (no Mathlib), shared by the instance
-- (`LvmM3Inst`) and the executable verifier's decision (`LvmDecideM3Real`).

/-!
# lvm M3 tables as data

`CPoly` (monomial lists over column indices, coefficients in `Lvm.FK`), `Key` (separator, address,
value limbs), `ColSrc` (committed at an offset of `C_main`/`C_rec`, or fixed with its closed-form
extension), `Tab` (log-height, columns, constraints, reads with their count columns, seeds with their
finalize columns, degree at most two). Mathlib-free: the executable verifier builds and evaluates these.
The `M3Instance` they define is `LvmM3Inst.inst`.
-/

namespace Lvm.M3

/-- A polynomial in a table's columns: monomials, each a coefficient and the column indices it
multiplies. -/
abbrev CPoly := List (FK × List Nat)

namespace CPoly

/-- The column `i`. -/
def var (i : Nat) : CPoly := [(1, [i])]

/-- The constant `c`. -/
def const (c : FK) : CPoly := [(c, [])]

/-- Every monomial has at most two columns. -/
def Deg2 (P : CPoly) : Prop := ∀ m ∈ P, m.2.length ≤ 2

end CPoly

/-! ## Messages -/

/-- What a read or a seed names: the memory's separator, the address, the value limbs. -/
structure Key where
  /-- The domain separator (`g^3` for `K` cells, `g^4` for `E` cells). -/
  sep : FK
  /-- The address. -/
  addr : CPoly
  /-- The value limbs (one or three). -/
  val : List CPoly

/-- The polynomials of a key have degree at most two. -/
def Key.Deg2 (k : Key) : Prop := k.addr.Deg2 ∧ ∀ P ∈ k.val, P.Deg2

/-! ## Tables -/

/-- A column: committed (an aligned block of `C_main`, or of `C_rec` when `rec`), or fixed (cell
`x` is `f x`; `ev` evaluates its multilinear extension, for the executable verifier). -/
inductive ColSrc where
  | com (rec : Bool) (off : Nat)
  | fix (f : Nat → FK) (ev : List FE → FE)

/-- An lvm table. -/
structure Tab where
  /-- Log-height. -/
  τ : Nat
  /-- The columns. -/
  cols : List ColSrc
  /-- The constraints, each vanishing on every row. -/
  cons : List CPoly
  /-- The reads: a key and the read-count column. -/
  reads : List (Key × Nat)
  /-- The seeds: a key and the finalize-count column. -/
  seeds : List (Key × Nat)
  /-- Constraints and keys have degree at most two. -/
  deg : (∀ C ∈ cons, C.Deg2) ∧ (∀ r ∈ reads, r.1.Deg2) ∧ ∀ s ∈ seeds, s.1.Deg2

namespace Tab

variable (t : Tab)

/-- The width. -/
abbrev w : Nat := t.cols.length

/-- The read-count columns, those inside the width. -/
def counts : List (Fin t.w) :=
  t.reads.filterMap fun r ↦ if h : r.2 < t.w then some ⟨r.2, h⟩ else none

/-- The fixed column `i`, if column `i` is fixed. -/
def fixedOf (i : Nat) : Option (Nat → FK) :=
  match t.cols[i]? with
  | some (.fix f _) => some f
  | _ => none

end Tab

end Lvm.M3

end ScopeLvmM3Tab

section ScopeLvmE2QField
-- New for lvm2 E2F (slice S1, E2F-Q; E2AC-DES §1.2): coordinates of the front field `E2 = K[X]/(X² + xX + 1)` on
-- machine words for LoopIR's `E2` rows. The field itself is E2F-V's `FE2` (LvmFieldE2Fast, canonical per
-- E2F-LEAD 2026-11-13); its ring and the bridge to Mathlib's `E2` are LvmFieldE2Correct.

/-!
# Coordinates of `FE2`

`FE2` (E2F-V's `LvmFieldE2Fast`) is `re + im·X` with `X² = 1 + x·X`. LoopIR's `E2` rows write one coordinate each
(`coord`); `ext_coord` rebuilds a value from its two coordinates. Nothing here imports Mathlib: LoopIR's
interpreter runs this code.
-/

namespace Lvm

namespace FE2

/-- Coordinate `h` (`false`: `re`, `true`: `im`). -/
def coord (v : FE2) (h : Bool) : FK := if h then v.im else v.re

theorem add_def (a b : FE2) : a + b = ⟨a.re + b.re, a.im + b.im⟩ := rfl

@[simp] theorem coord_false (v : FE2) : v.coord false = v.re := rfl
@[simp] theorem coord_true (v : FE2) : v.coord true = v.im := rfl

theorem ext_coord {a b : FE2} (h0 : a.coord false = b.coord false) (h1 : a.coord true = b.coord true) :
    a = b := by
  cases a; cases b; simp only [coord_false, coord_true] at h0 h1; subst h0; subst h1; rfl

end FE2

end Lvm

end ScopeLvmE2QField
