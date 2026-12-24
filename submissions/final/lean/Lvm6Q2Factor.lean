-- New for H6 (shape B): the doubled typed circuit `Q2 = Q ⊕ Q` and its `Φ` factor lemma. Copy A keeps `Q`'s
-- entries, copy B's are `(o, x + 2^20, y + 2^21, c)`; on the 45-variable cube (matrix 2 bits, slot 21 bits, word
-- 22 bits) `Φ_Q2 (κ ++ r_x ++ [t_x] ++ r_y ++ [t_y]) = [(1 + t_x)(1 + t_y) + t_x t_y] · Φ_Q (κ ++ r_x ++ r_y)`
-- (characteristic 2: `1 − t = 1 + t`). So V evaluates `Φ_Q` once (H6-LOG Stage 0 G1).
import PackedBundle0197

/-!
# `Q2 = Q ⊕ Q` and `Φ_{Q2} = [(1+t_x)(1+t_y) + t_x t_y]·Φ_Q`

* `copyB e`: an entry moved to the second copy (`x + 2^xVars`, `y + 2^yVars`).
* `entsQ2 es = es ++ es.map copyB`; `idxQ2 e = o + 4·(x + 2^(xVars+1)·y)` (one more slot bit and one more word bit).
* `PhiQ2FE es pt`, `PhiQ2E Q lay pt`: `Φ` of the doubled entries (45 variables, the deployed order
  `κ ++ r_x ++ [t_x] ++ r_y ++ [t_y]`).
* **`phiQ2_factor`** (at `FE2`, any entry list in range), **`PhiQ2FE_factor`** (at `Q`'s entries),
  **`PhiQ2E_factor`** (over `E2`).
* `facQ2_char2`: the factor is `1 + t_x + t_y`.

The range hypothesis `EntsIn` (every entry has `x < 2^20`, `y < 2^21`; `o < 4` holds by `entsE`'s filter) is the
typed layout's own bound; it is an explicit premise here.
-/

set_option autoImplicit false

namespace Lvm6.Q2

open LeanVM.Parameters Lvm Lvm.Typed Lvm.E2V Lvm.Loop
open Lvm6.Ty (entsE PhiQFE PhiQE)

/-- An entry of copy B: slot `x + 2^20`, word `y + 2^21`. -/
def copyB (e : EntT) : EntT := ⟨e.o, e.x + 2 ^ xVars, e.y + 2 ^ yVars, e.c⟩

/-- **Two-circuit combined entries**: copy 0 (`es0`) then copy 1 (`es1` shifted by `copyB`). -/
def entsTwo (es0 es1 : List EntT) : List EntT := es0 ++ es1.map copyB

/-- **The doubled entries**: copy A then copy B. -/
def entsQ2 (es : List EntT) : List EntT := entsTwo es es

/-- An entry's index on `Φ_{Q2}`'s 45-variable cube: matrix (2 bits), slot (21 bits), word (22 bits). -/
def idxQ2 (e : EntT) : ℕ := e.o + 4 * (e.x + 2 ^ (xVars + 1) * e.y)

/-- `Φ` of two combined circuits' entries, at a point of 45 coordinates. -/
def PhiTwoFE (es0 es1 : List EntT) (pt : List FE2) : FE2 :=
  (entsTwo es0 es1).foldr (fun e acc ↦ e.c * eqWT pt (idxQ2 e) + acc) 0

/-- **`Φ_{two}` over `E2`** (45 variables). -/
def PhiTwoE (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (pt : List E2) : E2 :=
  FE2.toE2 (PhiTwoFE (entsE Q0 lay0) (entsE Q1 lay1) (pt.map ofE2))

/-- `Φ` of the doubled entries, at a point of 45 coordinates. -/
def PhiQ2FE (es : List EntT) (pt : List FE2) : FE2 := PhiTwoFE es es pt

/-- **`Φ_{Q2}` over `E2`** (45 variables). -/
def PhiQ2E (Q : Program) (lay : Lay) (pt : List E2) : E2 := PhiTwoE Q lay Q lay pt

/-- Copy-0 selector factor `(1 + t_x)(1 + t_y) = eq([t_x], 0) · eq([t_y], 0)`. -/
def fac0 {F : Type} [Field F] (tx ty : F) : F := (1 + tx) * (1 + ty)

/-- Copy-1 selector factor `t_x · t_y = eq([t_x], 1) · eq([t_y], 1)`. -/
def fac1 {F : Type} [Field F] (tx ty : F) : F := tx * ty

/-- The copy factor `(1 + t_x)(1 + t_y) + t_x t_y` (`eq((t_x, t_y), (0,0)) + eq((t_x, t_y), (1,1))`). -/
def facQ2 {F : Type} [Field F] (tx ty : F) : F := fac0 tx ty + fac1 tx ty

/-- The entries lie in `Q`'s cube: matrix `< 4`, slot `< 2^20`, word `< 2^21`. -/
def EntsIn (es : List EntT) : Prop := ∀ e ∈ es, e.o < 4 ∧ e.x < 2 ^ xVars ∧ e.y < 2 ^ yVars

/-! ## The algebra -/

section Alg

variable {F : Type} [Field F]

/-- A point split in two at an index split in two. -/
theorem eqAtF_split2 (a b : List F) {u : ℕ} (hu : u < 2 ^ a.length) (v : ℕ) :
    eqAtF (a ++ b) (u + 2 ^ a.length * v) = eqAtF a u * eqAtF b v := by
  rw [eqAtF_append, eqAtF_mod a (u + _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hu, zero_add]

theorem eqAtF_single (t : F) (b : ℕ) (hb : b < 2) : eqAtF [t] b = if b = 1 then t else 1 + t := by
  interval_cases b <;> simp [eqAtF_succ]

/-- **One entry's weight**: copy `b ∈ {0, 1}` of an entry in range, at the 45-variable point. -/
theorem eqAtF_copy (κx ry : List F) (tx ty : F) (hκx : κx.length = 22) (hry : ry.length = 21)
    {o x y : ℕ} (ho : o < 4) (hx : x < 2 ^ 20) (hy : y < 2 ^ 21) (b : ℕ) (hb : b < 2) :
    eqAtF (κx ++ [tx] ++ ry ++ [ty]) (o + 4 * (x + 2 ^ 20 * b + 2 ^ 21 * (y + 2 ^ 21 * b))) =
      eqAtF (κx ++ ry) (o + 4 * (x + 2 ^ 20 * y)) * (eqAtF [tx] b * eqAtF [ty] b) := by
  have hu : o + 4 * x < 2 ^ κx.length := by rw [hκx]; omega
  have e1 : o + 4 * (x + 2 ^ 20 * b + 2 ^ 21 * (y + 2 ^ 21 * b)) =
      (o + 4 * x) + 2 ^ κx.length * (b + 2 ^ [tx].length * (y + 2 ^ ry.length * b)) := by
    rw [hκx, hry]; simp only [List.length_singleton]; ring
  have e2 : o + 4 * (x + 2 ^ 20 * y) = (o + 4 * x) + 2 ^ κx.length * y := by rw [hκx]; ring
  rw [e1, e2, List.append_assoc, List.append_assoc, eqAtF_split2 _ _ hu, eqAtF_split2 _ _ hu,
    eqAtF_split2 [tx] _ (by simpa using hb), eqAtF_split2 ry _ (by rw [hry]; exact hy)]
  ring

/-- Copy-0 and copy-1 `eq` factors. -/
theorem eq_fac0 (tx ty : F) : eqAtF [tx] 0 * eqAtF [ty] 0 = fac0 tx ty := by
  simp [eqAtF_succ, fac0]

theorem eq_fac1 (tx ty : F) : eqAtF [tx] 1 * eqAtF [ty] 1 = fac1 tx ty := by
  simp [eqAtF_succ, fac1]

/-- Two copies' weights add to the factor. -/
theorem copies_sum (tx ty : F) : eqAtF [tx] 0 * eqAtF [ty] 0 + eqAtF [tx] 1 * eqAtF [ty] 1 = facQ2 tx ty := by
  simp [eqAtF_succ, facQ2, fac0, fac1]

/-- In characteristic 2 the factor is `1 + t_x + t_y`. -/
theorem facQ2_char2 [CharP F 2] (tx ty : F) : facQ2 tx ty = 1 + tx + ty := by
  unfold facQ2 fac0 fac1
  linear_combination (tx * ty) * CharTwo.two_eq_zero (R := F)

end Alg

/-! ## The factor lemma -/

theorem eqWT_copyA (κx ry : List FE2) (tx ty : FE2) (hκx : κx.length = 22) (hry : ry.length = 21) (e : EntT)
    (he : e.o < 4 ∧ e.x < 2 ^ xVars ∧ e.y < 2 ^ yVars) :
    eqWT (κx ++ [tx] ++ ry ++ [ty]) (idxQ2 e) =
      eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) * (eqAtF [tx] 0 * eqAtF [ty] 0) := by
  have e1 : idxQ2 e = e.o + 4 * (e.x + 2 ^ 20 * 0 + 2 ^ 21 * (e.y + 2 ^ 21 * 0)) := by
    unfold idxQ2; simp only [xVars]; ring
  have e2 : Lvm6.Ty.EntT.idxE e = e.o + 4 * (e.x + 2 ^ 20 * e.y) := by
    unfold Lvm6.Ty.EntT.idxE; simp only [xVars]
  rw [Lvm6.V.eqWT_eq, Lvm6.V.eqWT_eq, e1, e2,
    eqAtF_copy κx ry tx ty hκx hry he.1 he.2.1 he.2.2 0 (by norm_num)]

theorem eqWT_copyB (κx ry : List FE2) (tx ty : FE2) (hκx : κx.length = 22) (hry : ry.length = 21) (e : EntT)
    (he : e.o < 4 ∧ e.x < 2 ^ xVars ∧ e.y < 2 ^ yVars) :
    eqWT (κx ++ [tx] ++ ry ++ [ty]) (idxQ2 (copyB e)) =
      eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) * (eqAtF [tx] 1 * eqAtF [ty] 1) := by
  have e1 : idxQ2 (copyB e) = e.o + 4 * (e.x + 2 ^ 20 * 1 + 2 ^ 21 * (e.y + 2 ^ 21 * 1)) := by
    unfold idxQ2 copyB; simp only [xVars, yVars]; ring
  have e2 : Lvm6.Ty.EntT.idxE e = e.o + 4 * (e.x + 2 ^ 20 * e.y) := by
    unfold Lvm6.Ty.EntT.idxE; simp only [xVars]
  rw [Lvm6.V.eqWT_eq, Lvm6.V.eqWT_eq, e1, e2,
    eqAtF_copy κx ry tx ty hκx hry he.1 he.2.1 he.2.2 1 (by norm_num)]

private theorem foldr_eq_sum {α : Type} (g : α → FE2) (l : List α) :
    l.foldr (fun e acc ↦ g e + acc) 0 = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **Two-circuit factor lemma**: `Φ_{two}(es0, es1)` at `κx ++ [tx] ++ ry ++ [ty]` splits into
`fac0 tx ty · Φ(es0) + fac1 tx ty · Φ(es1)`. -/
theorem phiTwo_factor (es0 es1 : List EntT) (h0 : EntsIn es0) (h1 : EntsIn es1)
    (κx ry : List FE2) (tx ty : FE2) (hκx : κx.length = 22) (hry : ry.length = 21) :
    PhiTwoFE es0 es1 (κx ++ [tx] ++ ry ++ [ty]) =
      fac0 tx ty * es0.foldr (fun e acc ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) + acc) 0 +
      fac1 tx ty * es1.foldr (fun e acc ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) + acc) 0 := by
  unfold PhiTwoFE entsTwo
  rw [foldr_eq_sum, foldr_eq_sum, foldr_eq_sum, List.map_append, List.sum_append, List.map_map]
  have hA : (es0.map fun e ↦ e.c * eqWT (κx ++ [tx] ++ ry ++ [ty]) (idxQ2 e)).sum =
      fac0 tx ty * (es0.map fun e ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e)).sum := by
    rw [mul_comm, ← List.sum_map_mul_right, ← eq_fac0]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    rw [eqWT_copyA κx ry tx ty hκx hry e (h0 e he), mul_assoc]
  have hB : (es1.map ((fun e ↦ e.c * eqWT (κx ++ [tx] ++ ry ++ [ty]) (idxQ2 e)) ∘ copyB)).sum =
      fac1 tx ty * (es1.map fun e ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e)).sum := by
    rw [mul_comm, ← List.sum_map_mul_right, ← eq_fac1]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    simp only [Function.comp_apply]
    rw [show (copyB e).c = e.c from rfl, eqWT_copyB κx ry tx ty hκx hry e (h1 e he), mul_assoc]
  rw [hA, hB]

theorem PhiTwoFE_factor (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : EntsIn (entsE Q0 lay0)) (h1 : EntsIn (entsE Q1 lay1))
    (κx ry : List FE2) (tx ty : FE2) (hκx : κx.length = 22) (hry : ry.length = 21) :
    PhiTwoFE (entsE Q0 lay0) (entsE Q1 lay1) (κx ++ [tx] ++ ry ++ [ty]) =
      fac0 tx ty * PhiQFE Q0 lay0 (κx ++ ry) + fac1 tx ty * PhiQFE Q1 lay1 (κx ++ ry) :=
  phiTwo_factor _ _ h0 h1 κx ry tx ty hκx hry

theorem PhiTwoE_factor (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : EntsIn (entsE Q0 lay0)) (h1 : EntsIn (entsE Q1 lay1))
    (κx ry : List E2) (tx ty : E2) (hκx : κx.length = 22) (hry : ry.length = 21) :
    PhiTwoE Q0 lay0 Q1 lay1 (κx ++ [tx] ++ ry ++ [ty]) =
      fac0 tx ty * PhiQE Q0 lay0 (κx ++ ry) + fac1 tx ty * PhiQE Q1 lay1 (κx ++ ry) := by
  unfold PhiTwoE PhiQE
  have hm : (κx ++ [tx] ++ ry ++ [ty]).map ofE2 = κx.map ofE2 ++ [ofE2 tx] ++ ry.map ofE2 ++ [ofE2 ty] := by
    simp
  have h := PhiTwoFE_factor Q0 lay0 Q1 lay1 h0 h1 (κx.map ofE2) (ry.map ofE2) (ofE2 tx) (ofE2 ty)
    (by simp [hκx]) (by simp [hry])
  have hr : ∀ y : E2, Lvm.FE2.toE2 (ofE2 y) = y := fun y ↦ Lvm.FE2.toE2_ofE2 y
  have hf0 : Lvm.FE2.toE2 (fac0 (ofE2 tx) (ofE2 ty)) = fac0 tx ty := by
    unfold fac0
    rw [← Lvm.FE2.ringEquivE2_apply, map_mul, map_add, map_add, map_one,
      Lvm.FE2.ringEquivE2_apply, Lvm.FE2.ringEquivE2_apply, hr, hr]
  have hf1 : Lvm.FE2.toE2 (fac1 (ofE2 tx) (ofE2 ty)) = fac1 tx ty := by
    unfold fac1
    rw [← Lvm.FE2.ringEquivE2_apply, map_mul, Lvm.FE2.ringEquivE2_apply, Lvm.FE2.ringEquivE2_apply, hr, hr]
  rw [hm, h, List.map_append, ← Lvm.FE2.ringEquivE2_apply, map_add, map_mul, map_mul,
    Lvm.FE2.ringEquivE2_apply, Lvm.FE2.ringEquivE2_apply, Lvm.FE2.ringEquivE2_apply, Lvm.FE2.ringEquivE2_apply,
    hf0, hf1]

/-- **The factor lemma** (any entries in range): `Φ` of the doubled entries at `κx ++ [t_x] ++ r_y ++ [t_y]` is
the factor times `Φ` of the entries at `κx ++ r_y` (`κx = κ ++ r_x`, 22 coordinates; `r_y`, 21). -/
theorem phiQ2_factor (es : List EntT) (hes : EntsIn es) (κx ry : List FE2) (tx ty : FE2)
    (hκx : κx.length = 22) (hry : ry.length = 21) :
    PhiQ2FE es (κx ++ [tx] ++ ry ++ [ty]) =
      facQ2 tx ty * es.foldr (fun e acc ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) + acc) 0 := by
  rw [PhiQ2FE, phiTwo_factor es es hes hes κx ry tx ty hκx hry, ← add_mul, facQ2]

/-- **At `Q`'s entries** (`Lvm6.Ty.PhiQFE`, the 43-variable `Φ_Q`). -/
theorem PhiQ2FE_factor (Q : Program) (lay : Lay) (hin : EntsIn (entsE Q lay)) (κx ry : List FE2) (tx ty : FE2)
    (hκx : κx.length = 22) (hry : ry.length = 21) :
    PhiQ2FE (entsE Q lay) (κx ++ [tx] ++ ry ++ [ty]) = facQ2 tx ty * PhiQFE Q lay (κx ++ ry) :=
  phiQ2_factor _ hin κx ry tx ty hκx hry

/-- **Over `E2`**: `Φ_{Q2}(κx ++ [t_x] ++ r_y ++ [t_y]) = facQ2 t_x t_y · Φ_Q(κx ++ r_y)`. -/
theorem PhiQ2E_factor (Q : Program) (lay : Lay) (hin : EntsIn (entsE Q lay)) (κx ry : List E2) (tx ty : E2)
    (hκx : κx.length = 22) (hry : ry.length = 21) :
    PhiQ2E Q lay (κx ++ [tx] ++ ry ++ [ty]) = facQ2 tx ty * PhiQE Q lay (κx ++ ry) := by
  rw [PhiQ2E, PhiTwoE_factor Q lay Q lay hin hin κx ry tx ty hκx hry, ← add_mul, facQ2]

/-- Entries of copy B are past copy A's cube in both slot and word (the two copies' cells do not meet). -/
theorem copyB_apart (e : EntT) (he : e.x < 2 ^ xVars ∧ e.y < 2 ^ yVars) :
    2 ^ xVars ≤ (copyB e).x ∧ (copyB e).x < 2 ^ (xVars + 1) ∧
      2 ^ yVars ≤ (copyB e).y ∧ (copyB e).y < 2 ^ (yVars + 1) := by
  simp only [copyB, xVars, yVars] at he ⊢; omega

end Lvm6.Q2
