import Lvm6PhiStrF
import PackedBundle0224
import PackedBundle0209
import Lvm6PhBTyCheck
import Lvm6KMultiShapeB
import PackedBundle0212
import Lvm6TyStmt
import PackedBundle0205
import Lvm6WhirProg

section BroadPackedBundle0231Part1
section ScopeLvm6VPhiGK
-- New for lvm6 (WP-PHIV3, lever G): the gather kind of `Φ_Q`'s class evaluator. A loop block's entries that no
-- class or run covers (per-iteration coefficients, irregular word reads: QLT's `CONST`s, Q_sig's BITS reads) sit
-- at slots `x₀ + j` (`x₀` aligned to `2^l`, `j < 2^l`): `eq(m, x₀ + j) = eq(m_lo, j)·eq(m_hi, x₀ / 2^l)`, the low
-- factor off the shared slot kernel. Per row two products, per high-word group one, per word (column) one, per line
-- one more at a coefficient `≠ 1` (PHIV4). Flat layout: groups, columns and lines are offset ranges into scalar
-- arrays; coefficients are indices into a table of the distinct ones.

/-!
# The gather kind

* **`GK`** (`l`; rows `(x₀, o, g₀, g₁)` with groups `[g₀, g₁)`; group `h`: high word `gh[h]`, columns
  `[go[h], go[h+1])`; column `c`: low word `cw[c]`, lines `[co[c], co[c+1])`; line `t`: slot offset `lj[t]`,
  coefficient index `lk[t]` into the packed table `cv` (`rdE`; `0`: the coefficient `1`)), **`GK.ents`** (line
  `(coef t, o, x₀ + lj[t], cw[c] + 2^11·gh[h])`), **`GK.okB`** (start-up: `l ≤ 20`, `x₀` aligned, `cw < 2^11`,
  every line's `lj < 2^l`).
* `goSum` (a sum over an index range, `goSum_eq`); **`GK.valW`** (weights `fa`, `xlo = eq(m.take l, ·)`,
  `xhi = eq(m.drop l, ·)`, `ylo = eq(b.take 11, ·)`, `yhi = eq(b.drop 11, ·)`): per row
  `fa(o)·xhi(x₀/2^l)·Σ_h yhi(gh[h])·Σ_c ylo(cw[c])·Σ_t coef t·xlo(lj[t])`; **`GK.valW_eq`**: the sum of the
  entries' `qv`. PHIV4: a column costs one product (was two: `eq(b, y)` and the column sum), a group one.
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- `acc + Σ_{a ≤ i < b} f i`. -/
@[specialize] def goSum (f : ℕ → FE2) (a b : ℕ) (acc : FE2) : FE2 :=
  if a < b then goSum f (a + 1) b (acc + f a) else acc
termination_by b - a

theorem goSum_eq (f : ℕ → FE2) (b : ℕ) : ∀ (d a : ℕ) (acc : FE2), b - a = d →
    goSum f a b acc = acc + ((List.range' a (b - a)).map f).sum
  | 0, a, acc, hd => by
    rw [goSum, if_neg (by omega), hd]; simp
  | d + 1, a, acc, hd => by
    rw [goSum, if_pos (by omega), goSum_eq f b d (a + 1) _ (by omega),
      show b - a = (b - (a + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons, add_assoc]

/-- PHIV5: `c·v` by the coefficient's shape: `1` free, `X` a shift (`mX`), `c ∈ K` two `K` products (`mK`), else
three. -/
@[inline] def cmulK (c v : FE2) : FE2 :=
  if c.im.val = 0 then (if c.re.val = 1 then v else KT.mK v c.re)
  else if c.re.val = 0 ∧ c.im.val = 1 then KT.mX v else mulE c v

theorem cmulK_eq (c v : FE2) : cmulK c v = c * v := by
  obtain ⟨⟨r⟩, ⟨i⟩⟩ := c
  unfold cmulK
  dsimp only
  split
  · rename_i hi
    subst hi
    split
    · rename_i hr
      subst hr
      exact (one_mul v).symm
    · rw [KT.mK_eq, mul_comm]
      rfl
  · split
    · rename_i hx
      obtain ⟨rfl, rfl⟩ := hx
      exact KT.mX_eq v
    · exact mulE_eq _ _

/-- A little-endian word at byte `o` (`0` past the end). -/
@[inline] def rd64 (a : ByteArray) (o : ℕ) : UInt64 :=
  if h : o + 8 ≤ a.size then
    a[o].toUInt64 ||| (a[o + 1].toUInt64 <<< 8) ||| (a[o + 2].toUInt64 <<< 16) ||| (a[o + 3].toUInt64 <<< 24) |||
      (a[o + 4].toUInt64 <<< 32) ||| (a[o + 5].toUInt64 <<< 40) ||| (a[o + 6].toUInt64 <<< 48) |||
      (a[o + 7].toUInt64 <<< 56)
  else 0

/-- Entry `k` of a packed table: sixteen bytes, `re` first (a contiguous table: no pointer per entry). -/
@[inline] def rdE (a : ByteArray) (k : ℕ) : FE2 := ⟨⟨rd64 a (16 * k)⟩, ⟨rd64 a (16 * k + 8)⟩⟩

/-- **A gather kind** (PHIV4: words split, columns grouped by their high word, coefficients by index): rows
`(x₀, o, g₀, g₁)` own the groups `[g₀, g₁)`; group `h` has the high word `gh[h]` and the columns `[go[h], go[h+1])`;
column `c` reads the word `cw[c] + 2^11·gh[h]` on its lines `[co[c], co[c+1])`; line `t` sits at the slot
`x₀ + lj[t]` with the coefficient `coef t` (`lk[t] = 0`: `1`, else entry `lk[t] − 1` of the packed table `cv`). -/
structure GK where
  l : ℕ
  rows : Array (ℕ × ℕ × ℕ × ℕ)
  gh : Array ℕ
  go : Array ℕ
  cw : Array ℕ
  co : Array ℕ
  lj : Array ℕ
  lk : Array ℕ
  cv : ByteArray
  deriving Inhabited

/-- Line `t`'s coefficient. -/
def GK.coef (g : GK) (t : ℕ) : FE2 := if g.lk.getD t 0 = 0 then 1 else rdE g.cv (g.lk.getD t 0 - 1)

/-- `coef t · v`, no product at index `0`. -/
@[inline] def GK.cmul (g : GK) (t : ℕ) (v : FE2) : FE2 :=
  let k := g.lk.getD t 0
  if k = 0 then v else cmulK (rdE g.cv (k - 1)) v

theorem GK.cmul_eq (g : GK) (t : ℕ) (v : FE2) : g.cmul t v = g.coef t * v := by
  unfold GK.cmul GK.coef
  by_cases h : g.lk.getD t 0 = 0
  · simp [h]
  · simp only [h, ↓reduceIte, cmulK_eq]

/-- The index range `[a[i], a[i+1])`. -/
def rg (a : Array ℕ) (i : ℕ) : List ℕ := List.range' (a.getD i 0) (a.getD (i + 1) 0 - a.getD i 0)

/-- **Its entries.** -/
def GK.ents (g : GK) : List Q4 :=
  g.rows.toList.flatMap fun r => (List.range' r.2.2.1 (r.2.2.2 - r.2.2.1)).flatMap fun h =>
    (rg g.go h).flatMap fun c => (rg g.co c).map fun t =>
      (g.coef t, r.2.1, r.1 + g.lj.getD t 0, g.cw.getD c 0 + 2 ^ 11 * g.gh.getD h 0)

/-- **Its start-up check**: the base slots aligned, every column's low word below `2^11`, every line's slot
offset below `2^l`. -/
def GK.okB (g : GK) : Bool :=
  decide (g.l ≤ 20) &&
  let limit := 2 ^ g.l
  g.rows.toList.all fun r => r.1 % limit == 0 &&
    (List.range' r.2.2.1 (r.2.2.2 - r.2.2.1)).all fun h => (rg g.go h).all fun c =>
      decide (g.cw.getD c 0 < 2 ^ 11) && (rg g.co c).all fun t => decide (g.lj.getD t 0 < limit)

/-- **Its value** with its weights (`xlo`, `xhi`: slot bits below and from `l`; `ylo`, `yhi`: word bits below and
from `11`): per row `fa(o)·xhi(x₀/2^l)·Σ_h yhi(gh[h])·Σ_c ylo(cw[c])·Σ_t coef t·xlo(lj[t])`: one product a column,
one a group, one a line at an index `≠ 0`. -/
@[specialize] def GK.valW (g : GK) (fa xlo xhi ylo yhi : ℕ → FE2) : FE2 :=
  g.rows.foldl (fun s r => s + mulE (mulE (fa r.2.1) (xhi (r.1 / 2 ^ g.l)))
    (goSum (fun h => mulE (yhi (g.gh.getD h 0))
      (goSum (fun c => mulE (ylo (g.cw.getD c 0))
        (goSum (fun t => g.cmul t (xlo (g.lj.getD t 0))) (g.co.getD c 0) (g.co.getD (c + 1) 0) 0))
        (g.go.getD h 0) (g.go.getD (h + 1) 0) 0))
      r.2.2.1 r.2.2.2 0)) 0

/-- **The gather kind is the sum of its entries.** -/
theorem GK.valW_eq (g : GK) (hok : g.okB = true) (fa : ℕ → FE2) (m b : List FE2) (hm : m.length = 20)
    (hb : b.length = 21) (xlo xhi ylo yhi : ℕ → FE2) (hlo : ∀ j, xlo j = eqAtF (m.take g.l) j)
    (hhi : ∀ v, xhi v = eqAtF (m.drop g.l) v) (hylo : ∀ w, w < 2 ^ 11 → ylo w = eqAtF (b.take 11) w)
    (hyhi : ∀ v, yhi v = eqAtF (b.drop 11) v) :
    g.valW fa xlo xhi ylo yhi = (g.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  simp only [GK.okB, rg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
  obtain ⟨hl, hrows⟩ := hok
  unfold GK.valW GK.ents rg
  rw [← Array.foldl_toList, foldl_add_eq, zero_add, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  obtain ⟨hx, hhs⟩ := hrows r hr
  rw [goSum_eq _ _ _ _ _ rfl, zero_add, sum_map_flatMap, mulE_eq, mulE_eq, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
  rw [goSum_eq _ _ _ _ _ rfl, zero_add, sum_map_flatMap, mulE_eq, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  obtain ⟨hw, hcs⟩ := hhs h hh c hc
  rw [goSum_eq _ _ _ _ _ rfl, zero_add, mulE_eq, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have hj := hcs t ht
  have h1 : (r.1 + g.lj.getD t 0) % 2 ^ g.l = g.lj.getD t 0 := by
    rw [Nat.add_mod, hx, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  have h2 : (r.1 + g.lj.getD t 0) / 2 ^ g.l = r.1 / 2 ^ g.l := by
    obtain ⟨q, hq⟩ : 2 ^ g.l ∣ r.1 := Nat.dvd_of_mod_eq_zero hx
    rw [hq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hj, add_zero, Nat.mul_div_cancel_left _ (by positivity)]
  have hx' : eqAtF m (r.1 + g.lj.getD t 0) =
      eqAtF (m.take g.l) (g.lj.getD t 0) * eqAtF (m.drop g.l) (r.1 / 2 ^ g.l) := by
    rw [← eq_ysplit m g.l (r.1 + g.lj.getD t 0) (by omega), h1, h2]
  have hy' := eq_split b 11 (g.cw.getD c 0) (g.gh.getD h 0) (by omega) hw
  simp only [Function.comp_apply, GK.cmul_eq, qv, hlo, hhi, hylo _ hw, hyhi, hx', hy']
  ring

end Lvm6.V

end ScopeLvm6VPhiGK

section ScopeLvm6QCFinV
-- New for lvm6 (WP CC8, second slice). The `Ŵ` cells shared between a level's values and its glue
-- (PHI-decision §3.2: no second `W_i(a)` chain), and the claim chain `gluedC` that feeds the final
-- level's claim cell. Statements first (frozen before the proofs), then the gadgets.

/-!
# Shared `Ŵ` cells and the claim chain (CC8, second slice)

**Statements** (Category A, CC8):
* `WsRep M ps wss n`: the cells `wss` hold `Ŵ_i(K(x))`, `i < n`, for each position cell `x` of `ps`.
* `ValsWAt c M vals n G`: `ValsAt`'s values, and `WsRep` of the second output.
* **`LevelHarWStmt L G n`** (CC-4 with the shared cells): `G posG valsGW g ℓ lev wdI lvN a gate`
  re-executes `levelP`; Rep: `LevelRep` and `WsRep` of the positions' `Ŵ` cells.
* **`WGlueWStmt G`** (CC-8g with the shared cells): the glue step reads `Ŵ` cells `wss` (`n ≥ ko + 1`)
  on memories where `WsRep M oc.ps wss n` holds, instead of calling a `Ŵ` gadget.
* **`ClaimGlueStmt G`** (CC-8c): from cells of a level's claim, rounds and interface, the next
  level's claim `gluedC (foldsC ℓ rs σ) y λ c`.

**Gadgets and proofs**: `valAtW` (CCV's `valAt`, handing out its `Ŵ_i(a)` cells), `valsGenW`,
`valsGenW_ok`; `levelGenW`, **`levelHarW`**; `colsGW`, `glueGW`, **`glueHarW`**; `psumG`,
`claimGlueG`, **`claimGlueHar`**. Each gadget is one call per instance, no instance constant.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)

variable {c : Ctx} {M : Mem}

/-! ## Statements -/

/-- **The `Ŵ` cells of the positions**: list `k` holds `Ŵ_i(K(x_k))`, `i < n`. -/
def WsRep (M : Mem) (ps : List Cell) (wss : List (List C2)) (n : ℕ) : Prop :=
  wss.map (·.map (ev2 M)) =
    ps.map fun x ↦ (List.range n).map fun i ↦ algebraMap K E2 (normVanishingAt i (kv M x))

/-- **A value gadget with `Ŵ` cells** (at a memory): `ValsAt`'s values, and the positions' `Ŵ`. -/
def ValsWAt {n t : ℕ} (c : Ctx) (M : Mem)
    (vals : List E2 → (Fin t → Fin n) → List (List K) → Fin t → E2) (nw : ℕ)
    (G : List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2 × List (List C2))) :
    Prop :=
  ∀ (hi : List C2) (ps : List Cell) (rows : List (List (Option ℕ))) (gate : Cell), gate.val M = 1 →
    HsA c M (G hi ps rows gate) fun r ↦ (∀ p : Fin t → Fin n,
      posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
        r.1.map (ev2 M) = List.ofFn (vals (hi.map (ev2 M)) p (rowsOf M rows))) ∧ WsRep M ps r.2 nw

/-! ## `mapB` with any output -/

theorem hs_mapB2 {α β γ : Type} (f : α → BM β) (F : α → γ) (g : β → γ)
    (hf : ∀ a, Hs c M (f a) fun r ↦ g r = F a) :
    ∀ l : List α, Hs c M (mapB f l) fun rs ↦ rs.map g = l.map F
  | [] => hs_pure rfl
  | a :: l => hs_bind (hf a) fun r hr ↦ hs_bind (hs_mapB2 f F g hf l) fun rs hrs ↦
    hs_pure (by rw [List.map_cons, List.map_cons, hr, hrs])

theorem map_range_getD {α β : Type} (G : α → β) (l : List α) (d : α) :
    (List.range l.length).map (fun k ↦ G (l.getD k d)) = l.map G := by
  apply List.ext_getElem
  · simp
  intro k h1 _
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

/-! ## The glue step reading the shared cells -/

theorem colL_eqW (κ n x : ℕ) (hκ : κ ≤ n) (wl : List E2)
    (hw : wl = (List.range n).map fun i ↦ algebraMap K E2 (normVanishingAt i (K.ofBits x)))
    (y : List E2) :
    Whir.colL κ x y = Whir.prodL (fun i X ↦ 1 + (X * wl.getD i 0 + X)) κ y := by
  refine prodL_congr κ _ _ y fun i hi X ↦ ?_
  rw [hw, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  linear_combination (-X) * two_E2

/-- **The query terms from the shared cells**, one instance per position's `Ŵ` list. -/
def colsGW (z one lam : C2) (y : List C2) (ν : ℕ) : List (List C2) → C2 → C2 → BM C2
  | [], _, acc => pure acc
  | ws :: wss, pw, acc => g2Mul pw lam z >>= fun pw' ↦
      prodFG z one (colFac z one ws) ν y >>= fun cv ↦ g2Mul pw' cv acc >>= fun acc' ↦
        colsGW z one lam y ν wss pw' acc'

theorem hsA_colsGW {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (lam : C2)
    (y : List C2) {ν nw : ℕ} (hν : ν ≤ nw) : ∀ (xs : List Cell) (wss : List (List C2)) (m : ℕ)
      (pw acc : C2), WsRep M xs wss nw → ev2 M pw = ev2 M lam ^ (m + 1) →
      HsA c M (colsGW z one lam y ν wss pw acc) fun r ↦ ev2 M r = ev2 M acc +
        colsV (ev2 M lam) (fun x ↦ Whir.colL ν x (y.map (ev2 M))) (xs.map fun x ↦ kToNat (kv M x)) m
  | [], [], _, _, _, _, _ => hsA_pure (by simp [colsV])
  | [], _ :: _, _, _, _, h, _ => absurd h (by simp [WsRep])
  | _ :: _, [], _, _, _, h, _ => absurd h (by simp [WsRep])
  | x :: xs, ws :: wss, m, pw, acc, hw, hpw => by
    simp only [WsRep, List.map_cons, List.cons.injEq] at hw
    have hp1 : ev2 M (pw) * ev2 M lam = ev2 M lam ^ (m + 2) := by rw [hpw]; ring
    refine hsA_bind (hsA_of_hs (hs_g2Mul pw lam z)) fun pw' hpw' ↦
      hsA_bind (hsA_prodFG hz hone ν (colFac z one ws)
        (fun i X ↦ 1 + (X * (ws.map (ev2 M)).getD i 0 + X))
        (fun i x' ↦ hsA_of_hs (hs_colFac hz hone ws i x')) y) fun cv hcv ↦
      hsA_bind (hsA_of_hs (hs_g2Mul pw' cv acc)) fun acc' hacc' ↦
      hsA_mono (hsA_colsGW hz hone lam y hν xs wss (m + 1) pw' acc' hw.2 (by
        rw [ev2_mul hpw', ev2_of_zero hz, add_zero, hp1])) fun r hr ↦ ?_
    rw [hr, ev2_mul hacc', ev2_mul hpw', ev2_of_zero hz, add_zero, hp1, hcv,
      ← colL_eqW ν nw _ hν _ (by rw [hw.1, ofBits_kToNat])]
    simp only [List.map_cons, colsV]
    ring

/-! ## The claim chain -/

/-- `Σ_k λ^(m+k+2)·v_k`. -/
noncomputable def psV (lam : E2) : List E2 → ℕ → E2
  | [], _ => 0
  | v :: vs, m => lam ^ (m + 2) * v + psV lam vs (m + 1)

theorem psV_ofFn (lam : E2) : ∀ (t : ℕ) (f : Fin t → E2) (m : ℕ),
    psV lam (List.ofFn f) m = ∑ k : Fin t, lam ^ (m + (k : ℕ) + 2) * f k
  | 0, _, _ => by simp [psV]
  | t + 1, f, m => by
    rw [List.ofFn_succ, psV, psV_ofFn lam t, Fin.sum_univ_succ]
    have e : ∀ k : Fin t, m + 1 + (k : ℕ) + 2 = m + ((k.succ : Fin (t + 1)) : ℕ) + 2 :=
      fun k ↦ by simp only [Fin.val_succ]; omega
    simp only [e, Fin.val_zero, Nat.add_zero]

/-- **The answers' powers of `λ`**, one instance per answer: `pw' = pw·λ`, `acc' = pw'·v + acc`. -/
def psumG (z lam : C2) : List C2 → C2 → C2 → BM C2
  | [], _, acc => pure acc
  | v :: vs, pw, acc => g2Mul pw lam z >>= fun pw' ↦ g2Mul pw' v acc >>= fun acc' ↦
      psumG z lam vs pw' acc'

theorem hs_psumG {z : C2} (hz : z.val M = 0) (lam : C2) : ∀ (vs : List C2) (m : ℕ) (pw acc : C2),
    ev2 M pw = ev2 M lam ^ (m + 1) →
    Hs c M (psumG z lam vs pw acc) fun r ↦ ev2 M r = ev2 M acc + psV (ev2 M lam) (vs.map (ev2 M)) m
  | [], _, _, _, _ => hs_pure (by simp [psV])
  | v :: vs, m, pw, acc, hpw => by
    have hp1 : ev2 M pw * ev2 M lam = ev2 M lam ^ (m + 2) := by rw [hpw]; ring
    refine hs_bind (hs_g2Mul pw lam z) fun pw' hpw' ↦ hs_bind (hs_g2Mul pw' v acc) fun acc' hacc' ↦
      hs_mono (hs_psumG hz lam vs (m + 1) pw' acc' (by
        rw [ev2_mul hpw', ev2_of_zero hz, add_zero, hp1])) fun r hr ↦ ?_
    rw [hr, ev2_mul hacc', ev2_mul hpw', ev2_of_zero hz, add_zero, hp1]
    simp only [List.map_cons, psV]
    ring

end Lvm6.QC

end ScopeLvm6QCFinV
end BroadPackedBundle0231Part1

section BroadPackedBundle0232Part1
section ScopeLvm6VPhiBK
-- New for lvm6 (WP-PHIV6): the `BITS` kind of `Φ_Q`'s class evaluator. NODE3's F2 lays every row of a `BITS` class
-- (`LvmQTypedBits.chunkRows`, `Lvm6NodeBits.rowBlk6`) as one instance of an auxiliary class: `2^β` booleanity rows
-- (bit word `z` at slot `z`, matrices `bo`) and the word row (slot `iw`, matrix `ow`, bit `z` with coefficient
-- `g^z`) over the instance's first `nb ≤ 2^β` words (`BITS`: `nb = 64`; PoW: `nb = 64 − g`). Their template sum has a closed form in `O(β)` products, so the kind
-- costs `O(β + L)` products a class, none an instance; the outputs and cells stay a class (`CTpl`) and externals.

/-!
# The `BITS` kind

* **`BKB`**: a class geometry (`xb`, `a`, `yb`, `bb`, `n`, `L`) and the bit template's parameters (`β`, `nb`, `bo`,
  `iw`, `ow`, `g`); **`BKB.tpl`** (the template entries), **`BKB.toCTpl`** (the same as a class with only these
  entries), **`BKB.ents`**, **`BKB.okB`** (`toCTpl`'s check, `β ≤ a`, `β ≤ bb`).
* `gpw` (powers by multiplication), **`powPre`**, **`powPre_eq`**: `Σ_{z<e} g^z·eq(r, z)` by the bits of `e`.
* **`BKB.V0`**: the template's sum on the low tables in closed form (`wPreH` for the booleanity rows, `powPre` for the
  word row), **`BKB.V0_eq`**.
* **`BKB.valW`** (`clsCombF` with `V0`, no previous-instance or fixed-word sums), **`BKB.valW_eq`**: the sum of the
  entries' `qv`.
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- `g^z` by repeated multiplication. -/
def gpw (g : FE2) : ℕ → FE2
  | 0 => 1
  | z + 1 => gpw g z * g

theorem gpw_sq (g : FE2) : ∀ u, gpw g (2 * u) = gpw (g * g) u
  | 0 => rfl
  | u + 1 => by
    rw [show 2 * (u + 1) = 2 * u + 1 + 1 by ring, gpw, gpw, gpw, gpw_sq g u, mul_assoc]

/-- **A `BITS` kind**: a class geometry and its bit template's parameters. -/
structure BKB where
  xb : ℕ
  a : ℕ
  yb : ℕ
  bb : ℕ
  n : ℕ
  L : ℕ
  β : ℕ
  nb : ℕ
  bo : List ℕ
  iw : ℕ
  ow : ℕ
  g : FE2
  deriving Inhabited

/-- **The bit template**: booleanity entries `(1, o, z, z)` (`o ∈ bo`, `z < nb`) and the word row
`(g^z, ow, iw, z)`. -/
def BKB.tpl (k : BKB) : List Q4 :=
  (k.bo.flatMap fun o => (List.range k.nb).map fun z => ((1 : FE2), o, z, z)) ++
    (List.range k.nb).map fun z => (gpw k.g z, k.ow, k.iw, z)

/-- A cover of singles only. -/
def sglCov (t : List Q4) : RCov := ⟨⟨#[], #[], #[], #[], (t.map fun e => (⟨e.2.1, e.2.2.1, e.1, e.2.2.2⟩ : CSgl)).toArray⟩, #[]⟩

theorem sglCov_ents (t : List Q4) : (sglCov t).ents = t := by
  have h0 : ∀ (β : ℕ) (sl ce : Array ℕ), (default : FBk).ents β sl ce = [] := fun _ _ _ => rfl
  simp [sglCov, RCov.ents, FCov.ents, h0, Function.comp_def]

/-- The kind as a class with only its template's entries. -/
def BKB.toCTpl (k : BKB) : CTpl := ⟨k.xb, k.a, k.yb, k.bb, k.n, k.L, sglCov k.tpl, sglCov [], sglCov []⟩

/-- **Its entries.** -/
def BKB.ents (k : BKB) : List Q4 := k.toCTpl.ents

/-- **Its start-up check.** -/
def BKB.okB (k : BKB) : Bool :=
  k.toCTpl.okB && decide (k.β ≤ k.a) && decide (k.β ≤ k.bb) && decide (k.nb ≤ 2 ^ k.β)

/-- `(Σ_{z<e} g^z·eq(r, z), g^e·eq(r, e))` by the bits of `e` (`wPreH`'s recursion with the factors
`(1 + r_i, g^{2^i}·r_i)`): at most four products a level. -/
def powPre : FE2 → List FE2 → ℕ → FE2 × FE2
  | g, r :: rs, e =>
    let q := powPre (mulE g g) rs (e / 2)
    let h0 := 1 + r
    let h1 := mulE g r
    (mulE (h0 + h1) q.1 + (if e % 2 = 1 then mulE h0 q.2 else 0), mulE (if e % 2 = 1 then h1 else h0) q.2)
  | g, [], e => (if e = 0 then 0 else 1, if e = 0 then 1 else g)

theorem gpw_eqAt (g r0 : FE2) (rs : List FE2) (x : ℕ) : gpw g x * eqAtF (r0 :: rs) x =
    (if x % 2 = 1 then g * r0 else 1 + r0) * (gpw (g * g) (x / 2) * eqAtF rs (x / 2)) := by
  rw [eqAtF_succ]
  obtain ⟨q, rfl | rfl⟩ : ∃ q, x = 2 * q ∨ x = 2 * q + 1 := ⟨x / 2, by omega⟩
  · rw [if_neg (by omega), if_neg (by omega), show 2 * q / 2 = q by omega, gpw_sq]
    ring
  · rw [if_pos (by omega), if_pos (by omega), show (2 * q + 1) / 2 = q by omega, gpw, gpw_sq]
    ring

theorem powPre_eq : ∀ (r : List FE2) (g : FE2) (e : ℕ), e ≤ 2 ^ r.length →
    powPre g r e = (((List.range e).map fun z => gpw g z * eqAtF r z).sum, gpw g e * eqAtF r e)
  | [], g, e, he => by
    have : e = 0 ∨ e = 1 := by simp at he; omega
    rcases this with rfl | rfl <;> simp [powPre, gpw]
  | r0 :: rs, g, e, he => by
    have hq : e / 2 ≤ 2 ^ rs.length := by simp only [List.length_cons, pow_succ] at he; omega
    rw [powPre, powPre_eq rs (mulE g g) (e / 2) hq]
    simp only [mulE_eq]
    rw [show (fun z => gpw g z * eqAtF (r0 :: rs) z) =
      (fun x => (if x % 2 = 1 then g * r0 else 1 + r0) * (gpw (g * g) (x / 2) * eqAtF rs (x / 2))) from
        funext (gpw_eqAt g r0 rs), gpw_eqAt g r0 rs e]
    have hS := fun q => sum_range_pairG (fun u => gpw (g * g) u * eqAtF rs u) (1 + r0) (r0 * g) q
    obtain ⟨q, rfl | rfl⟩ : ∃ q, e = 2 * q ∨ e = 2 * q + 1 := ⟨e / 2, by omega⟩
    · have e1 : (2 * q) % 2 = 0 := by omega
      have e2 : (2 * q) / 2 = q := by omega
      have h := hS q
      simp only [mul_comm r0 g] at h
      rw [h]
      simp only [e1, e2, show (0 : ℕ) ≠ 1 from by decide, if_false, add_zero]
    · have e3 : (2 * q + 1) % 2 = 1 := by omega
      have e4 : (2 * q + 1) / 2 = q := by omega
      have e1 : (2 * q) % 2 = 0 := by omega
      have e2 : (2 * q) / 2 = q := by omega
      have h := hS q
      simp only [mul_comm r0 g] at h
      rw [range_add1 (2 * q), List.map_append, List.sum_append, h]
      simp only [e1, e2, e3, e4, if_true, show (0 : ℕ) ≠ 1 from by decide, if_false, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]

/-- **The template's sum on the low tables, closed form**: `p`, `r` the slot and word low coordinates. -/
def BKB.V0 (k : BKB) (fa : ℕ → FE2) (p r : List FE2) : FE2 :=
  let zr := eqAtF (r.drop k.β) 0
  let B := mulE (mulE (eqAtF (p.drop k.β) 0) zr) (wPreH (hzip (p.take k.β) (r.take k.β)) k.nb).1
  let W := mulE zr (powPre k.g (r.take k.β) k.nb).1
  mulE (k.bo.foldl (fun s o => s + fa o) 0) B + mulE (mulE (fa k.ow) (eqAtF p k.iw)) W

theorem BKB.V0_eq (k : BKB) (fa : ℕ → FE2) (p r : List FE2) (hp : k.β ≤ p.length) (hr : k.β ≤ r.length)
    (hnb : k.nb ≤ 2 ^ k.β) :
    k.V0 fa p r = (k.tpl.map (qv fa (eqAtF p) (eqAtF r))).sum := by
  have hpt : (p.take k.β).length = k.β := by simp; omega
  have hrt : (r.take k.β).length = k.β := by simp; omega
  have hsp : ∀ z, z < 2 ^ k.β → eqAtF p z = eqAtF (p.take k.β) z * eqAtF (p.drop k.β) 0 := fun z hz => by
    rw [← eq_split p k.β z 0 hp hz, mul_zero, add_zero]
  have hsr : ∀ z, z < 2 ^ k.β → eqAtF r z = eqAtF (r.take k.β) z * eqAtF (r.drop k.β) 0 := fun z hz => by
    rw [← eq_split r k.β z 0 hr hz, mul_zero, add_zero]
  have hB : (wPreH (hzip (p.take k.β) (r.take k.β)) k.nb).1 =
      ((List.range k.nb).map fun z => eqAtF (p.take k.β) z * eqAtF (r.take k.β) z).sum := by
    rw [wPreH_eq, wPre_eq _ _ _ (by rw [hpt, hrt]) (by rw [hpt]; exact hnb)]
  have hW : (powPre k.g (r.take k.β) k.nb).1 =
      ((List.range k.nb).map fun z => gpw k.g z * eqAtF (r.take k.β) z).sum := by
    rw [powPre_eq _ _ _ (by rw [hrt]; exact hnb)]
  unfold BKB.V0 BKB.tpl
  simp only [mulE_eq]
  rw [hB, hW, foldl_add_eq, zero_add, List.map_append, List.sum_append, sum_map_flatMap, List.map_map]
  congr 1
  · rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun o _ => ?_)
    rw [List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    have hz' := lt_of_lt_of_le (List.mem_range.mp hz) hnb
    simp only [Function.comp_apply, qv]
    rw [hsp z hz', hsr z hz']
    ring
  · rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    simp only [Function.comp_apply, qv]
    rw [hsr z (lt_of_lt_of_le (List.mem_range.mp hz) hnb)]
    ring

/-- The slot and word blocks' high weights (`CTpl.XH`, `CTpl.YH` of `toCTpl`, without building its template). -/
def BKB.XH (k : BKB) (m : List FE2) : FE2 := eqAtF ((m.drop k.a).drop k.L) (k.xb / 2 ^ (k.a + k.L))
def BKB.YH (k : BKB) (b : List FE2) : FE2 := eqAtF ((b.drop k.bb).drop k.L) (k.yb / 2 ^ (k.bb + k.L))

/-- **The kind's value** (`fa` the matrices' weights, `m`, `b` the slot and word points). -/
def BKB.valW (k : BKB) (fa : ℕ → FE2) (m b : List FE2) : FE2 :=
  clsCombF k.n ((m.drop k.a).take k.L) ((b.drop k.bb).take k.L) (k.XH m) (k.YH b)
    (k.V0 fa (m.take k.a) (b.take k.bb)) 0 0

/-- **The `BITS` kind is the sum of its entries.** -/
theorem BKB.valW_eq (k : BKB) (hok : k.okB = true) (fa : ℕ → FE2) (m b : List FE2) (hm : m.length = 20)
    (hb : b.length = 21) : k.valW fa m b = (k.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  simp only [BKB.okB, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hc, hβa⟩, hβb⟩, hnb⟩ := hok
  have hc2 := hc
  simp only [CTpl.okB, Bool.and_eq_true, decide_eq_true_eq] at hc2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hbb⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc2
  have ha' : k.a + k.L ≤ 20 := by simpa [BKB.toCTpl] using ha
  have hbb' : k.bb + k.L ≤ 21 := by simpa [BKB.toCTpl] using hbb
  unfold BKB.valW BKB.ents
  rw [class_eq fa m b k.toCTpl (by simp only [BKB.toCTpl]; omega) (by simp only [BKB.toCTpl]; omega) hc,
    clsCombF_eq]
  simp only [BKB.toCTpl, sglCov_ents, List.map_nil, List.sum_nil]
  rw [k.V0_eq fa _ _ (by simp [hm]; omega) (by simp [hb]; omega) hnb]
  rfl

end Lvm6.V

end ScopeLvm6VPhiBK

section ScopeLvm6NodeChildOk
-- New for lvm6 (WP NODE2). `ChildOk` from the node circuit's composed HARs: the link, header and signature
-- fields from `Q_link`/`Q_sig` (CA's `childLink6`) and CB's trace digest, the grinds from the PoW lanes, and
-- V1's decision `F6` from the phase runs (CB, CD) with the commitment, ring and opening phases (CC) named.

/-!
# `ChildOk` from the node circuit (WP NODE2)

The proofs use the HAR interfaces only (`Runs`, `Har`/`HarIn` conclusions, `childLink6`'s and
`traceDigest6`'s statements), never a gadget's rows.

* **Transcript values as events.** V1's decision `F6` replays `prog6` on the values `NV.val` read off the
  proof (`V.replay`, values `V.Val`). `afterV` is `VerifierProgram.after` on values, with `replay`'s
  extra checks (a cap's shape, an opening's commitment index and positions). `replay_of_afterV`,
  `afterV_bind_append`, and **`afterV_of_runs`**: a phase that `Runs` on its slots, on values without
  openings whose events (`toEv`) match the slots, returns on those values.
* **`replay_prog6`**: `prog6` replays to `true` on `vc ++ vt ++ vs ++ vy ++ vr ++ vo` when each phase
  returns on its segment, the `J₀` bound holds and the opening returns `true`.
* **`dec_of_runs`**: the `dec` field for `phases6 (typedPhase6 · ∘ tyOf) ring whir` from the runs of
  `node6E_har` (tree, sponge caller and link, typed), with named hypotheses for the parts without a
  placed gadget: the value split (`EvMatch` bridge, NODE §7 (i)), the commitment phase (lanes only),
  and `htail`: ring switching (CC-5′) and the opening (CC-2/CC-3 per level, CC-8; CCV/CC8).
* **`powOK6_of_lanes`**: the PoW rows' conclusion on the stream lanes gives `PowOK6`.
* **`linkHdrSig6`**: `childLink6`'s conclusion at `planOf P17`, CB-4's trace digest and the digest cells
  give `link`, `hdr`, `sig`. **`childOk_of_node`** assembles the five fields.
-/

set_option autoImplicit false

namespace Lvm6.Node

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QK Lvm6.QK.W Lvm.QSig Lvm.QLink
open LeanVM.Parameters

/-! ## Transcript values as events -/

/-- The event a transcript value stands for (a cap's matrix words are not observed). -/
def toEv : V.Val → Ev
  | .e x => .read x
  | .c x => .sample x
  | .cap ht w => .commit ht w fun _ ↦ []
  | .rows _ _ r => .query r

/-- No value is an opening. -/
def NoRows (vs : List V.Val) : Prop := ∀ v ∈ vs, ∀ i ps r, v ≠ .rows i ps r

/-- **`after` on transcript values**, with `replay`'s checks. -/
def afterV {α : Type} : VerifierProgram α → List V.Val → Option (VerifierProgram α)
  | p, [] => some p
  | .read k, .e x :: tr => afterV (k x) tr
  | .sample k, .c x :: tr => afterV (k x) tr
  | .commit ht w k, .cap ht' w' :: tr => if ht = ht' ∧ w = w' then afterV k tr else none
  | .query i ps k, .rows i' ps' r :: tr => if i = i' ∧ ps = ps' then afterV (k r) tr else none
  | _, _ :: _ => none

theorem replay_of_afterV : ∀ (p : VerifierProgram Bool) (vs : List V.Val),
    afterV p vs = some (.ret true) → V.replay p vs = true
  | p, [], h => by
    simp only [afterV, Option.some.injEq] at h
    subst h
    rfl
  | p, v :: vs, h => by
    cases p <;> cases v <;> simp only [afterV, reduceCtorEq] at h
    all_goals first
      | exact replay_of_afterV _ vs h
      | (split at h
         · rename_i hc
           obtain ⟨rfl, rfl⟩ := hc
           simp only [V.replay, beq_self_eq_true, Bool.and_self, Bool.true_and]
           exact replay_of_afterV _ vs h
         · simp at h)

theorem afterV_append {α : Type} : ∀ (p : VerifierProgram α) (l₁ l₂ : List V.Val),
    afterV p (l₁ ++ l₂) = (afterV p l₁).bind fun q ↦ afterV q l₂
  | p, [], l₂ => by simp [afterV]
  | p, v :: l₁, l₂ => by
    cases p <;> cases v <;> simp only [List.cons_append, afterV, Option.bind_none]
    all_goals first
      | exact afterV_append _ l₁ l₂
      | (split
         · exact afterV_append _ l₁ l₂
         · rfl)

theorem afterV_bind_of {α β : Type} (f : α → VerifierProgram β) : ∀ (p : VerifierProgram α)
    (l : List V.Val) {q : VerifierProgram α}, afterV p l = some q → afterV (p.bind f) l = some (q.bind f)
  | p, [], _, h => by simp only [afterV, Option.some.injEq] at h; simp [afterV, h]
  | p, v :: vs, _, h => by
    cases p <;> cases v <;> simp only [afterV, reduceCtorEq] at h
    all_goals first
      | exact afterV_bind_of f _ vs h
      | (split at h
         · rename_i hc
           simp only [VerifierProgram.bind, afterV, hc, and_self, ↓reduceIte]
           exact afterV_bind_of f _ vs h
         · simp at h)

/-- After a return of `p` on `l₁`, `p >>= f` runs `f` on `l₂`. -/
theorem afterV_bind_append {α β : Type} (f : α → VerifierProgram β) {p : VerifierProgram α}
    {l₁ : List V.Val} {a : α} (h : afterV p l₁ = some (.ret a)) (l₂ : List V.Val) :
    afterV (p >>= f) (l₁ ++ l₂) = afterV (f a) l₂ := by
  rw [afterV_append, show p >>= f = p.bind f from rfl, afterV_bind_of f p l₁ h]
  rfl

/-- Without openings, `afterV` is `after` on the events. -/
theorem afterV_of_after {α : Type} : ∀ (p : VerifierProgram α) (vs : List V.Val) {q : VerifierProgram α},
    NoRows vs → p.after (vs.map toEv) = some q → afterV p vs = some q
  | p, [], _, _, h => by simpa [afterV, VerifierProgram.after] using h
  | p, v :: vs, _, hn, h => by
    have hn' : NoRows vs := fun w hw ↦ hn w (List.mem_cons_of_mem _ hw)
    cases v with
    | rows i ps r => exact absurd rfl (hn _ (by simp) i ps r)
    | _ =>
      cases p <;> simp only [List.map_cons, toEv, VerifierProgram.after, reduceCtorEq] at h
      all_goals first
        | exact afterV_of_after _ vs hn' h
        | (split at h
           · rename_i hc
             simp only [afterV, hc, and_self, ↓reduceIte]
             exact afterV_of_after _ vs hn' h
           · simp at h)

/-- **A phase that runs on its slots returns on matching values.** -/
theorem afterV_of_runs {β : Type} {M : Mem} {lay : List LEv} {p : VerifierProgram β} {P : β → Prop}
    (h : Runs M lay p P) (hp : PowLay M lay) {vs : List V.Val} (hn : NoRows vs)
    (he : EvMatch M lay (vs.map toEv)) : ∃ out, afterV p vs = some (.ret out) ∧ P out := by
  obtain ⟨out, h1, h2⟩ := h hp _ he
  exact ⟨out, afterV_of_after p vs hn h1, h2⟩

variable {M : Mem}

/-! ## The grinds -/

/-- **The PoW rows' conclusion** (SLOT): every ground draw's PoW lane (answer word 2) passes its grind. -/
def PowLanes6 (P : List PE6) (ws : List Word) : Prop :=
  ∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g → lw ws (ansLane6 P i + 2) < 2 ^ (64 - g)

end Lvm6.Node

end ScopeLvm6NodeChildOk

section ScopeLvm6QCFinB
-- New for lvm6 (WP CC8, second slice). The level-0 weight cell of `wFinG` (NODE §6a (i)): the
-- λ₀-batch of the stack claims' weights at the WHIR point (`w₀ cl`, rotated: the level-0 rounds'
-- challenges are the stack index's top six bits), from one weight gadget per claim; with the
-- gadgets of the `eq`-point claims (FORMAT6 §6.5's tree claims 2–14) and of the ring claims (CC-7).

/-!
# The level-0 weight cell (CC8)

**Statements** (Category A, CC8):
* `ClaimAt Pre cl G`: on memories with `Pre`, `G x` is the claim's weight `cl.1` at the cells `x`.
* **`WBatchStmt G`** (CC-8b): for claims `cs` with weight gadgets `Gs` (`ClaimAt`, one each), a cell
  holding `λ₀`, and the batch affine in its 24 variables (W1's `whirSpecD` hypothesis), `G Gs lc`
  meets `WAt Pre (w₀ (batch λ₀ cs))`.

**Gadgets and proofs**: `wBatchG` (one call per claim gadget at the point `τ ++ α₀`, then Horner at
`λ₀`, CC-6b's form), **`wBatchHar`** (W1's `w₀` reads its point through `padD`; `WAt` asks only at `τ`
of `w₀`'s 18 variables, where `padD (α₀ ++ τ)` is the point itself: `padD_self`, `MA_ofFn_getD`);
`eqPtG`/`eqClaimG`, **`eqClaim_ok`** (`(eqPt a ·, v)`, the claim's point as cells); `ringClaimG`,
**`ringClaim_ok`** (`ringClaim μ r sv [] f g`, CC-7's gadget).
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

/-! ## Statements -/

/-- **A claim's weight gadget** on memories with `Pre`: at the cells `x`, the weight `cl.1`. -/
def ClaimAt (Pre : Mem → Prop) (cl : Ring.Claim) (G : List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem), Pre M → ∀ (x : List C2) (gate : Cell), gate.val M = 1 →
    HsA c M (G x gate) fun o ↦ ev2 M o = cl.1 (x.map (ev2 M))

/-! ## The `eq`-point claims -/

/-- `∏ (1 + a_i + x_i)` over the shorter of the two lists (`eqPt`, characteristic 2). -/
def eqPtG (z one : C2) : List C2 → List C2 → BM C2
  | ai :: a, xi :: x => g2Add ai xi >>= fun s ↦ g2Add one s >>= fun f ↦ eqPtG z one a x >>= fun p ↦
      g2Mul f p z
  | _, _ => pure one

theorem hs_eqPtG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) : ∀ a x : List C2,
    Hs c M (eqPtG z one a x) fun r ↦ ev2 M r = eqPt (a.map (ev2 M)) (x.map (ev2 M))
  | [], _ => hs_pure (by simp [eqPt, hone])
  | _ :: _, [] => hs_pure (by simp [eqPt, hone])
  | ai :: a, xi :: x => hs_bind (hs_g2Add ai xi) fun s hs ↦ hs_bind (hs_g2Add one s) fun f hf ↦
    hs_bind (hs_eqPtG hz hone a x) fun p hp ↦ hs_mono (hs_g2Mul f p z) fun r hr ↦ by
      rw [ev2_mul hr, ev2_of_zero hz, add_zero, ev2_add hf, ev2_add hs, hone, hp]
      simp only [eqPt, List.map_cons, List.zipWith_cons_cons, List.prod_cons]
      linear_combination (-(ev2 M ai * ev2 M xi) *
        (List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) (a.map (ev2 M)) (x.map (ev2 M))).prod) *
          two_E2

/-- **An `eq`-point claim's gadget** (one instance per claim; the point `a` as cells). -/
def eqClaimG (a : List C2) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqPtG z one a x

/-- **`ClaimAt` for an `eq`-point claim** whose point the cells `a` hold on `Pre`. -/
theorem eqClaim_ok (Pre : Mem → Prop) (a : List C2) (al : List E2) (v : E2)
    (ha : ∀ M, Pre M → a.map (ev2 M) = al) :
    ClaimAt Pre ((fun pt ↦ eqPt al pt), v) (eqClaimG a) := by
  intro c M hP x gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_mono (hs_eqPtG hz (ev2_one' hone) a x) fun r hr ↦ ?_)
  rw [hr, ha M hP]

/-! ## The ring claims -/

/-- **A ring claim's gadget**: CC-7's `ring_weight` at the point's first `μ` coordinates. -/
def ringClaimG (μ : ℕ) (r f g : List C2) (x : List C2) (gate : Cell) : BM C2 :=
  ringWeightGen r (x.take μ) f g gate

/-- **`ClaimAt` for a ring claim** (`ringOf`'s form, no selector): the point and the maps as cells. -/
theorem ringClaim_ok (Pre : Mem → Prop) (μ : ℕ) (r f g : List C2) (rv sv fv gv : List E2)
    (hr : ∀ M, Pre M → r.map (ev2 M) = rv ∧ f.map (ev2 M) = fv ∧ g.map (ev2 M) = gv) :
    ClaimAt Pre (Ring.ringClaim μ rv sv [] fv gv) (ringClaimG μ r f g) := by
  intro c M hP x gate hg
  refine hsA_mono (ringWeightHar c M r (x.take μ) f g gate hg) fun o ho ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hr M hP
  rw [ho, h1, h2, h3, List.map_take]
  simp [Ring.ringClaim, eqEvalF]

end Lvm6.QC

end ScopeLvm6QCFinB
end BroadPackedBundle0232Part1
