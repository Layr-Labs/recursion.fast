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

/-- **CC-4 with the shared `Ŵ` cells** (statement). -/
def LevelHarWStmt {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (nw : ℕ)
    (G : ((Fin (L.kq + 1) → C2) → Cell → BM (List Cell)) →
      (List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell →
        BM (List C2 × List (List C2))) →
      ℕ → ℕ → Level → ℕ → ℕ → ℕ → Cell → BM (List RndC × TailOutC × List (List C2))) : Prop :=
  ∀ (vals : List (Whir.Rnd E2) → List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    posG valsGW, PosOK L.pos posG →
    (∀ c M rc rs, RndsRep M rc rs → ValsWAt c M (vals rs) nw (valsGW rc)) →
    ∀ (g ht wd i gO gQ ℓ : ℕ), g ≤ 64 → gO ≤ 64 → gQ ≤ 64 →
    ∀ (lev : Level) (wdI lvN a : ℕ) (gate : Cell),
      HarO gate (G posG valsGW g ℓ lev wdI lvN a gate)
        (Whir.levelP Whir.chalE2 L g gO gQ ht wd i ℓ vals)
        (layRounds g ℓ a ++ layTail L.nh L.ko L.kq L.t lev wdI ht wd lvN gO gQ (a + 27 * ℓ))
        fun M o out ↦ LevelRep M (o.1, o.2.1) out ∧ WsRep M o.2.1.ps o.2.2 nw

/-- **CC-8g with the shared `Ŵ` cells** (statement). -/
def WGlueWStmt (G : (List RndC → List C2 → Cell → BM C2) → List RndC → TailOutC →
    List (List C2) → List RndC → List C2 → Cell → BM C2) : Prop :=
  ∀ (κ' ℓ' ko t h ℓ nw : ℕ), 0 + ℓ' + κ' = ko + 1 → ko + 1 ≤ nw →
    ∀ (w : Whir.WtE.Wt (0 + ℓ)) (Pre : Mem → Prop) wGp, Whir.wokE (ko + 1) ℓ w → WAt Pre w wGp →
    ∀ (rcP : List RndC) (rs : List (Whir.Rnd E2)) (oc : TailOutC) (o : Whir.TailOut E2 ko t (2 ^ h))
      (wss : List (List C2)), rs.length = ℓ →
      WAt (ℓ := ℓ') (fun M ↦ Pre M ∧ RndsRep M rcP rs ∧ TailRep M oc o ∧ WsRep M oc.ps wss nw)
        (Whir.wGlueE κ' ℓ' ko t h (Whir.wFolds Whir.WtE ℓ rs w) o) (G wGp rcP oc wss)

/-- **CC-8c, the claim chain** (statement): `G σc rc oc` is the next level's claim
`gluedC (foldsC ℓ rs σ) y λ c` when `σc` holds `σ` and the cells represent the rounds and interface. -/
def ClaimGlueStmt (G : C2 → List RndC → TailOutC → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem) (σc : C2) (rc : List RndC) (rs : List (Whir.Rnd E2)) (oc : TailOutC)
    {ko t n : ℕ} (o : Whir.TailOut E2 ko t n), RndsRep M rc rs → TailRep M oc o →
    HsA c M (G σc rc oc) fun s ↦
      ev2 M s = Whir.gluedC (Whir.foldsC rs.length rs (ev2 M σc)) o.y o.lam o.c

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

/-! ## The value gadget handing out its `Ŵ` cells -/

/-- **CCV's `valAt`, with its `Ŵ_i(a)` cells** (`i < max (κ + 1) ℓ`) as a second output. -/
def valAtW (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : BM (C2 × List C2) :=
  vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapB (novG z one nws) (List.range ℓ) >>= fun novs ↦
  g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldG z ⟨pc, z.re⟩ ℓ rc (lanesC zz z.re ℓ r) >>= fun fv ↦
  g2Add fv hv >>= fun o ↦ pure (o, nws)

theorem hs_valAtW {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (k : List C2 × List C2)
    (zz : Bool) (ℓ κ : ℕ) (hk : ConstsOK M z (max (κ + 1) ℓ) k)
    {rc : List RndC} {rs : List (Whir.Rnd E2)} (hrep : RndsRep M rc rs) (hi : List C2) (pc : Cell)
    (r : List (Option ℕ)) :
    Hs c M (valAtW z one k zz ℓ κ rc hi pc r) fun o ↦
      (ev2 M o.1, o.2.map (ev2 M)) = (valOf rs zz ℓ κ (hi.map (ev2 M)) (kv M pc) (r.map (lw M)),
        (List.range (max (κ + 1) ℓ)).map fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) ℓ - 1) ≤ max (κ + 1) ℓ := by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < max (κ + 1) ℓ, ev2 M (nws.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hnws hz, getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs) (le_max_right _ _)))
    fun novs hnovs ↦ hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_bind (hs_foldG hz _ ℓ rc rs hrep _ (Whir.laneVal zz (r.map (lw M))) fun s hs ↦ ?_)
    fun fv hfv ↦ hs_bind (hs2_add fv hv) fun o ho ↦ hs_pure ?_
  · rw [lanesC, getD_range_map _ _ hs, ev2_laneC hzk]
  · have hL : ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)).map
        (fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range ℓ).map fun s ↦
          (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (novelAt s (kv M pc)) := by
      rw [List.map_map]
      refine List.map_congr_left fun s hs ↦ ?_
      simp only [Function.comp_apply]
      rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, getD_range_map _ _ (List.mem_range.mp hs)]
    refine Prod.ext ?_ hnws
    show ev2 M o = _
    rw [ho, hfv, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL]
    rfl

/-- **The value gadget with `Ŵ` cells**: CCV's prelude, then one `valAtW` instance per position. -/
def valsGenW (zz : Bool) (_h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2 × List (List C2)) :=
  valsPre κ ℓ gate >>= fun e ↦
    mapB (fun k ↦ valAtW e.1 e.2.1 e.2.2 zz ℓ κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)

/-- **`ValsWAt` for W1's mid-level values**, `Ŵ_i` for `i < max (κ + 1) ℓ`. -/
theorem valsGenW_ok (zz : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) (t : ℕ) (c : Ctx) (M : Mem)
    (rc : List RndC) (rs : List (Whir.Rnd E2)) (hrep : RndsRep M rc rs) :
    ValsWAt (t := t) c M (Whir.valsE zz h ℓ κ hh rs) (max (κ + 1) ℓ) (valsGenW zz h ℓ κ rc) := by
  intro hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre κ ℓ gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_bind (hs_mapB2 _ (fun k ↦ (valOf rs zz ℓ κ (hi.map (ev2 M)) (kv M (ps.getD k gate))
      ((rows.getD k []).map (lw M)), (List.range (max (κ + 1) ℓ)).map fun i ↦
        algebraMap K E2 (normVanishingAt i (kv M (ps.getD k gate)))))
    (fun o ↦ (ev2 M o.1, o.2.map (ev2 M)))
    (fun k ↦ hs_valAtW hz hone e.2.2 zz ℓ κ hk hrep hi _ _) _) fun prs hprs ↦ hs_pure ⟨?_, ?_⟩
  · intro p hp
    have hcs : (prs.map Prod.fst).map (ev2 M) = (List.range ps.length).map fun k ↦
        valOf rs zz ℓ κ (hi.map (ev2 M)) (kv M (ps.getD k gate)) ((rows.getD k []).map (lw M)) := by
      have := congrArg (List.map Prod.fst) hprs
      rw [List.map_map, List.map_map] at this
      rw [List.map_map]
      exact this
    have hlen : ps.length = t := by simpa [posOf] using congrArg List.length hp
    rw [hcs]
    apply List.ext_getElem
    · simp [hlen]
    intro k h1 _
    have hk' : k < t := by simpa [hlen] using h1
    have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
      have e := congrArg (fun l ↦ l[k]?) hp
      simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
        List.getElem?_ofFn, Option.map_some] at e
      simp only [hk', ↓reduceDIte] at e
      exact Option.some.inj e
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [valsE_eq, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
    congr 1
    show _ = (rows.map (·.map (lw M))).getD k []
    rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]
  · show (prs.map Prod.snd).map (·.map (ev2 M)) = _
    have := congrArg (List.map Prod.snd) hprs
    simp only [List.map_map] at this
    rw [List.map_map, ← map_range_getD _ ps gate]
    exact this

/-! ## One level with the shared cells -/

/-- **One level's cells with the positions' `Ŵ` cells**: `ℓ` rounds, then CC-3's interface cells
(as `tailGen`), the value gadget `valsGW rc` handing out the `Ŵ` cells. -/
def levelGenW {kq : ℕ} (nh ko t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (valsGW : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell →
      BM (List C2 × List (List C2)))
    (g ℓ : ℕ) (lev : Level) (wdI lvN a : ℕ) (gate : Cell) :
    BM (List RndC × TailOutC × List (List C2)) :=
  roundsGen g ℓ a gate >>= fun rc ↦
  posG (fun j ↦ ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 * 1) j) gate >>= fun ps ↦
  valsGW rc ((List.range nh).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)) ps
    (openRows lev wdI (tailOpenAt nh ko kq lvN (a + 27 * ℓ) - 4) t) gate >>= fun r ↦
  pure (rc, ⟨(List.range nh).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j),
    List.ofFn (fun j : Fin (ko + 1) ↦ ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9) j),
    ld2 (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko), ps,
    ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 * 1) (kq + 1), r.1⟩, r.2)

/-- **CC-4 with the shared `Ŵ` cells proved.** -/
theorem levelHarW {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (nw : ℕ) :
    LevelHarWStmt L nw (levelGenW L.nh L.ko L.t) := by
  intro vals posG valsGW hpos hvals g ht wd i gO gQ ℓ hg hgO hgQ lev wdI lvN a gate c M hgate
  unfold levelGenW
  rw [roundsGen_eq]
  refine hsA_bind (hsA_pure (P := fun rc ↦ rc = roundsCells ℓ a) rfl) fun rc hrc ↦ ?_
  subst hrc
  refine hsA_bind (hpos c M _ gate hgate) fun ps hps ↦ ?_
  refine hsA_bind (hsA_pi fun rs ↦ hsA_pi fun (hr : RndsRep M (roundsCells ℓ a) rs) ↦
    hvals c M _ rs hr _ ps _ gate hgate) fun r hr ↦ hsA_pure ?_
  exact runsO_of_eq (by rw [List.append_nil]) (runsO_bind (runsO_roundsP M hg ℓ a) fun rs hrs ↦
    runsO_bind (runsO_tailP L M (vals rs) hgO hgQ lev wdI lvN (a + 27 * ℓ) ps r.1 hps (hr rs hrs).1)
      fun o' ho' ↦ runsO_pure ⟨⟨hrs, ho'⟩, (hr rs hrs).2⟩)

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

/-- **The glue step reading the shared `Ŵ` cells** (`glueG` with `colsGW`). -/
def glueGW (wGp : List RndC → List C2 → Cell → BM C2) (rcP : List RndC) (oc : TailOutC)
    (wss : List (List C2)) (rc : List RndC) (τ : List C2) (gate : Cell) : BM C2 :=
  let y := rc.map (·.α) ++ τ
  wGp rcP y gate >>= fun pv ↦
  g2Zero oc.lam >>= fun z ↦ g2Const 1 z >>= fun one ↦
  prodFG z one (eqFac z one oc.z) oc.z.length y >>= fun ev ↦
  g2Mul oc.lam ev pv >>= fun acc ↦
  colsGW z one oc.lam y oc.z.length wss oc.lam acc

/-- **CC-8g with the shared cells proved.** -/
theorem glueHarW : WGlueWStmt glueGW := by
  intro κ' ℓ' ko t h ℓ nw hκ hnw w Pre wGp hwok hwp rcP rs oc o wss hlenP c M hpre rc rs' hr' hl'
    τ hτ gate hgate
  obtain ⟨hP, hrP, hoc, hws⟩ := hpre
  obtain ⟨_, hzs, _, hps, hlam, _⟩ := hoc
  have hν : oc.z.length = ko + 1 := by simpa using congrArg List.length hzs
  have hY : (rc.map (·.α) ++ τ).map (ev2 M) = rs'.map (·.α) ++ τ.map (ev2 M) := by
    rw [List.map_append, rndsRep_alpha hr']
  unfold glueGW
  have hyl : (rc.map (·.α) ++ τ).length = w.1 := by
    have hτ' : τ.length = κ' := hτ
    rw [List.length_append, List.length_map, List.Forall₂.length_eq hr', hl', hτ', hwok.1]
    omega
  refine hsA_bind (hwp c M hP rcP rs hrP hlenP _ hyl gate hgate) fun pv hpv ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero oc.lam)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one hone ↦ ?_
  have hone' : ev2 M one = 1 := by
    show FE2.ringEquivE2 (one.val M) = 1
    rw [hone, map_one]
  refine hsA_bind (hsA_prodFG hz hone' oc.z.length (eqFac z one oc.z)
    (fun i X ↦ 1 + ((oc.z.map (ev2 M)).getD i 0 + X)) (fun i x ↦
      hsA_of_hs (hs_eqFac hz hone' oc.z i x)) _) fun ev hev ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul oc.lam ev pv)) fun acc hacc ↦ ?_
  refine hsA_mono (hsA_colsGW hz hone' oc.lam _ (by omega) oc.ps wss 0 oc.lam acc hws (by simp))
    fun r hr ↦ ?_
  have hma : Whir.MA ((rs'.map (·.α)).length + κ')
      (Whir.wGlueE κ' ℓ' ko t h (Whir.wFolds Whir.WtE ℓ rs w) o).2 := by
    rw [List.length_map, hl']
    exact (Whir.hglue_E hκ w hwok rs o).2
  rw [wFolds_snd ℓ' rs' _ hl', foldsT_MA _ _ κ' hma, hr, ev2_mul hacc, hev, hpv, ← hY]
  have hps' : oc.ps.map (fun x ↦ kToNat (kv M x)) = List.ofFn fun k ↦ (o.ps k : ℕ) := hps
  rw [hps', colsV_ofFn, hν, ← eqL_eq o.z _ hzs, hlam]
  show _ = _ + o.lam * _ + _
  simp only [Nat.zero_add]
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

/-- **The next level's claim**: the claim folded by the rounds, `+ λ·y`, `+ Σ_k λ^(k+2)·c_k`. -/
def claimGlueG (σc : C2) (rc : List RndC) (oc : TailOutC) : BM C2 :=
  foldsCG σc rc >>= fun σf ↦ g2Zero σc >>= fun z ↦ g2Mul oc.lam oc.y σf >>= fun acc ↦
    psumG z oc.lam oc.c oc.lam acc

/-- **CC-8c proved.** -/
theorem claimGlueHar : ClaimGlueStmt claimGlueG := by
  intro c M σc rc rs oc ko t n o hr hoc
  obtain ⟨_, _, hy, _, hlam, hcs⟩ := hoc
  refine hsA_of_hs (hs_bind (hs_foldsCG rc σc) fun σf hσf ↦ hs_bind (hs_g2Zero σc) fun z hz ↦
    hs_bind (hs_g2Mul oc.lam oc.y σf) fun acc hacc ↦
      hs_mono (hs_psumG hz oc.lam oc.c 0 oc.lam acc (by simp)) fun s hs ↦ ?_)
  rw [hs, ev2_mul hacc, hσf rs hr, hcs, psV_ofFn, hy, hlam, Whir.gluedC]
  simp only [Nat.zero_add]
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

theorem gpw_add (g : FE2) (u : ℕ) : ∀ v, gpw g (u + v) = gpw g u * gpw g v
  | 0 => by simp [gpw]
  | v + 1 => by rw [← Nat.add_assoc, gpw, gpw, gpw_add g u v, mul_assoc]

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

theorem afterV_require {c : Prop} [Decidable c] (hc : c) :
    afterV (VerifierProgram.require c) [] = some (.ret ()) := by
  simp [afterV, VerifierProgram.require, hc]

/-! ## `prog6` from its phases -/

/-- **`prog6` replays to `true`** on the concatenated phase segments. -/
theorem replay_prog6 (Φ : Phases) (sh : Shape) (vk : Digest) (x : List UInt8)
    {vc vt vs vy vr vo : List V.Val} {c0 : StackClaim6} {t s : TreeOut} {ty : List StackClaim6}
    {cl : StackClaim6}
    (hc : afterV (Φ.commit sh) vc = some (.ret c0))
    (ht : afterV (Φ.tree sh (hdrView sh x)) vt = some (.ret t))
    (hs : afterV (Φ.sponge sh (hdrView sh x)) vs = some (.ret s))
    (hy : afterV (Φ.typed sh (hdrView sh x)) vy = some (.ret ty))
    (hJ : [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ sh.J₀)
    (hr : afterV (Φ.ring sh [t.slices, s.slices] (stackedOf c0 t s ty)) vr = some (.ret cl))
    (hw : afterV (Φ.whir sh cl) vo = some (.ret true)) :
    V.replay (prog6 Φ sh vk x) (vc ++ (vt ++ (vs ++ (vy ++ (vr ++ vo))))) = true := by
  apply replay_of_afterV
  have hb : afterV (batchJ Φ sh [t.slices, s.slices] (stackedOf c0 t s ty)) vr = some (.ret cl) := by
    rw [batchJ, ← List.nil_append vr, afterV_bind_append _ (afterV_require hJ)]
    exact hr
  rw [prog6, afterV_bind_append _ hc, rest6, afterV_bind_append _ ht, afterV_bind_append _ hs,
    afterV_bind_append _ hy, afterV_bind_append _ hb]
  exact hw

/-! ## The node's phases from the runs -/

theorem treeShape_P17 : K.TreeShapeOK P17 := by unfold K.TreeShapeOK; decide

/-- At `P17` the tree phase is `treeProg 18`, its output mapped by `toS`. -/
theorem treeProgS6_P17 (x : Hdr) :
    K.treeProgS6 P17 x = K.treeProg 18 >>= fun out ↦ pure (K.toS 18 x.h out) := by
  rw [K.treeProgS6, if_pos treeShape_P17, if_pos (by decide)]
  rfl

theorem contRows6_eq : SP.contRows6 = rowsBK2 2954 3471 3936 := rfl

/-- At `P17` the sponge phase is the caller, then the link, mapped by `spS`. -/
theorem spongePhase6_P17 (x : Hdr) : SP.spongePhase6 P17 x = SP.spongeBody := by
  rw [SP.spongePhase6, if_pos ⟨by decide, rfl⟩]

variable {M : Mem}

theorem tree_afterV {x : Hdr} {P : K.TreeOut → Prop}
    (h : Runs M (layItems (treeItems 18) aTree) (K.treeProg 18) P)
    (hp : PowLay M (layItems (treeItems 18) aTree)) {vt : List V.Val} (hn : NoRows vt)
    (he : EvMatch M (layItems (treeItems 18) aTree) (vt.map toEv)) :
    ∃ t, afterV (K.treeProgS6 P17 x) vt = some (.ret t) ∧ ∃ o, P o ∧ t = K.toS 18 x.h o := by
  have hR : Runs M (layItems (treeItems 18) aTree ++ []) (K.treeProgS6 P17 x)
      fun t ↦ ∃ o, P o ∧ t = K.toS 18 x.h o := by
    rw [treeProgS6_P17]
    exact runs_bind h fun o ho ↦ runs_pure ⟨o, ho, rfl⟩
  rw [List.append_nil] at hR
  exact afterV_of_runs hR hp hn he

theorem sponge_afterV {x : Hdr} {P : K.SpOut → Prop} {Q : SP.LinkOut → Prop}
    (hs : Runs M (layItems (KB.spItemsB 12) aSp) (KB.spCaller6Multi 12) P)
    (hl : Runs M (layItems (linkItems 12) aLink) (ksLinkProgE2 12 10 (rowsBK2 2954 3471 3936)) Q)
    (hp : PowLay M (layItems (KB.spItemsB 12 ++ linkItems 12) aSp)) {vs : List V.Val} (hn : NoRows vs)
    (he : EvMatch M (layItems (KB.spItemsB 12 ++ linkItems 12) aSp) (vs.map toEv)) :
    ∃ s, afterV (SP.spongePhase6 P17 x) vs = some (.ret s) ∧ ∃ o lk, P o ∧ Q lk ∧ s = SP.spS o lk := by
  have hlay : layItems (KB.spItemsB 12 ++ linkItems 12) aSp =
      layItems (KB.spItemsB 12) aSp ++ (layItems (linkItems 12) aLink ++ []) := by
    rw [layItems_append, List.append_nil]
    rfl
  have hR : Runs M (layItems (KB.spItemsB 12 ++ linkItems 12) aSp) (SP.spongePhase6 P17 x)
      fun s ↦ ∃ o lk, P o ∧ Q lk ∧ s = SP.spS o lk := by
    rw [spongePhase6_P17, SP.spongeBody, hlay, contRows6_eq]
    exact runs_bind hs fun o ho ↦ runs_bind hl fun lk hlk ↦ runs_pure ⟨o, lk, ho, hlk, rfl⟩
  exact afterV_of_runs hR hp hn he

theorem typed_afterV {i : Lvm6.Ty.TyInst6} {L : Lvm.M3.Lay} {P : Lvm6.Ty.OpenClaimsE → Prop} {lay : List LEv}
    (hL : L = Lvm6.Ty.L6) (h : Runs M lay (Lvm6.Ty.typedProgE i.Ti L i.pw i.acc) P) (hp : PowLay M lay)
    {vy : List V.Val} (hn : NoRows vy) (he : EvMatch M lay (vy.map toEv)) :
    ∃ ty, afterV (Lvm6.Ty.typedPhase6 P17 i) vy = some (.ret ty) ∧ ∃ o, P o ∧ ty = Lvm6.Ty.claimsOnStack o := by
  subst hL
  have hR : Runs M (lay ++ []) (Lvm6.Ty.typedPhase6 P17 i) fun ty ↦ ∃ o, P o ∧ ty = Lvm6.Ty.claimsOnStack o := by
    rw [Lvm6.Ty.typedPhase6, if_pos (by decide)]
    exact runs_bind h fun o ho ↦ runs_pure ⟨o, ho, rfl⟩
  rw [List.append_nil] at hR
  exact afterV_of_runs hR hp hn he

/-! ## The decision -/

theorem phases6_sponge {ty : Shape → Hdr → VerifierProgram (List StackClaim6)}
    {r : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} : (phases6 ty r w).sponge = SP.spongePhase6 := rfl

theorem phases6_typed {ty : Shape → Hdr → VerifierProgram (List StackClaim6)}
    {r : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} : (phases6 ty r w).typed = ty := rfl

/-- The header view `F6` replays `prog6` at: `hdrView` of the proof's first `hdrLen` bytes. -/
def hdrOf6 (π : ByteArray) : Hdr := hdrView P17 ((Lvm.Replay.bl π).take (V.hdrLen (toV P17)))

/-- **The `dec` field from the phase runs** (`node6E_har`'s conclusions at the node's lanes). The value
split `hsplit` with its `EvMatch`/`NoRows`/`PowLay` facts is the stream-lane bridge (NODE §7 (i)); the
commitment phase `hc` (lanes only) and `htail` (CC's ring and opening) are named. The typed run `hY` and
`htail` are taken at the header `F6` replays, `hdrOf6 π` (N4-tail: the typed instance's `pw`, `acc` and the
tree's root claims depend on the header, so a `∀ x` form could not be met). -/
theorem dec_of_runs {tyOf : Hdr → Lvm6.Ty.TyInst6}
    {ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {vk : Digest} {π : ByteArray} {acc : List V.NV}
    {L : Lvm.M3.Lay} (hL : L = Lvm6.Ty.L6)
    {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    {layY : List LEv}
    (hT : Runs M (layItems (treeItems 18) aTree) (K.treeProg 18) Pt)
    (hS : Runs M (layItems (KB.spItemsB 12) aSp) (KB.spCaller6Multi 12) Ps)
    (hK : Runs M (layItems (linkItems 12) aLink) (ksLinkProgE2 12 10 (rowsBK2 2954 3471 3936)) Pl)
    (hY : Runs M layY (Lvm6.Ty.typedProgE (tyOf (hdrOf6 π)).Ti L (tyOf (hdrOf6 π)).pw (tyOf (hdrOf6 π)).acc) Py)
    {vc vt vs vy vr vo : List V.Val}
    (hsplit : (acc.map (V.NV.val π)).reverse = vc ++ (vt ++ (vs ++ (vy ++ (vr ++ vo)))))
    (hpT : PowLay M (layItems (treeItems 18) aTree)) (hnT : NoRows vt)
    (heT : EvMatch M (layItems (treeItems 18) aTree) (vt.map toEv))
    (hpS : PowLay M (layItems (KB.spItemsB 12 ++ linkItems 12) aSp)) (hnS : NoRows vs)
    (heS : EvMatch M (layItems (KB.spItemsB 12 ++ linkItems 12) aSp) (vs.map toEv))
    (hpY : PowLay M layY) (hnY : NoRows vy) (heY : EvMatch M layY (vy.map toEv))
    {c0 : StackClaim6} (hc : afterV (commit6 P17) vc = some (.ret c0))
    (htail : ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      let t := K.toS 18 (hdrOf6 π).h ot; let s := SP.spS os lk; let ty := Lvm6.Ty.claimsOnStack oy
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17.J₀ ∧
      ∃ cl, afterV (ring P17 [t.slices, s.slices] (stackedOf c0 t s ty)) vr = some (.ret cl) ∧
        afterV (whir P17 cl) vo = some (.ret true)) :
    F6 (phases6 (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ring whir) P17 vk π acc = true := by
  unfold F6
  rw [hsplit]
  have ex : hdrOf6 π = hdrView P17 ((Lvm.Replay.bl π).take (V.hdrLen (toV P17))) := rfl
  rw [ex] at hY htail
  generalize (Lvm.Replay.bl π).take (V.hdrLen (toV P17)) = xb at hY htail ⊢
  obtain ⟨t, ht, ot, hot, rfl⟩ := tree_afterV (x := hdrView P17 xb) hT hpT hnT heT
  obtain ⟨s, hs, os, lk, hos, hlk, rfl⟩ := sponge_afterV (x := hdrView P17 xb) hS hK hpS hnS heS
  obtain ⟨ty, hy, oy, hoy, rfl⟩ := typed_afterV (i := tyOf (hdrView P17 xb)) hL hY hpY hnY heY
  obtain ⟨hJ, cl, hr, hw⟩ := htail ot os lk oy hot hos hlk hoy
  refine replay_prog6 (phases6 (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ring whir) P17 vk xb
    (vc := vc) (vt := vt) (vs := vs) (vy := vy) ?_ ?_ ?_ ?_ hJ hr hw
  · exact hc
  · exact ht
  · rw [phases6_sponge]
    exact hs
  · rw [phases6_typed]
    exact hy

/-! ## The grinds -/

/-- **The PoW rows' conclusion** (SLOT): every ground draw's PoW lane (answer word 2) passes its grind. -/
def PowLanes6 (P : List PE6) (ws : List Word) : Prop :=
  ∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g → lw ws (ansLane6 P i + 2) < 2 ^ (64 - g)

/-- **`pow` from the PoW lanes.** -/
theorem powOK6_of_lanes {P : List PE6} {ws : List Word} (hS : streamOkL6 P = true)
    (hw : hashedLen6 P ≤ 8 * ws.length) (h : PowLanes6 P ws) : PowOK6 P (decode6 P ws) := by
  intro i hi st g hk
  have ha := aOf_lanes6 hS hw hi
  have hb := ansLane6_bound hS hw (e := i) hi
  have hl : ((ws.drop (ansLane6 P i)).take 4).length = 4 := by
    rw [List.length_take, List.length_drop]; omega
  have e := Lvm.QLink.u64At_digest hl ha (k := 2) (by norm_num)
  rw [Lvm.QLink.lw_of_slice (ws := ws) (a := ansLane6 P i) (n := 4) (l := 2) (by norm_num) (by omega)] at e
  have e2 : Lvm6.Q.powLane (aOf (decode6 P ws) i) = lw ws (ansLane6 P i + 2) := e
  rw [Lvm6.Q.powOK, e2]
  exact decide_eq_true (h i hi st g hk)

/-! ## Link, header, signature -/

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

/-- **CC-8b, the level-0 weight cell** (statement). -/
def WBatchStmt (G : List (List C2 → Cell → BM C2) → C2 → List RndC → List C2 → Cell → BM C2) :
    Prop :=
  ∀ (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2)) (lam : E2) (lc : C2)
    (Pre : Mem → Prop), List.Forall₂ (fun G cl ↦ ClaimAt Pre cl G) Gs cs →
    (∀ M, Pre M → ev2 M lc = lam) →
    Whir.MA 22 (fun y ↦ (Ring.batch lam cs).1 (y.drop 5 ++ y.take 5)) →
    WAt Pre (Whir.w₀ (Ring.batch lam cs)) (G Gs lc)

/-! ## The batch -/

/-- **The level-0 weight cell**: each claim's gadget at the point `τ ++ α₀` (W1's `w₀` rotation),
then Horner at `λ₀`. -/
def wBatchG (Gs : List (List C2 → Cell → BM C2)) (lc : C2) (rc : List RndC) (τ : List C2)
    (gate : Cell) : BM C2 :=
  mapB (fun G ↦ G (τ ++ rc.map (·.α)) gate) Gs >>= fun ws ↦ g2Zero lc >>= fun z ↦ hornerG z lc ws

theorem hsA_mapClaims {Pre : Mem → Prop} (hP : Pre M) (x : List C2) {gate : Cell}
    (hg : gate.val M = 1) : ∀ {Gs : List (List C2 → Cell → BM C2)} {cs : List Ring.Claim},
    List.Forall₂ (fun G cl ↦ ClaimAt Pre cl G) Gs cs →
    HsA c M (mapB (fun G ↦ G x gate) Gs) fun ws ↦ ws.map (ev2 M) = cs.map fun cl ↦ cl.1 (x.map (ev2 M))
  | [], [], _ => hsA_pure rfl
  | _ :: _, _ :: _, List.Forall₂.cons h1 h2 =>
    hsA_bind (h1 c M hP x gate hg) fun w hw ↦ hsA_bind (hsA_mapClaims hP x hg h2) fun ws hws ↦
      hsA_pure (by rw [List.map_cons, List.map_cons, hw, hws])

/-- A table affine in its first `n` variables stays so when read on the first `n` entries, zero-padded. -/
theorem MA_ofFn_getD : ∀ (n : ℕ) (f : List E2 → E2), Whir.MA n f →
    Whir.MA n fun y ↦ f (List.ofFn fun i : Fin n ↦ y.getD i 0)
  | 0, _, _ => trivial
  | n + 1, f, h => by
    have hc : ∀ (X : E2) (x : List E2), (List.ofFn fun i : Fin (n + 1) ↦ (X :: x).getD i 0) =
        X :: List.ofFn fun i : Fin n ↦ x.getD i 0 := fun X x ↦ by simp [List.ofFn_succ]
    refine ⟨fun X x ↦ ?_, fun X ↦ ?_⟩
    · simp only [hc]
      exact h.1 X _
    · simp only [hc]
      exact MA_ofFn_getD n (fun y ↦ f (X :: y)) (h.2 X)

/-- `padD` is the identity on lists of length 22. -/
theorem padD_self {y : List E2} (hy : y.length = 22) : Whir.padD y = y :=
  List.ext_getElem (by simp [Whir.padD, hy]) fun i h1 h2 ↦ by
    simp only [Whir.padD, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ h2]

/-- **CC-8b proved** (on W1's padded `w₀`, at points of `w₀`'s 17 variables). -/
theorem wBatchHar : WBatchStmt wBatchG := by
  intro cs Gs lam lc Pre hGs hlc hma c M hP rc rs hr hl τ hτ gate hgate
  unfold wBatchG
  refine hsA_bind (hsA_mapClaims hP _ hgate hGs) fun ws hws ↦
    hsA_bind (hsA_of_hs (hs_g2Zero lc)) fun z hz ↦ hsA_of_hs (hs_mono (hs_hornerG hz lc ws)
      fun o ho ↦ ?_)
  have hα : (rs.map (·.α)).length = 5 := by rw [List.length_map, hl]
  have hma' : Whir.MA ((rs.map (·.α)).length + 17) (Whir.w₀ (Ring.batch lam cs)).2 := by
    rw [hα]
    exact MA_ofFn_getD 22 _ hma
  rw [wFolds_snd 5 rs _ hl, foldsT_MA _ _ 17 hma']
  have hτ' : τ.length = 17 := hτ
  have hpad : Whir.padD ((rs.map (·.α)) ++ τ.map (ev2 M)) = (rs.map (·.α)) ++ τ.map (ev2 M) :=
    padD_self (by rw [List.length_append, hα, List.length_map, hτ'])
  show ev2 M o = (Ring.batch lam cs).1 ((Whir.padD ((rs.map (·.α)) ++ τ.map (ev2 M))).drop 5 ++
    (Whir.padD ((rs.map (·.α)) ++ τ.map (ev2 M))).take 5)
  rw [hpad, List.drop_left' hα, List.take_left' hα]
  have hx : (τ ++ rc.map (·.α)).map (ev2 M) = τ.map (ev2 M) ++ rs.map (·.α) := by
    rw [List.map_append, rndsRep_alpha hr]
  have hd := dotF_powersF lam (cs.map fun cl ↦ cl.1 (τ.map (ev2 M) ++ rs.map (·.α)))
  rw [List.length_map] at hd
  show ev2 M o = dotF (powersF lam cs.length) (cs.map fun cl ↦ cl.1 (τ.map (ev2 M) ++ rs.map (·.α)))
  rw [hd, ← hx, ← hws, ← hlc M hP]
  show FE2.toE2 (o.val M) = _
  rw [ho, toE2_polyEvalF, List.map_map]
  rfl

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
