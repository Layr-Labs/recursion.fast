import Lvm6KStmt
import Lvm6KMultiHead
import Lvm6Format
import Lvm6FormatP17
import LvmE2QWKit
import LvmE2QWKitSem
import LvmE2VBaseLemmas
import LvmE2VProgKS
import LvmFieldE2Correct

section
-- LvmE2QLSem
section
-- LvmE2QL
-- New for lvm2 E2F (slice S1, E2F-QH2): the `KS` link `KSlink` at `E2` (V's `LvmDecideE2.ksLinkD`, the `E2` twin of
-- `LvmQLinkArithKS.ksLinkGadget`/`ksGlueE14`): the challenges, the shift sumcheck from `0`, the four values, the
-- interval shift sums `pre(H)` (`LvmQLinkArithRows.preLevel`'s twelve rows per coordinate, on the `E2` kit), the
-- gated check; and the cells the link's claims need (`eq(λ, ·)`, the selector).

/-!
# The `KS` link at `E2` (`ksLinkG2`)

V's `ksLinkD hk xl rows` (`rows = contRowsF = [1, B) ∪ [K + 1, K + 32)`):

* `hk + 5` ground challenges (`ρ = kchal[0, hk)`, `λ = kchal[hk, hk + 5)`), answers `qa + 10 i` (nonce at
  `qa − 1 + 10 i`, PoW lane `qa + 2 + 10 i`);
* the shift sumcheck from `0` (`sc2 hk`, first message `qa + 10 hk + 49`); the four values `Y, in, M, X` after it;
* **the check** `gate·(f + Sc·Y + eqEval(ρ, ρ')·(in + M + sel·X)) = 0`, `Sc = pre(B − 1) + pre(K + 31) + pre(K)`
  (`contShiftF rows ρ ρ'`, `LvmQLinkArith.preCF`), `sel = Π_{j ≥ xl} ρ'_j` (`selXF`).

`KsLinkOut2` also carries `eq(λ, ·)` (32 values) for the link's claims.
-/

set_option autoImplicit false

namespace Lvm.Q2

open Lvm Lvm.Loop Lvm.Loop.Build

/-- One coordinate of `preCF` (`LvmQLinkArith.preStep`; `LvmQLinkArithRows.preLevel`'s rows): from the tail's
`(pre, E, Pt)` to this level's, `h` the bound's bit. -/
def g2PreLevel (z : C2) (h : Bool) (x0 y0 : C2) (r : C2 × C2 × C2) : BM (C2 × C2 × C2) :=
  g2One y0 >>= fun l0 => g2One x0 >>= fun l1 =>
  g2Mul l0 x0 z >>= fun l2 => g2Mul y0 l1 z >>= fun l3 => g2Mul l0 l1 z >>= fun l4 => g2Mul y0 x0 z >>= fun l5 =>
  g2Add r.2.1 (if h then r.2.2 else z) >>= fun l6 =>
  g2Mul l3 r.1 z >>= fun l7 => g2Mul l2 l6 l7 >>= fun npre =>
  g2Mul l5 r.2.1 z >>= fun l9 => g2Mul l4 l6 l9 >>= fun nE =>
  g2Mul (if h then l5 else l4) r.2.2 z >>= fun nPt => pure (npre, nE, nPt)

/-- **`preCF xs ys H`**, the last coordinate first (`base = (0, 0, 1)`). -/
def g2PreRec (z : C2) : List C2 → List C2 → Nat → C2 × C2 × C2 → BM (C2 × C2 × C2)
  | x0 :: x, y0 :: y, H, base => g2PreRec z x y (H / 2) base >>= fun r => g2PreLevel z (H % 2 = 1) x0 y0 r
  | _, _, _, base => pure base

/-- `acc · eqEvalF xs ys = acc · Π (1 + x + y)`, one `lin` and one product per coordinate. -/
def g2EqEval (z : C2) : C2 → List C2 → List C2 → BM C2
  | acc, x :: xs, y :: ys => g2Lin 1 1 x y >>= fun f => g2Mul acc f z >>= fun acc' => g2EqEval z acc' xs ys
  | acc, _, _ => pure acc

/-- The `KS` link's outputs. -/
structure KsLinkOut2 where
  /-- The `hk + 5` challenges. -/
  kchal : List C2
  /-- The shift point `ρ'` (`hk`) and the sumcheck's final claim. -/
  shift : List C2
  final : C2
  /-- `Y, in, M, X`. -/
  vals : List C2
  /-- `eq(λ, ·)` (32 values). -/
  om : List C2
  /-- `selXF xl ρ'`. -/
  sel : C2

/-- The lanes of the link from its first answer lane `qa`: the shift sumcheck's first message, the four values. -/
def ksLinkQ1 (hk qa : Nat) : Nat := qa + 10 * hk + 49

/-- The values' lane. -/
def ksLinkQV (hk qa : Nat) : Nat := ksLinkQ1 hk qa + roundLanes2 * hk

/-- **V's `ksLinkD hk xl contRowsF`** at `E2`, `contRowsF = [1, B) ∪ [K + 1, K + 32)` (`B = spongeBlocks`,
`K = ksSplit + 399`), first answer lane `qa`, every check gated by `gate`. -/
def ksLinkG2 (hk xl B K qa : Nat) (gate : Cell) : BM KsLinkOut2 :=
  let kchal := (List.range (hk + 5)).map fun i => ld2 (qa + 10 * i)
  let rho := kchal.take hk
  let vals := (List.range 4).map fun k => ld2 (ksLinkQV hk qa + 2 * k)
  g2Zero (ld2 qa) >>= fun z => g2One z >>= fun one =>
  sc2 hk (ksLinkQ1 hk qa) z >>= fun sh =>
  let rho' := sh.1
  g2PreRec z rho rho' (B - 1) (z, z, one) >>= fun p1 =>
  g2PreRec z rho rho' (K + 31) (z, z, one) >>= fun p2 =>
  g2PreRec z rho rho' K (z, z, one) >>= fun p3 =>
  g2Add p1.1 p2.1 >>= fun s12 => g2Add s12 p3.1 >>= fun cs =>
  g2EqEval z one rho rho' >>= fun ee =>
  g2Prod z one (rho'.drop xl) >>= fun sel =>
  g2Add (vals.getD 1 default) (vals.getD 2 default) >>= fun im =>
  g2Mul sel (vals.getD 3 default) im >>= fun inner =>
  g2Mul ee inner z >>= fun t1 =>
  g2Mul cs (vals.getD 0 default) t1 >>= fun rhs =>
  g2Add sh.2 rhs >>= fun e =>
  g2Assert e gate >>= fun _ =>
  g2EqTab z [one] (kchal.drop hk) >>= fun om =>
  pure ⟨kchal, rho', sh.2, vals, om, sel⟩

/-- The PoW lanes of the link. -/
def ksLinkPow (hk qa : Nat) : List Nat :=
  (List.range (hk + 5)).map (fun i => qa + 10 * i + 2) ++ sc2Pow hk (ksLinkQ1 hk qa)

end Lvm.Q2

end

-- New for lvm2 E2F (slice S1, E2F-QH2): the `KS` link at `E2` is sound: the interval shift sums (`LvmQLinkArith`'s
-- `preCF`, here over any field of characteristic 2 with V's `eqAtF`) give V's `contShiftF contRowsF`; the gadget's
-- cells are the stream's values and its assertion is V's check.

/-!
# The `KS` link's soundness

* **`preCFF_eq`** (generic `F`): the low-bit recursion `preCFF x y H` is `(pre(H), E(H), eq(y,H)·eq(x,H))`,
  `pre(H) = Σ_{k<H} eq(y, k)·eq(x, k + 1)`, for `H < 2^|x|`; **`contShiftF_pre`**: `contShiftF` on
  `[1, B) ∪ [K + 1, K + 32)` is `pre(B − 1) + pre(K + 31) + pre(K)`.
-/

set_option autoImplicit false

namespace Lvm.Q2

open Lvm Lvm.E2V Finset

section Gen

variable {F : Type} [Field F] [CharP F 2]

/-- `pre(H) = Σ_{k<H} eq(y, k)·eq(x, k + 1)`. -/
def preSumF (x y : List F) (H : ℕ) : F := ∑ k ∈ range H, E2V.eqAtF y k * E2V.eqAtF x (k + 1)

/-- `E(H) = Σ_{k<H} eq(y, k)·eq(x, k)`. -/
def eSumF (x y : List F) (H : ℕ) : F := ∑ k ∈ range H, E2V.eqAtF y k * E2V.eqAtF x k

/-- One level of the recursion (`LvmQLinkArith.preStep`). -/
def preStepF (x0 y0 : F) (h : Bool) (r : F × F × F) : F × F × F :=
  let E1 := if h then r.2.1 + r.2.2 else r.2.1
  ((1 + y0) * x0 * E1 + y0 * (1 + x0) * r.1,
   (1 + y0) * (1 + x0) * E1 + y0 * x0 * r.2.1,
   (if h then y0 * x0 else (1 + y0) * (1 + x0)) * r.2.2)

/-- **The recursion**, base `(0, 0, 1)`. -/
def preCFF : List F → List F → ℕ → F × F × F
  | x0 :: x, y0 :: y, H => preStepF x0 y0 (H % 2 = 1) (preCFF x y (H / 2))
  | _, _, _ => (0, 0, 1)

theorem eqAtF_even' (r : F) (rs : List F) (w : ℕ) : E2V.eqAtF (r :: rs) (2 * w) = (1 + r) * E2V.eqAtF rs w := by
  show (if 2 * w % 2 = 1 then r else 1 + r) * E2V.eqAtF rs (2 * w / 2) = _
  rw [if_neg (by omega), show 2 * w / 2 = w by omega]

theorem eqAtF_odd' (r : F) (rs : List F) (w : ℕ) : E2V.eqAtF (r :: rs) (2 * w + 1) = r * E2V.eqAtF rs w := by
  show (if (2 * w + 1) % 2 = 1 then r else 1 + r) * E2V.eqAtF rs ((2 * w + 1) / 2) = _
  rw [if_pos (by omega), show (2 * w + 1) / 2 = w by omega]

theorem sum_range_two_mulF (g : ℕ → F) : ∀ N : ℕ,
    ∑ x ∈ range (2 * N), g x = ∑ x ∈ range N, (g (2 * x) + g (2 * x + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_two_mulF g N,
      sum_range_succ]
    ring

theorem sum_range_parityF (f : ℕ → F) (H : ℕ) :
    ∑ k ∈ range H, f k = ∑ k ∈ range (H / 2 + H % 2), f (2 * k) + ∑ k ∈ range (H / 2), f (2 * k + 1) := by
  rcases Nat.mod_two_eq_zero_or_one H with h0 | h1
  · have hH : H = 2 * (H / 2) := by omega
    rw [h0, Nat.add_zero]
    conv_lhs => rw [hH]
    rw [sum_range_two_mulF, sum_add_distrib]
  · have hH : H = 2 * (H / 2) + 1 := by omega
    rw [h1]
    conv_lhs => rw [hH]
    rw [sum_range_succ, sum_range_two_mulF, sum_add_distrib, sum_range_succ]
    ring

theorem preSumF_cons (x0 y0 : F) (x y : List F) (H : ℕ) :
    preSumF (x0 :: x) (y0 :: y) H =
      (1 + y0) * x0 * eSumF x y (H / 2 + H % 2) + y0 * (1 + x0) * preSumF x y (H / 2) := by
  unfold preSumF eSumF
  rw [sum_range_parityF (fun k => E2V.eqAtF (y0 :: y) k * E2V.eqAtF (x0 :: x) (k + 1)) H, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_) (sum_congr rfl fun k _ => ?_)
  · rw [eqAtF_even', eqAtF_odd']; ring
  · rw [eqAtF_odd', show 2 * k + 1 + 1 = 2 * (k + 1) by ring, eqAtF_even']; ring

theorem eSumF_cons (x0 y0 : F) (x y : List F) (H : ℕ) :
    eSumF (x0 :: x) (y0 :: y) H =
      (1 + y0) * (1 + x0) * eSumF x y (H / 2 + H % 2) + y0 * x0 * eSumF x y (H / 2) := by
  unfold eSumF
  rw [sum_range_parityF (fun k => E2V.eqAtF (y0 :: y) k * E2V.eqAtF (x0 :: x) k) H, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_) (sum_congr rfl fun k _ => ?_)
  · rw [eqAtF_even', eqAtF_even']; ring
  · rw [eqAtF_odd', eqAtF_odd']; ring

theorem ptF_cons (x0 y0 : F) (x y : List F) (H : ℕ) :
    E2V.eqAtF (y0 :: y) H * E2V.eqAtF (x0 :: x) H =
      (if H % 2 = 1 then y0 * x0 else (1 + y0) * (1 + x0)) * (E2V.eqAtF y (H / 2) * E2V.eqAtF x (H / 2)) := by
  show (if H % 2 = 1 then y0 else 1 + y0) * E2V.eqAtF y (H / 2) *
    ((if H % 2 = 1 then x0 else 1 + x0) * E2V.eqAtF x (H / 2)) = _
  split <;> ring

theorem eSumF_succ_bit (x y : List F) (H : ℕ) :
    (if H % 2 = 1 then eSumF x y (H / 2) + E2V.eqAtF y (H / 2) * E2V.eqAtF x (H / 2) else eSumF x y (H / 2)) =
      eSumF x y (H / 2 + H % 2) := by
  rcases Nat.mod_two_eq_zero_or_one H with h0 | h1
  · rw [h0]; simp
  · rw [h1, if_pos rfl, eSumF, eSumF, sum_range_succ]

/-- **The recursion's closed form** (`H < 2^|x|`). -/
theorem preCFF_eq : ∀ (x y : List F) (H : ℕ), x.length = y.length → H < 2 ^ x.length →
    preCFF x y H = (preSumF x y H, eSumF x y H, E2V.eqAtF y H * E2V.eqAtF x H)
  | [], [], H, _, hH => by
    obtain rfl : H = 0 := by simpa using hH
    simp [preCFF, preSumF, eSumF]
  | x0 :: x, y0 :: y, H, h, hH => by
    have ih := preCFF_eq x y (H / 2) (by simpa using h) (by
      simp only [List.length_cons, pow_succ] at hH; omega)
    rw [show preCFF (x0 :: x) (y0 :: y) H = preStepF x0 y0 (H % 2 = 1) (preCFF x y (H / 2)) from rfl, ih,
      preSumF_cons, eSumF_cons, ptF_cons, ← eSumF_succ_bit]
    unfold preStepF
    by_cases hb : H % 2 = 1 <;> simp [hb]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h

/-- The rows `[1, B) ∪ [K + 1, K + 32)` (V's `contRowsF` with `B = spongeBlocksF`, `K = ksSplit + 399`). -/
def rowsBK (B K : ℕ) : List ℕ := (List.range (B - 1)).map (· + 1) ++ (List.range 31).map (K + 1 + ·)

theorem lsum_range (f : ℕ → F) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsum_range f n, sum_range_succ]; simp

/-- **`contShiftF` on the two intervals** is `pre(B − 1) + pre(K + 31) + pre(K)`. -/
theorem contShiftF_pre (B K : ℕ) (rho rho' : List F) :
    contShiftF (rowsBK B K) rho rho' = preSumF rho rho' (B - 1) + preSumF rho rho' (K + 31) + preSumF rho rho' K := by
  rw [contShiftF, sumF_eq_sum, rowsBK, List.map_append, List.sum_append, List.map_map, List.map_map, lsum_range,
    lsum_range]
  have e1 : ∑ i ∈ range (B - 1), ((fun i => E2V.eqAtF rho i * E2V.eqAtF rho' (i - 1)) ∘ (· + 1)) i =
      preSumF rho rho' (B - 1) := by
    unfold preSumF
    refine sum_congr rfl fun k _ => ?_
    simp only [Function.comp_apply, Nat.add_sub_cancel]; ring
  have e2 : preSumF rho rho' (K + 31) = preSumF rho rho' K +
      ∑ i ∈ range 31, ((fun i => E2V.eqAtF rho i * E2V.eqAtF rho' (i - 1)) ∘ (K + 1 + ·)) i := by
    unfold preSumF
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [Function.comp_apply, show K + 1 + k - 1 = K + k by omega, show K + k + 1 = K + 1 + k by omega]; ring
  rw [e1, e2]
  linear_combination (-preSumF rho rho' K) * CharTwo.two_eq_zero (R := F)

end Gen

/-! ## The gadget -/

instance charP_FE2 : CharP FE2 2 :=
  charP_of_injective_algebraMap (fun a b h => by
    have := congrArg FE2.re h
    rw [FE2.algebraMap_eq_ofK, FE2.algebraMap_eq_ofK] at this
    exact this) 2

open Lvm.Loop Lvm.Loop.Build Lvm.Har

variable {c : Ctx} {M : Mem}

/-- **Holds and asserts**: on a memory where the gadget's segments hold and its assertions hold, `P` of its output. -/
def HsA {α : Type} (c : Ctx) (M : Mem) (m : BM α) (P : α → Prop) : Prop :=
  ∀ p : Ptr, SegsHold c M p (m p).2 → SegsAssert M p (m p).2 → P (m p).1

theorem hsA_of_hs {α : Type} {m : BM α} {P : α → Prop} (h : Hs c M m P) : HsA c M m P := fun p hh _ => h p hh

theorem hsA_bind {α β : Type} {m : BM α} {f : α → BM β} {P : α → Prop} {Q : β → Prop}
    (hm : HsA c M m P) (hf : ∀ a, P a → HsA c M (f a) Q) : HsA c M (m >>= f) Q := by
  intro p hh ha
  rw [hold_bind] at hh; rw [assert_bind] at ha
  have := hf _ (hm p hh.1 ha.1) _ hh.2 ha.2
  rwa [bind_apply] at *

theorem hsA_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : HsA c M (pure a) P := fun _ _ _ => h

theorem hsA_mono {α : Type} {m : BM α} {P Q : α → Prop} (h : HsA c M m P) (hPQ : ∀ a, P a → Q a) : HsA c M m Q :=
  fun p hh ha => hPQ _ (h p hh ha)

/-- **An `E2` assertion with gate `1`** makes the value `0`. -/
theorem hsA_g2Assert (a : C2) (gate : Cell) (hg : gate.val M = 1) : HsA c M (g2Assert a gate) (fun _ => a.val M = 0) := by
  intro p _ ha
  simp only [g2Assert] at ha
  rw [assert_bind] at ha
  have h0 := assert0_spec ha.1
  have h1 := assert0_spec ha.2
  rw [hg, one_mul] at h0 h1
  apply FE2.ext_coord
  · show (a.re.val M).c₀ = (0 : FE2).re
    rw [h0]; rfl
  · show (a.im.val M).c₀ = (0 : FE2).im
    rw [h1]; rfl

/-- One level's values. -/
theorem hs_g2PreLevel {z : C2} (hz : z.val M = 0) (h : Bool) (x0 y0 : C2) (r : C2 × C2 × C2) :
    Hs c M (g2PreLevel z h x0 y0 r) (fun o => (o.1.val M, o.2.1.val M, o.2.2.val M) =
      preStepF (x0.val M) (y0.val M) h (r.1.val M, r.2.1.val M, r.2.2.val M)) := by
  unfold g2PreLevel
  refine hs_bind (hs_g2One _) fun l0 h0 => hs_bind (hs_g2One _) fun l1 h1 =>
    hs_bind (hs_g2Mul _ _ _) fun l2 h2 => hs_bind (hs_g2Mul _ _ _) fun l3 h3 =>
    hs_bind (hs_g2Mul _ _ _) fun l4 h4 => hs_bind (hs_g2Mul _ _ _) fun l5 h5 =>
    hs_bind (hs_g2Add _ _) fun l6 h6 => hs_bind (hs_g2Mul _ _ _) fun l7 h7 =>
    hs_bind (hs_g2Mul _ _ _) fun np hnp => hs_bind (hs_g2Mul _ _ _) fun l9 h9 =>
    hs_bind (hs_g2Mul _ _ _) fun nE hnE => hs_bind (hs_g2Mul _ _ _) fun nPt hnPt => hs_pure ?_
  simp only [preStepF]
  cases h
  · simp only [Bool.false_eq_true, if_false] at h6 hnPt ⊢
    rw [hnp, hnE, hnPt, h7, h9, h6, h2, h3, h4, h5, h0, h1, hz]
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  · simp only [if_true] at h6 hnPt ⊢
    rw [hnp, hnE, hnPt, h7, h9, h6, h2, h3, h4, h5, h0, h1, hz]
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

/-- **The recursion's values** are `preCFF`'s (base `(0, 0, 1)`). -/
theorem hs_g2PreRec {z one : C2} (hz : z.val M = 0) (ho : one.val M = 1) : ∀ (x y : List C2) (H : ℕ),
    Hs c M (g2PreRec z x y H (z, z, one)) (fun o => (o.1.val M, o.2.1.val M, o.2.2.val M) =
      preCFF (x.map (C2.val M)) (y.map (C2.val M)) H)
  | x0 :: x, y0 :: y, H => hs_bind (hs_g2PreRec hz ho x y (H / 2)) fun r hr =>
    hs_mono (hs_g2PreLevel hz _ x0 y0 r) fun o ho' => by
      rw [ho', List.map_cons, List.map_cons, preCFF, ← hr]
  | [], _, H => hs_pure (by simp [preCFF, hz, ho])
  | _ :: _, [], H => hs_pure (by simp [preCFF, hz, ho])

theorem eqEvalF_cons' (a b : FE2) (x y : List FE2) :
    E2V.eqEvalF (a :: x) (b :: y) = (1 + a + b) * E2V.eqEvalF x y := by
  unfold E2V.eqEvalF
  rw [List.zipWith_cons_cons, ← List.prod_eq_foldl, ← List.prod_eq_foldl, List.prod_cons]

theorem hs_g2EqEval {z : C2} (hz : z.val M = 0) : ∀ (acc : C2) (xs ys : List C2), xs.length = ys.length →
    Hs c M (g2EqEval z acc xs ys) (fun r => r.val M = acc.val M * E2V.eqEvalF (xs.map (C2.val M)) (ys.map (C2.val M)))
  | acc, x :: xs, y :: ys, h => hs_bind (hs_g2Lin 1 1 x y) fun f hf => hs_bind (hs_g2Mul acc f z) fun a ha =>
    hs_mono (hs_g2EqEval hz a xs ys (by simpa using h)) fun r hr => by
      rw [hr, ha, hf, hz, List.map_cons, List.map_cons, eqEvalF_cons', show FE2.ofK 1 = (1 : FE2) from rfl]
      ring
  | acc, [], [], _ => hs_pure (by simp [E2V.eqEvalF])
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h

theorem prodF_eq (l : List FE2) : E2V.prodF l = l.prod := by
  unfold E2V.prodF; rw [← List.prod_eq_foldl]

theorem sc2Ans_length (R q : ℕ) : (sc2Ans R q).length = R := by simp [sc2Ans]

/-- **The `KS` link gadget is sound**: with the gate on, where its rows hold and its assertion holds, its outputs
are the stream's values and V's `ksLinkD` check holds on them (`contShiftF` on `[1, B) ∪ [K + 1, K + 32)`). -/
theorem ksLinkG2_sound {hk xl B K qa : ℕ} {gate : Cell} (hg : gate.val M = 1) (hB : B - 1 < 2 ^ hk)
    (hK : K + 31 < 2 ^ hk) :
    HsA c M (ksLinkG2 hk xl B K qa gate) (fun o =>
      o.kchal = (List.range (hk + 5)).map (fun i => ld2 (qa + 10 * i)) ∧
      o.shift = (sc2Ans hk (ksLinkQ1 hk qa)).map ld2 ∧
      o.vals = (List.range 4).map (fun k => ld2 (ksLinkQV hk qa + 2 * k)) ∧
      o.final.val M = scFold2 (fun k => (ld2 k).val M) hk (ksLinkQ1 hk qa) 0 ∧
      o.om.map (C2.val M) = E2V.eqKernelF ((o.kchal.drop hk).map (C2.val M)) ∧
      o.sel.val M = E2V.selXF xl (o.shift.map (C2.val M)) ∧
      o.final.val M = contShiftF (rowsBK B K) ((o.kchal.take hk).map (C2.val M)) (o.shift.map (C2.val M)) *
          (o.vals.getD 0 default).val M +
        E2V.eqEvalF ((o.kchal.take hk).map (C2.val M)) (o.shift.map (C2.val M)) *
          ((o.vals.getD 1 default).val M + (o.vals.getD 2 default).val M +
            E2V.selXF xl (o.shift.map (C2.val M)) * (o.vals.getD 3 default).val M)) := by
  unfold ksLinkG2
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz => hsA_bind (hsA_of_hs (hs_g2One z)) fun one ho => ?_
  rw [hz, add_zero] at ho
  refine hsA_bind (hsA_of_hs (hs_sc2 hk (ksLinkQ1 hk qa) z)) fun sh ⟨hs1, hs2⟩ => ?_
  have hlr : (((List.range (hk + 5)).map fun i => ld2 (qa + 10 * i)).take hk).length = hk := by simp
  have hl' : sh.1.length = hk := by rw [hs1, List.length_map, sc2Ans_length]
  have hlv : ((((List.range (hk + 5)).map fun i => ld2 (qa + 10 * i)).take hk).map (C2.val M)).length = hk := by
    simp
  have hl'v : (sh.1.map (C2.val M)).length = hk := by simp [hl']
  refine hsA_bind (hsA_of_hs (hs_g2PreRec hz ho _ _ (B - 1))) fun p1 hp1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2PreRec hz ho _ _ (K + 31))) fun p2 hp2 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2PreRec hz ho _ _ K)) fun p3 hp3 => ?_
  rw [preCFF_eq _ _ _ (by rw [hlv, hl'v]) (by rw [hlv]; exact hB)] at hp1
  rw [preCFF_eq _ _ _ (by rw [hlv, hl'v]) (by rw [hlv]; exact hK)] at hp2
  rw [preCFF_eq _ _ _ (by rw [hlv, hl'v]) (by rw [hlv]; omega)] at hp3
  simp only [Prod.mk.injEq] at hp1 hp2 hp3
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun s12 h12 => hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun cs hcs => ?_
  refine hsA_bind (hsA_of_hs (hs_g2EqEval hz one _ _ (by rw [hlr, hl']))) fun ee hee => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Prod hz one _)) fun sel hsel => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun im him => hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun inner hin => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun t1 ht1 => hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun rhs hrhs => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e he => hsA_bind (hsA_g2Assert e gate hg) fun _ hE => ?_
  refine hsA_of_hs (hs_bind (hs_g2EqTab hz [one] _) fun om hom => hs_pure ?_)
  have hsel' : sel.val M = E2V.selXF xl (sh.1.map (C2.val M)) := by
    rw [hsel, ho, one_mul, E2V.selXF, prodF_eq, List.map_drop]
  refine ⟨rfl, hs1, rfl, by rw [hs2, hz], by rw [hom, List.map_cons, ho]; rfl, hsel', ?_⟩
  have hfin : sh.2.val M = rhs.val M := by
    rw [he] at hE
    linear_combination hE - (rhs.val M) * CharTwo.two_eq_zero (R := FE2)
  simp only
  rw [hfin, hrhs, ht1, hin, him, hsel', hee, ho, one_mul, hz, add_zero, hcs, h12, contShiftF_pre, ← hp1.1, ← hp2.1,
    ← hp3.1]
  ring

end Lvm.Q2

end

-- New for lvm6 (WP CB). The frozen statements of the child-verification circuit's Keccak family:
-- the node circuit's re-execution of the child's tree batch, sponge caller and sponge link
-- (`docs/lvm6/stages/CB-circuit.md`). Season 1's builder (`Lvm.Loop.Build`, `BM`), its `E2` kit
-- (`LvmE2QWKit`) and its gadget logic (`HsA`, `LvmE2QLSem`), as CA uses them.

/-!
# CB's frozen statements

**The `V` side is K1's DSL programs.** The node circuit re-executes the child's Keccak phases:
`treeProg κ` (FORMAT6 §6.2), `spCaller6 h` (§6.3 with §T's caller) and season 1's
`ksLinkProgE2` (§T's link). A HAR (honest arithmetisation relation) says: on a memory where the
gadget's rows and gated assertions hold (`HsA`, gate `1`), for every event list whose
observables are the stream lanes (`EvMatch`) and whose ground draws pass their grinds on the PoW
lane (`PowLay`), the program **returns** after exactly those events (`after evs = some (ret out)`)
and the gadget's output cells are `out`'s fields (`Rep`). With `after_bind_append` the phases
compose along the child's whole program, so `node6` chains them in schedule order.

* **Stream geometry** (FORMAT6 §3, §4): an entry is `enc64 |q|` (1 lane), the query, the answer
  (4 lanes); a chain query is `st` (4 lanes) then `buf`. `layItems its a` lays FORMAT6 items
  (`Lvm6.Item`, WP-S's type) from the lane `a` of the current entry's `buf`: `E k` = `k` scalars
  of 2 lanes, `K k` = `k` lanes, `G g` = the nonce lane, then the answer (next entry's `buf` 10
  lanes on), `D k` = `k` answers with empty `buf` (9 lanes apart).
* **Events** (`LEv`): `e a` an `E2` scalar at lanes `a, a+1`; `k a` an 8-byte word at `a` (a `K`
  word or a nonce); `d a g` a draw whose answer starts at `a`, its PoW lane `a + 2` at grind `g`
  (`g = 0`: further draw, no check). `EvMatch` asks only what the programs observe (`e2OfE` of a
  scalar, lane 0 of a word, the three lanes of an answer), so it holds for any codec that puts the
  stream bytes into those limbs.
* **The statements** take the generator as an argument (CB's gadgets land against them, a proof
  never changes them): `TreeHarStmt G` (CB-1), `SpHarStmt G` (CB-2), `LinkHarStmt G` (CB-3).
  `treeItems κ`, `spItems h` are WP-S's `treePart`/`keccakCore` at `κ`, so the layouts follow
  `sched6` (`treeItems_P18` (in `Lvm6P18Park` since INT11), `treeItems_P17`: equal to `P18.treePart`, `P17.treePart`, by `rfl`).

Category: the programs and `Lvm6.Item` are frozen elsewhere (K1, S); `layItems`, `EvMatch`,
`PowLay`, `Har` and the `Rep` relations are Category A (specification of intent, CB).
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)

/-! ## Stream geometry and events -/

/-- An event slot of a phase: an `E2` scalar at lanes `a, a+1`; an 8-byte word at `a`; a draw
whose answer starts at `a` (PoW lane `a + 2`) at grind `g`. -/
inductive LEv where
  | e (a : ℕ)
  | k (a : ℕ)
  | d (a g : ℕ)
  deriving DecidableEq, Repr

/-- The further draws of `pos i g` at the node's shape `P17` (`draws − 1`; PORT17: level 2 has 3, not 4). -/
def posD (i : ℕ) : ℕ := (P17.levs.getD i default).draws - 1

/-- The lanes of `cap i` at the node's shape `P17`: `32·2^lv` bytes. -/
def capL (i : ℕ) : ℕ := 4 * 2 ^ (P17.levs.getD i default).lv

/-- **The event slots of FORMAT6 items** laid from lane `a` (the current entry's `buf`): `G g`'s
nonce at `a`, its answer at `a + 1`, the next `buf` at `a + 10`; a further draw's answer at `a`,
the next `buf` at `a + 9`; a bind `B` is one such draw (grind 0, value ignored). `pos i g` is laid as
V1's walk reads it (FORMAT6 v2.5.3 §5, CA2's `itOfs`): its ground group `G g`, then `D(draws − 1)`
(`posD i`, level `i` of `P17`); a cap `cap i` occupies its `4·2^lv` lanes (its bytes are buffered into the
next query, V1's `fsLensAux`) and is not an event; an opening is laid by CC's `openStride` geometry (no
lanes here). WP NODE's `laneChk_P17` checks these lane counts against the plan of `sched6 P17`. Caps,
openings and positions do not occur in the Keccak phases. -/
def layItems : List Item → ℕ → List LEv
  | [], _ => []
  | .E n :: its, a => (List.range n).map (fun i ↦ LEv.e (a + 2 * i)) ++ layItems its (a + 2 * n)
  | .K n :: its, a => (List.range n).map (fun i ↦ LEv.k (a + i)) ++ layItems its (a + n)
  | .G g :: its, a => [LEv.k a, LEv.d (a + 1) g] ++ layItems its (a + 10)
  | .D n :: its, a => (List.range n).map (fun i ↦ LEv.d (a + 9 * i) 0) ++ layItems its (a + 9 * n)
  | .B :: its, a => [LEv.d a 0] ++ layItems its (a + 9)
  | .pos i g :: its, a => [LEv.k a, LEv.d (a + 1) g] ++
      ((List.range (posD i)).map (fun j ↦ LEv.d (a + 10 + 9 * j) 0) ++ layItems its (a + 10 + 9 * posD i))
  | .cap i :: its, a => layItems its (a + capL i)
  | .open _ :: its, a => layItems its a

/-- The lane after the items (the next `buf`). -/
def layEnd : List Item → ℕ → ℕ
  | [], a => a
  | .E n :: its, a => layEnd its (a + 2 * n)
  | .K n :: its, a => layEnd its (a + n)
  | .G _ :: its, a => layEnd its (a + 10)
  | .D n :: its, a => layEnd its (a + 9 * n)
  | .B :: its, a => layEnd its (a + 9)
  | .pos i _ :: its, a => layEnd its (a + 10 + 9 * posD i)
  | .cap i :: its, a => layEnd its (a + capL i)
  | .open _ :: its, a => layEnd its a

/-- A `K` cell's word in the DSL's field. -/
def lk (M : Mem) (a : ℕ) : K := FK.toBF64 (M.k a)

/-- A `K`-typed cell's word. -/
def kv (M : Mem) (x : Cell) : K := FK.toBF64 (x.val M).c₀

/-- An `E2` operand's value in the DSL's field. -/
def ev2 (M : Mem) (x : C2) : E2 := FE2.toE2 (x.val M)

/-- **One event matches its slot**: the observables of the event are the stream lanes. -/
def EvM (M : Mem) : LEv → Ev → Prop
  | .e a, .read x => e2OfE x = ev2 M (ld2 a)
  | .k a, .read x => x.limb 0 = lk M a
  | .d a _, .sample x => x.limb 0 = lk M a ∧ x.limb 1 = lk M (a + 1) ∧ x.limb 2 = lk M (a + 2)
  | _, _ => False

/-- **The events match the slots**, one for one, in order. -/
def EvMatch (M : Mem) (lay : List LEv) (evs : List Ev) : Prop := List.Forall₂ (EvM M) lay evs

/-- **Every ground draw of the slots passes its grind** on its PoW lane (`< 2^(64−g)`). -/
def PowLay (M : Mem) (lay : List LEv) : Prop :=
  ∀ a g, LEv.d a g ∈ lay → kToNat (lk M (a + 2)) < 2 ^ (64 - g)

/-- **A HAR**: with the gate on, where the gadget's rows and assertions hold, every matching event
list with passing grinds makes the program return, and the outputs are represented. -/
def Har {α β : Type} (gate : Cell) (g : BM α) (prog : VerifierProgram β) (lay : List LEv)
    (Rep : Mem → α → β → Prop) : Prop :=
  ∀ (c : Ctx) (M : Mem), gate.val M = 1 → HsA c M g fun o ↦
    PowLay M lay → ∀ evs, EvMatch M lay evs → ∃ out, prog.after evs = some (.ret out) ∧ Rep M o out

/-! ## The phases' items (WP-S's lists at `κ`) -/

/-- The tree batch's items for `2^κ` rows (zero-midstate `16:1` RMFE `D = 24, S = 1`): `P18.treePart` at `κ, layers=24`. -/
def treeItems (κ : ℕ) : List Item :=
  Shape.treePart { P18 with logN := κ - 1, κ := κ, layers := 24, treeTape := true }

/-- **§T, the sponge caller** (frozen by CB): `h` ground draws `G(1)`, the 25 output scalars. -/
def spCallerItems (h : ℕ) : List Item := rep h [.G 1] ++ [.E 25]

/-- **§T, the sponge link** (frozen by CB): `hk + 5` ground draws `G(1)`, `hk` plain rounds
`R(2, 2)`, the four values `E(4)` (season 1's `ksLinkProgE2`). -/
def linkItems (hk : ℕ) : List Item := rep (hk + 5) [.G 1] ++ rep hk (rnd 2 2) ++ [.E 4]

/-- The tree items at the node's shape `P17` are WP-S's. -/
theorem treeItems_P17 : treeItems 18 = P17.treePart := rfl

end Lvm6.QK

namespace Lvm6.KB

open Lvm6 (Item rep rnd)

/-- One unpacked multi-segment layer's items (`κ + 3` instance+segment rounds, 11 position rounds). -/
def layerItemsB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 11 (rnd 3 2) ++ [.E 3, .G 2]

/-- Multi-segment head items: `G(4) D(7)`, `c_st`, 3 unpacked layers, 8 slot rounds, `c_out`. -/
def headCoreItemsB (κ : ℕ) : List Item :=
  [.G 4, .D 7] ++ ([.E 1] ++ (rep 3 (layerItemsB κ) ++ (rep 8 (rnd 2 2) ++ [.E 1])))

/-- Unpacked multi-segment sponge core items: head + 8 slot rounds + 64 slices. -/
def coreItemsB (κ : ℕ) : List Item :=
  headCoreItemsB κ ++ rep 8 (rnd 2 2) ++ [.E 64]

/-- Multi-segment sponge caller + core items (`h` instance coords + 25 outputs + core). -/
def spItemsB (h : ℕ) : List Item :=
  rep h [.G 1] ++ [.E 25] ++ coreItemsB h

theorem layerItemsB_eq (κ : ℕ) : layerItemsB κ =
    rep (κ + 3) (rnd 2 2) ++ (rep 11 (rnd 3 2) ++ ([.E 3] ++ [.G 2])) := by
  simp only [layerItemsB, List.append_assoc, List.cons_append, List.nil_append]

theorem spItemsB_eq (h : ℕ) : spItemsB h =
    rep h [.G 1] ++ ([.E 25] ++ (headCoreItemsB h ++ (rep 8 (rnd 2 2) ++ [.E 64]))) := by
  simp only [spItemsB, coreItemsB, headCoreItemsB, List.append_assoc, List.cons_append, List.nil_append]

end Lvm6.KB

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)

/-- The multi-segment sponge items at `P17` (caller + core + link) match `P17.spongePart`. -/
theorem spItemsB_P17 : Lvm6.KB.spItemsB 12 ++ linkItems 12 = P17.spongePart := by decide +kernel

/-! ## What the gadgets hand on -/

/-- **The tree gadget's outputs** (zero-midstate `D = 24, S = 1`): `δ` (`K` cells), `ρ`, `D⁰ D¹`,
`u`, the slice point (`κ + 4` coords) and the 64 slices. -/
structure TreeOutC where
  δ : List Cell
  ρ : List C2
  dd : List C2
  u : C2
  pt : List C2
  s : List C2

/-- The tree gadget's cells represent the program's output. -/
def TreeRep (M : Mem) (o : TreeOutC) (out : Lvm6.K.TreeOut) : Prop :=
  o.δ.map (kv M) = out.δ ∧ o.ρ.map (ev2 M) = out.ρ ∧ o.dd.map (ev2 M) = out.dd ∧
    ev2 M o.u = out.u ∧ o.pt.map (ev2 M) = out.en.pt ∧ o.s.map (ev2 M) = out.en.s

/-- **The sponge caller gadget's outputs**: `r`, the 25 output scalars, the middle opening's point
and word, the slice point and the slices (what `SpongeClaims` reads). -/
structure SpOutC where
  r : List C2
  v : List C2
  ϱm : List C2
  cout : C2
  pt : List C2
  s : List C2

/-- The sponge caller gadget's cells represent the program's output. -/
def SpRep (M : Mem) (o : SpOutC) (out : SpOut) : Prop :=
  o.r.map (ev2 M) = out.1 ∧ o.v.map (ev2 M) = out.2.1 ∧ o.ϱm.map (ev2 M) = out.2.2.1.ϱm ∧
    ev2 M o.cout = out.2.2.1.cout ∧ o.pt.map (ev2 M) = out.2.2.2.pt ∧ o.s.map (ev2 M) = out.2.2.2.s

/-- **The sponge link gadget's outputs**: the `hk + 5` challenges, the shift point and final
claim, the four values `Y, in, M, X` (what `KsClaimsE2` reads). -/
structure LinkOutC where
  kchal : List C2
  shift : List C2
  final : C2
  vals : List C2

/-- The link gadget's cells represent the program's output. -/
def LinkRep (M : Mem) (o : LinkOutC) (out : List E2 × (List E2 × E2) × List E2) : Prop :=
  o.kchal.map (ev2 M) = out.1 ∧ o.shift.map (ev2 M) = out.2.1.1 ∧ ev2 M o.final = out.2.1.2 ∧
    o.vals.map (ev2 M) = out.2.2

/-! ## The frozen HAR statements -/

/-- **CB-1, the tree batch** (statement): the generator `G κ a gate` (lanes from `a`, gated by
`gate`) re-executes `treeProg κ` on the stream laid out by `treeItems κ`. -/
def TreeHarStmt (G : ℕ → ℕ → Cell → BM TreeOutC) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ (a : ℕ) (gate : Cell),
    Har gate (G κ a gate) (treeProg κ) (layItems (treeItems κ) a) TreeRep

/-- **CB-2 multi-segment (`D = 3, S = 8`), the sponge caller** (statement):
`G h a gate` re-executes `KB.spCaller6Multi h` on `KB.spItemsB h`. -/
def SpHarMultiStmt (G : ℕ → ℕ → Cell → BM SpOutC) : Prop :=
  ∀ h, 5 ≤ h → ∀ (a : ℕ) (gate : Cell),
    Har gate (G h a gate) (Lvm6.KB.spCaller6Multi h) (layItems (Lvm6.KB.spItemsB h) a) SpRep

/-- **CB-3, the sponge link** (statement): `G hk xl B K a gate` re-executes season 1's
`ksLinkProgE2 hk xl rows` with `rows = [1, B) ∪ [K + 1, K + 32)` (`rowsBK B K`). -/
def LinkHarStmt (G : ℕ → ℕ → ℕ → ℕ → ℕ → Cell → BM LinkOutC) : Prop :=
  ∀ (hk xl B K : ℕ), B - 1 < 2 ^ hk → K + 31 < 2 ^ hk → ∀ (a : ℕ) (gate : Cell),
    Har gate (G hk xl B K a gate) (ksLinkProgE2 hk xl (rowsBK B K)) (layItems (linkItems hk) a)
      LinkRep

end Lvm6.QK
