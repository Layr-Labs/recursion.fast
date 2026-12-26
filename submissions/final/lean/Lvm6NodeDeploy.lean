import Lvm6NodeQ
import Lvm6QDStmt
import Lvm6QSig
import Lvm6QCFinB
import Lvm6SpProg
import Lvm6TyStmt
import Lvm6QDWire
import LvmTypedLayout
import Lvm6QCRing6
import Lvm6QKStmt
import Lvm6QFormat
import Lvm6QLinkBridge
import Lvm6P17Memo
import LvmVFastQ
import Lvm6QltF
import Lvm6QLinkP17
import TerminalHorner10
import MultiproofCircuitLink
import SmallCapsLayerStatic

section
-- Lvm6QDSig
-- New for lvm6 (WP CD). `σ_leaf`'s copy rows: `STREAM` holds `σ_leaf` in `readSig`'s order (CD's
-- frozen layout, X2's reader), season 1's leaf walk reads it in `permC` order (`sigAtP`, roll #33).

/-!
# `σ_leaf`'s copy rows

**`sigLeafCopy6 dst src fg`**: 597 gated equalities, from the stream cells of `σ_leaf` (from `src`,
`readSig`'s order: index, 133 chain values, 16 siblings, 4 words each) to the cells the leaf walk
reads (from `dst`, chain `i` at `dst + 1 + 4·posC i`). **`sigLeafCopy6_spec`**: with the gate on,
`sigAtP M.k dst = sigAt' M.k src`, so `qsig6 I Il sb` with `Il.sg = dst` checks `σ_leaf` as stored.
-/

set_option autoImplicit false

namespace Lvm6.QD

open RecursionFast Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig

/-- The copies `(walk cell, stream cell)`. -/
def sigPairs6 (dst src : ℕ) : List (ℕ × ℕ) :=
  [(dst, src)] ++ (List.range wotsLen).flatMap (fun i ↦ (List.range 4).map fun l ↦
    (dst + 1 + 4 * posC i + l, src + 1 + 4 * i + l)) ++
    (List.range (4 * sigHeight)).map fun j ↦ (dst + 533 + j, src + 533 + j)

/-- **The copy rows**, gated by the cell `fg`. -/
def sigLeafCopy6 (dst src fg : ℕ) : BM Unit := do
  let _ ← seqAll ((sigPairs6 dst src).map fun pr ↦ assertEq (kc pr.1) (kc pr.2) (kc fg))
  pure ()

section
variable {c : Ctx} {M : Mem}

/-- **The copy rows give the leaf walk's signature**: `σ_leaf` as stored. -/
theorem sigLeafCopy6_spec {dst src fg : ℕ} {p : Ptr} (h : Ok c M (sigLeafCopy6 dst src fg) p)
    (hg : M.k fg = 1) : sigAtP M.k dst = sigAt' M.k src := by
  unfold sigLeafCopy6 at h
  obtain ⟨q1, h1, -⟩ := ok_bind h
  have hp : ∀ pr ∈ sigPairs6 dst src, M.k pr.1 = M.k pr.2 := fun pr hpr ↦ by
    obtain ⟨q, hq⟩ := ok_seqAll _ _ h1 _ (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
    exact assertEqKK_spec hq.1 hq.2 hg
  have h0 : M.k dst = M.k src :=
    hp (dst, src) (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
  have e1 : (List.range wotsLen).map (fun i ↦ digAt M.k (dst + 1 + 4 * posC i)) =
      (List.range wotsLen).map (fun i ↦ digAt M.k (src + 1 + 4 * i)) := by
    refine List.map_congr_left fun i hi ↦ ?_
    unfold digAt
    refine Lvm.QSig.SigH.digOfW_congr fun l hl ↦ ?_
    rw [hp (dst + 1 + 4 * posC i + l, src + 1 + 4 * i + l) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩⟩)))]
  have e2 : (List.range sigHeight).map (fun t ↦ digAt M.k (dst + 533 + 4 * t)) =
      (List.range sigHeight).map (fun t ↦ digAt M.k (src + 533 + 4 * t)) := by
    refine List.map_congr_left fun t ht ↦ ?_
    unfold digAt
    refine Lvm.QSig.SigH.digOfW_congr fun l hl ↦ ?_
    have hj : 4 * t + l < 4 * sigHeight := by have := List.mem_range.mp ht; omega
    have := hp (dst + 533 + (4 * t + l), src + 533 + (4 * t + l))
      (List.mem_append_right _ (List.mem_map.mpr ⟨4 * t + l, List.mem_range.mpr hj, rfl⟩))
    rw [show dst + 533 + 4 * t + l = dst + 533 + (4 * t + l) by ring,
      show src + 533 + 4 * t + l = src + 533 + (4 * t + l) by ring, this]
  unfold sigAtP sigAt'
  rw [h0, e1, e2]

end

end Lvm6.QD

end

section
-- Lvm6QCFinM
section
-- Lvm6QCFinC
-- New for lvm6 (WP CLG). The claim gadgets of the level-0 weight cell (CC8's `wBatchG`) that CC8
-- left open: claim 0 (OOD), the sponge claims 16–43 and 45, the typed and mini-bus claims 46–52
-- (FORMAT6 §6.4, §6.5; ORD's order). One `ClaimAt` gadget class per claim form, each instance one
-- generator call; constants of an instance (block bits, selectors) are cells chosen from the
-- instance's own `0`/`1` cells, never row coefficients.

/-!
# The claim gadgets of the level-0 weight cell (CLG)

Each gadget computes the claim's weight at the cells `x`, for every length of `x` (`ClaimAt`).
Region and lane weights use closed forms, not sums over their words:

* `eq` point claims with constant high bits: **`eqBitsClaimG`** (`eqPt (a ++ bits(w, n))`):
  claims 16 (`cOut_ok`), 17–41 (`cTied_ok`); claim 0 is CC8's `eqClaimG` (`oodClaim_ok`).
* Window/block selectors: **`aboveG p G`** (`eq_above(p)·W(x.take vc)`, `claimAt_above`).
* Region claims: **`regClaimG`**, one `regionG` per region,
  `Σ_{i<2^m} eq(r, b+i)·eq(X, t+i) = eq(r_{≥m}, b/2^m)·eq(X_{≥m}, t/2^m)·eq(r_{<m}, X_{<m})`
  (`regTerm_eq`, every length of `X`): claims 47 (`sigClaim_ok`, σ′ on `C_rec`), 48/49
  (`regClaim_ok` under `RegAff`: com, KS).
* Point claim on `C_rec`: claim 46 (`relayClaim_ok`).
* Mini-bus sum claims: **`mbClaimG`**, one `aboveG`/`eqClaimG` part per committed column
  (`mbClaim_ok`): claims 50–52.
* Lane sums `Σ_{l<N} eq(λ, l)·eq(p ++ bits(t + l, n))`: **`laneSumG`** (`laneClaim_ok`), the sum
  over `l < N` by a carry-free binary recursion on `N` (`ltS`, `ltG`, two products a bit):
  claims 42 (`cY_ok`), 43 (`cIn_ok`), 45 (`cX_ok`).

Claim 44 (the stream words `17x + ℓ`, `x < 7,168`, `ℓ < 17`) is not provided here.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm6.QK

variable {c : Ctx} {M : Mem}

/-! ## `eq` algebra (characteristic 2, every length) -/

theorem eqPt_nil (y : List E2) : eqPt [] y = 1 := by simp [eqPt]

theorem eqPt_nil' (a : List E2) : eqPt a [] = 1 := by simp [eqPt]

theorem eqPt_cons (a b : E2) (x y : List E2) : eqPt (a :: x) (b :: y) = (1 + a + b) * eqPt x y := by
  unfold eqPt
  rw [List.zipWith_cons_cons, List.prod_cons]
  linear_combination (a * b * (List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) x y).prod) * two_E2

theorem eqPt_comm : ∀ (a b : List E2), eqPt a b = eqPt b a
  | [], _ => by simp [eqPt_nil, eqPt_nil']
  | _ :: _, [] => by simp [eqPt_nil, eqPt_nil']
  | a0 :: a, b0 :: b => by rw [eqPt_cons, eqPt_cons, eqPt_comm a b]; ring

theorem eqPt_append : ∀ (a b x : List E2),
    eqPt (a ++ b) x = eqPt a (x.take a.length) * eqPt b (x.drop a.length)
  | [], b, x => by simp [eqPt_nil]
  | _ :: _, _, [] => by simp [eqPt_nil']
  | a0 :: a, b, x0 :: x => by
    rw [List.cons_append, eqPt_cons, eqPt_append a b x, List.length_cons, List.take_succ_cons,
      List.drop_succ_cons, eqPt_cons, mul_assoc]

theorem eqPt_bitsF : ∀ (y : List E2) (w n : ℕ),
    eqPt y (E2V.bitsF w n) = E2V.eqAtF (y.take n) w
  | [], _, _ => by simp [eqPt_nil]
  | _ :: _, _, 0 => by simp [E2V.bitsF, eqPt_nil']
  | y0 :: y, w, n + 1 => by
    rw [E2V.bitsF, eqPt_cons, eqPt_bitsF y (w / 2) n, List.take_succ_cons, E2V.eqAtF]
    split_ifs
    · linear_combination (E2V.eqAtF (y.take n) (w / 2)) * two_E2
    · ring

theorem eqEvalF_eq_eqPt : ∀ (a b : List E2), E2V.eqEvalF a b = eqPt a b
  | [], _ => by simp [E2V.eqEvalF, eqPt_nil]
  | _ :: _, [] => by simp [E2V.eqEvalF, eqPt_nil']
  | a0 :: a, b0 :: b => by rw [E2V.eqEvalF_cons, eqPt_cons, eqEvalF_eq_eqPt a b]

/-- An index inside an aligned block of `2^m`: the low `m` coordinates and the block's bits
(every length of `X`). -/
theorem eqAtF_aligned {m t i : ℕ} (ht : t % 2 ^ m = 0) (hi : i < 2 ^ m) (X : List E2) :
    E2V.eqAtF X (t + i) = E2V.eqAtF (X.take m) i * E2V.eqAtF (X.drop m) (t / 2 ^ m) := by
  rcases le_or_gt m X.length with h | h
  · exact QD.eqAtF_block X ht hi h
  · rw [List.drop_eq_nil_of_le h.le, List.take_of_length_le h.le,
      show E2V.eqAtF ([] : List E2) (t / 2 ^ m) = 1 from rfl, mul_one]
    obtain ⟨k, hk⟩ := (Nat.pow_dvd_pow 2 h.le).trans (Nat.dvd_of_mod_eq_zero ht)
    rw [E2V.eqAtF_mod X (t + i), E2V.eqAtF_mod X i, hk, Nat.add_comm, Nat.add_mul_mod_self_left]

/-- `Σ_{i<2^|ρ|} eq(ρ, i)·eq(Y, i) = eq(ρ, Y)` for `|Y| ≤ |ρ|`. -/
theorem sum_eqAtF_mul_le : ∀ (ρ Y : List E2), Y.length ≤ ρ.length →
    ∑ i ∈ Finset.range (2 ^ ρ.length), E2V.eqAtF ρ i * E2V.eqAtF Y i = E2V.eqEvalF ρ Y
  | [], [], _ => by simp [E2V.eqEvalF, E2V.eqAtF]
  | [], _ :: _, h => by simp at h
  | a :: ρ, [], _ => by
    have h0 : ∀ n, E2V.eqAtF ([] : List E2) n = 1 := fun _ ↦ rfl
    rw [List.length_cons, E2V.sum_cube_succW,
      show E2V.eqEvalF (a :: ρ) ([] : List E2) = E2V.eqEvalF ρ [] by simp [E2V.eqEvalF],
      ← sum_eqAtF_mul_le ρ [] (Nat.zero_le _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [E2V.eqAtF_even, E2V.eqAtF_odd]
    simp only [h0]
    linear_combination (a * E2V.eqAtF ρ w) * two_E2
  | a :: ρ, b :: Y, h => by
    simp only [List.length_cons, add_le_add_iff_right] at h
    rw [List.length_cons, E2V.sum_cube_succW, E2V.eqEvalF_cons, ← sum_eqAtF_mul_le ρ Y h,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [E2V.eqAtF_even, E2V.eqAtF_even, E2V.eqAtF_odd, E2V.eqAtF_odd]
    linear_combination (a * b * (E2V.eqAtF ρ w * E2V.eqAtF Y w)) * two_E2

/-! ## Constant bits as cells, `eq` at a constant index -/

/-- The bits of `w` (low first, `n` of them) as the cells `0`/`1`. -/
def bitC (z one : C2) : ℕ → ℕ → List C2
  | _, 0 => []
  | w, n + 1 => (if w % 2 = 1 then one else z) :: bitC z one (w / 2) n

theorem bitC_map {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) :
    ∀ w n, (bitC z one w n).map (ev2 M) = (E2V.bitsF w n : List E2)
  | _, 0 => rfl
  | w, n + 1 => by
    rw [bitC, List.map_cons, bitC_map hz hone (w / 2) n, E2V.bitsF]
    split_ifs <;> simp [hz, hone]

/-- `eq(ys, w)` for a constant index `w`: `eqPtG` against `w`'s bit cells. -/
def eqAtG (z one : C2) (ys : List C2) (w : ℕ) : BM C2 := eqPtG z one ys (bitC z one w ys.length)

theorem hs_eqAtG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (ys : List C2) (w : ℕ) :
    Hs c M (eqAtG z one ys w) fun r ↦ ev2 M r = E2V.eqAtF (ys.map (ev2 M)) w :=
  hs_mono (hs_eqPtG hz hone ys _) fun r hr ↦ by
    rw [hr, bitC_map (ev2_of_zero hz) hone, eqPt_bitsF, List.take_of_length_le (by simp)]

/-- An `eq` claim's semantics without `Pre` (CC8's `eqClaimG`). -/
theorem hs_eqClaimG (a x : List C2) (gate : Cell) :
    Hs c M (eqClaimG a x gate) fun r ↦ ev2 M r = eqPt (a.map (ev2 M)) (x.map (ev2 M)) :=
  hs_bind (hs_g2Zero _) fun _ hz ↦ hs_bind (hs_g2Const 1 _) fun one hone ↦
    hs_eqPtG hz (ev2_one' hone) a x

theorem ClaimAt.congr {Pre : Mem → Prop} {cl cl' : Ring.Claim} {G : List C2 → Cell → BM C2}
    (h : ClaimAt Pre cl G) (he : ∀ X, cl.1 X = cl'.1 X) : ClaimAt Pre cl' G :=
  fun c M hP x gate hg ↦ hsA_mono (h c M hP x gate hg) fun o ho ↦ by rw [ho, he]

/-! ## Claim 0 and the sponge point claims 16–41 -/

/-- **Claim 0** (`commit6`'s OOD claim `q̃(z₀) = y₀`): CC8's `eqClaimG` at `z₀`'s cells. -/
theorem oodClaim_ok (Pre : Mem → Prop) (zc : List C2) (z : List E2) (y : E2)
    (h : ∀ M, Pre M → zc.map (ev2 M) = z) : ClaimAt Pre ((fun pt ↦ eqPt z pt), y) (eqClaimG zc) :=
  eqClaim_ok Pre zc z y h

/-- **An `eq` claim with `n` constant high bits `w`** (one instance per claim). -/
def eqBitsClaimG (a : List C2) (w n : ℕ) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqPtG z one (a ++ bitC z one w n) x

theorem eqBitsClaim_ok (Pre : Mem → Prop) (a : List C2) (al : List E2) (w n : ℕ) (v : E2)
    (ha : ∀ M, Pre M → a.map (ev2 M) = al) :
    ClaimAt Pre ((fun pt ↦ eqPt (al ++ E2V.bitsF w n) pt), v) (eqBitsClaimG a w n) := by
  intro c M hP x gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_mono (hs_eqPtG hz (ev2_one' hone) _ x) fun r hr ↦ ?_)
  rw [hr, List.map_append, ha M hP, bitC_map (ev2_of_zero hz) (ev2_one' hone)]

/-- **Claim 16** (`sp̃(r, ϱm) = c_out` on `SP`, block 2 of `2^20`, selector `2` on `2` bits): the point `(r, ϱm)` as
cells. -/
theorem cOut_ok (Pre : Mem → Prop) (o : K.SpOut) (rc : List C2)
    (h : ∀ M, Pre M → rc.map (ev2 M) = o.1 ++ o.2.2.1.ϱm) :
    ClaimAt Pre (SP.cOut o) (eqBitsClaimG rc 2 2) :=
  eqBitsClaim_ok Pre rc _ 2 2 _ h

/-- **Claims 17 + ℓ** (`Ỹ_ℓ(r) = v_ℓ`, block `736 + ℓ`): the point `r` as cells. -/
theorem cTied_ok (Pre : Mem → Prop) (o : K.SpOut) (l : ℕ) (rc : List C2)
    (h : ∀ M, Pre M → rc.map (ev2 M) = o.1) :
    ClaimAt Pre (SP.cTied o l) (eqBitsClaimG rc (736 + l) 10) :=
  eqBitsClaim_ok Pre rc _ (736 + l) 10 _ h

/-! ## Window and block selectors -/

/-- **`eq_above(p)·W(x.take vc)`**: the selector against the bits of `p.index / 2^vc`, then the
inner gadget on the block's coordinates. -/
def aboveG (p : LeanVM.Protocol.Verifier.Placement) (G : List C2 → Cell → BM C2) (x : List C2)
    (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦
    eqAtG z one (x.drop p.variableCount) (p.index / 2 ^ p.variableCount) >>= fun s ↦
      G (x.take p.variableCount) gate >>= fun i ↦ g2Mul s i z

theorem hsA_aboveG (p : LeanVM.Protocol.Verifier.Placement) {G : List C2 → Cell → BM C2}
    {w : List E2 → E2} (x : List C2) {gate : Cell}
    (hG : HsA c M (G (x.take p.variableCount) gate) fun o ↦
      ev2 M o = w ((x.take p.variableCount).map (ev2 M))) :
    HsA c M (aboveG p G x gate) fun o ↦
      ev2 M o = Mb.eqAboveG p (x.map (ev2 M)) * w ((x.map (ev2 M)).take p.variableCount) := by
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2Const 1 z))
    fun one hone ↦ hsA_bind (hsA_of_hs (hs_eqAtG hz (ev2_one' hone) _ _)) fun s hs ↦
      hsA_bind hG fun i hi ↦ hsA_of_hs (hs_mono (hs_g2Mul s i z) fun o ho ↦ ?_)
  obtain ⟨vc, idx⟩ := p
  rw [ev2_mul ho, ev2_of_zero hz, add_zero, hs, hi, Mb.eqAboveG_eq, List.map_drop, List.map_take]

/-- **`ClaimAt` under a selector** (`BClaimG.onStack`, `recClaim`). -/
theorem claimAt_above {Pre : Mem → Prop} (p : LeanVM.Protocol.Verifier.Placement)
    {w : List E2 → E2} {v v' : E2} {G : List C2 → Cell → BM C2} (hG : ClaimAt Pre (w, v) G) :
    ClaimAt Pre ((fun X ↦ Mb.eqAboveG p X * w (X.take p.variableCount)), v') (aboveG p G) :=
  fun c M hP x gate hg ↦ hsA_aboveG p x (hG c M hP _ gate hg)

/-! ## Region claims (46–49) -/

/-- One aligned region and its target: `Σ_{i<2^m} eq(r, b+i)·eq(X, t+i)` in closed form. -/
theorem regTerm_eq (r X : List E2) {lg b t : ℕ} (w : ℕ → ℕ) (hb : b % 2 ^ lg = 0)
    (ht : t % 2 ^ lg = 0) (hw : ∀ i < 2 ^ lg, w (b + i) = t + i) (hr : lg ≤ r.length) :
    ((List.range (2 ^ lg)).map fun i ↦ E2V.eqAtF r (b + i) * E2V.eqAtF X (w (b + i))).sum =
      E2V.eqAtF (r.drop lg) (b / 2 ^ lg) * E2V.eqAtF (X.drop lg) (t / 2 ^ lg) *
        E2V.eqEvalF (r.take lg) (X.take lg) := by
  have hl : (r.take lg).length = lg := by simp [hr]
  have hs := sum_eqAtF_mul_le (r.take lg) (X.take lg) (by rw [hl]; exact List.length_take_le _ _)
  rw [hl] at hs
  rw [lsum_range]
  have key : ∀ i ∈ Finset.range (2 ^ lg), E2V.eqAtF r (b + i) * E2V.eqAtF X (w (b + i)) =
      E2V.eqAtF (r.drop lg) (b / 2 ^ lg) * E2V.eqAtF (X.drop lg) (t / 2 ^ lg) *
        (E2V.eqAtF (r.take lg) i * E2V.eqAtF (X.take lg) i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hw i hi', eqAtF_aligned hb hi', eqAtF_aligned ht hi']
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, hs]

/-- **The regions of a source and their targets** `(region, target base)`: the source's regions,
aligned, the map affine on each. -/
def RegAff (Ti : Ty.TInst6) (s : Lvm.Typed.YSrc) (w : ℕ → ℕ)
    (regs : List (Lvm.Typed.YReg × ℕ)) : Prop :=
  (Ti.lay.yregs.filter fun r ↦ r.src == s) = regs.map Prod.fst ∧
    ∀ p ∈ regs, p.1.base % 2 ^ p.1.log = 0 ∧ p.2 % 2 ^ p.1.log = 0 ∧
      ∀ i < 2 ^ p.1.log, w (p.1.base + i) = p.2 + i

/-- A region's closed-form term, the region as `(log, base, target)`. -/
noncomputable def regT (r X : List E2) (q : ℕ × ℕ × ℕ) : E2 :=
  E2V.eqAtF (r.drop q.1) (q.2.1 / 2 ^ q.1) * E2V.eqAtF (X.drop q.1) (q.2.2 / 2 ^ q.1) *
    E2V.eqEvalF (r.take q.1) (X.take q.1)

/-- The static description of the regions. -/
def regQs (regs : List (Lvm.Typed.YReg × ℕ)) : List (ℕ × ℕ × ℕ) :=
  regs.map fun p ↦ (p.1.log, p.1.base, p.2)

theorem regClaimE_eq {Ti : Ty.TInst6} {s : Lvm.Typed.YSrc} {w : ℕ → ℕ}
    {regs : List (Lvm.Typed.YReg × ℕ)} (hA : RegAff Ti s w regs) {r : List E2}
    (hr : ∀ p ∈ regs, p.1.log ≤ r.length) (v : E2) (X : List E2) :
    (Ty.regClaimE Ti s w r v).1 X = ((regQs regs).map (regT r X)).sum := by
  obtain ⟨hf, ha⟩ := hA
  show Ty.regSumT Ti (fun s' ↦ s' == s) (fun y ↦ E2V.eqAtF X (w y)) r = _
  unfold Ty.regSumT
  rw [QD.regSumW_filter, hf, List.map_map, regQs, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  obtain ⟨hb, ht, hw⟩ := ha p hp
  exact regTerm_eq r X w hb ht hw (hr p hp)

/-- **One region** (one instance per region): `acc + eq(r_{≥m}, b/2^m)·eq(x_{≥m}, t/2^m)·eq(r_{<m},
x_{<m})`. -/
def regionG (z one acc : C2) (rc : List C2) (q : ℕ × ℕ × ℕ) (x : List C2) : BM C2 :=
  eqAtG z one (rc.drop q.1) (q.2.1 / 2 ^ q.1) >>= fun s1 ↦
    eqAtG z one (x.drop q.1) (q.2.2 / 2 ^ q.1) >>= fun s2 ↦
      eqPtG z one (rc.take q.1) (x.take q.1) >>= fun s3 ↦ g2Mul s1 s2 z >>= fun u ↦ g2Mul u s3 acc

/-- The regions, one `regionG` each. -/
def regsG (z one : C2) (rc : List C2) : C2 → List (ℕ × ℕ × ℕ) → List C2 → BM C2
  | acc, [], _ => pure acc
  | acc, q :: qs, x => regionG z one acc rc q x >>= fun a ↦ regsG z one rc a qs x

theorem hs_regsG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (rc x : List C2) :
    ∀ (qs : List (ℕ × ℕ × ℕ)) (acc : C2), Hs c M (regsG z one rc acc qs x) fun o ↦
      ev2 M o = ev2 M acc + (qs.map (regT (rc.map (ev2 M)) (x.map (ev2 M)))).sum
  | [], acc => hs_pure (by simp)
  | q :: qs, acc => by
    refine hs_bind (hs_bind (hs_eqAtG hz hone _ _) fun s1 h1 ↦ hs_bind (hs_eqAtG hz hone _ _)
      fun s2 h2 ↦ hs_bind (hs_eqPtG hz hone _ _) fun s3 h3 ↦ hs_bind (hs_g2Mul s1 s2 z) fun u hu ↦
        hs_mono (hs_g2Mul u s3 acc) fun a ha ↦ (?_ : ev2 M a = ev2 M acc +
          regT (rc.map (ev2 M)) (x.map (ev2 M)) q)) fun a ha ↦
      hs_mono (hs_regsG hz hone rc x qs a) fun o ho ↦ ?_
    · rw [ev2_mul ha, ev2_mul hu, ev2_of_zero hz, add_zero, h1, h2, h3, regT,
        ← eqEvalF_eq_eqPt, List.map_drop, List.map_drop, List.map_take, List.map_take]
      ring
    · rw [ho, ha, List.map_cons, List.sum_cons, add_assoc]

/-- **A region claim's gadget**: `0`/`1` cells, then the regions. -/
def regClaimG (rc : List C2) (qs : List (ℕ × ℕ × ℕ)) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ regsG z one rc z qs x

/-- **`ClaimAt` for a region claim** (`regClaimE`) whose regions are affine (`RegAff`). -/
theorem regClaim_ok (Pre : Mem → Prop) (Ti : Ty.TInst6) (s : Lvm.Typed.YSrc) (w : ℕ → ℕ)
    (regs : List (Lvm.Typed.YReg × ℕ)) (hA : RegAff Ti s w regs) (rc : List C2) (ry : List E2)
    (v : E2) (hr : ∀ p ∈ regs, p.1.log ≤ ry.length) (h : ∀ M, Pre M → rc.map (ev2 M) = ry) :
    ClaimAt Pre (Ty.regClaimE Ti s w ry v) (regClaimG rc (regQs regs)) := by
  intro c M hP x gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_mono (hs_regsG hz (ev2_one' hone) rc x _ z) fun o ho ↦ ?_)
  rw [ho, ev2_of_zero hz, zero_add, regClaimE_eq hA hr, h M hP]

/-- **Claim 46** (`S_flat` on `C_rec`, FORMAT6 §6.4 claim 1): one region of `2^16` words at `bs`,
targets `0 + p`. -/
def sflatClaimG (rc : List C2) (bs : ℕ) : List C2 → Cell → BM C2 :=
  aboveG ⟨16, Ty.recOff⟩ (regClaimG rc [(Ty.relayRounds, bs, 0)])

/-- Claim 46's gadget on the window `⟨r, off⟩`, the `S_flat` region of `2^sl` words at `bs` targeting
stream word `0` (any shape). -/
def sflatClaimGG (r off sl : ℕ) (rc : List C2) (bs : ℕ) : List C2 → Cell → BM C2 :=
  aboveG ⟨r, off⟩ (regClaimG rc [(sl, bs, 0)])

theorem sflatClaimG_eq_G : sflatClaimG = sflatClaimGG 16 Ty.recOff Ty.relayRounds := rfl

theorem sflatClaim_okG (r off sl : ℕ) (Pre : Mem → Prop) (Ti : Ty.TInst6)
    (hok : Ti.Ok) (bs : ℕ)
    (hf : (Ti.lay.yregs.filter fun r ↦ r.src == .sflat) = [⟨bs, sl, .sflat⟩])
    (hw : ∀ p < 2 ^ sl, Ti.sflatW (bs + p) = p) (rc : List C2) (ry : List E2)
    (v : E2) (hry : sl ≤ ry.length) (h : ∀ M, Pre M → rc.map (ev2 M) = ry) :
    ClaimAt Pre (Ty.recClaimG r off (Ty.regClaimE Ti .sflat Ti.sflatW ry v)) (sflatClaimGG r off sl rc bs) := by
  have hmem : (⟨bs, sl, .sflat⟩ : Lvm.Typed.YReg) ∈ Ti.lay.yregs := by
    have : (⟨bs, sl, .sflat⟩ : Lvm.Typed.YReg) ∈
        Ti.lay.yregs.filter (fun r ↦ r.src == .sflat) := by
      rw [hf]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp this).1
  have hA : RegAff Ti .sflat Ti.sflatW [(⟨bs, sl, .sflat⟩, 0)] := by
    refine ⟨by rw [hf]; rfl, fun p hp ↦ ?_⟩
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨QD.ok_aligned hok _ hmem, Nat.zero_mod _, fun i hi ↦ (hw i hi).trans (Nat.zero_add i).symm⟩
  exact claimAt_above (v := v) _ (regClaim_ok Pre Ti .sflat Ti.sflatW _ hA rc ry v
    (fun p hp ↦ by rw [List.mem_singleton] at hp; subst hp; exact hry) h)

theorem sflatClaim_ok (Pre : Mem → Prop) (Ti : Ty.TInst6) (hok : Ti.Ok) (bs : ℕ)
    (hf : (Ti.lay.yregs.filter fun r ↦ r.src == .sflat) = [⟨bs, Ty.relayRounds, .sflat⟩])
    (hw : ∀ p < 2 ^ Ty.relayRounds, Ti.sflatW (bs + p) = p) (rc : List C2) (ry : List E2)
    (v : E2) (hry : Ty.relayRounds ≤ ry.length) (h : ∀ M, Pre M → rc.map (ev2 M) = ry) :
    ClaimAt Pre (Ty.recClaim (Ty.regClaimE Ti .sflat Ti.sflatW ry v)) (sflatClaimG rc bs) :=
  sflatClaim_okG 16 Ty.recOff Ty.relayRounds Pre Ti hok bs hf hw rc ry v hry h

/-- **Claim 47** (σ′ on `C_rec`, FORMAT6 §6.4 claim 2): one region of `2^11` words at `bg`,
targets `sB + j`. -/
def sigClaimG (rc : List C2) (bg : ℕ) : List C2 → Cell → BM C2 :=
  aboveG ⟨16, Ty.recOff⟩ (regClaimG rc [(QD.sigLog, bg, QD.sB)])

/-- Claim 47's gadget on the window `⟨r, off⟩`, the `σ` region of `2^sl` words at `bg` targeting stream word `sb`
(any shape). -/
def sigClaimGG (r off sl sb : ℕ) (rc : List C2) (bg : ℕ) : List C2 → Cell → BM C2 :=
  aboveG ⟨r, off⟩ (regClaimG rc [(sl, bg, sb)])

theorem sigClaimG_eq_G : sigClaimG = sigClaimGG 16 Ty.recOff QD.sigLog QD.sB := rfl

theorem sigClaim_okG (r off sl sb : ℕ) (hsb : sb % 2 ^ sl = 0) (Pre : Mem → Prop) (Ti : Ty.TInst6)
    (hok : Ti.Ok) (bg : ℕ)
    (hf : (Ti.lay.yregs.filter fun r ↦ r.src == .sigma) = [⟨bg, sl, .sigma⟩])
    (hw : ∀ j < 2 ^ sl, Ti.sigmaW (bg + j) = sb + j) (rc : List C2) (ry : List E2)
    (v : E2) (hry : sl ≤ ry.length) (h : ∀ M, Pre M → rc.map (ev2 M) = ry) :
    ClaimAt Pre (Ty.recClaimG r off (Ty.regClaimE Ti .sigma Ti.sigmaW ry v)) (sigClaimGG r off sl sb rc bg) := by
  have hmem : (⟨bg, sl, .sigma⟩ : Lvm.Typed.YReg) ∈ Ti.lay.yregs := by
    have : (⟨bg, sl, .sigma⟩ : Lvm.Typed.YReg) ∈
        Ti.lay.yregs.filter (fun r ↦ r.src == .sigma) := by
      rw [hf]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp this).1
  have hA : RegAff Ti .sigma Ti.sigmaW [(⟨bg, sl, .sigma⟩, sb)] := by
    refine ⟨by rw [hf]; rfl, fun p hp ↦ ?_⟩
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨QD.ok_aligned hok _ hmem, hsb, hw⟩
  exact claimAt_above (v := v) _ (regClaim_ok Pre Ti .sigma Ti.sigmaW _ hA rc ry v
    (fun p hp ↦ by rw [List.mem_singleton] at hp; subst hp; exact hry) h)

theorem sigClaim_ok (Pre : Mem → Prop) (Ti : Ty.TInst6) (hok : Ti.Ok) (bg : ℕ)
    (hf : (Ti.lay.yregs.filter fun r ↦ r.src == .sigma) = [⟨bg, QD.sigLog, .sigma⟩])
    (hw : ∀ j < 2 ^ QD.sigLog, Ti.sigmaW (bg + j) = QD.sB + j) (rc : List C2) (ry : List E2)
    (v : E2) (hry : QD.sigLog ≤ ry.length) (h : ∀ M, Pre M → rc.map (ev2 M) = ry) :
    ClaimAt Pre (Ty.recClaim (Ty.regClaimE Ti .sigma Ti.sigmaW ry v)) (sigClaimG rc bg) :=
  sigClaim_okG 16 Ty.recOff QD.sigLog QD.sB (by decide) Pre Ti hok bg hf hw rc ry v hry h

/-! ## Lane sums (42, 43, 45): `Σ_{l<N} eq(λ, l)·eq(p ++ bits(t + l, n), ·)` -/

/-- The product `Π_i f_i(l_i)` of per-coordinate pairs `(f_i(0), f_i(1))`. -/
def termP : List (E2 × E2) → ℕ → E2
  | [], _ => 1
  | f :: fs, l => (if l % 2 = 1 then f.2 else f.1) * termP fs (l / 2)

/-- The pairs of `eq(a, ·)·eq(y, ·)` per coordinate (a missing coordinate is a factor `1`). -/
def fpE : List E2 → List E2 → List (E2 × E2)
  | a :: as, y :: ys => ((1 + a) * (1 + y), a * y) :: fpE as ys
  | a :: as, [] => (1 + a, a) :: fpE as []
  | [], ys => ys.map fun y ↦ (1 + y, y)

theorem termP_ones : ∀ (y : List E2) (l : ℕ), termP (y.map fun y ↦ (1 + y, y)) l = E2V.eqAtF y l
  | [], _ => rfl
  | y0 :: y, l => by
    rw [List.map_cons, termP, termP_ones y]
    rfl

theorem termP_fpE : ∀ (a y : List E2) (l : ℕ),
    termP (fpE a y) l = E2V.eqAtF a l * E2V.eqAtF y l
  | a0 :: a, y0 :: y, l => by
    simp only [fpE, termP, termP_fpE a y, E2V.eqAtF]
    split_ifs <;> ring
  | a0 :: a, [], l => by
    simp only [fpE, termP, termP_fpE a [], E2V.eqAtF]
    split_ifs <;> ring
  | [], y, l => by rw [fpE, termP_ones]; exact (one_mul _).symm

/-- `Σ_{l<N} Π_i f_i(l_i)`. -/
noncomputable def ltS (fs : List (E2 × E2)) (N : ℕ) : E2 := ∑ l ∈ Finset.range N, termP fs l

theorem natCast_E2 (N : ℕ) : (N : E2) = if N % 2 = 1 then 1 else 0 := by
  conv_lhs => rw [← Nat.div_add_mod N 2]
  push_cast
  rw [two_E2, zero_mul, zero_add]
  rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h]

theorem ltS_nil (N : ℕ) : ltS [] N = if N % 2 = 1 then 1 else 0 := by
  rw [ltS, ← natCast_E2]
  simp [termP]

theorem ltS_cons (f : E2 × E2) (fs : List (E2 × E2)) (N : ℕ) :
    ltS (f :: fs) N = (f.1 + f.2) * ltS fs (N / 2) +
      if N % 2 = 1 then f.1 * termP fs (N / 2) else 0 := by
  have hev : ∀ n, ∑ l ∈ Finset.range (2 * n), termP (f :: fs) l = (f.1 + f.2) * ltS fs n := by
    intro n
    rw [E2V.sum_range_two_mulW, ltS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [termP]
    rw [if_neg (by omega), if_pos (by omega), show 2 * w / 2 = w by omega,
      show (2 * w + 1) / 2 = w by omega]
    ring
  rcases Nat.mod_two_eq_zero_or_one N with h | h
  · obtain ⟨n, rfl⟩ : ∃ n, N = 2 * n := ⟨N / 2, by omega⟩
    rw [ltS, hev, if_neg (by omega), add_zero, show 2 * n / 2 = n by omega]
  · obtain ⟨n, rfl⟩ : ∃ n, N = 2 * n + 1 := ⟨N / 2, by omega⟩
    rw [ltS, Finset.sum_range_succ, hev, if_pos h, show (2 * n + 1) / 2 = n by omega]
    simp only [termP]
    rw [if_neg (by omega), show 2 * n / 2 = n by omega]

/-- The pairs' cells: `(1+a)(1+y)`, `a·y` (or `1+a`, `a` when `y` is missing, and so on). -/
def fpG (z : C2) : List C2 → List C2 → BM (List (C2 × C2))
  | a :: as, y :: ys => g2One a >>= fun a1 ↦ g2One y >>= fun y1 ↦ g2Mul a1 y1 z >>= fun p0 ↦
      g2Mul a y z >>= fun p1 ↦ fpG z as ys >>= fun r ↦ pure ((p0, p1) :: r)
  | a :: as, [] => g2One a >>= fun a1 ↦ fpG z as [] >>= fun r ↦ pure ((a1, a) :: r)
  | [], ys => mapB (fun y ↦ g2One y >>= fun y1 ↦ pure (y1, y)) ys

/-- The pairs' values. -/
def pairsV (M : Mem) (fs : List (C2 × C2)) : List (E2 × E2) := fs.map fun f ↦ (ev2 M f.1, ev2 M f.2)

theorem pairsV_cons (f : C2 × C2) (fs : List (C2 × C2)) :
    pairsV M (f :: fs) = (ev2 M f.1, ev2 M f.2) :: pairsV M fs := rfl

theorem pairsV_nil : pairsV M [] = [] := rfl

theorem ev2_onePlus {r a : C2} (h : r.val M = 1 + a.val M) : ev2 M r = 1 + ev2 M a := by
  simp [ev2, h, FE2.toE2_add]

theorem hs_onesG : ∀ (ys : List C2), Hs c M (mapB (fun y ↦ g2One y >>= fun y1 ↦ pure (y1, y)) ys)
    fun fs ↦ pairsV M fs = (ys.map (ev2 M)).map fun y ↦ (1 + y, y)
  | [] => hs_pure rfl
  | y :: ys => by
    refine hs_bind (P := fun b : C2 × C2 ↦ ev2 M b.1 = 1 + ev2 M y ∧ b.2 = y)
      (hs_bind (hs_g2One y) fun y1 hy1 ↦ hs_pure ⟨ev2_onePlus hy1, rfl⟩) fun b hb ↦
        hs_bind (hs_onesG ys) fun r hr ↦ hs_pure ?_
    rw [pairsV_cons, hr, hb.1, hb.2, List.map_cons, List.map_cons]

theorem hs_fpG {z : C2} (hz : z.val M = 0) : ∀ (as ys : List C2),
    Hs c M (fpG z as ys) fun fs ↦ pairsV M fs = fpE (as.map (ev2 M)) (ys.map (ev2 M))
  | a :: as, y :: ys => by
    rw [fpG]
    exact hs_bind (hs_g2One a) fun a1 ha1 ↦ hs_bind (hs_g2One y) fun y1 hy1 ↦
      hs_bind (hs_g2Mul a1 y1 z) fun p0 hp0 ↦ hs_bind (hs_g2Mul a y z) fun p1 hp1 ↦
        hs_bind (hs_fpG hz as ys) fun r hr ↦ hs_pure (by
          rw [pairsV_cons, hr, ev2_mul hp0, ev2_mul hp1, ev2_onePlus ha1, ev2_onePlus hy1,
            ev2_of_zero hz, add_zero, add_zero, List.map_cons, List.map_cons, fpE])
  | a :: as, [] => by
    rw [fpG]
    exact hs_bind (hs_g2One a) fun a1 ha1 ↦ hs_bind (hs_fpG hz as []) fun r hr ↦ hs_pure (by
      rw [pairsV_cons, hr, ev2_onePlus ha1, List.map_cons, List.map_nil, fpE])
  | [], ys => by
    rw [fpG]
    exact hs_mono (hs_onesG ys) fun fs h ↦ by rw [h, List.map_nil, fpE]

/-- **`Σ_{l<N} Π f_i(l_i)` and `Π f_i(N_i)`**, by the bits of `N` (low first): two or three
products a coordinate. -/
def ltG (z one : C2) : List (C2 × C2) → ℕ → BM (C2 × C2)
  | [], N => pure (if N % 2 = 1 then one else z, one)
  | f :: fs, N => ltG z one fs (N / 2) >>= fun tp ↦ g2Add f.1 f.2 >>= fun s ↦
      g2Mul s tp.1 z >>= fun t0 ↦
        if N % 2 = 1 then g2Mul f.1 tp.2 t0 >>= fun t ↦ g2Mul f.2 tp.2 z >>= fun p ↦ pure (t, p)
        else g2Mul f.1 tp.2 z >>= fun p ↦ pure (t0, p)

theorem hs_ltG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) :
    ∀ (fs : List (C2 × C2)) (N : ℕ), Hs c M (ltG z one fs N) fun tp ↦
      ev2 M tp.1 = ltS (pairsV M fs) N ∧ ev2 M tp.2 = termP (pairsV M fs) N
  | [], N => hs_pure (by
      rw [pairsV_nil, ltS_nil]
      refine ⟨?_, by rw [hone]; rfl⟩
      split_ifs <;> simp [hone, ev2_of_zero hz])
  | f :: fs, N => by
    refine hs_bind (hs_ltG hz hone fs (N / 2)) fun tp htp ↦ hs_bind (hs_g2Add f.1 f.2) fun s hs ↦
      hs_bind (hs_g2Mul s tp.1 z) fun t0 ht0 ↦ ?_
    have e0 : ev2 M t0 = (ev2 M f.1 + ev2 M f.2) * ltS (pairsV M fs) (N / 2) := by
      rw [ev2_mul ht0, ev2_add hs, htp.1, ev2_of_zero hz, add_zero]
    by_cases hN : N % 2 = 1
    · simp only [hN, if_true]
      exact hs_bind (hs_g2Mul f.1 tp.2 t0) fun t ht ↦ hs_bind (hs_g2Mul f.2 tp.2 z) fun p hp ↦
        hs_pure ⟨by rw [ev2_mul ht, e0, htp.2, pairsV_cons, ltS_cons, if_pos hN]; ring,
          by rw [ev2_mul hp, htp.2, ev2_of_zero hz, add_zero, pairsV_cons, termP, if_pos hN]⟩
    · simp only [hN, if_false]
      exact hs_bind (hs_g2Mul f.1 tp.2 z) fun p hp ↦
        hs_pure ⟨by rw [e0, pairsV_cons, ltS_cons, if_neg hN, add_zero],
          by rw [ev2_mul hp, htp.2, ev2_of_zero hz, add_zero, pairsV_cons, termP, if_neg hN]⟩

/-- **The lane-sum weight in closed form**: `Σ_{l<N} eq(λ, l)·eq(p ++ bits(t + l, n), pt)` for
`t` aligned to `2^m ≥ N`. -/
theorem laneW_eq (lam p : List E2) {N t m : ℕ} (n : ℕ) (ht : t % 2 ^ m = 0) (hN : N ≤ 2 ^ m)
    (pt : List E2) :
    ∑ l ∈ Finset.range N, E2V.eqAtF lam l * eqPt (p ++ E2V.bitsF (t + l) n) pt =
      eqPt p (pt.take p.length) * E2V.eqAtF (((pt.drop p.length).take n).drop m) (t / 2 ^ m) *
        ltS (fpE lam (((pt.drop p.length).take n).take m)) N := by
  rw [ltS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' : l < 2 ^ m := lt_of_lt_of_le (Finset.mem_range.mp hl) hN
  rw [eqPt_append, eqPt_comm (E2V.bitsF (t + l) n), eqPt_bitsF, eqAtF_aligned ht hl', termP_fpE]
  ring

/-- **A lane-sum claim's gadget** (one instance per claim): `eq(p, ·)` on the first `|p|`
coordinates, the block bits `t/2^m`, then `ltG` on the lane coordinates. -/
def laneSumG (lc pc : List C2) (N t m n : ℕ) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦
    eqPtG z one pc (x.take pc.length) >>= fun e1 ↦
      eqAtG z one (((x.drop pc.length).take n).drop m) (t / 2 ^ m) >>= fun e2 ↦
        fpG z lc (((x.drop pc.length).take n).take m) >>= fun fs ↦ ltG z one fs N >>= fun tp ↦
          g2Mul e1 e2 z >>= fun u ↦ g2Mul u tp.1 z

/-- **`ClaimAt` for a lane-sum claim**: `λ` and `p` as cells. -/
theorem laneClaim_ok (Pre : Mem → Prop) (lc pc : List C2) (lam p : List E2) {N t m : ℕ} (n : ℕ)
    (v : E2) (ht : t % 2 ^ m = 0) (hN : N ≤ 2 ^ m)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lam ∧ pc.map (ev2 M) = p) :
    ClaimAt Pre ((fun pt ↦ ∑ l ∈ Finset.range N,
      E2V.eqAtF lam l * eqPt (p ++ E2V.bitsF (t + l) n) pt), v) (laneSumG lc pc N t m n) := by
  intro c M hP x gate _
  obtain ⟨hl, hp⟩ := h M hP
  have hlen : pc.length = p.length := by rw [← hp, List.length_map]
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_bind (hs_eqPtG hz (ev2_one' hone) _ _) fun e1 h1 ↦
      hs_bind (hs_eqAtG hz (ev2_one' hone) _ _) fun e2 h2 ↦ hs_bind (hs_fpG hz _ _) fun fs hfs ↦
        hs_bind (hs_ltG hz (ev2_one' hone) fs N) fun tp htp ↦ hs_bind (hs_g2Mul e1 e2 z)
          fun u hu ↦ hs_mono (hs_g2Mul u tp.1 z) fun o ho ↦ ?_)
  show ev2 M o = ∑ l ∈ Finset.range N, E2V.eqAtF lam l * eqPt (p ++ E2V.bitsF (t + l) n)
    (x.map (ev2 M))
  rw [laneW_eq lam p n ht hN, ev2_mul ho, ev2_mul hu, ev2_of_zero hz, add_zero, add_zero, h1, h2,
    htp.1, hfs, hl, hp, ← hlen]
  simp only [List.map_take, List.map_drop]

/-- **Claim 42** (`Σ_{ℓ<25} eq(λ, ℓ)·Ỹ_ℓ(ρ')`, blocks `736 + ℓ`). -/
theorem cY_ok (Pre : Mem → Prop) (lk : SP.LinkOut) (lc pc : List C2)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lk.1.drop 12 ∧ pc.map (ev2 M) = lk.2.1.1) :
    ClaimAt Pre (SP.cY lk) (laneSumG lc pc 25 736 5 10) :=
  laneClaim_ok Pre lc pc _ _ 10 _ (by norm_num) (by norm_num) h

/-- **Claim 43** (`Σ_{ℓ<25} eq(λ, ℓ)·sp̃(ρ', slot ℓ)`, blocks `512 + ℓ`). -/
theorem cIn_ok (Pre : Mem → Prop) (lk : SP.LinkOut) (lc pc : List C2)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lk.1.drop 12 ∧ pc.map (ev2 M) = lk.2.1.1) :
    ClaimAt Pre (SP.cIn lk) (laneSumG lc pc 25 512 5 10) :=
  laneClaim_ok Pre lc pc _ _ 10 _ (by norm_num) (by norm_num) h

/-- **Claim 45** (`Σ_{ℓ<17} eq(λ, ℓ)·X̃_ℓ(ρ'_{<10})`, blocks `2848 + ℓ` of `2^10` words, lane group `2^5`). -/
theorem cX_ok (Pre : Mem → Prop) (lk : SP.LinkOut) (lc pc : List C2)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lk.1.drop 12 ∧ pc.map (ev2 M) = lk.2.1.1.take 10) :
    ClaimAt Pre (SP.cX lk) (laneSumG lc pc 17 2848 5 12) :=
  laneClaim_ok Pre lc pc _ _ 12 _ (by norm_num) (by norm_num) h

end Lvm6.QC

end

-- New for lvm6 (WP CLG, second slice). Claim 44's gadget (FORMAT6 §6.5: the sponge link's stream
-- claim `Σ_{ℓ<17, x<7168} eq(λ, ℓ)·eq(ρ', x)·M(x, ℓ)`, `M(x, ℓ)` the stream word `17x + ℓ`): the
-- weight's extension at the point by a carry recursion over the point's 19 low coordinates.

/-!
# Claim 44 (CLG)

`F(c, X, L) = Σ_{x<X, ℓ<L} eq(ρ, x)·eq(λ, ℓ)·eq(Y, 17x + ℓ + c)` satisfies, with `Y = y :: Y'` and
`x = 2x' + a`, `ℓ = 2ℓ' + b` (`cmF_cons`):

`F(c, X, L) = Σ_{a,b ∈ {0,1}} h_ρ(a)·h_λ(b)·e(y, (a+b+c) mod 2)·F'((17a+b+c)/2, ⌊(X+1−a)/2⌋, ⌊(L+1−b)/2⌋)`

(`h_ρ(a)` the low coordinate's factor, `1` once `ρ` is exhausted), and at `Y = []` it is
`(Σ_{x<X} eq(ρ, x))·(Σ_{ℓ<L} eq(λ, ℓ))` (`cmF_nil`, CLG's `ltS`). Carries stay `≤ 17` and the bounds at
level `k` are `⌊X/2^k⌋ + {0, 1}`, so each level is a table of `18·2·2 = 72` cells (`cmTab`), each
cell four products of the next level's table (`cmEntryG`). The weight of claim 44 at `pt` is
`eq(pt_{19..25}, 33)·F(0, 7168, 17)` at `Y = pt_{<19}` (`cMW_eq`).

**Gadget** `cMG` (one instance), **`cM_ok : ClaimAt Pre (SP.cM lk) (cMG lc ρc)`**.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm6.QK

variable {c : Ctx} {M : Mem}

/-! ## The recursion -/

/-- `F(c, X, L) = Σ_{x<X, ℓ<L} eq(ρ, x)·eq(λ, ℓ)·eq(Y, 17x + ℓ + c)`. -/
noncomputable def cmF (ρ lam Y : List E2) (c X L : ℕ) : E2 :=
  ∑ x ∈ Finset.range X, ∑ l ∈ Finset.range L,
    E2V.eqAtF ρ x * E2V.eqAtF lam l * E2V.eqAtF Y (17 * x + l + c)

theorem cmF_congr (ρ lam Y : List E2) {c c' X X' L L' : ℕ} (h1 : c = c') (h2 : X = X') (h3 : L = L') :
    cmF ρ lam Y c X L = cmF ρ lam Y c' X' L' := by
  subst h1 h2 h3; rfl

/-- The low coordinate's factor at bit `a` (`1` once the point is exhausted). -/
def cmHd : List E2 → ℕ → E2
  | [], _ => 1
  | r :: _, a => if a = 1 then r else 1 + r

theorem eqAtF_two (ρ : List E2) (x a : ℕ) (ha : a < 2) :
    E2V.eqAtF ρ (2 * x + a) = cmHd ρ a * E2V.eqAtF ρ.tail x := by
  cases ρ with
  | nil => simp [cmHd, E2V.eqAtF]
  | cons r rs =>
    rw [E2V.eqAtF_succ, show (2 * x + a) / 2 = x by omega, List.tail_cons]
    simp only [cmHd]
    by_cases h : a = 1
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]

/-- `⌊(X + 1 − a)/2⌋`: the bound on `x'` for `x = 2x' + a < X`. -/
def cmHalf (X a : ℕ) : ℕ := (X + 1 - a) / 2

theorem sum_par (g : ℕ → E2) (X : ℕ) :
    ∑ x ∈ Finset.range X, g x = ∑ x ∈ Finset.range (cmHalf X 0), g (2 * x + 0) +
      ∑ x ∈ Finset.range (cmHalf X 1), g (2 * x + 1) := by
  simp only [cmHalf, add_zero, Nat.sub_zero, Nat.add_sub_cancel]
  rcases Nat.even_or_odd' X with ⟨n, rfl | rfl⟩
  · rw [E2V.sum_range_two_mulW, Finset.sum_add_distrib, show (2 * n + 1) / 2 = n by omega,
      show 2 * n / 2 = n by omega]
  · rw [Finset.sum_range_succ, E2V.sum_range_two_mulW, Finset.sum_add_distrib,
      show (2 * n + 1 + 1) / 2 = n + 1 by omega, show (2 * n + 1) / 2 = n by omega,
      Finset.sum_range_succ]
    ring

theorem sum2_par (g : ℕ → ℕ → E2) (X L : ℕ) :
    ∑ x ∈ Finset.range X, ∑ l ∈ Finset.range L, g x l =
      ∑ x ∈ Finset.range (cmHalf X 0), ∑ l ∈ Finset.range (cmHalf L 0), g (2 * x + 0) (2 * l + 0) +
      ∑ x ∈ Finset.range (cmHalf X 0), ∑ l ∈ Finset.range (cmHalf L 1), g (2 * x + 0) (2 * l + 1) +
      (∑ x ∈ Finset.range (cmHalf X 1), ∑ l ∈ Finset.range (cmHalf L 0), g (2 * x + 1) (2 * l + 0) +
      ∑ x ∈ Finset.range (cmHalf X 1), ∑ l ∈ Finset.range (cmHalf L 1), g (2 * x + 1) (2 * l + 1)) := by
  rw [sum_par (fun x ↦ ∑ l ∈ Finset.range L, g x l) X]
  simp only [sum_par (g _) L, Finset.sum_add_distrib]

/-- The weight of branch `(a, b)` at carry `c`. -/
def cmW (ρ lam : List E2) (y : E2) (c a b : ℕ) : E2 :=
  cmHd ρ a * cmHd lam b * (if (a + b + c) % 2 = 1 then y else 1 + y)

theorem cmF_cons (ρ lam Y : List E2) (y : E2) (c X L : ℕ) :
    cmF ρ lam (y :: Y) c X L =
      cmW ρ lam y c 0 0 * cmF ρ.tail lam.tail Y ((17 * 0 + 0 + c) / 2) (cmHalf X 0) (cmHalf L 0) +
      cmW ρ lam y c 0 1 * cmF ρ.tail lam.tail Y ((17 * 0 + 1 + c) / 2) (cmHalf X 0) (cmHalf L 1) +
      (cmW ρ lam y c 1 0 * cmF ρ.tail lam.tail Y ((17 * 1 + 0 + c) / 2) (cmHalf X 1) (cmHalf L 0) +
      cmW ρ lam y c 1 1 * cmF ρ.tail lam.tail Y ((17 * 1 + 1 + c) / 2) (cmHalf X 1) (cmHalf L 1)) := by
  have key : ∀ a b, a < 2 → b < 2 → ∀ Xr Lr, (∑ x ∈ Finset.range Xr, ∑ l ∈ Finset.range Lr,
      E2V.eqAtF ρ (2 * x + a) * E2V.eqAtF lam (2 * l + b) *
        E2V.eqAtF (y :: Y) (17 * (2 * x + a) + (2 * l + b) + c)) =
      cmW ρ lam y c a b * cmF ρ.tail lam.tail Y ((17 * a + b + c) / 2) Xr Lr := by
    intro a b ha hb Xr Lr
    rw [cmF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eqAtF_two ρ x a ha, eqAtF_two lam l b hb, E2V.eqAtF_succ,
      show (17 * (2 * x + a) + (2 * l + b) + c) / 2 = 17 * x + l + (17 * a + b + c) / 2 by omega]
    unfold cmW
    by_cases h : (a + b + c) % 2 = 1
    · rw [if_pos (show (17 * (2 * x + a) + (2 * l + b) + c) % 2 = 1 by omega), if_pos h]
      ring
    · rw [if_neg (show ¬ (17 * (2 * x + a) + (2 * l + b) + c) % 2 = 1 by omega), if_neg h]
      ring
  rw [cmF, sum2_par (fun x l ↦ E2V.eqAtF ρ x * E2V.eqAtF lam l * E2V.eqAtF (y :: Y) (17 * x + l + c))]
  rw [key 0 0 (by norm_num) (by norm_num), key 0 1 (by norm_num) (by norm_num),
    key 1 0 (by norm_num) (by norm_num), key 1 1 (by norm_num) (by norm_num)]

theorem cmF_nil (ρ lam : List E2) (c X L : ℕ) :
    cmF ρ lam [] c X L = ltS (fpE ρ []) X * ltS (fpE lam []) L := by
  have h0 : ∀ n, E2V.eqAtF ([] : List E2) n = 1 := fun _ ↦ rfl
  rw [cmF, ltS, ltS, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [termP_fpE, termP_fpE, h0, h0, h0]
  ring

/-! ## The level tables -/

/-- Entry `j` of a level's table: carry `j/4`, bounds `X + (j/2 mod 2)`, `L + (j mod 2)`. -/
noncomputable def cmTab (ρ lam Y : List E2) (X L j : ℕ) : E2 :=
  cmF ρ lam Y (j / 4) (X + j / 2 % 2) (L + j % 2)

/-- Where branch `(a, b)` of a state lands in the next level's table (base `X/2`, `L/2`). -/
def cmIdx (a b c X' L' X L : ℕ) : ℕ :=
  (17 * a + b + c) / 2 * 4 + (cmHalf X' a - X / 2) * 2 + (cmHalf L' b - L / 2)

theorem cmTab_cons (ρ lam Y : List E2) (y : E2) (X L i : ℕ) :
    cmTab ρ lam (y :: Y) X L i =
      cmW ρ lam y (i / 4) 0 0 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 0 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) +
      cmW ρ lam y (i / 4) 0 1 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 0 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) +
      (cmW ρ lam y (i / 4) 1 0 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 1 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) +
      cmW ρ lam y (i / 4) 1 1 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 1 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L)) := by
  have e : ∀ a b, a < 2 → b < 2 → cmF ρ.tail lam.tail Y ((17 * a + b + i / 4) / 2)
      (cmHalf (X + i / 2 % 2) a) (cmHalf (L + i % 2) b) =
      cmTab ρ.tail lam.tail Y (X / 2) (L / 2) (cmIdx a b (i / 4) (X + i / 2 % 2) (L + i % 2) X L) := by
    intro a b ha hb
    unfold cmTab cmIdx
    have hx1 : cmHalf (X + i / 2 % 2) a ≤ X / 2 + 1 := by unfold cmHalf; omega
    have hx2 : X / 2 ≤ cmHalf (X + i / 2 % 2) a := by unfold cmHalf; omega
    have hl1 : cmHalf (L + i % 2) b ≤ L / 2 + 1 := by unfold cmHalf; omega
    have hl2 : L / 2 ≤ cmHalf (L + i % 2) b := by unfold cmHalf; omega
    generalize cmHalf (X + i / 2 % 2) a = hX at *
    generalize cmHalf (L + i % 2) b = hL at *
    generalize (17 * a + b + i / 4) / 2 = q
    exact cmF_congr _ _ _ (by omega) (by omega) (by omega)
  show cmF ρ lam (y :: Y) (i / 4) (X + i / 2 % 2) (L + i % 2) = _
  rw [cmF_cons, e 0 0 (by norm_num) (by norm_num), e 0 1 (by norm_num) (by norm_num),
    e 1 0 (by norm_num) (by norm_num), e 1 1 (by norm_num) (by norm_num)]

theorem cmIdx_lt {a b i X L : ℕ} (ha : a < 2) (hb : b < 2) (hi : i < 72) :
    cmIdx a b (i / 4) (X + i / 2 % 2) (L + i % 2) X L < 72 := by
  unfold cmIdx
  have hx1 : cmHalf (X + i / 2 % 2) a ≤ X / 2 + 1 := by unfold cmHalf; omega
  have hl1 : cmHalf (L + i % 2) b ≤ L / 2 + 1 := by unfold cmHalf; omega
  have hq : (17 * a + b + i / 4) / 2 ≤ 17 := by omega
  generalize cmHalf (X + i / 2 % 2) a = hX at *
  generalize cmHalf (L + i % 2) b = hL at *
  generalize (17 * a + b + i / 4) / 2 = q at *
  omega

/-! ## Gadgets -/

theorem hs_mapB_eq {f : ℕ → BM C2} {g : ℕ → E2} : ∀ (l : List ℕ),
    (∀ i ∈ l, Hs c M (f i) fun o ↦ ev2 M o = g i) →
      Hs c M (mapB f l) fun os ↦ os.map (ev2 M) = l.map g
  | [], _ => hs_pure rfl
  | i :: l, h => hs_bind (h i (List.mem_cons_self ..)) fun o ho ↦
      hs_bind (hs_mapB_eq l fun j hj ↦ h j (List.mem_cons_of_mem _ hj)) fun os hos ↦
        hs_pure (by rw [List.map_cons, List.map_cons, ho, hos])

theorem ev2_getD_tab {l : List C2} {g : ℕ → E2} {n j : ℕ} (h : l.map (ev2 M) = (List.range n).map g)
    (hj : j < n) (z : C2) : ev2 M (l.getD j z) = g j := by
  have hl : l.length = n := by simpa using congrArg List.length h
  have h2 := congrArg (fun l' ↦ l'[j]?) h
  simp only [List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem (hl ▸ hj),
    Option.map_some, Option.some.injEq] at h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hj), Option.getD_some, h2]

/-- The low coordinate's two factors as cells (`(1, 1)` once the point is exhausted). -/
def cmHdC (one : C2) : List C2 → BM (C2 × C2)
  | [] => pure (one, one)
  | r :: _ => g2One r >>= fun r1 ↦ pure (r1, r)

theorem hs_cmHdC {one : C2} (hone : ev2 M one = 1) : ∀ ρc : List C2, Hs c M (cmHdC one ρc) fun p ↦
    ev2 M p.1 = cmHd (ρc.map (ev2 M)) 0 ∧ ev2 M p.2 = cmHd (ρc.map (ev2 M)) 1
  | [] => hs_pure ⟨by simp [cmHd, hone], by simp [cmHd, hone]⟩
  | r :: _ => hs_bind (hs_g2One r) fun r1 h1 ↦ hs_pure ⟨by simp [cmHd, ev2_onePlus h1], by simp [cmHd]⟩

/-- Branch `(a, b)`'s weight cell at parity `e mod 2`. -/
def cmSel (z : C2) (ws : List (C2 × C2)) (a b e : ℕ) : C2 :=
  if e % 2 = 1 then (ws.getD (2 * a + b) (z, z)).2 else (ws.getD (2 * a + b) (z, z)).1

/-- **One table entry** (one instance per entry): four products of the next level's table. -/
def cmEntryG (z : C2) (ws : List (C2 × C2)) (nxt : List C2) (X L i : ℕ) : BM C2 :=
  g2Mul (cmSel z ws 0 0 (0 + 0 + i / 4)) (nxt.getD (cmIdx 0 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z)
      z >>= fun t1 ↦
    g2Mul (cmSel z ws 0 1 (0 + 1 + i / 4))
      (nxt.getD (cmIdx 0 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z) t1 >>= fun t2 ↦
    g2Mul (cmSel z ws 1 0 (1 + 0 + i / 4))
      (nxt.getD (cmIdx 1 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z) t2 >>= fun t3 ↦
    g2Mul (cmSel z ws 1 1 (1 + 1 + i / 4))
      (nxt.getD (cmIdx 1 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z) t3

/-- **One level** (one instance per coordinate of `Y`): the eight branch weights, then 72 entries. -/
def cmLevelG (z one : C2) (ρc lc : List C2) (y : C2) (X L : ℕ) (nxt : List C2) : BM (List C2) :=
  cmHdC one ρc >>= fun hr ↦ cmHdC one lc >>= fun hl ↦ g2One y >>= fun y1 ↦
    g2Mul hr.1 hl.1 z >>= fun u00 ↦ g2Mul hr.1 hl.2 z >>= fun u01 ↦
    g2Mul hr.2 hl.1 z >>= fun u10 ↦ g2Mul hr.2 hl.2 z >>= fun u11 ↦
    g2Mul u00 y1 z >>= fun w000 ↦ g2Mul u00 y z >>= fun w001 ↦
    g2Mul u01 y1 z >>= fun w010 ↦ g2Mul u01 y z >>= fun w011 ↦
    g2Mul u10 y1 z >>= fun w100 ↦ g2Mul u10 y z >>= fun w101 ↦
    g2Mul u11 y1 z >>= fun w110 ↦ g2Mul u11 y z >>= fun w111 ↦
    mapB (cmEntryG z [(w000, w001), (w010, w011), (w100, w101), (w110, w111)] nxt X L)
      (List.range 72)

theorem hs_cmLevelG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (ρc lc : List C2) (y : C2)
    (X L : ℕ) (nxt : List C2) (Y : List E2)
    (hn : nxt.map (ev2 M) = (List.range 72).map
      (cmTab (ρc.map (ev2 M)).tail (lc.map (ev2 M)).tail Y (X / 2) (L / 2))) :
    Hs c M (cmLevelG z one ρc lc y X L nxt) fun t ↦
      t.map (ev2 M) = (List.range 72).map (cmTab (ρc.map (ev2 M)) (lc.map (ev2 M)) (ev2 M y :: Y) X L) := by
  have z0 := ev2_of_zero hz
  refine hs_bind (hs_cmHdC hone ρc) fun hr hhr ↦ hs_bind (hs_cmHdC hone lc) fun hl hhl ↦
    hs_bind (hs_g2One y) fun y1 hy1 ↦
    hs_bind (hs_g2Mul _ _ z) fun u00 h00 ↦ hs_bind (hs_g2Mul _ _ z) fun u01 h01 ↦
    hs_bind (hs_g2Mul _ _ z) fun u10 h10 ↦ hs_bind (hs_g2Mul _ _ z) fun u11 h11 ↦
    hs_bind (hs_g2Mul _ _ z) fun w000 g000 ↦ hs_bind (hs_g2Mul _ _ z) fun w001 g001 ↦
    hs_bind (hs_g2Mul _ _ z) fun w010 g010 ↦ hs_bind (hs_g2Mul _ _ z) fun w011 g011 ↦
    hs_bind (hs_g2Mul _ _ z) fun w100 g100 ↦ hs_bind (hs_g2Mul _ _ z) fun w101 g101 ↦
    hs_bind (hs_g2Mul _ _ z) fun w110 g110 ↦ hs_bind (hs_g2Mul _ _ z) fun w111 g111 ↦ ?_
  set ρ := ρc.map (ev2 M)
  set lam := lc.map (ev2 M)
  have hy : ev2 M y1 = 1 + ev2 M y := ev2_onePlus hy1
  have hsel : ∀ a b k, a < 2 → b < 2 → ev2 M (cmSel z [(w000, w001), (w010, w011), (w100, w101),
      (w110, w111)] a b (a + b + k)) = cmW ρ lam (ev2 M y) k a b := by
    intro a b k ha hb
    unfold cmSel cmW
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    all_goals
      simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add, List.getD_cons_zero,
        List.getD_cons_succ]
      split_ifs
      all_goals
        first
        | rw [ev2_mul g001, ev2_mul h00, hhr.1, hhl.1, z0]; ring
        | rw [ev2_mul g000, ev2_mul h00, hhr.1, hhl.1, hy, z0]; ring
        | rw [ev2_mul g011, ev2_mul h01, hhr.1, hhl.2, z0]; ring
        | rw [ev2_mul g010, ev2_mul h01, hhr.1, hhl.2, hy, z0]; ring
        | rw [ev2_mul g101, ev2_mul h10, hhr.2, hhl.1, z0]; ring
        | rw [ev2_mul g100, ev2_mul h10, hhr.2, hhl.1, hy, z0]; ring
        | rw [ev2_mul g111, ev2_mul h11, hhr.2, hhl.2, z0]; ring
        | rw [ev2_mul g110, ev2_mul h11, hhr.2, hhl.2, hy, z0]; ring
  refine hs_mapB_eq (List.range 72) fun i hi ↦ ?_
  have hi' : i < 72 := List.mem_range.mp hi
  refine hs_bind (hs_g2Mul _ _ z) fun t1 h1 ↦ hs_bind (hs_g2Mul _ _ t1) fun t2 h2 ↦
    hs_bind (hs_g2Mul _ _ t2) fun t3 h3 ↦ hs_mono (hs_g2Mul _ _ t3) fun t4 h4 ↦ ?_
  rw [ev2_mul h4, ev2_mul h3, ev2_mul h2, ev2_mul h1, z0,
    hsel 0 0 _ (by norm_num) (by norm_num), hsel 0 1 _ (by norm_num) (by norm_num),
    hsel 1 0 _ (by norm_num) (by norm_num), hsel 1 1 _ (by norm_num) (by norm_num),
    ev2_getD_tab hn (cmIdx_lt (by norm_num) (by norm_num) hi') z,
    ev2_getD_tab hn (cmIdx_lt (by norm_num) (by norm_num) hi') z,
    ev2_getD_tab hn (cmIdx_lt (by norm_num) (by norm_num) hi') z,
    ev2_getD_tab hn (cmIdx_lt (by norm_num) (by norm_num) hi') z, cmTab_cons]
  ring

/-- **The tables** (recursion on `Y`'s cells): at `Y = []` the four products `ltS·ltS`. -/
def cmTabG (z one : C2) : List C2 → List C2 → List C2 → ℕ → ℕ → BM (List C2)
  | ρc, lc, [], X, L => fpG z ρc [] >>= fun fr ↦ fpG z lc [] >>= fun fl ↦
      ltG z one fr X >>= fun r0 ↦ ltG z one fr (X + 1) >>= fun r1 ↦
      ltG z one fl L >>= fun l0 ↦ ltG z one fl (L + 1) >>= fun l1 ↦
      g2Mul r0.1 l0.1 z >>= fun p00 ↦ g2Mul r0.1 l1.1 z >>= fun p01 ↦
      g2Mul r1.1 l0.1 z >>= fun p10 ↦ g2Mul r1.1 l1.1 z >>= fun p11 ↦
      pure ((List.range 72).map fun j ↦
        if j / 2 % 2 = 1 then (if j % 2 = 1 then p11 else p10) else (if j % 2 = 1 then p01 else p00))
  | ρc, lc, y :: Y, X, L => cmTabG z one ρc.tail lc.tail Y (X / 2) (L / 2) >>= fun nxt ↦
      cmLevelG z one ρc lc y X L nxt

theorem hs_cmTabG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) :
    ∀ (Yc ρc lc : List C2) (X L : ℕ), Hs c M (cmTabG z one ρc lc Yc X L) fun t ↦
      t.map (ev2 M) = (List.range 72).map (cmTab (ρc.map (ev2 M)) (lc.map (ev2 M)) (Yc.map (ev2 M)) X L)
  | [], ρc, lc, X, L => by
    have z0 := ev2_of_zero hz
    refine hs_bind (hs_fpG hz ρc []) fun fr hfr ↦ hs_bind (hs_fpG hz lc []) fun fl hfl ↦
      hs_bind (hs_ltG hz hone fr X) fun r0 hr0 ↦ hs_bind (hs_ltG hz hone fr (X + 1)) fun r1 hr1 ↦
      hs_bind (hs_ltG hz hone fl L) fun l0 hl0 ↦ hs_bind (hs_ltG hz hone fl (L + 1)) fun l1 hl1 ↦
      hs_bind (hs_g2Mul _ _ z) fun p00 g00 ↦ hs_bind (hs_g2Mul _ _ z) fun p01 g01 ↦
      hs_bind (hs_g2Mul _ _ z) fun p10 g10 ↦ hs_bind (hs_g2Mul _ _ z) fun p11 g11 ↦ hs_pure ?_
    rw [List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply, cmTab, List.map_nil, cmF_nil]
    rw [hfr] at hr0 hr1
    rw [hfl] at hl0 hl1
    simp only [List.map_nil] at hr0 hr1 hl0 hl1
    split_ifs with h1 h2 h2
    · rw [ev2_mul g11, hr1.1, hl1.1, z0, add_zero, h1, h2]
    · rw [ev2_mul g10, hr1.1, hl0.1, z0, add_zero, h1, show j % 2 = 0 by omega, add_zero]
    · rw [ev2_mul g01, hr0.1, hl1.1, z0, add_zero, show j / 2 % 2 = 0 by omega, h2, add_zero]
    · rw [ev2_mul g00, hr0.1, hl0.1, z0, add_zero, show j / 2 % 2 = 0 by omega,
        show j % 2 = 0 by omega, add_zero, add_zero]
  | y :: Y, ρc, lc, X, L =>
    hs_bind (hs_cmTabG hz hone Y ρc.tail lc.tail (X / 2) (L / 2)) fun nxt hn ↦
      hs_cmLevelG hz hone ρc lc y X L nxt _ (by rw [hn, List.map_tail, List.map_tail])

/-! ## Claim 44 -/

/-- **Claim 44's weight in closed form on any shape**: the stream words `17x + ℓ` of `C_rec`'s window
`⟨r, 2^r·s⟩` (`x < X`, `17·X ≤ 2^r`) on a stack of `2^M` words: `eq(pt_{r..M}, s)·F(0, X, 17)` at
`Y = pt_{<r}`. -/
theorem cMW_eqG (M r s X : ℕ) (hX : 17 * X ≤ 2 ^ r) (lam ρ pt : List E2) :
    ∑ i ∈ Finset.range 17 ×ˢ Finset.range X, E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ r * s) M) pt =
    E2V.eqAtF ((pt.take M).drop r) s * cmTab ρ lam ((pt.take M).take r) X 17 0 := by
  rw [show cmTab ρ lam ((pt.take M).take r) X 17 0 =
    cmF ρ lam ((pt.take M).take r) 0 X 17 from rfl, cmF, Finset.mul_sum, Finset.sum_product,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hx' := Finset.mem_range.mp hx
  have hl' := Finset.mem_range.mp hl
  have hlt : 17 * x + l < 2 ^ r := by omega
  rw [eqPt_comm, eqPt_bitsF, show 17 * x + l + 2 ^ r * s = 2 ^ r * s + (17 * x + l) by ring,
    eqAtF_aligned (m := r) (Nat.mul_mod_right _ _) hlt, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r),
    add_zero]
  ring

/-- **Claim 44's weight in closed form** (`P17`): `eq(pt_{16..22}, 45)·F(0, 3072, 17)` at `Y = pt_{<16}`. -/
theorem cMW_eq (lam ρ pt : List E2) :
    ∑ i ∈ Finset.range 17 ×ˢ Finset.range 3072, E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ 16 * 45) 22) pt =
    E2V.eqAtF ((pt.take 22).drop 16) 45 * cmTab ρ lam ((pt.take 22).take 16) 3072 17 0 :=
  cMW_eqG 22 16 45 3072 (by norm_num) lam ρ pt

theorem cM_weight (lk : SP.LinkOut) (pt : List E2) :
    (SP.cM lk).1 pt = E2V.eqAtF ((pt.take 22).drop 16) 45 *
      cmTab lk.2.1.1 (lk.1.drop 12) ((pt.take 22).take 16) 3072 17 0 := by
  rw [← cMW_eq]
  unfold SP.cM
  dsimp only

/-- **Claim 44's gadget on any shape** (one instance): the selector bits `s` on `M − r` bits, the tables over
`r` coordinates, `X` rows, entry `0`. -/
def cMGG (M r s X : ℕ) (lc ρc : List C2) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦
    eqAtG z one ((x.take M).drop r) s >>= fun sv ↦
      cmTabG z one ρc lc ((x.take M).take r) X 17 >>= fun t ↦ g2Mul sv (t.getD 0 z) z

/-- **Claim 44's gadget** (one instance, `P17`): the selector bits `45`, the tables, entry `0`. -/
def cMG (lc ρc : List C2) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦
    eqAtG z one ((x.take 22).drop 16) 45 >>= fun s ↦
      cmTabG z one ρc lc ((x.take 22).take 16) 3072 17 >>= fun t ↦ g2Mul s (t.getD 0 z) z

theorem cMG_eq_G : cMG = cMGG 22 16 45 3072 := rfl

/-- **Claim 44 on any shape**: the weight `Σ_{ℓ<17, x<X} eq(λ, ℓ)·eq(ρ', x)·[stack word 17x + ℓ + 2^r·s]` on
`2^M` words. -/
theorem cM_okG (M r s X : ℕ) (hX : 17 * X ≤ 2 ^ r) (Pre : Mem → Prop) (lam ρ : List E2) (v : E2)
    (lc ρc : List C2) (h : ∀ M, Pre M → lc.map (ev2 M) = lam ∧ ρc.map (ev2 M) = ρ) :
    ClaimAt Pre ((fun pt ↦ ∑ i ∈ Finset.range 17 ×ˢ Finset.range X, E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ r * s) M) pt), v) (cMGG M r s X lc ρc) := by
  intro c Mm hP x gate _
  obtain ⟨hl, hr⟩ := h Mm hP
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_bind (hs_eqAtG hz (ev2_one' hone) _ _) fun sv hs ↦
      hs_bind (hs_cmTabG hz (ev2_one' hone) _ ρc lc X 17) fun t ht ↦
        hs_mono (hs_g2Mul sv (t.getD 0 z) z) fun o ho ↦ ?_)
  show ev2 Mm o = ∑ i ∈ Finset.range 17 ×ˢ Finset.range X, E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ r * s) M) (x.map (ev2 Mm))
  rw [cMW_eqG M r s X hX, ev2_mul ho, ev2_of_zero hz, add_zero, hs, ev2_getD_tab ht (by norm_num) z, hl, hr]
  simp only [List.map_take, List.map_drop]

/-- **Claim 44** (`Σ_{ℓ<17, x<3072} eq(λ, ℓ)·eq(ρ', x)·[stream word 17x + ℓ]`): `λ`, `ρ'` as cells. -/
theorem cM_ok (Pre : Mem → Prop) (lk : SP.LinkOut) (lc ρc : List C2)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lk.1.drop 12 ∧ ρc.map (ev2 M) = lk.2.1.1) :
    ClaimAt Pre (SP.cM lk) (cMG lc ρc) :=
  cM_okG 22 16 45 3072 (by norm_num) Pre _ _ _ lc ρc h

end Lvm6.QC

end

section
-- Lvm6KSParams
-- New for lvm6 (WP KSA, RV4 B2): the `KS` alias regions as parameters — families of input cells laid by lanes,
-- each lane one `KS` region mapped onto an aligned window of the stack — with their `Ok` interface, the deployed
-- word map they define, and the region targets claim 49 uses.

/-!
# `KS` alias parameters

A **family** `f : KSFam` is the input cells `f.c0 + f.w·r + l` (`l < f.w` lanes, `r < 2^f.cap` rows; the first
`f.rows` rows are aliased). The layout lays it lane by lane (`f.w` regions of `2^f.cap` words, `specOf`'s
multiplicity `f.w`); lane `l`, row `r` is the stack word `f.tgt r l = f.tb + l·f.ts + r`.

* **`KSParams`**: the families; **`KSParams.cellTgt`**: an input cell's stack word (`0` off the families).
* **`cellOfWord lay y`**: the input cell whose word is `y` (the inverse of `DReg.word` on the `K` input regions).
* **`ksWOf P lay`** (`= P.cellTgt ∘ cellOfWord lay`): the deployed `KS` word map. On every lane region it is the
  shift onto `f.tb + l·f.ts`; **`ksTgt P lay r`**: a `KS` region's target base (its first word's image).
* **`KSFam.Ok`**, **`KSParams.Ok`** (the interface an instance proves once): lanes and rows fit (`0 < w`,
  `rows ≤ 2^cap`), every lane's target base is `2^cap`-aligned (CLG's `RegAff` needs aligned shifts), the
  families' cell windows are disjoint. The stack side (which family is which sponge column) is the instance's
  lemma; the guard (`Lvm6NodeKS.ksAliasPB`) and its soundness lemma are generic in `P`.
-/

set_option autoImplicit false

namespace Lvm6.KSP

open Lvm.Typed

/-- **A family of `KS` alias cells**: cells `c0 + w·r + l`, lane `l < w`, row `r < 2^cap` (aliased rows
`r < rows`); lane `l`, row `r` ↦ stack word `tb + l·ts + r`. -/
structure KSFam where
  /-- The first cell. -/
  c0 : ℕ
  /-- The lanes. -/
  w : ℕ
  /-- `log₂` of a lane's words. -/
  cap : ℕ
  /-- The aliased rows. -/
  rows : ℕ
  /-- The stack word of lane `0`, row `0`. -/
  tb : ℕ
  /-- The stack stride between lanes. -/
  ts : ℕ
  deriving Repr, Inhabited, DecidableEq

namespace KSFam

variable (f : KSFam)

/-- The cell after the family's window. -/
def cellHi : ℕ := f.c0 + f.w * 2 ^ f.cap

/-- Cell `n` lies in the family's window. -/
def holds (n : ℕ) : Bool := decide (f.c0 ≤ n ∧ n < f.cellHi)

/-- **The stack word of lane `l`, row `r`.** -/
def tgt (r l : ℕ) : ℕ := f.tb + l * f.ts + r

/-- The stack word of cell `n` (row `(n − c0)/w`, lane `(n − c0) mod w`). -/
def tgtOf (n : ℕ) : ℕ := f.tgt ((n - f.c0) / f.w) ((n - f.c0) % f.w)

/-- **A family's interface**: lanes, rows within a lane, aligned lane targets. -/
structure Ok : Prop where
  w_pos : 0 < f.w
  rows_le : f.rows ≤ 2 ^ f.cap
  aligned : ∀ l < f.w, (f.tb + l * f.ts) % 2 ^ f.cap = 0

instance : Decidable f.Ok :=
  decidable_of_iff (0 < f.w ∧ f.rows ≤ 2 ^ f.cap ∧ ∀ l < f.w, (f.tb + l * f.ts) % 2 ^ f.cap = 0)
    ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩

/-- Cell `c0 + w·r + l` of the window is lane `l`, row `r`. -/
theorem tgtOf_cell (h : f.Ok) {r l : ℕ} (hl : l < f.w) : f.tgtOf (f.c0 + f.w * r + l) = f.tgt r l := by
  have hw := h.w_pos
  unfold tgtOf
  rw [show f.c0 + f.w * r + l - f.c0 = l + f.w * r by omega, Nat.add_mul_div_left _ _ hw,
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, Nat.zero_add]

/-- A row `r < rows` lies in the window. -/
theorem holds_cell (h : f.Ok) {r l : ℕ} (hr : r < f.rows) (hl : l < f.w) : f.holds (f.c0 + f.w * r + l) = true := by
  have h1 : r < 2 ^ f.cap := lt_of_lt_of_le hr h.rows_le
  have h2 : f.w * r + l < f.w * 2 ^ f.cap := by
    calc f.w * r + l < f.w * r + f.w := by omega
      _ = f.w * (r + 1) := by ring
      _ ≤ f.w * 2 ^ f.cap := Nat.mul_le_mul_left _ h1
  unfold holds cellHi
  exact decide_eq_true ⟨Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _), by
    rw [Nat.add_assoc]; exact Nat.add_lt_add_left h2 _⟩

end KSFam

/-- **The `KS` alias parameters**: the families. -/
structure KSParams where
  /-- The families. -/
  fams : List KSFam
  deriving Repr, Inhabited

namespace KSParams

variable (P : KSParams)

/-- **The parameters' interface**: every family is `Ok`, the families' cell windows are disjoint. -/
structure Ok : Prop where
  fams : ∀ f ∈ P.fams, f.Ok
  disjoint : P.fams.Pairwise fun f g ↦ f.cellHi ≤ g.c0 ∨ g.cellHi ≤ f.c0

instance : Decidable P.Ok :=
  decidable_of_iff ((∀ f ∈ P.fams, f.Ok) ∧ P.fams.Pairwise fun f g ↦ f.cellHi ≤ g.c0 ∨ g.cellHi ≤ f.c0)
    ⟨fun ⟨a, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨a, b⟩⟩

/-- **An input cell's stack word** (the first family holding it). -/
def cellTgt (n : ℕ) : ℕ :=
  match P.fams.find? (·.holds n) with
  | some f => f.tgtOf n
  | none => 0

/-- The `specOf` entries of the families: `(first cell, end, lanes)`. -/
def regs : List (ℕ × ℕ × ℕ) := P.fams.map fun f ↦ (f.c0, f.cellHi, f.w)

/-- With disjoint windows, cell `n` of family `f`'s window has `f`'s stack word. -/
theorem cellTgt_of_mem (h : P.Ok) {f : KSFam} (hf : f ∈ P.fams) {n : ℕ} (hn : f.holds n = true) :
    P.cellTgt n = f.tgtOf n := by
  unfold cellTgt
  have hd := h.disjoint
  generalize P.fams = fs at hf hd
  induction fs with
  | nil => simp at hf
  | cons g gs ih =>
    rw [List.find?_cons]
    by_cases hg : g.holds n = true
    · rw [hg]
      rcases List.mem_cons.mp hf with rfl | hmem
      · rfl
      · have := List.rel_of_pairwise_cons hd hmem
        simp only [KSFam.holds, decide_eq_true_eq] at hg hn
        omega
    · rw [Bool.not_eq_true] at hg
      rw [hg]
      rcases List.mem_cons.mp hf with rfl | hmem
      · rw [hn] at hg; exact absurd hg (by decide)
      · exact ih hmem (List.Pairwise.of_cons hd)

end KSParams

/-! ## The targets and the cells (PFW's `KSTgt`) -/

/-- **The `C_main` targets of the `KS` aliases** (PFW `NodeLay.ks`): `Y` lane `l`, row `x` is the stack word
`yBase + l·yLane + x`, `X` lane `l`, row `i` is `xBase + l·xLane + i`; `ys` starts at `Y`'s row `rowY`, `ysl` at
`rowYl`, `md` is row `rowMd`. -/
structure KSTgt where
  yBase : ℕ
  xBase : ℕ
  yLane : ℕ
  xLane : ℕ
  rowY : ℕ
  rowYl : ℕ
  rowMd : ℕ
  deriving Repr, Inhabited, DecidableEq

/-- **The alias cells**: the four families' first cells, lanes, aliased rows and `log₂` lane lengths. -/
structure KSCells where
  xs : ℕ
  ys : ℕ
  ysl : ℕ
  md : ℕ
  xLanes : ℕ
  xRows : ℕ
  xCap : ℕ
  yLanes : ℕ
  yRows : ℕ
  yCap : ℕ
  ylRows : ℕ
  ylCap : ℕ
  deriving Repr, Inhabited, DecidableEq

namespace KSTgt

variable (T : KSTgt) (C : KSCells)

/-- `xs`: lane `l`, row `r` ↦ `X(r, l)`. -/
def xFam : KSFam := ⟨C.xs, C.xLanes, C.xCap, C.xRows, T.xBase, T.xLane⟩
/-- `ys`: lane `l`, row `r` ↦ `Y_l(rowY + r)`. -/
def yFam : KSFam := ⟨C.ys, C.yLanes, C.yCap, C.yRows, T.yBase + T.rowY, T.yLane⟩
/-- `ysl`: lane `l`, row `r` ↦ `Y_l(rowYl + r)`. -/
def ylFam : KSFam := ⟨C.ysl, C.yLanes, C.ylCap, C.ylRows, T.yBase + T.rowYl, T.yLane⟩
/-- `md`: lane `l` ↦ `Y_l(rowMd)`. -/
def mdFam : KSFam := ⟨C.md, C.yLanes, 0, 1, T.yBase + T.rowMd, T.yLane⟩

/-- **The parameters of `T` on the cells `C`.** -/
def params : KSParams := ⟨[T.xFam C, T.yFam C, T.ylFam C, T.mdFam C]⟩

theorem xFam_tgt (r l : ℕ) : (T.xFam C).tgt r l = T.xBase + l * T.xLane + r := rfl
theorem yFam_tgt (r l : ℕ) : (T.yFam C).tgt r l = T.yBase + l * T.yLane + (T.rowY + r) := by
  simp only [yFam, KSFam.tgt]; omega
theorem ylFam_tgt (r l : ℕ) : (T.ylFam C).tgt r l = T.yBase + l * T.yLane + (T.rowYl + r) := by
  simp only [ylFam, KSFam.tgt]; omega
theorem mdFam_tgt (l : ℕ) : (T.mdFam C).tgt 0 l = T.yBase + l * T.yLane + T.rowMd := by
  simp only [mdFam, KSFam.tgt]; omega

end KSTgt

/-! ## The deployed word map -/

/-- Word `y` lies in lane `l`'s words of input region `d` (all its words if it is not laned). -/
def inLane (d : DReg) (l y : ℕ) : Bool :=
  if d.lanes ≤ 1 then decide (d.bases.headD 0 ≤ y ∧ y < d.bases.headD 0 + d.n)
  else decide (d.laneBases.getD l 0 ≤ y ∧ y < d.laneBases.getD l 0 + d.n / d.lanes)

/-- **The input cell of word `y`** (`K` input regions; the inverse of `DReg.word`). -/
def cellOfWord (lay : Lay) (y : ℕ) : ℕ :=
  match lay.inp.find? (fun d ↦ d.ty == .K && (List.range (max d.lanes 1)).any fun l ↦ inLane d l y) with
  | some d =>
    if d.lanes ≤ 1 then d.lo + (y - d.bases.headD 0)
    else
      let l := ((List.range d.lanes).find? fun l ↦ inLane d l y).getD 0
      d.lo + d.lanes * (y - d.laneBases.getD l 0) + l
  | none => 0

/-- **The deployed `KS` word map**: a word goes to its input cell's stack word. -/
def ksWOf (P : KSParams) (lay : Lay) (y : ℕ) : ℕ := P.cellTgt (cellOfWord lay y)

/-- **A `KS` region's target base** (its first word's image; `ksWOf` is a shift on it when `regAffB` holds). -/
def ksTgt (P : KSParams) (lay : Lay) (r : YReg) : ℕ := ksWOf P lay r.base

end Lvm6.KSP

end

section
-- Lvm6NodeLanes
-- New for lvm6 (WP NODE, coordinator's request). The circuit's lane geometry (`QK.layItems`/`layEnd`) against
-- the stream geometry of the plan of `sched6 P17` (PORT17: the node's shape) (CA's `planOf`, FORMAT6 v2.5.3 §3–§5), item by item, by the kernel.

/-!
# The circuit's lanes are the schedule's (`laneChk_P17`)

**Decision (layout disagreement).** FORMAT6 v2.5.3 and V1's walk (`Lvm6VSched`: `queriesI (.pos i _) = draws`,
`fsLensAux (.pos i _) = (32 + b + 8) :: replicate (draws − 1) 32`, one nonce) read `pos i g` as the ground group
`G g` followed by `D(draws − 1)`; CA2's `itOfs` maps it to `[G g, D (d − 1)]`. So CB's form (two slots, the
nonce and the first draw, then the next buffer) and CD's (no slot) both miscount when `draws > 1`. `QK.layItems`
now lays `pos i g` as `G g, D (posD i)` (`posD i = draws − 1` of level `i` of `P17`), and a cap `cap i` as its
`4·2^lv` lanes (its bytes are buffered into the next query, `fsLensAux`), with no event.

**The check.** `laneWalk` walks `sched6 P17` and, in step, the plan's entries from entry 2 (after `q₀` and the
seed): `off` is the stream byte offset of the current chain entry (`40 + len` bytes each: length word, query,
answer; `bOff6`), `pend` the lanes buffered since the last draw. At every item it asks that the circuit's lane
(`layEnd` of the items before it, from the first buffer) is the stream's: `off / 8 + 5 + pend`. A draw (`G`, `D`,
`B`, `pos`) consumes `queriesI` entries; `E k`, `K k`, `cap i` add `2k`, `k`, `capL i` pending lanes; an opening
consumes its `t·(1 + path)` entries and the walk resynchronises after it; there it also asks (LAY2, CC8's
request) that the lane after the openings is CC's `a + t·openStride` (`openStrideV`: the leaf entry's `lb/8 + 5`
lanes and `path` node entries of 13), from the opening's lane `a`, and at the final level that `a` is CC-8's
cursor `finOpenAt = aL + 27ℓ + 2nf + 10 + 9kq` (`finOff17`: `ℓ = 4`, `nf = P17.finalLen = 8`, `kq = 2`, i.e.
`aL + 152`) from
the level's first lane `aL` (the lane after level 3's openings). So `layFin`'s tail rounds `R(2, gT)` start at
the lane the stream puts them (they are then checked item by item as before).
**`laneChk_P17`**: the walk accepts the whole schedule of `P17` (`decide +kernel`).
-/

set_option autoImplicit false

namespace Lvm6.Node

open Lvm6.Q (planOf eLane6 bOff6 lens6 PE6)
open Lvm.QLink (slenS)
open Lvm6.QK (layEnd capL)

/-- **CC's `openStride`** on V's level (CC §2): the leaf entry (`lb/8 + 5` lanes) and `path` node entries of
13 lanes each. -/
def openStrideV (l : V.Lev) : ℕ := l.lb / 8 + 5 + 13 * l.path

/-- **CC-8's cursor offset** at the final level (`finOpenAt nf kq ℓ a = a + 27ℓ + 2nf + 9 + 10 + 9kq`; `ℓ = 4`,
`nf = P17.finalLen = 516`, `kq = 4`). -/
def finOff17 : ℕ := 27 * 4 + 2 * P17.finalLen + 9 + 10 + 9 * 4

/-- **The lane walk** (see the module doc); `aL` is the lane after the last opening (the current level's first). -/
def laneWalk (L : List V.Lev) : List V.Item → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _, _ => true
  | it :: its, lens, a, off, pend, aL =>
    (a == off / 8 + 5 + pend) &&
      match it with
      | .E k => laneWalk L its lens (layEnd [it] a) off (pend + 2 * k) aL
      | .K k => laneWalk L its lens (layEnd [it] a) off (pend + k) aL
      | .cap i => laneWalk L its lens (layEnd [it] a) off (pend + capL i) aL
      | .open i =>
        let n := V.queriesI L (.open i)
        let off' := off + slenS (lens.take n)
        let lv := L.getD i default
        (off' / 8 + 5 == a + lv.t * openStrideV lv) && (i + 1 != L.length || a == aL + finOff17) &&
          laneWalk L its (lens.drop n) (off' / 8 + 5) off' 0 (off' / 8 + 5)
      | _ =>
        let n := V.queriesI L it
        laneWalk L its (lens.drop n) (layEnd [it] a) (off + slenS (lens.take n)) 0 aL

/-- The plan's lengths from entry 2, and entry 2's stream offset. -/
def lens2 : List ℕ := (lens6 (planOf P17)).drop 2

def off2 : ℕ := bOff6 (planOf P17) 2

/-- **The check**: the walk accepts `sched6 P17` from entry 2's buffer, and every entry of the plan is used. -/
def laneChk : Bool :=
  laneWalk P17.levs (sched6 P17) lens2 (off2 / 8 + 5) off2 0 (off2 / 8 + 5) &&
    (V.queriesOf P17.levs (sched6 P17) == lens2.length)

/-- **The circuit's lanes are the schedule's** at `P17` (kernel). -/
theorem laneChk_P17 : laneChk = true := by
  unfold laneChk lens2 off2
  rw [Lvm6.planOf_P17_eq, Lvm6.sched6_P17_eq]
  decide +kernel

end Lvm6.Node

end

-- New for lvm6 (WP NODE3, item 7). The deployed node circuit's definition in Lean: the cell bases, `Q_link`'s
-- and `Q_sig`'s layouts, CC's generator at `P18` (`ccG`, with LAY5's aligned position-bit blocks `bOf`) and the
-- five families in program order (`famQ6`). Until now these lived only in LAY's exporter (`exportN.tpl`).

/-!
# The deployed node circuit (`famQ6`, WP NODE3)

The text is the exporter's (`/home/devops/scratch-lvm6/LAY5/probe/exportN.tpl`, LAY5, the blob `q6-lay5.blob`),
with the tracing (`CT`, instance marks, classes) left out: the exporter should import this module instead of
carrying its own copy, so the program it exports is `toProgramF nK 0 (famQ6 lay)`.

* **`bOf B j = B + [0, 4096, 5120, 6144, 6656][j]`** (LAY5, W3 lever 1): level `j`'s position-bit block inside
  `ccbC`'s `2^13` cells. It was an exporter-side constant only; here it is the argument `posGen (bOf B j)` of the
  circuit's definition (`levCall`, `ccGI`), so the circuit and the blob fix the same values. `bOf_blocks`: the
  five blocks (`128·(kq+1)` cells each) are disjoint and inside the region.
* **CC's inputs** (NODE3 phase 2): `famQ6` runs CC on `node6E`'s output cells (`ccGo`, `inpReal`, `ccPre`;
  ORD's order); the stream lanes (`z₀`, `y₀`, ring and level lanes) are derived from `sched6 P17` (`lanesD`).
  `ccG` (representative `mkInp`) is kept for comparison only.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

section Consts

open Lvm.Typed

def sbC : ℕ := 0
def pbC : ℕ := 2 ^ 19
def sgC : ℕ := 2 ^ 19 + 2 ^ 11
def ksC : ℕ := 2 ^ 20
def xsC : ℕ := ksC
def ysC : ℕ := ksC + 2 ^ 15
def mdC : ℕ := ksC + 2 ^ 15 + 2 ^ 13
def zC : ℕ := 2 ^ 20 + 2 ^ 18
def X0 : ℕ := 2 ^ 20 + 2 ^ 18 + 2 ^ 16
def qtC : ℕ := X0
def bbC : ℕ := X0 + 2 ^ 13
def obC : ℕ := X0 + 2 * 2 ^ 13
def olC : ℕ := X0 + 3 * 2 ^ 13
def dstC : ℕ := X0 + 4 * 2 ^ 13
def hdC : ℕ := X0 + 4 * 2 ^ 13 + 2 ^ 11
/-- CC's `posGen` bit cells (`128` per draw, levels 0–4: `128·38` cells), its own committed region. -/
def ccbC : ℕ := X0 + 5 * 2 ^ 13
def nK : ℕ := X0 + 6 * 2 ^ 13

/-! ### The `KS` alias parameters (WP KSA, RV4 B2; `Lvm6KSParams`, guarded by `Lvm6NodeKS.ksAliasB`) -/

/-- **The deployed `C_main` targets** (`place17`, `M = 22`): `Y` at `2^21 + 224·2^12` (`2^12` words a lane), `X` at
`2^21 + 200·2^12` (`2^10` a lane); `ys` from row 3072, `ysl` from row 3584, `md` at row 3020 (`B - 1`). -/
def ksT : Lvm6.KSP.KSTgt :=
  ⟨2 ^ 21 + 224 * 2 ^ 12, 2 ^ 21 + 200 * 2 ^ 12, 2 ^ 12, 2 ^ 10, 3072, 3584, 3020⟩
/-- **The deployed alias cells**: `xs` 17 lanes × 912 rows (`2^10` a lane), `ys` 4 × 449 (`2^10`), `ysl` 4 × 400
(`2^9`, from `ysC + 4·2^10`), `md` 4 single words. -/
def ksCD : Lvm6.KSP.KSCells := ⟨xsC, ysC, ysC + 4 * 2 ^ 10, mdC, 17, 912, 10, 4, 449, 10, 400, 9⟩
def ksXs : Lvm6.KSP.KSFam := ksT.xFam ksCD
def ksYs : Lvm6.KSP.KSFam := ksT.yFam ksCD
def ksYsl : Lvm6.KSP.KSFam := ksT.ylFam ksCD
def ksMd : Lvm6.KSP.KSFam := ksT.mdFam ksCD
/-- **The deployed `KS` alias parameters.** -/
def ksP : Lvm6.KSP.KSParams := ksT.params ksCD

/-- **The instance meets the interface** (lanes, rows, aligned targets, disjoint windows). -/
theorem ksP_ok : ksP.Ok := by decide

/-- **The deployed `KS` word map.** -/
def ksWOf (lay : Lay) : ℕ → ℕ := Lvm6.KSP.ksWOf ksP lay

/-- **A `KS` region's target base** (claim 49's `regTgt`, the blob's `TYPED` offset). -/
def ksTgt (lay : Lay) (r : YReg) : ℕ := Lvm6.KSP.ksTgt ksP lay r

/-- **A region's `C_main`/`C_rec` target base** (the blob's `TYPED` offset; CC's claims 48, 49): `com` words at
`3·2^20 + y` (half-slots 24–31), `σ′` at `QD.sB = 31·2^11`, `KS` per KSA's `ksTgt` (one target base per lane region). -/
def regTgt (lay : Lay) (r : YReg) : ℕ :=
  match r.src with
  | .com => 3 * 2 ^ 20 + r.base
  | .sigma => 31 * 2 ^ 11
  | .ks => ksTgt lay r
  | _ => 0

/-- **The region-affine word map**: a word in a region `r` of source `s` maps to `tgt r + (y - r.base)`. -/
def regW6 (tgt : YReg → ℕ) (lay : Lay) (s : YSrc) (y : ℕ) : ℕ :=
  match lay.yregs.find? fun r ↦ r.src == s && decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log) with
  | some r => tgt r + (y - r.base)
  | none => 0

end Consts

section CC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6 Lvm6.QK Lvm6.QC

/-! ## Stream lanes of `sched6 P18` (NODE's `laneWalk`, recording the lane at every item) -/

/-- The lane `a` at every item (as `Lvm6.Node.laneWalk`: resynchronised after each opening). -/
def walkA (L : List V.Lev) : List V.Item → List ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | it :: its, lens, a, off =>
    a :: (match it with
      | .E _ => walkA L its lens (layEnd [it] a) off
      | .K _ => walkA L its lens (layEnd [it] a) off
      | .cap _ => walkA L its lens (layEnd [it] a) off
      | .open i =>
        let n := V.queriesI L (.open i)
        let off' := off + Lvm.QLink.slenS (lens.take n)
        walkA L its (lens.drop n) (off' / 8 + 5) off'
      | _ =>
        let n := V.queriesI L it
        walkA L its (lens.drop n) (layEnd [it] a) (off + Lvm.QLink.slenS (lens.take n)))

/-- The stream lanes of `sched6 P17` (the node's shape; the name is kept until C1's rename). -/
def lanesD : Array ℕ :=
  (walkA P17.levs (sched6 P17) ((Lvm6.Q.lens6 (Lvm6.Q.planOf P17)).drop 2)
    (Lvm6.Q.bOff6 (Lvm6.Q.planOf P17) 2 / 8 + 5) (Lvm6.Q.bOff6 (Lvm6.Q.planOf P17) 2)).toArray


/-- The schedule's items and their lanes, computed once and passed around. -/
structure Geo where
  ln : Array ℕ
  it : Array V.Item

def laneAt (G : Geo) (i : ℕ) : ℕ := G.ln.getD i 0
def itAt (G : Geo) (i : ℕ) : V.Item := G.it.getD i default

/-- The answer cells of the draws of item `i` (`layItems`' geometry). -/
def drawsAt (G : Geo) (i : ℕ) : List C2 :=
  let a := laneAt G i
  match itAt G i with
  | .G _ => [ld2 (a + 1)]
  | .D k => (List.range k).map fun j ↦ ld2 (a + 9 * j)
  | .B => [ld2 a]
  | .pos l _ => ld2 (a + 1) :: (List.range ((P17.levs.getD l default).draws - 1)).map fun j ↦ ld2 (a + 10 + 9 * j)
  | _ => []

/-- The scalar cells of item `i` (`E n`). -/
def scalarsAt (G : Geo) (i : ℕ) : List C2 :=
  match itAt G i with
  | .E n => (List.range n).map fun j ↦ ld2 (laneAt G i + 2 * j)
  | _ => []

def drawsIn (G : Geo) (lo hi : ℕ) : List C2 := (List.range (hi - lo)).flatMap fun d ↦ drawsAt G (lo + d)
def scalarsIn (G : Geo) (lo hi : ℕ) : List C2 :=
  (List.range (hi - lo)).flatMap fun d ↦ scalarsAt G (lo + d)

/-! ### Item indices of the parts of `sched6 P17` -/

def iT : ℕ := P17.commitPart.length
def iS : ℕ := iT + P17.treePart.length
def iSc : ℕ := iS + P17.subT.spCaller.length
def iSl : ℕ := iSc + P17.spongeCore.length
def iTy : ℕ := iS + P17.spongePart.length
def iBus : ℕ := iTy + P17.subT.typed.length
def iR : ℕ := iBus + P17.subT.bus.length
def iO : ℕ := iR + P17.ringPart.length
def iLev (j : ℕ) : ℕ := iO + ((List.range j).map fun i ↦ (P17.levelPart i).length).sum

/-! ### The level parameters of `P17` (W1's `lad`; P17-freeze §3.3) -/

structure LP where
  ko : ℕ
  ℓ : ℕ
  h : ℕ
  kq : ℕ
  t : ℕ
  c : ℕ

/-- Levels 0–1 (`midE i ko ℓ h … kq t c`), level 2 = the final level (`h = 17, ℓ = 4, kq = 4, t = 29, c = 7`). -/
def lp : ℕ → LP
  | 0 => ⟨16, 5, 20, 12, 74, 6⟩
  | 1 => ⟨12, 4, 18, 6, 45, 7⟩
  | _ => ⟨9, 4, 17, 4, 29, 7⟩

/-- Level `j`'s position-bit region: aligned blocks of `128·(kq + 1)` cells (1664, 896, 512) inside `ccbC`'s `2^13`. -/
def bOf (B j : ℕ) : ℕ := B + [0, 4096, 5120].getD j 0

/-! ### Inputs: derived stream lanes and representative ones (computed once, `Inp`) -/

def sigBg : ℕ := 2 ^ 19 + 2 ^ 11

structure Inp where
  aRing : ℕ
  aLev : List ℕ
  z0 : List C2
  y0 : List C2
  svT : List C2
  svS : List C2
  treeX : List C2
  /-- The tree's `ρ` (claims 2–9's point `ρ ‖ 0 ‖ bits(m, 4)`). -/
  tRho : List C2
  spX : List C2
  rS : List C2
  rhoM : List C2
  rhoP : List C2
  lamL : List C2
  rY : List C2
  vs : List C2
  /-- Claim 46's `S_flat` region base (`sflatBgOf`). -/
  sflatB : ℕ
  /-- Claim 47's `σ` region base (`sigBgOf`). -/
  sigB : ℕ
  /-- Claims 48 and 49's regions `(log, base, target)` (B1: the layout's `com` and `ks` regions, `regsOf`). -/
  comQs : List (ℕ × ℕ × ℕ)
  ksQs : List (ℕ × ℕ × ℕ)

/-- Representative inputs from the stream lanes of `sched6 P17` (`inpD`; `inpReal` overwrites all real cells). -/
def mkInp (G : Geo) : Inp :=
  let tyD := drawsIn G iTy iBus
  let spc := drawsIn G iSc iSl
  let lk := drawsIn G iSl iTy
  let y0 := scalarsAt G 4
  { aRing := laneAt G iR
    aLev := (List.range 3).map fun j ↦ laneAt G (iLev j)
    z0 := drawsIn G 2 4
    y0 := y0
    svT := scalarsAt G (iS - 1)
    svS := scalarsAt G (iSl - 1)
    treeX := (drawsIn G iT iS).reverse.take 22 |>.reverse
    tRho := ((drawsIn G iT iS).reverse.take 22 |>.reverse).take 17
    spX := spc.reverse.take 22 |>.reverse
    rS := drawsIn G iS (iS + 12)
    rhoM := (spc.drop (spc.length - 20)).take 8
    rhoP := lk.take 12
    lamL := (lk.drop 12).take 5
    rY := (tyD.drop 41).take 21
    sflatB := 0
    sigB := sigBg
    comQs := [(19, 0, 3 * 2 ^ 20)]
    ksQs := [(18, 2 ^ 20, 2 ^ 21 + 224 * 2 ^ 12)]
    vs := y0 ++ (scalarsAt G (iT + 5)).take 12 ++ scalarsAt G (iS + 12) ++ scalarsAt G (iTy - 1) ++
      scalarsAt G (iTy + 104) ++ scalarsAt G (iTy + 105) }

def geoD : Geo := ⟨lanesD, (sched6 P17).toArray⟩
def inpD : Inp := mkInp geoD

def Inp.aL (I : Inp) (j : ℕ) : ℕ := I.aLev.getD j 0

/-- `levelGenW` at level `j`, the generator. -/
def levCall (I : Inp) (B j : ℕ) (gate : Cell) : BM (List RndC × TailOutC × List (List C2)) :=
  let q := lp j
  levelGenW q.ℓ q.ko q.t (posGen (bOf B j) q.h q.c q.kq q.t) (valsGenW (j == 0) q.h q.ℓ (q.ko + 1)) (P17.lvl j).gFold q.ℓ
    (P17.lvl j) (wdOf j) (P17.lvl (j + 1)).lv (I.aL j) gate

/-- **Tree claims 2–13** (`K.treeColsS`, zero-midstate `D = 24, S = 1`, slots `0..7`): `ρ ‖ 0 ‖ bits(m, 4)`
for `m < 8` (tail `bits(2 * m, 5)`); `bits(0, 18) ‖ bits(4 + m, 4) = bits((4 + m)·2^18, 22)` for `m < 4`. -/
def treeClaimGs (I : Inp) : List (List C2 → Cell → BM C2) :=
  ((List.range 8).map fun m ↦ eqBitsClaimG I.tRho (2 * m) 5) ++
    (List.range 4).map fun m ↦ eqBitsClaimG [] ((4 + m) * 2 ^ 18) 22

/-- **The level-0 claims' weight gadgets** in ORD's order (`placeRing`): 0, ring 1, 2–13, ring 14, 15–48 (49
gadgets; claim `cM` is CLG's `cMG λ ρ'`; the last four are the four region claims). -/
def claimGs (I : Inp) (rp : RingPhC) : List (List C2 → Cell → BM C2) :=
  [eqClaimG I.z0, ringClaimG 22 I.treeX rp.ft rp.gt] ++
  treeClaimGs I ++
  [ringClaimG 22 I.spX rp.fs rp.gs, eqBitsClaimG (I.rS ++ I.rhoM) 2 2] ++
  (List.range 25).map (fun l ↦ eqBitsClaimG I.rS (736 + l) 10) ++
  [laneSumG I.lamL I.rhoP 25 736 5 10,
   laneSumG I.lamL I.rhoP 25 512 5 10,
   cMG I.lamL I.rhoP,
   laneSumG I.lamL (I.rhoP.take 10) 17 2848 5 12,
   sflatClaimG I.rY I.sflatB,
   sigClaimG I.rY I.sigB,
   regClaimG I.rY I.comQs,
   regClaimG I.rY I.ksQs]


/-- The recursive check runs the ring phase and the three opening levels. -/
def ccGI (I : Inp) (B : ℕ) (gate : Cell) : BM Unit := do
  let rp ← ringPhaseGen P17.gRing I.svT I.svS I.vs I.aRing gate
  let (r0, c0, p0) ← levCall I B 0 gate
  let (r1, c1, p1) ← levCall I B 1 gate
  let s1 ← claimGlueG rp.val r0 c0
  let s2 ← claimGlueG s1 r1 c1
  let w0 := wBatchG (claimGs I rp) rp.lam
  let w1 := glueGW w0 r0 c0 p0
  let w2 := glueGW w1 r1 c1 p1
  let lev := P17.lvl 2
  let _ ← finGen P17.finalLen lev.nOpen (posGen (bOf B 2) lev.ht 7 4 lev.nOpen)
    (fvGen lev.ht lev.fold P17.tail) fpGenHorner10 w2
    lev.gFold 2 P17.tail lev.fold lev 32 (I.aL 2) s2 gate
  pure ()

/-- **`ccG`** at the stream lanes of `P17` (`inpD`: representative claim data; superseded by `ccGo`). -/
def ccG (B : ℕ) (gate : Cell) : BM Unit := ccGI inpD B gate

/-- The child header's lane `l` in the stream (`HDR` from word `hdrW 0` of `S_flat`, at `sbC = 0`). -/
def hdrLaneC (l : ℕ) : Cell := kc (11 + l)

/-- **CC's computed inputs** from the node's outputs: a zero and a one, and tree claims 3–6's values
`D⁰_m + eq(ρ, 0)·δ_m` (`K.treeColsS`). -/
def ccPre (o : Lvm6.Node.NodeOutE) : BM (C2 × C2 × List C2) :=
  g2Zero o.tree.u >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqAtG z one o.tree.ρ 0 >>= fun e ↦
    mapB (fun m ↦ g2Mul e ⟨o.tree.δ.getD m z.re, z.re⟩ (o.tree.dd.getD m z)) (List.range 4) >>= fun tv ↦
      pure (z, one, tv)

/-- **The layout's regions of a source** with their targets (CC's claims 48, 49: `RegAff`'s list). -/
def regsOf (lay : Lvm.Typed.Lay) (s : Lvm.Typed.YSrc) : List (Lvm.Typed.YReg × ℕ) :=
  (lay.yregs.filter fun r ↦ r.src == s).map fun r ↦ (r, regTgt lay r)

/-- **The layout's `S_flat` region base** (CC's claim 46). -/
def sflatBgOf (lay : Lvm.Typed.Lay) : ℕ := (((lay.yregs.filter fun r ↦ r.src == .sflat).head?).map (·.base)).getD 0

/-- **The layout's `σ′` region base** (CC's claim 47). -/
def sigBgOf (lay : Lvm.Typed.Lay) : ℕ := (((lay.yregs.filter fun r ↦ r.src == .sigma).head?).map (·.base)).getD 0

/-- **CC's real inputs** (NODE3 phase 2), in ORD's order, from the cells of `node6E`'s outputs:
* slices: the tree's `en` (`pt`, `s`), the sponge core's (`pt ‖ bits(0, 4)`, `s`) (`K.toS`, `SP.spS`);
* tree claims 2–14 (`treeClaimGs`) with values `c_out`, `D⁰_m + eq(ρ, 0)·δ_m` (`ccPre`), `D¹_m`, and the child
  header's root lanes `h_m` (`HDR` bytes 24–55, lanes 3–6) as `K` cells;
* sponge claims: `r`, `ϱm`, `v` (caller), `ρ'` = the link's `shift`, `λ` = `kchal` past 12, the link's values;
* typed: `r_y` (wiring), the four region values `rv[1]` (`S_flat`), `rv[2]` (`σ`), `rv[0]` (`com`), `rv[3]` (`KS`).
`z₀`, `y₀`, the ring and level lanes are the stream's (`mkInp`, derived). -/
def inpReal (o : Lvm6.Node.NodeOutE) (lay : Lvm.Typed.Lay) (z one : C2) (tv : List C2) : Inp :=
  let kC : Cell → C2 := fun k ↦ ⟨k, z.re⟩
  { inpD with
    sflatB := sflatBgOf lay
    sigB := sigBgOf lay
    comQs := regQs (regsOf lay .com)
    ksQs := regQs (regsOf lay .ks)
    svT := o.tree.s
    svS := o.sp.s
    treeX := o.tree.pt
    tRho := o.tree.ρ
    spX := o.sp.pt ++ bitC z one 2 2
    rS := o.sp.r
    rhoM := o.sp.ϱm
    rhoP := o.link.shift
    lamL := o.link.kchal.drop 12
    rY := o.ty.wire.ry
    vs := inpD.y0 ++ tv ++ ((List.range 4).map fun m ↦ o.tree.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ kC (hdrLaneC (3 + m))) ++ [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
      [o.ty.wire.rv.getD 1 z, o.ty.wire.rv.getD 2 z, o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z] }

/-- **The deployed CC part**: `ccPre`, then `ccGI` on the real inputs. -/
def ccGo (o : Lvm6.Node.NodeOutE) (lay : Lvm.Typed.Lay) (B : ℕ) (gate : Cell) : BM Unit :=
  ccPre o >>= fun pr ↦ ccGI (inpReal o lay pr.1 pr.2.1 pr.2.2) B gate
end CC

section Cells

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (Layout6 qlink6 opensP17 qsig6)

/-- `Q_link`'s layout (`m = 16`: the stream's `2^16` cells at `P17` Strike 2B; CD's `K = 6`, `aQ = 11`; `cp` = the child's statement cells, `Q_sig`'s `I.cL`). -/
def lay6 : Layout6 := ⟨sbC, pbC + 1, qtC, bbC, 16, 6, 11, pbC + 7⟩

/-- `Q_sig`'s walk over `σ'` (season 1's `sigIn` offsets; `KS` rows lane-split). NODE3 F1 (N4-cells): the key
`vk = pbC + 11` and `cL = pbC + 7` are FORMAT6 §2's `PUB` lanes (season 1's order put them at `+2`, `+6`). -/
def sigI : SigIn :=
  ⟨pbC + 1, pbC + 11, pbC + 7, pbC + 18, hdC, sgC, mdC, ysC, ysC + 4 * 430, ysC + 4 * 447, ysC + 4 * 448,
    obC, obC + 18, obC + 274, obC + 284, obC + 3476, obC + 4540, obC + 4820, obC + 4796, obC + 4804, obC + 4812,
    xsC, 18⟩

/-- The leaf walk over `σ_leaf` (variant C's offsets, `sigInLC`; its own `KS` rows and `BITS` region). -/
def sigIl : SigIn :=
  { sigI with
    sg := dstC
    ys := ysC + 4 * 2 ^ 10
    yc := ysC + 4 * 2 ^ 10 + 4 * (nStepRowsC + 31)
    yls := ysC + 4 * 2 ^ 10 + 4 * 447
    yns := ysC + 4 * 2 ^ 10 + 4 * 448
    bi := olC
    bd := olC + 18
    bc := olC + 274
    bx := olC + 18
    be := olC + 18 + gBxC 3
    bp := olC + 18 + gBxC 3 + 1064
    xs := xsC + 17 * 2 ^ 9 }

/-- The PoW answers of a plan, the lanes by lookups (SU2; `powAnsOf_eq`). -/
def powAnsOf (P : List Lvm6.Q.PE6) : List (ℕ × ℕ) :=
  let A := (Lvm6.Q.offsL P 1).toArray
  let PA := P.toArray
  (List.range P.length).filterMap fun i ↦ match (PA.getD i default).k with
    | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLaneF A PA P.length i, g) else none
    | _ => none

theorem powAnsOf_eq (P : List Lvm6.Q.PE6) : powAnsOf P =
    (List.range P.length).filterMap fun i ↦ match (P.getD i default).k with
      | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLane6 P i, g) else none
      | _ => none := by
  simp only [powAnsOf, Lvm6.Q.ansLaneF_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]

/-- The PoW answers `(stream cell of the answer, g)`: every chain entry `fs st g` with `g ≥ 1` (`PowOK6`;
`powAns_eq`). -/
def powAns : List (ℕ × ℕ) := powAnsOf P6

theorem powAns_eq : powAns = (List.range P6.length).filterMap fun i ↦ match (P6.getD i default).k with
    | .fs _ g => if 1 ≤ g then some (sbC + Lvm6.Q.ansLane6 P6 i, g) else none
    | _ => none := powAnsOf_eq P6

def hdrW (k : ℕ) : ℕ := 11 + k

theorem hdrLaneC_eq (l : ℕ) : hdrLaneC l = kc (sbC + hdrW l) := by
  simp [hdrLaneC, sbC, hdrW]
def ainC : List C2 := (List.range 43).map fun i ↦ ld2 (sbC + hdrW (15 + 2 * i))
def yInC : C2 := ld2 (sbC + hdrW (15 + 86))
def ownC : List C2 := (List.range 43).map fun i ↦ ld2 (pbC + 15 + 2 * i)
def ownYC : C2 := ld2 (pbC + 15 + 86)
def gateC : Cell := kc (pbC + 1)

/-- The deployed typed instance (WP KSA: `ksW := ksWOf lay`, the `KS` aliases' targets). -/
def tiOf (lay : Lay) : Lvm6.Ty.TInst6 := ⟨toProgram 0 0 (pure ()), lay, id, ksWOf lay, id, id, fun _ ↦ 0⟩

def pubCOf (lay : Lay) (y : ℕ) : Cell :=
  let l := y - pubBase (tiOf lay)
  if l < 103 then kc (sbC + hdrW l) else kc zC
/-- The child stream groups its Merkle queries by depth. -/
def layerLink : BM Unit :=
  Multiproof.Plan.linkProgram Multiproof.SmallCaps.physicalPlan opensP17 lay6

/-- **`Q_link`, `Q_sig` and the `σ_leaf` copy** (the exporter's `famM lay 3` after `node6E`). -/
def famR : BM Unit :=
  layerLink >>= fun _ ↦ (qsig6 sigI sigIl sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
    sigLeafCopy6 dstC (sgC + 597) (pbC + 1)

/-- **The deployed node circuit**: `node6E` (tree, sponge caller and link, typed), then `famR`, then CC on
`node6E`'s output cells (`ccGo`). -/
def famQ6 (lay : Lay) : BM Unit :=
  node6E (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun o ↦ famR >>= fun _ ↦
    ccGo o lay ccbC gateC

/-- **The deployed program** on the layout `lay`. -/
def progQ6 (lay : Lay) : Program := Lvm.VF.toProgramF nK 0 (famQ6 lay)

/-- **The node's static Booleans over `opensP17` and the plan**: every opening's `0 < per` (`Asm.opens_per`) and
every plan grind `≤ 64` (`Dep.powG64B_P17`). -/
def nodeStaticB : Bool :=
  opensP17.all (fun o ↦ decide (0 < o.per)) &&
    Lvm6.Node.P6.all fun e ↦ match e.k with
      | .fs _ g => decide (g ≤ 64)
      | _ => true

def nodeStaticG (P : List Lvm6.Q.PE6) (O : List Lvm6.Q.Open6Q) : Bool :=
  O.all (fun o ↦ decide (0 < o.per)) &&
    P.all fun e ↦ match e.k with
      | .fs _ g => decide (g ≤ 64)
      | _ => true

theorem nodeStaticG_lit : nodeStaticG Lvm6.planP17 Lvm6.opensTabP17 = true := by decide +kernel

theorem nodeStaticB_true : nodeStaticB = true := by
  have hp : Lvm6.Node.P6 = Lvm6.planP17 := Lvm6.planOf_P17_eq
  have ho : opensP17 = Lvm6.opensTabP17 := Lvm6.Q.opensP17_eq
  have h := nodeStaticG_lit
  unfold nodeStaticG at h
  simpa only [nodeStaticB, hp, ho] using h

end Cells

/-- **LAY5's position-bit blocks** lie in `ccbC`'s `2^13` cells, in order and disjoint: level `j`'s block has
`128·(kq_j + 1)` cells (`kq` = 12, 6, 3 at `P17`). -/
theorem bOf_blocks : ∀ j < 3, bOf 0 j + 128 * ((lp j).kq + 1) ≤ (if j + 1 < 3 then bOf 0 (j + 1) else 2 ^ 13) := by
  decide

theorem bOf_add (B j : ℕ) : bOf B j = B + bOf 0 j := by
  simp [bOf]

end Lvm6.Node.Dep
