-- Milestone B3-1 (part 1): 4-ary `128 B` word-aligned Merkle `Q_link` gadgets (`nodeLoop4`, 4-indicator
-- fused `muladd` 4-to-1 MUX, `21` cells, zero `.readd`, zero `.tag228` projection, full 32 B digests),
-- `4 x 544 B` chunked `lv = 6` `64`-root cap lookup (`capLoop4`, ZERO-`.readd` 16x4 factored 64-way
-- inline MUX, `306` cells, exact 73-word chunk stride `lo + 4*(idx%16) + 73*(idx/16)`),
-- soundness proofs (`nodeLoop4_spec`, `capLoop4_spec`), and `linkProgram4` for `Leaf4_t8` & `Pure4_t7`.
import Lvm6WhirInner4Ary
import MultiproofStrides
import Lvm6QLink
import Lvm6QltF

set_option autoImplicit false

namespace Lvm6.Inner4Ary

open RecursionFast Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm6.Q
open Lvm hiding dot gpow

/-! ## 0. Shared list/algebra helpers for zero-`.readd` 4-ary `Q_link` templates -/

private theorem dot_replicate_zero : ∀ (d : ℕ) (J : List ℕ), dot (List.replicate d 0) J = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | d + 1, _ :: js => by
    simp only [List.replicate_succ, dot, Nat.zero_mul, Nat.zero_add]
    exact dot_replicate_zero d js

private theorem getD_flatMap_const {α β : Type} [Inhabited α] [Inhabited β] (f : α → List β) (k : ℕ)
    (hflen : ∀ a, (f a).length = k) :
    ∀ (xs : List α) (i j : ℕ), i < xs.length → j < k →
      (xs.flatMap f).getD (i * k + j) default = (f (xs.getD i default)).getD j default
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: as, 0, j, _, hj => by
    simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
    rw [List.getD_append _ _ _ _ (by rw [hflen]; exact hj)]
  | a :: as, i + 1, j, hi, hj => by
    simp only [List.flatMap_cons, List.getD_cons_succ]
    have hidx : (i + 1) * k + j = (f a).length + (i * k + j) := by rw [hflen]; ring
    rw [hidx, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact getD_flatMap_const f k hflen as i j (by simp at hi; omega) hj

private theorem getD_flatMap_range {β : Type} [Inhabited β] (f : ℕ → List β) (k : ℕ)
    (hflen : ∀ a, (f a).length = k) (n i j : ℕ) (hi : i < n) (hj : j < k) :
    ((List.range n).flatMap f).getD (i * k + j) default = (f i).getD j default := by
  have h := getD_flatMap_const f k hflen (List.range n) i j (by simpa using hi) hj
  have hr : (List.range n).getD i default = i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range hi]; rfl
  rw [hr] at h
  exact h

private theorem getD_map_range {β : Type} [Inhabited β] (f : ℕ → β) (n i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i default = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private theorem mux4Ind_fk (b0 b1 x0 x1 x2 x3 p : FK) (hb0 : b0 = 0 ∨ b0 = 1) (hb1 : b1 = 0 ∨ b1 = 1) :
    let w1 := b0 * b1 + b0
    let w3 := b0 + 1 * w1 + 0
    let w2 := b1 + 1 * w3 + 0
    let w0 := w1 + 1 * b1 + 1
    w3 * x3 + (w2 * x2 + (w1 * x1 + (w0 * x0 + p))) =
      (if b1 = 1 then (if b0 = 1 then x3 else x2) else (if b0 = 1 then x1 else x0)) + p := by
  have h01 : (0 : FK) ≠ 1 := by decide
  have h11 : (1 : FK) + 1 = 0 := by decide
  rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
    simp [h01, h11]

/-! ## 1. 4-ary `128 B` internal Merkle node loop (`nodeLoop4`, 4-indicator fused `muladd` MUX, `21` cells) -/

/-- One 64-bit word lane (`l < 4`) of a 4-ary `128 B` internal Merkle node check using the shared
4 indicators at rows `5 (w0), 2 (w1), 4 (w2), 3 (w3)` and fusing `+ P_l` into the first `muladd`:
only `4` committed cells + `1` `assert0` per word (`21` cells total per node!). -/
def nodeLane4 (C0 P : ℕ) (s prior : List ℕ) (g : Opd) (l : ℕ) : List LRow :=
  let x0 : Opd := .abs ⟨.K, C0 + l, s⟩
  let x1 : Opd := .abs ⟨.K, C0 + 4 + l, s⟩
  let x2 : Opd := .abs ⟨.K, C0 + 8 + l, s⟩
  let x3 : Opd := .abs ⟨.K, C0 + 12 + l, s⟩
  let k := 6 + 5 * l
  [⟨.muladd, .K, [.cur 5, x0, .abs ⟨.K, P + l, prior⟩]⟩,
   ⟨.muladd, .K, [.cur 2, x1, .cur k]⟩,
   ⟨.muladd, .K, [.cur 4, x2, .cur (k + 1)]⟩,
   ⟨.muladd, .K, [.cur 3, x3, .cur (k + 2)]⟩,
   ⟨.assert0, .K, [.cur (k + 3), g]⟩]

/-- Complete `26`-row (`21`-cell) 4-ary internal node template: asserts query length `len = 128`,
computes the 4 Boolean child indicators `w0..w3` once, and checks all 4 words of `P` via fused `muladd`. -/
def nodeTpl4 (len C0 P : ℕ) (s prior : List ℕ) (bt : ℕ) (sb : List ℕ) (z : ℕ) (sz : List ℕ) : List LRow :=
  let g : Opd := .abs ⟨.K, z, sz⟩
  let b0 : Opd := .abs ⟨.K, bt, sb⟩
  let b1 : Opd := .abs ⟨.K, bt + 1, sb⟩
  [⟨.lin 0 (kOf nodePayloadBytes4W), .K, [.abs ⟨.K, len, s⟩, .abs ⟨.K, len, s⟩]⟩,
   ⟨.assert0, .K, [.cur 0, g]⟩,
   ⟨.muladd, .K, [b0, b1, b0]⟩,
   ⟨.lin 1 0, .K, [b0, .cur 2]⟩,
   ⟨.lin 1 0, .K, [b1, .cur 3]⟩,
   ⟨.lin 1 1, .K, [.cur 2, b1]⟩] ++
    nodeLane4 C0 P s prior g 0 ++ nodeLane4 C0 P s prior g 1 ++
    nodeLane4 C0 P s prior g 2 ++ nodeLane4 C0 P s prior g 3

/-- Loop block checking a batch of 4-ary `128 B` Merkle internal nodes. -/
def nodeLoop4 (dims : List ℕ) (len C0 P : ℕ) (s prior : List ℕ) (bt : ℕ) (sb : List ℕ)
    (z : ℕ) (sz : List ℕ) : BM Unit := do
  let _ ← loop dims (nodeTpl4 len C0 P s prior bt sb z sz)
  pure ()

/-- **Soundness of `nodeLoop4`**: at every iteration `jf` with gate `1` and Boolean selector bits
`b0, b1 ∈ {0, 1}`, the node length word equals `128` and all 4 words of predecessor `P` equal the
4 words of child slot `bitSum 2 = b0 + 2 * b1` at `C0 + 4 * slot`. -/
theorem nodeLoop4_spec {c : Ctx} {M : Mem} {p : Ptr} {dims : List ℕ} {len C0 P bt z : ℕ}
    {s prior sb sz : List ℕ}
    (h : SegsHold c M p (nodeLoop4 dims len C0 P s prior bt sb z sz p).2)
    (hA : SegsAssert M p (nodeLoop4 dims len C0 P s prior bt sb z sz p).2)
    {jf : ℕ} (hjf : jf < 2 ^ dims.sum)
    (hz : M.k (z + dot sz (unflat dims jf)) = 1)
    (hb0 : M.k (bt + dot sb (unflat dims jf)) = 0 ∨ M.k (bt + dot sb (unflat dims jf)) = 1)
    (hb1 : M.k (bt + 1 + dot sb (unflat dims jf)) = 0 ∨ M.k (bt + 1 + dot sb (unflat dims jf)) = 1) :
    M.k (len + dot s (unflat dims jf)) = kOf nodePayloadBytes4W ∧
    ∀ l < 4, M.k (P + l + dot prior (unflat dims jf)) =
      M.k (C0 + 4 * bitSum M bt sb (unflat dims jf) 2 + l + dot s (unflat dims jf)) := by
  simp only [nodeLoop4, hold_bind, assert_bind] at h hA
  have hlen : (nodeTpl4 len C0 P s prior bt sb z sz).length = 26 := rfl
  have hR := fun t (ht : t < 26) => loop_rel h.1 hjf (t := t) (by rw [hlen]; exact ht)
  have hS := fun t (ht : t < 26) => loop_assert hA.1 hjf (t := t) (by rw [hlen]; exact ht)
  generalize hJ : unflat dims jf = J at *
  have vK : ∀ (b : ℕ) (st : List ℕ),
      (Opd.abs ⟨.K, b, st⟩).val M (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1 jf =
        FE.ofK (M.k (b + dot st J)) := fun b st => by
    rw [Opd.val_absK]; show _ = FE.ofK (M.k (b + dot st J)); rw [← hJ]; rfl
  have vc : ∀ t, (Opd.cur t).val M (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1 jf =
      ((loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.cell t jf).val M := fun t =>
    Opd.val_cur _ _ hjf t
  have hzero : ∀ t, t + 1 < 26 →
      (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.tpl.getD (t + 1) default =
        ⟨.assert0, .K, [.cur t, .abs ⟨.K, z, sz⟩]⟩ →
      ∀ X : FK, ((loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.cell t jf).val M = FE.ofK X → X = 0 := by
    intro t ht hr X hX
    have := lassert_of hr (hS (t + 1) ht)
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, hX] at this
    exact gate_one this hz
  have ew1 := lrel_muladd (t := 2) rfl (hR 2 (by decide))
  have ew3 := lrel_lin (t := 3) rfl (hR 3 (by decide))
  have ew2 := lrel_lin (t := 4) rfl (hR 4 (by decide))
  have ew0 := lrel_lin (t := 5) rfl (hR 5 (by decide))
  simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc] at ew1 ew3 ew2 ew0
  rw [ew1] at ew3 ew0; rw [ew3] at ew2
  simp only [← ofK_add, ← ofK_mul] at ew1 ew3 ew2 ew0
  refine ⟨?_, fun l hl => ?_⟩
  · have h0 := lrel_lin (t := 0) rfl (hR 0 (by decide))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, ofK_zero, zero_mul, add_zero] at h0
    rw [← ofK_add] at h0
    exact char2_eq (hzero 0 (by decide) rfl _ h0)
  · have key : ∀ lv, lv < 4 →
        (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.tpl.getD (6 + 5 * lv) default =
          ⟨.muladd, .K, [.cur 5, .abs ⟨.K, C0 + lv, s⟩, .abs ⟨.K, P + lv, prior⟩]⟩ ∧
        (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.tpl.getD (7 + 5 * lv) default =
          ⟨.muladd, .K, [.cur 2, .abs ⟨.K, C0 + 4 + lv, s⟩, .cur (6 + 5 * lv)]⟩ ∧
        (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.tpl.getD (8 + 5 * lv) default =
          ⟨.muladd, .K, [.cur 4, .abs ⟨.K, C0 + 8 + lv, s⟩, .cur (7 + 5 * lv)]⟩ ∧
        (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.tpl.getD (9 + 5 * lv) default =
          ⟨.muladd, .K, [.cur 3, .abs ⟨.K, C0 + 12 + lv, s⟩, .cur (8 + 5 * lv)]⟩ ∧
        (loop dims (nodeTpl4 len C0 P s prior bt sb z sz) p).1.tpl.getD (9 + 5 * lv + 1) default =
          ⟨.assert0, .K, [.cur (9 + 5 * lv), .abs ⟨.K, z, sz⟩]⟩ := by
      intro lv hlv; interval_cases lv <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨k0, k1, k2, k3, k4⟩ := key l hl
    have e0 := lrel_muladd k0 (hR _ (by omega))
    have e1 := lrel_muladd k1 (hR _ (by omega))
    have e2 := lrel_muladd k2 (hR _ (by omega))
    have e3 := lrel_muladd k3 (hR _ (by omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, ew0, ew1, ew2, ew3] at e0 e1 e2 e3
    rw [e0] at e1; rw [e1] at e2; rw [e2] at e3
    simp only [← ofK_add, ← ofK_mul] at e3
    have hmux := mux4Ind_fk _ _ (M.k (C0 + l + dot s J)) (M.k (C0 + 4 + l + dot s J))
      (M.k (C0 + 8 + l + dot s J)) (M.k (C0 + 12 + l + dot s J))
      (M.k (P + l + dot prior J)) hb0 hb1
    dsimp only at hmux
    have hsum0 : (if M.k (bt + 1 + dot sb J) = 1 then
        (if M.k (bt + dot sb J) = 1 then M.k (C0 + 12 + l + dot s J) else M.k (C0 + 8 + l + dot s J))
      else (if M.k (bt + dot sb J) = 1 then M.k (C0 + 4 + l + dot s J) else M.k (C0 + l + dot s J))) +
        M.k (P + l + dot prior J) = 0 := by
      rw [← hmux]
      exact hzero (9 + 5 * l) (by omega) k4 _ e3
    have hpeq := (char2_eq hsum0).symm
    rw [hpeq, bitSum_succ, bitSum_succ, show bitSum M bt sb J 0 = 0 from rfl]
    simp only [Nat.zero_add, Nat.add_zero, pow_zero, pow_one]
    have h01 : (0 : FK) ≠ 1 := by decide
    rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;>
      simp [h0, h1, h01]

/-! ## 2. ZERO-`.readd` `4 x 544 B` chunked `lv = 6` `64`-root cap lookup (`capLoop4`, `16 x 4` factored MUX) -/

/-- Word stride between consecutive `544 B` cap-chunk entries in `STREAM`:
`1` length word (`544`) + `4` prev-state words + `64` cap-root words (`16` roots) + `4` answer words = `73`. -/
def capChunkStride4 : ℕ := 73

/-- Word offset inside the 4-chunk cap table for 6-bit cap index `idx < 64`:
`4 * (idx % 16) + 73 * (idx / 16)`. -/
def capChunkOffset4 (idx : ℕ) : ℕ := 4 * (idx % 16) + capChunkStride4 * (idx / 16)

private def uRow4 (i : ℕ) : ℕ := match i with | 0 => 6 | 1 => 3 | 2 => 5 | _ => 4
private def vRow4 (j : ℕ) : ℕ := 7 + 2 * (j % 4) + j / 4
private def wRow4 (i : ℕ) : ℕ := 15 + 2 * (i % 8) + i / 8
private def cRow4 (k : ℕ) : ℕ := match k with | 0 => 34 | 1 => 31 | 2 => 33 | _ => 32

private def capChunkDot4 (lo : ℕ) (zs : List ℕ) (l c : ℕ) : List LRow :=
  let base := 35 + 69 * l + 16 * c
  (List.range 16).map fun i =>
    let prev : Opd := if i = 0 then .cur 2 else .cur (base + i - 1)
    ⟨.muladd, .K, [.cur (wRow4 i), .abs ⟨.K, lo + capChunkOffset4 (16 * c + i) + l, zs⟩, prev]⟩

private def capWord4 (A lo : ℕ) (answer zs : List ℕ) (g : Opd) (l : ℕ) : List LRow :=
  let base := 35 + 69 * l
  ((List.range 4).flatMap fun c => capChunkDot4 lo zs l c) ++
  [⟨.muladd, .K, [.cur (cRow4 0), .cur (base + 15), .abs ⟨.K, A + l, answer⟩]⟩,
   ⟨.muladd, .K, [.cur (cRow4 1), .cur (base + 31), .cur (base + 64)]⟩,
   ⟨.muladd, .K, [.cur (cRow4 2), .cur (base + 47), .cur (base + 65)]⟩,
   ⟨.muladd, .K, [.cur (cRow4 3), .cur (base + 63), .cur (base + 66)]⟩,
   ⟨.assert0, .K, [.cur (base + 67), g]⟩]

/-- Complete `311`-row (`306`-cell, **ZERO `.readd`**!) `lv = 6` `64`-root chunked cap template:
checks leaf length `row`, builds 16 within-chunk indicators `w0..w15` (`b0..b3`) and 4 chunk
indicators `c0..c3` (`b4..b5`), dots each of the 4 cap chunks (`capChunkOffset4`) for each word `l < 4`,
and checks the 4-way chunk MUX against `A..A+3` under gate `z`. -/
def capTpl4 (lenL row A lo : ℕ) (s answer : List ℕ) (bt : ℕ) (sb : List ℕ)
    (z : ℕ) (sz zs : List ℕ) : List LRow :=
  let g : Opd := .abs ⟨.K, z, sz⟩
  let b (k : ℕ) : Opd := .abs ⟨.K, bt + k, sb⟩
  [⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩,
   ⟨.assert0, .K, [.cur 0, g]⟩,
   ⟨.lin 1 0, .K, [b 0, b 0]⟩,
   ⟨.muladd, .K, [b 0, b 1, b 0]⟩,
   ⟨.lin 1 0, .K, [b 0, .cur 3]⟩,
   ⟨.lin 1 0, .K, [b 1, .cur 4]⟩,
   ⟨.lin 1 1, .K, [.cur 3, b 1]⟩] ++
  ((List.range 4).flatMap fun i =>
    [⟨.muladd, .K, [b 2, .cur (uRow4 i), .cur (uRow4 i)]⟩,
     ⟨.lin 1 0, .K, [.cur (uRow4 i), .cur (7 + 2 * i)]⟩]) ++
  ((List.range 8).flatMap fun j =>
    [⟨.muladd, .K, [b 3, .cur (vRow4 j), .cur (vRow4 j)]⟩,
     ⟨.lin 1 0, .K, [.cur (vRow4 j), .cur (15 + 2 * j)]⟩]) ++
  [⟨.muladd, .K, [b 4, b 5, b 4]⟩,
   ⟨.lin 1 0, .K, [b 4, .cur 31]⟩,
   ⟨.lin 1 0, .K, [b 5, .cur 32]⟩,
   ⟨.lin 1 1, .K, [.cur 31, b 5]⟩] ++
  ((List.range 4).flatMap fun l => capWord4 A lo answer zs g l)

/-- Loop block checking a batch of `lv = 6` (`64`-root, `4 x 544 B` chunked) Merkle caps with ZERO `.readd`s. -/
def capLoop4 (dims : List ℕ) (lenL row A lo : ℕ) (s answer : List ℕ) (bt : ℕ) (sb : List ℕ)
    (z : ℕ) (sz : List ℕ) : BM Unit := do
  let _ ← loop dims (capTpl4 lenL row A lo s answer bt sb z sz (List.replicate dims.length 0))
  pure ()

private theorem capChunkDot4_len (lo : ℕ) (zs : List ℕ) (l c : ℕ) :
    (capChunkDot4 lo zs l c).length = 16 := by
  simp [capChunkDot4]

private theorem capWord4_len (A lo : ℕ) (answer zs : List ℕ) (g : Opd) (l : ℕ) :
    (capWord4 A lo answer zs g l).length = 69 := by
  simp [capWord4, capChunkDot4_len, List.length_flatMap, List.map_const']

private theorem capTpl4_len (lenL row A lo : ℕ) (s answer : List ℕ) (bt : ℕ) (sb : List ℕ)
    (z : ℕ) (sz zs : List ℕ) :
    (capTpl4 lenL row A lo s answer bt sb z sz zs).length = 311 := by
  simp [capTpl4, capWord4_len, List.length_flatMap, List.map_const']

set_option maxHeartbeats 800000 in
/-- **Soundness of ZERO-`.readd` `capLoop4`**: with gate `1` and 6 Boolean cap bits `bt..bt+5`
(ZERO `GInj` needed!), the leaf length word equals `row` and the 4 top-of-climb answer words `A..A+3`
equal the 4 cap-root words at `lo + capChunkOffset4 (bitSum 6) + l` in the 4-chunk `544 B` cap table. -/
theorem capLoop4_spec {cx : Ctx} {M : Mem} {p : Ptr} {dims : List ℕ} {lenL row A lo bt z : ℕ}
    {s answer sb sz : List ℕ}
    (h : SegsHold cx M p (capLoop4 dims lenL row A lo s answer bt sb z sz p).2)
    (hA : SegsAssert M p (capLoop4 dims lenL row A lo s answer bt sb z sz p).2)
    {jf : ℕ} (hjf : jf < 2 ^ dims.sum)
    (hz : M.k (z + dot sz (unflat dims jf)) = 1)
    (hbits : ∀ y < 6, M.k (bt + y + dot sb (unflat dims jf)) = 0 ∨
      M.k (bt + y + dot sb (unflat dims jf)) = 1) :
    M.k (lenL + dot s (unflat dims jf)) = kOf row ∧
    ∀ l < 4, M.k (A + l + dot answer (unflat dims jf)) =
      M.k (lo + capChunkOffset4 (bitSum M bt sb (unflat dims jf) 6) + l) := by
  simp only [capLoop4, hold_bind, assert_bind] at h hA
  set zs := List.replicate dims.length 0
  set tpl := capTpl4 lenL row A lo s answer bt sb z sz zs
  have hlen : tpl.length = 311 := capTpl4_len lenL row A lo s answer bt sb z sz zs
  have hR := fun t (ht : t < 311) => loop_rel h.1 hjf (t := t) (by rw [hlen]; exact ht)
  have hS := fun t (ht : t < 311) => loop_assert hA.1 hjf (t := t) (by rw [hlen]; exact ht)
  set lo0 := (loop dims tpl p).1
  generalize hJ : unflat dims jf = J at *
  have hdotZ : dot zs J = 0 := dot_replicate_zero dims.length J
  have vK : ∀ (b : ℕ) (st : List ℕ),
      (Opd.abs ⟨.K, b, st⟩).val M lo0 jf = FE.ofK (M.k (b + dot st J)) := fun b st => by
    rw [Opd.val_absK]; show _ = FE.ofK (M.k (b + dot st J)); rw [← hJ]; rfl
  have vc : ∀ t, (Opd.cur t).val M lo0 jf = (lo0.cell t jf).val M := fun t => Opd.val_cur _ _ hjf t
  have htpl : lo0.tpl = tpl := rfl
  have hzero : ∀ t, t + 1 < 311 →
      tpl.getD (t + 1) default = ⟨.assert0, .K, [.cur t, .abs ⟨.K, z, sz⟩]⟩ →
      ∀ X : FK, (lo0.cell t jf).val M = FE.ofK X → X = 0 := by
    intro t ht hr X hX
    have := lassert_of (by rw [htpl]; exact hr) (hS (t + 1) ht)
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, hX] at this
    exact gate_one this hz
  have h01 : (0 : FK) ≠ 1 := by decide
  have h10 : (1 : FK) ≠ 0 := by decide
  have h11 : (1 : FK) + 1 = 0 := by decide
  -- Helper: split `tpl` into its 5 fixed-length sections `[0..7) ++ [7..15) ++ [15..31) ++ [31..35) ++ [35..311)`
  let gOp : Opd := .abs ⟨.K, z, sz⟩
  let bOp (k : ℕ) : Opd := .abs ⟨.K, bt + k, sb⟩
  let sec0 : List LRow :=
    [⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩,
     ⟨.assert0, .K, [.cur 0, gOp]⟩,
     ⟨.lin 1 0, .K, [bOp 0, bOp 0]⟩,
     ⟨.muladd, .K, [bOp 0, bOp 1, bOp 0]⟩,
     ⟨.lin 1 0, .K, [bOp 0, .cur 3]⟩,
     ⟨.lin 1 0, .K, [bOp 1, .cur 4]⟩,
     ⟨.lin 1 1, .K, [.cur 3, bOp 1]⟩]
  let f1 : ℕ → List LRow := fun i =>
    [⟨.muladd, .K, [bOp 2, .cur (uRow4 i), .cur (uRow4 i)]⟩,
     ⟨.lin 1 0, .K, [.cur (uRow4 i), .cur (7 + 2 * i)]⟩]
  let f2 : ℕ → List LRow := fun j =>
    [⟨.muladd, .K, [bOp 3, .cur (vRow4 j), .cur (vRow4 j)]⟩,
     ⟨.lin 1 0, .K, [.cur (vRow4 j), .cur (15 + 2 * j)]⟩]
  let sec1 : List LRow := (List.range 4).flatMap f1
  let sec2 : List LRow := (List.range 8).flatMap f2
  let sec3 : List LRow :=
    [⟨.muladd, .K, [bOp 4, bOp 5, bOp 4]⟩,
     ⟨.lin 1 0, .K, [bOp 4, .cur 31]⟩,
     ⟨.lin 1 0, .K, [bOp 5, .cur 32]⟩,
     ⟨.lin 1 1, .K, [.cur 31, bOp 5]⟩]
  let sec4 : List LRow := (List.range 4).flatMap fun l => capWord4 A lo answer zs gOp l
  have htplEq : tpl = sec0 ++ (sec1 ++ (sec2 ++ (sec3 ++ sec4))) := rfl
  have hlen0 : sec0.length = 7 := rfl
  have hlen1 : sec1.length = 8 := by simp [sec1, f1, List.length_flatMap, List.map_const']
  have hlen2 : sec2.length = 16 := by simp [sec2, f2, List.length_flatMap, List.map_const']
  have hlen3 : sec3.length = 4 := rfl
  have hget0 : ∀ t < 7, tpl.getD t default = sec0.getD t default := fun t ht => by
    rw [htplEq, List.getD_append _ _ _ _ (by rw [hlen0]; omega)]
  have hget1 : ∀ t < 8, tpl.getD (7 + t) default = sec1.getD t default := fun t ht => by
    rw [htplEq, List.getD_append_right _ _ _ _ (by rw [hlen0]; omega), hlen0, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [hlen1]; omega)]
  have hget2 : ∀ t < 16, tpl.getD (15 + t) default = sec2.getD t default := fun t ht => by
    rw [htplEq, List.getD_append_right _ _ _ _ (by rw [hlen0]; omega), hlen0,
      show 15 + t - 7 = 8 + t by omega,
      List.getD_append_right _ _ _ _ (by rw [hlen1]; omega), hlen1, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [hlen2]; omega)]
  have hget3 : ∀ t < 4, tpl.getD (31 + t) default = sec3.getD t default := fun t ht => by
    rw [htplEq, List.getD_append_right _ _ _ _ (by rw [hlen0]; omega), hlen0,
      show 31 + t - 7 = 24 + t by omega,
      List.getD_append_right _ _ _ _ (by rw [hlen1]; omega), hlen1,
      show 24 + t - 8 = 16 + t by omega,
      List.getD_append_right _ _ _ _ (by rw [hlen2]; omega), hlen2, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [hlen3]; omega)]
  have hget4 : ∀ t, tpl.getD (35 + t) default = sec4.getD t default := fun t => by
    rw [htplEq, List.getD_append_right _ _ _ _ (by rw [hlen0]; omega), hlen0,
      show 35 + t - 7 = 28 + t by omega,
      List.getD_append_right _ _ _ _ (by rw [hlen1]; omega), hlen1,
      show 28 + t - 8 = 20 + t by omega,
      List.getD_append_right _ _ _ _ (by rw [hlen2]; omega), hlen2,
      show 20 + t - 16 = 4 + t by omega,
      List.getD_append_right _ _ _ _ (by rw [hlen3]; omega), hlen3, Nat.add_sub_cancel_left]
  have vb : ∀ k, (bOp k).val M lo0 jf = FE.ofK (M.k (bt + k + dot sb J)) := fun k => vK (bt + k) sb
  -- Row 2 = zero
  have eZero : (lo0.cell 2 jf).val M = FE.ofK 0 := by
    have h2 := lrel_lin (t := 2) (by rw [htpl, hget0 2 (by decide)]; rfl) (hR 2 (by decide))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vb, ofK_one, one_mul, ofK_zero, add_zero, ← ofK_add,
      FK.add_self] at h2
    exact h2
  -- Bit values `bv k ∈ {0, 1}`
  let bv (k : ℕ) : ℕ := if M.k (bt + k + dot sb J) = 1 then 1 else 0
  have hbv_lt : ∀ k, bv k < 2 := fun k => by dsimp only [bv]; split_ifs <;> decide
  -- Indicators `u_0..u_3` (`bitSum2 = bv 0 + 2 * bv 1`)
  let idx2 := bv 0 + 2 * bv 1
  have hu : ∀ i < 4, (lo0.cell (uRow4 i) jf).val M = FE.ofK (if i = idx2 then 1 else 0) := by
    have e3 := lrel_muladd (t := 3) (by rw [htpl, hget0 3 (by decide)]; rfl) (hR 3 (by decide))
    have e4 := lrel_lin (t := 4) (by rw [htpl, hget0 4 (by decide)]; rfl) (hR 4 (by decide))
    have e5 := lrel_lin (t := 5) (by rw [htpl, hget0 5 (by decide)]; rfl) (hR 5 (by decide))
    have e6 := lrel_lin (t := 6) (by rw [htpl, hget0 6 (by decide)]; rfl) (hR 6 (by decide))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vb, vc] at e3 e4 e5 e6
    rw [e3] at e4 e6; rw [e4] at e5
    simp only [← ofK_add, ← ofK_mul] at e3 e4 e5 e6
    intro i hi
    have hb0 := hbits 0 (by decide); have hb1 := hbits 1 (by decide)
    simp only [Nat.add_zero] at hb0
    interval_cases i <;>
      (simp only [uRow4, e3, e4, e5, e6, idx2, bv, Nat.add_zero]; rcases hb0 with h0' | h0' <;> rcases hb1 with h1' | h1' <;>
        simp [h0', h1', h01, h10, h11])
  -- Indicators `v_0..v_7` (`idx3 = idx2 + 4 * bv 2`)
  let idx3 := idx2 + 4 * bv 2
  have hv : ∀ j < 8, (lo0.cell (vRow4 j) jf).val M = FE.ofK (if j = idx3 then 1 else 0) := by
    intro j hj
    have hq : j % 4 < 4 := Nat.mod_lt j (by decide)
    have hr0 : tpl.getD (7 + 2 * (j % 4)) default =
        ⟨.muladd, .K, [bOp 2, .cur (uRow4 (j % 4)), .cur (uRow4 (j % 4))]⟩ := by
      have hg := hget1 (2 * (j % 4)) (by omega)
      rw [hg]
      have hf := getD_flatMap_range f1 2 (fun _ => rfl) 4 (j % 4) 0 hq (by decide)
      simpa [sec1, f1, Nat.mul_comm] using hf
    have hr1 : tpl.getD (7 + 2 * (j % 4) + 1) default =
        ⟨.lin 1 0, .K, [.cur (uRow4 (j % 4)), .cur (7 + 2 * (j % 4))]⟩ := by
      have hg := hget1 (2 * (j % 4) + 1) (by omega)
      rw [show 7 + 2 * (j % 4) + 1 = 7 + (2 * (j % 4) + 1) by omega, hg]
      have hf := getD_flatMap_range f1 2 (fun _ => rfl) 4 (j % 4) 1 hq (by decide)
      simpa [sec1, f1, Nat.mul_comm] using hf
    have em := lrel_muladd (by rw [htpl]; exact hr0) (hR _ (by omega))
    have el := lrel_lin (by rw [htpl]; exact hr1) (hR _ (by omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vb, vc, hu (j % 4) hq] at em el
    rw [em] at el
    simp only [ofK_one, one_mul, ofK_zero, add_zero, ← ofK_add, ← ofK_mul] at em el
    have hidx2_lt : idx2 < 4 := by have := hbv_lt 0; have := hbv_lt 1; omega
    have hdiv : j / 4 = 0 ∨ j / 4 = 1 := by omega
    rcases hdiv with hd | hd
    · rw [vRow4, hd, Nat.add_zero, em]
      congr 1
      rcases hbits 2 (by decide) with hb2 | hb2
      · have hbv2 : bv 2 = 0 := by simp [bv, hb2, h01]
        have heq : (j % 4 = idx2) ↔ (j = idx3) := by dsimp only [idx3]; omega
        rw [hb2, if_congr heq rfl rfl]; split_ifs <;> simp
      · have hbv2 : bv 2 = 1 := by simp [bv, hb2]
        have hne : j ≠ idx3 := by dsimp only [idx3]; omega
        rw [hb2, if_neg hne]; split_ifs <;> simp [h11]
    · rw [vRow4, hd, el]
      congr 1
      rcases hbits 2 (by decide) with hb2 | hb2
      · have hbv2 : bv 2 = 0 := by simp [bv, hb2, h01]
        have hne : j ≠ idx3 := by dsimp only [idx3]; omega
        rw [hb2, if_neg hne]; split_ifs <;> simp [h11]
      · have hbv2 : bv 2 = 1 := by simp [bv, hb2]
        have heq : (j % 4 = idx2) ↔ (j = idx3) := by dsimp only [idx3]; omega
        rw [hb2, if_congr heq rfl rfl]; split_ifs <;> simp [h11]
  -- Indicators `w_0..w_15` (`idx4 = idx3 + 8 * bv 3`)
  let idx4 := idx3 + 8 * bv 3
  have hidx4_lt : idx4 < 16 := by
    have := hbv_lt 0; have := hbv_lt 1; have := hbv_lt 2; have := hbv_lt 3; omega
  have hw : ∀ i < 16, (lo0.cell (wRow4 i) jf).val M = FE.ofK (if i = idx4 then 1 else 0) := by
    intro i hi
    have hq : i % 8 < 8 := Nat.mod_lt i (by decide)
    have hr0 : tpl.getD (15 + 2 * (i % 8)) default =
        ⟨.muladd, .K, [bOp 3, .cur (vRow4 (i % 8)), .cur (vRow4 (i % 8))]⟩ := by
      have hg := hget2 (2 * (i % 8)) (by omega)
      rw [hg]
      have hf := getD_flatMap_range f2 2 (fun _ => rfl) 8 (i % 8) 0 hq (by decide)
      simpa [sec2, f2, Nat.mul_comm] using hf
    have hr1 : tpl.getD (15 + 2 * (i % 8) + 1) default =
        ⟨.lin 1 0, .K, [.cur (vRow4 (i % 8)), .cur (15 + 2 * (i % 8))]⟩ := by
      have hg := hget2 (2 * (i % 8) + 1) (by omega)
      rw [show 15 + 2 * (i % 8) + 1 = 15 + (2 * (i % 8) + 1) by omega, hg]
      have hf := getD_flatMap_range f2 2 (fun _ => rfl) 8 (i % 8) 1 hq (by decide)
      simpa [sec2, f2, Nat.mul_comm] using hf
    have em := lrel_muladd (by rw [htpl]; exact hr0) (hR _ (by omega))
    have el := lrel_lin (by rw [htpl]; exact hr1) (hR _ (by omega))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vb, vc, hv (i % 8) hq] at em el
    rw [em] at el
    simp only [ofK_one, one_mul, ofK_zero, add_zero, ← ofK_add, ← ofK_mul] at em el
    have hidx3_lt : idx3 < 8 := by
      have := hbv_lt 0; have := hbv_lt 1; have := hbv_lt 2; omega
    have hdiv : i / 8 = 0 ∨ i / 8 = 1 := by omega
    rcases hdiv with hd | hd
    · rw [wRow4, hd, Nat.add_zero, em]
      congr 1
      rcases hbits 3 (by decide) with hb3 | hb3
      · have hbv3 : bv 3 = 0 := by simp [bv, hb3, h01]
        have heq : (i % 8 = idx3) ↔ (i = idx4) := by dsimp only [idx4]; omega
        rw [hb3, if_congr heq rfl rfl]; split_ifs <;> simp
      · have hbv3 : bv 3 = 1 := by simp [bv, hb3]
        have hne : i ≠ idx4 := by dsimp only [idx4]; omega
        rw [hb3, if_neg hne]; split_ifs <;> simp [h11]
    · rw [wRow4, hd, el]
      congr 1
      rcases hbits 3 (by decide) with hb3 | hb3
      · have hbv3 : bv 3 = 0 := by simp [bv, hb3, h01]
        have hne : i ≠ idx4 := by dsimp only [idx4]; omega
        rw [hb3, if_neg hne]; split_ifs <;> simp [h11]
      · have hbv3 : bv 3 = 1 := by simp [bv, hb3]
        have heq : (i % 8 = idx3) ↔ (i = idx4) := by dsimp only [idx4]; omega
        rw [hb3, if_congr heq rfl rfl]; split_ifs <;> simp [h11]
  -- Chunk indicators `c_0..c_3` (`chk = bv 4 + 2 * bv 5`)
  have ec1 := lrel_muladd (t := 31) (by rw [htpl, hget3 0 (by decide)]; rfl) (hR 31 (by decide))
  have ec3 := lrel_lin (t := 32) (by rw [htpl, hget3 1 (by decide)]; rfl) (hR 32 (by decide))
  have ec2 := lrel_lin (t := 33) (by rw [htpl, hget3 2 (by decide)]; rfl) (hR 33 (by decide))
  have ec0 := lrel_lin (t := 34) (by rw [htpl, hget3 3 (by decide)]; rfl) (hR 34 (by decide))
  simp only [List.getD_cons_zero, List.getD_cons_succ, vb, vc] at ec1 ec3 ec2 ec0
  rw [ec1] at ec3 ec0; rw [ec3] at ec2
  simp only [← ofK_add, ← ofK_mul] at ec1 ec3 ec2 ec0
  refine ⟨?_, fun l hl => ?_⟩
  · have h0 := lrel_lin (t := 0) (by rw [htpl, hget0 0 (by decide)]; rfl) (hR 0 (by decide))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, ofK_zero, zero_mul, add_zero, ← ofK_add] at h0
    exact char2_eq (hzero 0 (by decide) (by rw [hget0 1 (by decide)]; rfl) _ h0)
  · -- Per-word lookup inside `sec4`
    have hwordGet : ∀ r < 69, tpl.getD (35 + 69 * l + r) default = (capWord4 A lo answer zs gOp l).getD r default := by
      intro r hr
      rw [show 35 + 69 * l + r = 35 + (l * 69 + r) by ring, hget4]
      exact getD_flatMap_range (fun l' => capWord4 A lo answer zs gOp l') 69
        (capWord4_len A lo answer zs gOp) 4 l r hl hr
    -- Chunk dot product for any `c < 4` yields `M.k (lo + capChunkOffset4 (16 * c + idx4) + l)`
    have hdotChunk : ∀ c < 4,
        (lo0.cell (35 + 69 * l + 16 * c + 15) jf).val M =
          FE.ofK (M.k (lo + capChunkOffset4 (16 * c + idx4) + l)) := by
      intro c hc
      suffices hstep : ∀ n ≤ 16, ∀ (hn : 0 < n),
          (lo0.cell (35 + 69 * l + 16 * c + (n - 1)) jf).val M =
            FE.ofK (if idx4 < n then M.k (lo + capChunkOffset4 (16 * c + idx4) + l) else 0) by
        simpa [hidx4_lt] using hstep 16 le_rfl (by decide)
      intro n hle
      induction n with
      | zero => intro h0; omega
      | succ m ih =>
        intro _
        have hrm : tpl.getD (35 + 69 * l + (16 * c + m)) default =
            ⟨.muladd, .K, [.cur (wRow4 m), .abs ⟨.K, lo + capChunkOffset4 (16 * c + m) + l, zs⟩,
              if m = 0 then .cur 2 else .cur (35 + 69 * l + 16 * c + m - 1)]⟩ := by
          rw [hwordGet (16 * c + m) (by omega)]
          unfold capWord4
          rw [List.getD_append _ _ _ _ (by simp [capChunkDot4_len, List.length_flatMap, List.map_const']; omega)]
          have hf := getD_flatMap_range (fun c' => capChunkDot4 lo zs l c') 16
            (capChunkDot4_len lo zs l) 4 c m hc (by omega)
          conv_lhs => rw [show 16 * c + m = c * 16 + m by ring]; rw [hf]
          unfold capChunkDot4
          rw [getD_map_range _ 16 m (by omega)]
        have em := lrel_muladd (t := 35 + 69 * l + 16 * c + m)
          (by rw [htpl, show 35 + 69 * l + 16 * c + m = 35 + 69 * l + (16 * c + m) by omega]; exact hrm)
          (hR _ (by omega))
        simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, hdotZ, Nat.add_zero, hw m (by omega)] at em
        rw [show m + 1 - 1 = m by omega, em]
        cases m with
        | zero =>
          simp only [↓reduceIte, vc, eZero, ← ofK_mul, ← ofK_add, add_zero]
          congr 1
          by_cases h0 : 0 = idx4
          · rw [← h0]; simp
          · have hlt : ¬ idx4 < 1 := by omega
            simp [h0, hlt]
        | succ k =>
          have hprev := ih (by omega) (by omega)
          simp only [Nat.add_one_ne_zero, ↓reduceIte, vc, show 35 + 69 * l + 16 * c + (k + 1) - 1 =
            35 + 69 * l + 16 * c + (k + 1 - 1) by omega, hprev, ← ofK_mul, ← ofK_add]
          congr 1
          by_cases heq : k + 1 = idx4
          · rw [if_pos heq, if_neg (by omega), if_pos (by omega), heq]; simp
          · rw [if_neg heq, zero_mul, zero_add]
            by_cases hlt : idx4 < k + 1
            · rw [if_pos hlt, if_pos (by omega)]
            · rw [if_neg hlt, if_neg (by omega)]
    -- Final 4-way chunk MUX + `assert0`
    have htail : ∀ k < 5, tpl.getD (35 + 69 * l + (64 + k)) default =
        ([⟨.muladd, .K, [.cur (cRow4 0), .cur (35 + 69 * l + 15), .abs ⟨.K, A + l, answer⟩]⟩,
          ⟨.muladd, .K, [.cur (cRow4 1), .cur (35 + 69 * l + 31), .cur (35 + 69 * l + 64)]⟩,
          ⟨.muladd, .K, [.cur (cRow4 2), .cur (35 + 69 * l + 47), .cur (35 + 69 * l + 65)]⟩,
          ⟨.muladd, .K, [.cur (cRow4 3), .cur (35 + 69 * l + 63), .cur (35 + 69 * l + 66)]⟩,
          ⟨.assert0, .K, [.cur (35 + 69 * l + 67), gOp]⟩] : List LRow).getD k default := by
      intro k hk
      rw [hwordGet (64 + k) (by omega)]
      unfold capWord4
      rw [List.getD_append_right _ _ _ _ (by simp [capChunkDot4_len, List.length_flatMap, List.map_const'])]
      simp [capChunkDot4_len, List.length_flatMap, List.map_const']
    have em0 := lrel_muladd (by rw [htpl]; exact htail 0 (by decide)) (hR _ (by omega))
    have em1 := lrel_muladd (by rw [htpl]; exact htail 1 (by decide)) (hR _ (by omega))
    have em2 := lrel_muladd (by rw [htpl]; exact htail 2 (by decide)) (hR _ (by omega))
    have em3 := lrel_muladd (by rw [htpl]; exact htail 3 (by decide)) (hR _ (by omega))
    have hd0 := hdotChunk 0 (by decide)
    have hd1 := hdotChunk 1 (by decide)
    have hd2 := hdotChunk 2 (by decide)
    have hd3 := hdotChunk 3 (by decide)
    simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero] at hd0 hd1 hd2 hd3
    have hd1' : (lo0.cell (35 + 69 * l + 31) jf).val M = FE.ofK (M.k (lo + capChunkOffset4 (16 + idx4) + l)) := by
      simpa [show 35 + 69 * l + 16 + 15 = 35 + 69 * l + 31 by omega] using hd1
    have hd2' : (lo0.cell (35 + 69 * l + 47) jf).val M = FE.ofK (M.k (lo + capChunkOffset4 (32 + idx4) + l)) := by
      simpa [show 35 + 69 * l + 32 + 15 = 35 + 69 * l + 47 by omega] using hd2
    have hd3' : (lo0.cell (35 + 69 * l + 63) jf).val M = FE.ofK (M.k (lo + capChunkOffset4 (48 + idx4) + l)) := by
      simpa [show 35 + 69 * l + 48 + 15 = 35 + 69 * l + 63 by omega] using hd3
    simp only [List.getD_cons_zero, List.getD_cons_succ, cRow4, vK, vc, ec0, ec1, ec2, ec3, hd0, hd1', hd2', hd3'] at em0 em1 em2 em3
    rw [em0] at em1; rw [em1] at em2; rw [em2] at em3
    simp only [← ofK_add, ← ofK_mul] at em3
    have hsum0 : _ = (0 : FK) := hzero (35 + 69 * l + 67) (by omega)
      (by simpa [show 35 + 69 * l + 67 + 1 = 35 + 69 * l + (64 + 4) by omega] using htail 4 (by decide)) _ em3
    have hmux := mux4Ind_fk _ _ (M.k (lo + capChunkOffset4 idx4 + l))
      (M.k (lo + capChunkOffset4 (16 + idx4) + l))
      (M.k (lo + capChunkOffset4 (32 + idx4) + l))
      (M.k (lo + capChunkOffset4 (48 + idx4) + l))
      (M.k (A + l + dot answer J)) (hbits 4 (by decide)) (hbits 5 (by decide))
    dsimp only at hmux
    rw [hmux] at hsum0
    have hAeq := (char2_eq hsum0).symm
    have hBS6 : bitSum M bt sb J 6 = idx4 + 16 * bv 4 + 32 * bv 5 := by
      simp only [bitSum, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, idx4, idx3, idx2, bv]
      have hite : ∀ (P : Prop) [Decidable P] (a : ℕ), (if P then a else 0) = a * (if P then 1 else 0) := by
        intro P _ a; split_ifs <;> simp
      rw [hite _ (2 ^ 0), hite _ (2 ^ 1), hite _ (2 ^ 2), hite _ (2 ^ 3), hite _ (2 ^ 4), hite _ (2 ^ 5)]
      ring
    rw [hAeq, hBS6]
    rcases hbits 4 (by decide) with h4 | h4 <;> rcases hbits 5 (by decide) with h5 | h5 <;>
      (simp only [bv, h4, h5, h01, ↓reduceIte]; exact congrArg (fun x => M.k (lo + capChunkOffset4 x + l)) (by omega))

/-! ## 3. Word-aligned 4-ary `Open4Q` descriptor & `linkProgram4` -/

/-- Opening descriptor for a 4-ary `lv = 6` (`4 x 544 B` chunked cap, `128 B` internal node) batch. -/
structure Open4Q where
  i0    : ℕ -- first entry index in `PE6` plan
  t     : ℕ -- number of opened positions
  row   : ℕ -- leaf payload bytes (`0 mod 8`)
  path4 : ℕ -- number of 4-ary internal climb steps (`(ht - 6) / 2`)
  h     : ℕ -- tree height (`2 * path4 + 6`)
  pd0   : ℕ -- first position-draw entry index in `PE6` plan
  per   : ℕ -- positions extracted per 128-bit draw (`128 / h`)
  ce    : ℕ -- entry index of cap chunk 0 in `PE6` plan (`ce, ce+1, ce+2, ce+3` are the 4 chunks)
  deriving DecidableEq, Repr, Inhabited

/-- Word stride of one 4-ary `128 B` internal node entry: `1` len + `16` children + `4` answer = `21` words. -/
def nodeStride4 : ℕ := 21

/-- Word stride of one full opened position: `(5 + row / 8)` leaf words + `21 * path4` node words. -/
def posStride4 (o : Open4Q) : ℕ := (5 + o.row / 8) + nodeStride4 * o.path4

/-- Stream word start of `(row, slot)` (`slot = 0` leaf, `1..path4` 4-ary nodes). -/
def entryStart4 (base : ℕ) (o : Open4Q) (row slot : ℕ) : ℕ :=
  let rowBase := base + row * posStride4 o
  if slot = 0 then rowBase else rowBase + (5 + o.row / 8) + nodeStride4 * (slot - 1)

/-- Stream word start of the 4-word answer of `(row, slot)`. -/
def entryAnswer4 (base : ℕ) (o : Open4Q) (row slot : ℕ) : ℕ :=
  entryStart4 base o row slot + if slot = 0 then 1 + o.row / 8 else 17

/-- Canonical 4-ary `lv = 6` opening loops for one batch `o : Open4Q` using exact power-of-2
`Lvm.Loop.Build.chunks o.t` (ZERO wasted padding iterations!), ZERO-`.readd` `capLoop4` (16x4 factored
64-way inline MUX), and 4-indicator fused `muladd` `nodeLoop4` (`21` cells/node, zero `.tag228`!). -/
def openingLoops4 (eLaneOf : ℕ → ℕ) (lay : Layout6) (bits : ℕ) (o : Open4Q) : BM Unit := do
  let base := lay.sb + eLaneOf o.i0
  let pStride := posStride4 o
  let firstNode := base + (5 + o.row / 8)
  -- Cap chunk 0 root 0 starts at `eLaneOf o.ce + 5` (after 1 len word + 4 prev-state words).
  let cap0 := lay.sb + eLaneOf o.ce + 5
  let _ ← seqAll ((Lvm.Loop.Build.chunks o.t).map fun chunk => do
    let b := bits + o.h * chunk.1
    let leaf := base + pStride * chunk.1
    let first := firstNode + pStride * chunk.1
    -- Top-of-climb answer is at `first + 21 * (path4 - 1) + 17`, checked against 6-bit chunked cap at `b + 2 * path4`.
    capLoop4 [chunk.2] leaf o.row
      (first + nodeStride4 * (o.path4 - 1) + 17) cap0 [pStride] [pStride]
      (b + 2 * o.path4) [o.h] lay.fg [0]
    -- First 4-ary internal node (`slot = 1`): children at `first + 1`, prior = leaf answer `leaf + 1 + o.row / 8`, bits `b, b+1`.
    nodeLoop4 [chunk.2] first (first + 1) (leaf + 1 + o.row / 8)
      [pStride] [pStride] b [o.h] lay.fg [0]
    -- Remaining `path4 - 1` 4-ary internal nodes (`slot = 2..path4`): 2 bits per level (`sb = [2, o.h]`).
    let _ ← seqAll ((Lvm.Loop.Build.chunks (o.path4 - 1)).map fun layers => do
      let previous := first + nodeStride4 * layers.1
      let curr := previous + nodeStride4
      nodeLoop4 [layers.2, chunk.2] curr (curr + 1) (previous + 17)
        [nodeStride4, pStride] [nodeStride4, pStride]
        (b + 2 * (layers.1 + 1)) [2, o.h] lay.fg [0, 0])
    pure ())
  pure ()

/-- Bit base for 4-ary opening batch `k` inside `lay.bb`. -/
def bitBase4 (os : List Open4Q) (lay : Layout6) (k : ℕ) : ℕ :=
  lay.bb + ((os.take k).map fun o => o.t * o.h).sum

/-- **Complete ZERO-dynamic-`.readd` 4-ary `lv = 6` `Q_link` circuit (`linkProgram4`)**:
`qltLoop` (chain/length/FS-state binding; its 9 `.readd`s are statically aliased by `qltAliasOf`),
exact-chunk `openingLoops4` for each 4-ary level (ZERO `.readd`s!), and `seedChk`! -/
def linkProgram4 (P : List PE6) (os : List Open4Q) (lay : Layout6) : BM Unit := do
  Lvm.Loop.Build.qltLoop lay.aQ lay.qt lay.sb lay.m (kc lay.fg)
  let _ ← seqAll ((List.range os.length).map fun k =>
    openingLoops4 (eLane6 P) lay (bitBase4 os lay k) (os.getD k default))
  Lvm6.Q.seedChk P lay

/-! ## 4. Exact 4-ary `PE6` Plan & `Open4Q` Builder for `Leaf4_t8` and `Pure4_t7` -/

private structure WS4 where
  i    : ℕ
  st   : ℕ
  buf  : ℕ
  caps : List (ℕ × ℕ) -- (levelIndex, chunk0EntryIdx)
  pd0  : ℕ
  deriving Inhabited

/-- Single-return `K9` (`leanprover/lean4#16973`) plan walker: emits ONLY `List PE6` without building or
projecting a giant `(List PE6 × List Open4Q)` tuple! -/
private def walkPlanOnly4 (L : List Lev4) : WS4 → List Item4 → List PE6
  | _, [] => []
  | w, it :: r =>
    match it with
    | .E k => walkPlanOnly4 L { w with buf := w.buf + 16 * k } r
    | .K k => walkPlanOnly4 L { w with buf := w.buf + 8 * k } r
    | .cap4 idx =>
      let i0 := w.i
      let c0 : PE6 := ⟨.fs w.st 0, 32 + w.buf + 32 * capChunkRoots4⟩
      let c1 : PE6 := ⟨.fs (i0 + 0) 0, capChunkQueryBytes4⟩
      let c2 : PE6 := ⟨.fs (i0 + 1) 0, capChunkQueryBytes4⟩
      let c3 : PE6 := ⟨.fs (i0 + 2) 0, capChunkQueryBytes4⟩
      c0 :: c1 :: c2 :: c3 ::
        walkPlanOnly4 L { w with i := i0 + 4, st := i0 + 3, buf := 0, caps := (idx, i0) :: w.caps } r
    | .G g =>
      let e : PE6 := ⟨.fs w.st g, 32 + w.buf + 8⟩
      e :: walkPlanOnly4 L { w with i := w.i + 1, st := w.i, buf := 0 } r
    | .D 0 => walkPlanOnly4 L w r
    | .D (k + 1) =>
      let i0 := w.i
      let e0 : PE6 := ⟨.fs w.st 0, 32 + w.buf⟩
      let rest : List PE6 := (List.range k).map fun j => ⟨.fs (i0 + j) 0, 32⟩
      e0 :: rest ++ walkPlanOnly4 L { w with i := i0 + k + 1, st := i0 + k, buf := 0 } r
    | .B =>
      let e : PE6 := ⟨.fs w.st 0, 32 + w.buf⟩
      e :: walkPlanOnly4 L { w with i := w.i + 1, st := w.i, buf := 0 } r
    | .pos idx g =>
      let l := L.getD idx default
      let d := l.draws
      let i0 := w.i
      let e0 : PE6 := ⟨.fs w.st g, 32 + w.buf + 8⟩
      let rest : List PE6 := (List.range (d - 1)).map fun j => ⟨.fs (i0 + j) 0, 32⟩
      e0 :: rest ++ walkPlanOnly4 L { w with i := i0 + d, st := i0 + d - 1, buf := 0, pd0 := i0 } r
    | .open4 idx =>
      let l := L.getD idx default
      let p4 := l.path4
      let ce := (w.caps.find? (·.1 == idx)).map Prod.snd |>.getD 0
      let entries : List PE6 := (List.range l.nOpen).flatMap fun j =>
        ⟨.leaf, l.leafB⟩ :: (List.range p4).map fun lvl =>
          ⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
            (if lvl + 1 = p4 then some (ce, 32, 2 * p4) else none), nodePayloadBytes4W⟩
      entries ++ walkPlanOnly4 L { w with i := w.i + l.nOpen * (1 + p4) } r

/-- Single-return `K9` (`leanprover/lean4#16973`) openings walker: emits ONLY `List Open4Q` without building
or projecting `List PE6`! -/
private def walkOpensOnly4 (L : List Lev4) : WS4 → List Item4 → List Open4Q
  | _, [] => []
  | w, it :: r =>
    match it with
    | .E k => walkOpensOnly4 L { w with buf := w.buf + 16 * k } r
    | .K k => walkOpensOnly4 L { w with buf := w.buf + 8 * k } r
    | .cap4 idx =>
      let i0 := w.i
      walkOpensOnly4 L { w with i := i0 + 4, st := i0 + 3, buf := 0, caps := (idx, i0) :: w.caps } r
    | .G _ =>
      walkOpensOnly4 L { w with i := w.i + 1, st := w.i, buf := 0 } r
    | .D 0 => walkOpensOnly4 L w r
    | .D (k + 1) =>
      let i0 := w.i
      walkOpensOnly4 L { w with i := i0 + k + 1, st := i0 + k, buf := 0 } r
    | .B =>
      walkOpensOnly4 L { w with i := w.i + 1, st := w.i, buf := 0 } r
    | .pos idx _ =>
      let l := L.getD idx default
      let d := l.draws
      let i0 := w.i
      walkOpensOnly4 L { w with i := i0 + d, st := i0 + d - 1, buf := 0, pd0 := i0 } r
    | .open4 idx =>
      let l := L.getD idx default
      let p4 := l.path4
      let ce := (w.caps.find? (·.1 == idx)).map Prod.snd |>.getD 0
      let op : Open4Q := ⟨w.i, l.nOpen, l.leafB, p4, l.ht, w.pd0, l.per, ce⟩
      op :: walkOpensOnly4 L { w with i := w.i + l.nOpen * (1 + p4) } r

/-- Word-aligned `PE6` plan of any 4-ary schedule `s` over levels `L` (single-return, zero tuple projection). -/
def planOnly4 (L : List Lev4) (hdrB : ℕ) (s : List Item4) : List PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, 32 + hdrB⟩ :: walkPlanOnly4 L ⟨2, 1, 0, [], 0⟩ s

/-- Word-aligned `Open4Q` descriptors of any 4-ary schedule `s` over levels `L` (single-return, zero tuple projection). -/
def opensOnly4 (L : List Lev4) (s : List Item4) : List Open4Q :=
  walkOpensOnly4 L ⟨2, 1, 0, [], 0⟩ s

/-- Canonical `PE6` plan of sound 2-OOD `Static-449` `Leaf4` (`b = 0`, `1,226` entries, `aQ = 10`). -/
def planLeaf4_t8 : List PE6 := planOnly4 PLeaf4_t8.levels PLeaf4_t8.hdrLen schedLeaf4_t8

/-- Canonical `Open4Q` descriptors of `Static-449` `Leaf4` (`2` levels: `27 x 8` + `20 x 7`). -/
def opensLeaf4_t8 : List Open4Q := opensOnly4 PLeaf4_t8.levels schedLeaf4_t8

/-- Canonical `PE6` plan of honest 2-child `Static-449` `Pure4` (`b ∈ {1, 2}`, `886` entries, `aQ = 9`). -/
def planPure4_t7 : List PE6 := planOnly4 levsPure4_t7 hdrLenPure4 schedPure4_t7

/-- Canonical `Open4Q` descriptors of `Static-449` `Pure4` (`2` levels: `27 x 8` + `20 x 7`). -/
def opensPure4_t7 : List Open4Q := opensOnly4 levsPure4_t7 schedPure4_t7

/-- Static stream well-formedness for 4-ary word-aligned plans (`0 mod 8` lengths after `q0`,
valid `fs` chain indices, valid `Open4Q` ranges, and `STREAM` fits in `2^16` words). -/
def plan4OkB (P : List PE6) (os : List Open4Q) : Bool :=
  decide (2 ≤ P.length) &&
  (P.getD 0 default == ⟨.q0, 7⟩) &&
  (P.tail.all fun e => e.len % 8 == 0 && decide (e.len ≤ RecursionFast.queryCap)) &&
  (P.zipIdx.all fun x => match x.1.k with
    | .fs st _ => decide (1 ≤ x.2 ∧ st < x.2 ∧ 32 ≤ x.1.len)
    | _ => true) &&
  (os.all fun o => decide (2 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ P.length ∧
    0 < o.per ∧ 0 < o.path4 ∧ o.h = 2 * o.path4 + 6 ∧ o.ce + 4 ≤ o.i0)) &&
  decide (hashedLen6 P ≤ 8 * 2 ^ 16)

/-- Kernel-verified static plan & stream geometry for sound 2-OOD + L1-sc9 `Static-449`
(`M = 21, ht = [22, 20], q = [27, 20], gQ = [21, 20]`) `Leaf4` (`b = 0`) and honest 2-child `Pure4`
(`b ∈ {1, 2}`, `κs = 12`, `S = 3, D = 8`, explicit `Y`):
* `planLeaf4_t8`: `1,226` entries, `hashedLen = 216,192 B`, `nBlk = 1,590` (`+449 = 2,039 <= 2,048` rows), `qlt <= 1,024` (`aQ = 10`);
* `planPure4_t7`: `886` entries, `hashedLen = 158,064 B`, `nBlk = 1,163` (`+449 = 1,612 <= 2,048` rows), `qlt <= 512` (`aQ = 9`)! -/
theorem plans4_verified :
    planLeaf4_t8.length = 1226 ∧
    hashedLen6 planLeaf4_t8 = 216192 ∧
    Lvm.KSponge.nBlk (hashedLen6 planLeaf4_t8) = 1590 ∧
    (qltEntries6F planLeaf4_t8 ⟨0, 0, 0, 0, 16, 6, 10, 0⟩).length ≤ 2 ^ 10 ∧
    plan4OkB planLeaf4_t8 opensLeaf4_t8 = true ∧
    planPure4_t7.length = 886 ∧
    hashedLen6 planPure4_t7 = 158064 ∧
    Lvm.KSponge.nBlk (hashedLen6 planPure4_t7) = 1163 ∧
    (qltEntries6F planPure4_t7 ⟨0, 0, 0, 0, 16, 6, 9, 0⟩).length ≤ 2 ^ 9 ∧
    plan4OkB planPure4_t7 opensPure4_t7 = true := by
  decide +kernel

end Lvm6.Inner4Ary
