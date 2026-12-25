import PackedBundle0134
import LvmQSigSound
import LvmTypedAcc
import PackedBundle0124Part1
import PackedBundle0010

section BroadPackedBundle0151Part2
section ScopeLvmSigBits
-- new for lvm (WP-12b): `Q_sig`'s `BITS` rows (WP-12's `SigBits`) as six `BITS` tables of the lvm
-- M3 instance, and `SigBitsOk`: the `SigBits` hypothesis of `qsig_sound` from the bus (WP-9b).
-- Searched for reuse: none of FR/leanerVM/leanVM has a bus-read bit table (see `LvmBitsTab`).



-- (GOLF2: 6 declarations that `certified` does not use moved verbatim to `LvmQAsmHar47Off`, outside its import closure.)

/-!
# `SigBitsOk`: `Q_sig`'s `BITS` outputs from the tables

**The tables** (`sigSpecs I o bpl`, one `BSpec` per output class; `bpl k` places class `k`'s
committed columns):

| k | class | rows (`2^τ`) | word cell of row `x` | outputs, cells |
|---|---|---|---|---|
| 0 | `idx` | 1 (1) | `σ'.idx` = `I.sg` | `shl 8`, `bit 0..15`, `shr 16` at `I.bi + j` |
| 1 | `md` | 4 (4) | `I.md + x` | `bit 0..63` at `I.bd + 64x + j` |
| 2 | `cs` | 1 (1) | none (free word) | `bit 0..9` at `I.bc + j` |
| 3 | step inputs | 1,596 (2^11) | `xin I o i s l`, `x = 4(3i+s)+l` | `shl 24`, `shr 40` at `I.bx + 2x + j` |
| 4 | byte shifts | 672 (2^10) | chain ends 532, path halves 128, `h'`, `c_L'`, `leafStmt` 4 each | `shl 8`, `shr 56` at `I.be`/`I.bp`/`I.bh`/`I.bcl`/`I.bls` `+ 2x' + j` |
| 5 | `n'` | 1 (1) | `I.hd + 13` | `shl 8`, `shr 56`, `bit 0..I.ln`, `shr (I.ln+1)`, `shl (64-I.ln)` at `I.bn + j` |

2,275 real rows, 3,079 table rows; Q_link's position fields (A20, `BOut.fld`) are further `BSpec`s
of QL's.

**`SigBitsOk`** (the hypothesis `NodeSound` hands to `qsig_sound`): `SigBits I o` holds for the
interpreter's `K` memory on the inputs read off the stack. **`sigBitsOk`** proves it from WP-9b's
`AuxHyps` (`loopir_sound`'s hypotheses), the six tables being auxiliary tables of the instance
(`SigTabsIn`), and their cells lying below `Q.cells .K` (`SigCellsLt`).
-/

set_option autoImplicit false

namespace Lvm.SigBits

open LeanVM.Parameters LeanVM.Protocol Lvm Lvm.Bits Lvm.BitsTab Lvm.M3 Lvm.Loop Lvm.QSig

/-! ## The six classes -/

section Specs

variable (I : SigIn) (o : SigOut) (pl : Nat → Bool × Nat)

/-- `σ'.idx`: its low byte shift, its 16 bits, its high part. -/
def sIdx : BSpec :=
  ⟨0, 1, .shl 8 :: ((List.range 16).map .bit ++ [.shr 16]), true, fun _ => I.sg,
    fun j _ => I.bi + j, pl, 18, by intros; omega⟩

/-- The message digest's 256 bits. -/
def sMd : BSpec :=
  ⟨2, 4, (List.range 64).map .bit, true, fun x => I.md + x, fun j x => I.bd + 64 * x + j, pl, 64,
    by intros; omega⟩

/-- The checksum's ten bits, of a free word. -/
def sCs : BSpec :=
  ⟨0, 1, (List.range 10).map .bit, false, fun _ => 0, fun j _ => I.bc + j, pl, 10, by intros; omega⟩

/-- The chain step inputs (11-byte prefix): `shl 24`, `shr 40`. -/
def s24 : BSpec :=
  ⟨11, 1596, [.shl 24, .shr 40], true, fun x => xin I o (x / 12) (x / 4 % 3) (x % 4),
    fun j x => I.bx + 2 * x + j, pl, 2, by intros; omega⟩

/-- The one-byte shifts: chain ends, path halves, `h'`, `c_L'`, `leafStmt` lanes. -/
def s8 : BSpec :=
  ⟨10, 672, [.shl 8, .shr 56], true,
    fun x => if x < 532 then endc o (x / 4) (x % 4)
      else if x < 660 then (o.pa.cell (4 + 4 * ((x - 532) / 4 % 2) + (x - 532) % 4) ((x - 532) / 8)).n
      else if x < 664 then I.hd + 14 + (x - 660)
      else if x < 668 then I.hd + 5 + (x - 664) else I.yls + (x - 668),
    fun j x => if x < 532 then I.be + 2 * x + j
      else if x < 660 then I.bp + 2 * (x - 532) + j
      else if x < 664 then I.bh + 2 * (x - 660) + j
      else if x < 668 then I.bcl + 2 * (x - 664) + j else I.bls + 2 * (x - 668) + j, pl, 2,
    by intros; split_ifs <;> omega⟩

/-- `n'`: its byte shifts, its low `I.ln + 1` bits, its range parts. -/
def sN : BSpec :=
  ⟨0, 1, .shl 8 :: .shr 56 :: ((List.range (I.ln + 1)).map .bit ++ [.shr (I.ln + 1), .shl (64 - I.ln)]),
    true, fun _ => I.hd + 13, fun j _ => I.bn + j, pl, I.ln + 5, by intros; omega⟩

/-- **`Q_sig`'s `BITS` tables**, class `k` placed by `bpl k`. -/
def sigSpecs (bpl : Nat → Nat → Bool × Nat) : List BSpec :=
  [sIdx I (bpl 0), sMd I (bpl 1), sCs I (bpl 2), s24 I o (bpl 3), s8 I o (bpl 4), sN I (bpl 5)]

end Specs

/-! ## `SigBitsOk` -/

section Ok

variable (Q : Program) (pl : ℕ → Var → Bool × ℕ) (groups : List Grp) (arrs : List InArr)
  (aux : List Tab) (L : Lay) (hτ : ∀ t ∈ lvmTabs Q pl groups arrs aux, t.τ ≤ L.μ)

theorem getD_idx {z : Nat} (hz : z < 16) :
    (BOut.shl 8 :: ((List.range 16).map BOut.bit ++ [BOut.shr 16])).getD (1 + z) (.bit 0) = .bit z := by
  rw [show 1 + z = z + 1 by (clear * - z; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; (clear * - hz; omega) : z < ((List.range 16).map BOut.bit).length), hz]

theorem getD_n {ln z : Nat} (hz : z ≤ ln) :
    (BOut.shl 8 :: BOut.shr 56 :: ((List.range (ln + 1)).map BOut.bit ++
      [BOut.shr (ln + 1), BOut.shl (64 - ln)])).getD (2 + z) (.bit 0) = .bit z := by
  rw [show 2 + z = z + 1 + 1 by (clear * - z ln; omega)]
  simp [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; (clear * - hz; omega) : z < ((List.range (ln + 1)).map BOut.bit).length),
    show z < ln + 1 by (clear * - z ln hz; omega)]

theorem getD_n_top {ln : Nat} :
    (BOut.shl 8 :: BOut.shr 56 :: ((List.range (ln + 1)).map BOut.bit ++
      [BOut.shr (ln + 1), BOut.shl (64 - ln)])).getD (ln + 3) (.bit 0) = .shr (ln + 1) := by
  rw [show ln + 3 = (ln + 1) + 1 + 1 by (clear * - ln; omega)]
  simp [List.getD_eq_getElem?_getD]

theorem getD_n_low {ln : Nat} :
    (BOut.shl 8 :: BOut.shr 56 :: ((List.range (ln + 1)).map BOut.bit ++
      [BOut.shr (ln + 1), BOut.shl (64 - ln)])).getD (ln + 4) (.bit 0) = .shl (64 - ln) := by
  rw [show ln + 4 = ((ln + 1) + 1) + 1 + 1 by (clear * - ln; omega)]
  simp [List.getD_eq_getElem?_getD]

theorem getD_bit {n z : Nat} (hz : z < n) : ((List.range n).map BOut.bit).getD z (.bit 0) = .bit z := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz]; rfl

end Ok

-- (lvm2 GOLF: the non-vacuity checks `honest_sig` and `honest_check` moved to `LvmSigBitsH`, outside `Solution`'s
-- import closure: nothing uses them, and `honest_check`'s decision cost ≈ 7 s of the certificate's build.)

end Lvm.SigBits

end ScopeLvmSigBits

section ScopeLvmTypedSpecP
-- New for lvm2 (roll 8 = B1, wave L, L-B): the generic pieces of `typedSpecR` (LvmTypedSpec): equality-mode
-- `sumcheck` rounds over doomed candidates (`eqSumcheckSpec`, after WP-2's `sumcheckSpec`/`packSpec` of
-- `LvmKeccakRounds`), the cube-sum families of the zerocheck, the wiring and the relayout, the quadratic escape of
-- `γ`, and the matrices' sums over their entries.



-- (GOLF2: 9 declarations that `certified` does not use moved verbatim to `LvmMPMidTOff`, outside its import closure.)

/-!
# The typed phases' generic specifications

* `roundError_eq`: `roundError L₀ d = L₀ · errE d` (the two forms of a round's escape).
* **`eqSumcheckSpec`**: `sumcheck claim count (r.map some)` (equality mode, the zerocheck's `gkrStep` form) from
  doom of `claim = F q acc` to doom of `final = F q (acc ++ point)` for an `EqFamily` at `r`; each challenge
  escapes at `L₀ · d/|E|` (WP-2's `sumcheckSpec` for the plain rounds, `packSpec` for the scaled ones).
* `tCubeSum n g acc = Σ_u g (acc ++ bits u)` (a plain family when `g` has degree `d` in each coordinate) and
  `eqCubeSum r n g acc = Σ_u eq(r_{≥|acc|}, u) · g (acc ++ bits u)` (an equality family at `r`).
* `quadT_escape`: `a + γ b + γ² c` against a different triple's agrees at `2/|E|` of the `γ`.
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakGkr
open Polynomial Finset
open scoped ENNReal NNReal

/-! ## Errors -/

/-- **A round's escape in both forms.** -/
theorem roundError_eq (L₀ d : ℕ) : roundError L₀ d = L₀ * errE d := by
  unfold roundError errE
  rw [Nat.card_eq_fintype_card]
  have h0 : (Fintype.card E : ℝ≥0) ≠ 0 := by
    rw [card_E]; positivity
  rw [ENNReal.coe_div h0, ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv]

/-! ## Equality-mode `sumcheck` rounds -/

section Eq

variable {β : Type} {C : List Ev → Set β} {εmax T : ℝ≥0∞}

/-- The escape of an equality-mode `sumcheck` round's challenge: the message against the family's next claim, a
polynomial identity of degree `d`. -/
theorem eqf_escape {F : β → List E → E} {r : List E} {d : ℕ} (hF : EqFamily F r d) (R : β → Prop)
    {acc msg : List E} (hacc : acc.length < r.length) (hd : msg.length - 1 ≤ d) (q : β)
    (hq : ¬ ((∀ x, polyEval msg x = F q (acc ++ [x])) ∧ R q)) :
    avgE (fun c ↦ indE (polyEval msg c = F q (acc ++ [c]) ∧ R q)) ≤ errE d := by
  by_cases hR : R q
  · have hne : ¬ ∀ x, polyEval msg x = F q (acc ++ [x]) := fun h ↦ hq ⟨h, hR⟩
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
      (msg_escape hd (hF q acc hacc).1 hne (fun _ ↦ 1) (PolyLE.const 0 1) ⟨0, one_ne_zero⟩)
    simp only [one_mul]
    exact hc.1
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2).trans ?_
    exact (avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le

variable [Finite β] {L₀ : ℕ}

/-- **Equality-mode `sumcheck` rounds** (`sumcheck claim count (rs.map some)`, the zerocheck's) at the point `r`,
from the challenges `acc` drawn (`rs = r.drop acc.length` left): from doom of `claim = F q acc` to doom of
`final = F q (acc ++ point)`, each challenge escaping at `L₀ · d/|E|`. Lead `T` (`0` when a round is left). -/
noncomputable def eqSumcheckSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (R : β → Prop) {F : β → List E → E} {r : List E} {d : ℕ} (hF : EqFamily F r d) {count : ℕ}
    (hc : 2 ≤ count) (hcd : count - 1 ≤ d) (hT : T ≤ εmax)
    (he : (L₀ : ℝ≥0∞) * errE d + T ≤ εmax) :
    (rs : List E) → (acc : List E) → (claim : E) → rs = r.drop acc.length →
      Spec (sumcheck claim count (rs.map some))
        (Doomed C (fun q ↦ claim = F q acc ∧ R q))
        (fun res h ↦ res.1.length = rs.length ∧ Doomed C (fun q ↦ res.2 = F q (acc ++ res.1) ∧ R q) h)
        εmax T T
  | [], acc, claim, _ =>
    (Spec.ret (Post := fun (res : List E × E) h ↦ res.1.length = 0 ∧
        Doomed C (fun q ↦ res.2 = F q (acc ++ res.1) ∧ R q) h) ([], claim)).mono
      (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | rk :: rs, acc, claim, hrs => by
    have hlt : acc.length < r.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hrs
      exact List.cons_ne_nil _ _ hrs
    have hrk : r[acc.length] = rk := by
      have := congrArg List.head? hrs
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at this
      simpa using this.symm
    refine ((roundSpec (T := (L₀ : ℝ≥0∞) * errE d + T) hst _ he count hc claim (some rk)).mono
      (fun _ h ↦ h) (fun msg h (hm : msg.length = count ∧ _ ∧ _) ↦ hm) le_rfl zero_le
      le_rfl).bind' fun msg ↦ ?_
    by_cases hm : msg.length = count
    · refine ((doomSample (εmax := εmax) (T := T) hst hcard
        (fun q ↦ (∀ x, polyEval msg x = F q (acc ++ [x])) ∧ R q)
        (fun c q ↦ polyEval msg c = F q (acc ++ [c]) ∧ R q) (errE d)
        (fun q hq ↦ eqf_escape hF R hlt (by omega) q hq)).mono
          (fun h (hh : msg.length = count ∧
              RoundSplit (some rk) claim (polyEval msg 0) (polyEval msg 1) ∧
              Doomed C (fun q ↦ claim = F q acc ∧ R q) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall, hR⟩ ↦ ⟨by
              have hs := hh.2.1
              rw [RoundSplit, hall, hall, ← hrk] at hs
              rw [← hs, (hF q acc hlt).2], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      · refine (eqSumcheckSpec hst hcard R hF hc hcd hT he rs (acc ++ [c]) (polyEval msg c)
          ?_).bind' fun res ↦ ?_
        · rw [List.length_append, List.length_singleton, ← List.drop_drop, ← hrs]
          rfl
        · exact (Spec.ret (c :: res.1, res.2)).mono
            (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Eq

/-! ## Cube sums -/

/-- `Σ_u g (acc ++ bits u)` over the cube of the `n − |acc|` coordinates left. -/
noncomputable def tCubeSum (n : ℕ) (g : List E → E) (acc : List E) : E :=
  ∑ u ∈ range (2 ^ (n - acc.length)), g (acc ++ bitsE u (n - acc.length))

/-- `Σ_u eq(r_{≥|acc|}, u) · g (acc ++ bits u)` over the cube of the `n − |acc|` coordinates left. -/
noncomputable def eqCubeSum (r : List E) (n : ℕ) (g : List E → E) (acc : List E) : E :=
  ∑ u ∈ range (2 ^ (n - acc.length)), eqAt (r.drop acc.length) u * g (acc ++ bitsE u (n - acc.length))

theorem tCubeSum_nil (n : ℕ) (g : List E → E) :
    tCubeSum n g [] = ∑ u ∈ range (2 ^ n), g (bitsE u n) := by
  simp [tCubeSum]

theorem tCubeSum_full (n : ℕ) (g : List E → E) {acc : List E} (h : acc.length = n) :
    tCubeSum n g acc = g acc := by
  simp [tCubeSum, h, bitsE]

theorem eqCubeSum_nil (r : List E) (n : ℕ) (g : List E → E) :
    eqCubeSum r n g [] = ∑ u ∈ range (2 ^ n), eqAt r u * g (bitsE u n) := by
  simp [eqCubeSum]

theorem eqCubeSum_full (r : List E) (n : ℕ) (g : List E → E) {acc : List E} (h : acc.length = n)
    (hr : r.length = n) : eqCubeSum r n g acc = g acc := by
  simp only [eqCubeSum, h, Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton, bitsE,
    List.append_nil]
  rw [List.drop_eq_nil_of_le (by (clear * - hr; omega)), eqAt_nil, one_mul]

/-- **A cube sum is a plain family** when its summand has degree `d` in each coordinate. -/
theorem tCubeSum_plainFamily {β : Type} (n d : ℕ) (G : β → List E → E)
    (hG : ∀ q pre post, PolyLE d fun x ↦ G q (pre ++ x :: post)) :
    PlainFamily (fun q acc ↦ tCubeSum n (G q) acc) d n := by
  intro q acc hacc
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by (clear * - hacc; omega)
  refine ⟨?_, ?_⟩
  · refine PolyLE.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (n - (acc.length + 1))),
      G q (acc ++ x :: bitsE u (n - (acc.length + 1)))) ?_ fun x ↦ ?_
    · exact PolyLE.sum _ fun u _ ↦ hG q acc _
    · simp only [tCubeSum, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
  · simp only [tCubeSum, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsE_two_mul, bitsE_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

/-- **An equality cube sum is an equality family** at `r` (`|r| = n`) when its summand has degree `d` in each
coordinate (as `FP_eqFamily`). -/
theorem eqCubeSum_eqFamily {β : Type} (r : List E) (n d : ℕ) (hr : r.length = n) (G : β → List E → E)
    (hG : ∀ q pre post, PolyLE d fun x ↦ G q (pre ++ x :: post)) :
    EqFamily (fun q acc ↦ eqCubeSum r n (G q) acc) r d := by
  intro q acc hacc
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by (clear * - hr hacc; omega)
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · refine PolyLE.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (n - (acc.length + 1))),
      eqAt (r.drop (acc.length + 1)) u * G q (acc ++ x :: bitsE u (n - (acc.length + 1)))) ?_ fun x ↦ ?_
    · exact PolyLE.sum _ fun u _ ↦ PolyLE.const_mul (hG q acc _) _
    · simp only [eqCubeSum, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
  · simp only [eqCubeSum, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succ, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [eqAt_cons, eqAt_cons, bitsE_two_mul, bitsE_two_mul_add_one]
    have h1 : 2 * u % 2 = 0 := by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    have h2 : (2 * u + 1) % 2 = 1 := by (clear * - h1; omega)
    have h3 : 2 * u / 2 = u := by (clear * - h1; omega)
    have h4 : (2 * u + 1) / 2 = u := by (clear * - h1 h2; omega)
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc,
      List.singleton_append]
    ring

/-! ## Degrees -/

/-- A list sum of functions of degree `d`. -/
theorem polyLE_listSum {γ : Type} (d : ℕ) (l : List γ) (F : γ → E → E) (h : ∀ a ∈ l, PolyLE d (F a)) :
    PolyLE d fun x ↦ (l.map fun a ↦ F a x).sum := by
  induction l with
  | nil => exact (PolyLE.const d 0).congr fun x ↦ by simp
  | cons a l ih =>
    refine (PolyLE.add (h a (List.mem_cons_self ..)) (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))).congr
      fun x ↦ ?_
    simp

/-! ## The quadratic escape of `γ` -/

/-! ## The matrices over their entries -/

/-- The multilinear extension of `f` on `n` coordinates at `pt`. -/
noncomputable def mleZ (n : ℕ) (f : ℕ → E) (pt : List E) : E := ∑ x ∈ range (2 ^ n), eqAt pt x * f x

/-- A word of `z` over `E`. -/
noncomputable def zwE (z : ℕ → FK) (y : ℕ) : E := FE.toExt3 (FE.ofK (z y))

/-- `(M_o z)(x)` over `E`. -/
noncomputable def matE (Q : Program) (lay : Lay) (z : ℕ → FK) (o x : ℕ) : E := FE.toExt3 (matZ Q lay o z x)

/-- The slot relation over `E`: `(A z)(B z) + ((D z) + (W z))` at `x`. -/
noncomputable def relE (Q : Program) (lay : Lay) (z : ℕ → FK) (x : ℕ) : E :=
  matE Q lay z 0 x * matE Q lay z 1 x + (matE Q lay z 2 x + matE Q lay z 3 x)

/-- The wiring's batching weights: `1, γ, γ², γ²` on `A, B, D, W`. -/
def wG (γ : E) (o : ℕ) : E := if o = 0 then 1 else if o = 1 then γ else γ * γ

/-- **The zerocheck's summand**: `Ã(pt)·B̃(pt) + C̃(pt)`, the slot extensions of `A z`, `B z`, `(D + W) z`. -/
noncomputable def zeroGT (Q : Program) (lay : Lay) (z : ℕ → FK) (pt : List E) : E :=
  mleZ xVars (matE Q lay z 0) pt * mleZ xVars (matE Q lay z 1) pt +
    mleZ xVars (fun x ↦ matE Q lay z 2 x + matE Q lay z 3 x) pt

/-- **The wiring's matrix weight** at `(r_x, pt)`: `Σ_e w_γ(o)·c·eq(r_x, x)·eq(pt, y)`. -/
noncomputable def wireM (Q : Program) (lay : Lay) (γ : E) (rx pt : List E) : E :=
  ((ents Q lay).map fun e ↦ wG γ e.o * FE.toExt3 e.c * eqAt rx e.x * eqAt pt e.y).sum

/-- **The wiring's summand**: the matrix weight times `z̃(pt)`. -/
noncomputable def wireGT (Q : Program) (lay : Lay) (z : ℕ → FK) (γ : E) (rx pt : List E) : E :=
  wireM Q lay γ rx pt * mleZ yVars (zwE z) pt

/-- The slot extension of a matrix's per-slot sums is the sum over its entries (slots below `2^n`). -/
theorem mle_filter (n o : ℕ) (r : List E) (f : Ent → E) :
    ∀ l : List Ent, (∀ e ∈ l, e.x < 2 ^ n) →
      ∑ x ∈ range (2 ^ n), eqAt r x * ((l.filter fun e ↦ e.o == o && e.x == x).map f).sum =
        ((l.filter fun e ↦ e.o == o).map fun e ↦ eqAt r e.x * f e).sum
  | [], _ => by simp
  | e :: l, hl => by
    have ih := mle_filter n o r f l fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')
    have he : e.x < 2 ^ n := hl e (List.mem_cons_self ..)
    rw [Finset.sum_congr rfl fun x _ ↦ show eqAt r x * (((e :: l).filter fun e ↦ e.o == o && e.x == x).map f).sum =
        (if e.x = x then (if e.o = o then eqAt r e.x * f e else 0) else 0) +
          eqAt r x * ((l.filter fun e ↦ e.o == o && e.x == x).map f).sum by
      by_cases hx : e.x = x
      · subst hx
        by_cases ho : e.o = o
        · simp [ho, mul_add]
        · simp [ho]
      · simp [hx]]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr he), ih]
    by_cases ho : e.o = o
    · simp [ho]
    · simp [ho]

/-- A finite sum of list sums is the list sum of the finite sums. -/
theorem sum_list_swap {α ι : Type} (s : Finset ι) (l : List α) (f : α → ι → E) :
    ∑ u ∈ s, (l.map fun a ↦ f a u).sum = (l.map fun a ↦ ∑ u ∈ s, f a u).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- **The zerocheck's claim**: before any challenge, the family is the `eq(τ, ·)`-weighted slot relation. -/
theorem zero_nil (Q : Program) (lay : Lay) (z : ℕ → FK) (τ : List E) :
    eqCubeSum τ xVars (zeroGT Q lay z) [] = ∑ w ∈ range (2 ^ xVars), eqAt τ w * relE Q lay z w := by
  rw [eqCubeSum_nil]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.mp hu
  unfold zeroGT mleZ relE
  rw [sum_eqAt_bitsE hu', sum_eqAt_bitsE hu', sum_eqAt_bitsE hu']

/-! ## Degrees of the summands -/

theorem polyLE_mleZ (n : ℕ) (f : ℕ → E) (pre post : List E) :
    PolyLE 1 fun x ↦ mleZ n f (pre ++ x :: post) :=
  polyLE_mle pre post _ f

theorem polyLE_zeroG (Q : Program) (lay : Lay) (z : ℕ → FK) (pre post : List E) :
    PolyLE 2 fun x ↦ zeroGT Q lay z (pre ++ x :: post) :=
  PolyLE.add (PolyLE.mul (polyLE_mleZ _ _ pre post) (polyLE_mleZ _ _ pre post))
    ((polyLE_mleZ _ _ pre post).mono (by norm_num))

/-! ## Cube points and fields -/

/-- `boolPoint` is `bitsE`. -/
theorem boolPoint_eq_bitsE : ∀ (m x : ℕ), LeanVM.Protocol.EndToEnd.boolPoint m x = bitsE x m
  | 0, _ => rfl
  | m + 1, x => by
    have h : LeanVM.Protocol.EndToEnd.boolPoint (m + 1) x =
        (if x.testBit 0 then 1 else 0) :: LeanVM.Protocol.EndToEnd.boolPoint m (x / 2) := by
      simp only [LeanVM.Protocol.EndToEnd.boolPoint, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp [Nat.testBit_succ]
    rw [h, boolPoint_eq_bitsE m (x / 2), bitsE, Nat.testBit_zero]
    simp

/-- A cube sum against equality weights picks the index (`n < 2^μ`). -/
theorem sum_fin_eqAt (μ n : ℕ) (hn : n < 2 ^ μ) (g : ℕ → E) :
    ∑ x : Fin (2 ^ μ), eqAt (LeanVM.Protocol.EndToEnd.boolPoint μ x) n * g x = g n := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqAt (LeanVM.Protocol.EndToEnd.boolPoint μ x) n * g x)]
  rw [Finset.sum_congr rfl fun x hx ↦ by
    rw [boolPoint_eq_bitsE, eqAt_bitsE_lt (Finset.mem_range.mp hx) hn]]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq (range (2 ^ μ)) n, ite_eq_left (Finset.mem_range.mpr hn)]

/-- The same over a range. -/
theorem sum_range_eqAt (μ n : ℕ) (hn : n < 2 ^ μ) (g : ℕ → E) :
    ∑ u ∈ range (2 ^ μ), eqAt (bitsE u μ) n * g u = g n := by
  rw [Finset.sum_congr rfl fun u hu ↦ by rw [eqAt_bitsE_lt (Finset.mem_range.mp hu) hn]]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq (range (2 ^ μ)) n, ite_eq_left (Finset.mem_range.mpr hn)]

/-- A list sum over a range is the finite sum. -/
theorem listRange_sum (n : ℕ) (f : ℕ → E) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- A base-field word read over `E`. -/
theorem zE_ofBF64 (k : K) : FE.toExt3 (FE.ofK (Lvm.FK.ofBF64 k)) = ofK k := by
  rw [FE.toExt3_ofK]; rfl

/-! ## Regions of the word space -/

/-- A region holds the word. -/
abbrev YReg.Has (r : YReg) (y : ℕ) : Prop := r.base ≤ y ∧ y < r.base + 2 ^ r.log

/-- `regSum`'s body over a region list. -/
noncomputable def regSumL (L : List YReg) (S : YSrc → Bool) (f : ℕ → E) (r : List E) : E :=
  (L.map fun reg ↦ if S reg.src then
    ((List.range (2 ^ reg.log)).map fun i ↦ eqAt r (reg.base + i) * f (reg.base + i)).sum else 0).sum

/-- `TInst.src?`'s body over a region list. -/
def ysrcL (L : List YReg) (y : ℕ) : Option YSrc :=
  (L.find? fun r ↦ decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)).map (·.src)

/-- Sorted regions are pairwise disjoint and below `2^yVars`. -/
theorem yregsSorted_pairwise : ∀ L : List YReg, yregsSorted L = true →
    L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log ≤ r'.base) ∧ ∀ r ∈ L, r.base + 2 ^ r.log ≤ 2 ^ yVars
  | [], _ => ⟨List.Pairwise.nil, by simp⟩
  | [r], h => by
    simp only [yregsSorted, decide_eq_true_eq] at h
    exact ⟨List.pairwise_singleton _ _, by simpa using h.2⟩
  | r :: r' :: rs, h => by
    simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, hb⟩ := yregsSorted_pairwise (r' :: rs) h.2
    have hr' : ∀ r'' ∈ r' :: rs, r'.base ≤ r''.base := by
      intro r'' hr''
      rcases List.mem_cons.mp hr'' with rfl | hr''
      · exact le_rfl
      · have := List.rel_of_pairwise_cons hp hr''
        have := Nat.two_pow_pos r'.log
        (clear h hb hp hr''; omega)
    refine ⟨List.Pairwise.cons (fun r'' hr'' ↦ (h.1.2.trans (hr' r'' hr''))) hp, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hb r' (List.mem_cons_self ..)
      have := Nat.two_pow_pos r'.log
      (clear hb hp hr' hx; omega)
    · exact hb x hx

/-- **A region's words have its source** (sorted regions). -/
theorem ysrcL_of_mem {L : List YReg} (hP : L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log ≤ r'.base))
    {reg : YReg} (hreg : reg ∈ L) {i : ℕ} (hi : i < 2 ^ reg.log) :
    ysrcL L (reg.base + i) = some reg.src := by
  induction L with
  | nil => simp at hreg
  | cons r rs ih =>
    unfold ysrcL
    by_cases hr : reg = r
    · subst hr
      rw [List.find?_cons_of_pos (by simp; omega)]
      rfl
    · have hreg' : reg ∈ rs := (List.mem_cons.mp hreg).resolve_left hr
      have hle := List.rel_of_pairwise_cons hP hreg'
      rw [List.find?_cons_of_neg (by simp; (clear * - hle; omega))]
      exact ih (List.Pairwise.of_cons hP) hreg'

/-- A word outside every region has no source. -/
theorem ysrcL_none {L : List YReg} {y : ℕ} (h : ∀ reg ∈ L, ¬ reg.Has y) : ysrcL L y = none := by
  unfold ysrcL
  rw [List.find?_eq_none.mpr fun r hr ↦ by simpa [YReg.Has] using h r hr]
  rfl

/-- **The cube sum splits into the regions' sums** (sorted regions inside `[0, N)`, `f` zero off them). -/
theorem sum_regions (N : ℕ) : ∀ (L : List YReg), L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log ≤ r'.base) →
    (∀ r ∈ L, r.base + 2 ^ r.log ≤ N) → ∀ (f : ℕ → E), (∀ y, (∀ reg ∈ L, ¬ reg.Has y) → f y = 0) →
    ∑ y ∈ range N, f y = (L.map fun reg ↦ ∑ i ∈ range (2 ^ reg.log), f (reg.base + i)).sum
  | [], _, _, f, hf => by
    simp only [List.map_nil, List.sum_nil]
    exact Finset.sum_eq_zero fun y _ ↦ hf y (by simp)
  | r :: rs, hP, hN, f, hf => by
    have hrN := hN r (List.mem_cons_self ..)
    have hsplit : ∑ y ∈ range N, f y = ∑ y ∈ range N, (if r.Has y then f y else 0) +
        ∑ y ∈ range N, (if r.Has y then 0 else f y) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    have h1 : ∑ y ∈ range N, (if r.Has y then f y else 0) = ∑ i ∈ range (2 ^ r.log), f (r.base + i) := by
      rw [← Finset.sum_filter]
      have hset : (range N).filter (fun y ↦ r.Has y) = Finset.Ico r.base (r.base + 2 ^ r.log) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, YReg.Has]; (clear * - hrN; omega)
      rw [hset, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h2 := sum_regions N rs (List.Pairwise.of_cons hP) (fun x hx ↦ hN x (List.mem_cons_of_mem _ hx))
      (fun y ↦ if r.Has y then 0 else f y) (fun y hy ↦ by
        split_ifs with hr
        · rfl
        · exact hf y fun reg hreg ↦ by
            rcases List.mem_cons.mp hreg with rfl | hreg
            · exact hr
            · exact hy reg hreg)
    rw [hsplit, h1, h2, List.map_cons, List.sum_cons]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ Finset.sum_congr rfl fun i hi ↦ ?_)
    have hle := List.rel_of_pairwise_cons hP hreg
    rw [ite_eq_right (by simp only [YReg.Has]; (clear * - hle; omega))]

/-- **The seven sources' region sums** add up to the regions' sums. -/
theorem regSumL_sources (L : List YReg) (f : ℕ → E) (r : List E) :
    regSumL L (· == .com) f r + regSumL L (· == .sflat) f r + regSumL L (· == .sigma) f r +
        regSumL L (· == .ks) f r + (regSumL L (· == .pub) f r + regSumL L (· == .qlt) f r +
          regSumL L (· == .one) f r) =
      (L.map fun reg ↦ ∑ i ∈ range (2 ^ reg.log), eqAt r (reg.base + i) * f (reg.base + i)).sum := by
  induction L with
  | nil => simp [regSumL]
  | cons reg L ih =>
    simp only [regSumL, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih, listRange_sum]
    cases reg.src <;> simp <;> ring

/-- Region sums agree when their functions agree on the regions' words. -/
theorem regSumL_congr (L : List YReg) (S : YSrc → Bool) {f g : ℕ → E} (r : List E)
    (h : ∀ reg ∈ L, S reg.src = true → ∀ i < 2 ^ reg.log, f (reg.base + i) = g (reg.base + i)) :
    regSumL L S f r = regSumL L S g r := by
  unfold regSumL
  refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ ?_)
  split_ifs with hS
  · refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [h reg hreg hS i (List.mem_range.mp hi)]
  · rfl

/-- **A region claim holds** iff its value is the region sum of the commitment's words (the maps inside the
commitment). -/
theorem holds_regClaim (μ : ℕ) (L : List YReg) (S : YSrc → Bool) (w : ℕ → ℕ) (r : List E) (v : E) (q : Column μ)
    (hw : ∀ reg ∈ L, S reg.src = true → ∀ i < 2 ^ reg.log, w (reg.base + i) < 2 ^ μ) :
    LeanVM.Protocol.EndToEnd.StackClaim.Holds μ (fun X ↦ regSumL L S (fun y ↦ eqAt X (w y)) r, v) q ↔
      regSumL L S (fun y ↦ ofK (q.values.getD (w y) 0)) r = v := by
  unfold LeanVM.Protocol.EndToEnd.StackClaim.Holds
  refine Eq.congr_left ?_
  simp only [regSumL]
  simp only [← List.sum_map_mul_right]
  rw [sum_list_swap]
  refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ ?_)
  split_ifs with hS
  · simp only [← List.sum_map_mul_right]
    rw [sum_list_swap]
    refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [← sum_fin_eqAt μ (w (reg.base + i)) (hw reg hreg hS i (List.mem_range.mp hi))
      (fun x ↦ ofK (q.values.getD x 0)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  · simp

/-! ## The relayout's family -/

/-- The relayout's kernel over a region list (`relayKern`'s body). -/
noncomputable def relayKernL (L : List YReg) (sw : ℕ → ℕ) (ry pt : List E) : E :=
  regSumL L (· == .sflat) (fun y ↦ eqAt pt (sw y)) ry

/-- **The relayout's summand**: the kernel times `C_rec`'s extension. -/
noncomputable def relayGT (L : List YReg) (sw : ℕ → ℕ) (ry : List E) (μ : ℕ) (f : ℕ → E) (pt : List E) : E :=
  relayKernL L sw ry pt * mleZ μ f pt

theorem polyLE_regSumL (L : List YReg) (S : YSrc → Bool) (ry : List E) (g : ℕ → ℕ) (pre post : List E) :
    PolyLE 1 fun x ↦ regSumL L S (fun y ↦ eqAt (pre ++ x :: post) (g y)) ry := by
  unfold regSumL
  refine polyLE_listSum 1 _ _ fun reg _ ↦ ?_
  by_cases hS : S reg.src = true
  · simp only [hS, ite_true]
    exact polyLE_listSum 1 _ _ fun i _ ↦ PolyLE.const_mul (polyLE_eqAt pre post _) _
  · simp only [hS, Bool.false_eq_true, ite_false]
    exact PolyLE.const 1 0

theorem polyLE_relayG (L : List YReg) (sw : ℕ → ℕ) (ry : List E) (μ : ℕ) (f : ℕ → E) (pre post : List E) :
    PolyLE 2 fun x ↦ relayGT L sw ry μ f (pre ++ x :: post) :=
  PolyLE.mul (polyLE_regSumL L _ ry sw pre post) (polyLE_mleZ μ f pre post)

/-- **The relayout's claim**: before any challenge, the family is the region sum of `C_rec`'s words through the
map (the map inside `C_rec`). -/
theorem relay_nil (L : List YReg) (sw : ℕ → ℕ) (ry : List E) (μ : ℕ) (f : ℕ → E)
    (hw : ∀ reg ∈ L, reg.src = .sflat → ∀ i < 2 ^ reg.log, sw (reg.base + i) < 2 ^ μ) :
    tCubeSum μ (relayGT L sw ry μ f) [] = regSumL L (· == .sflat) (fun y ↦ f (sw y)) ry := by
  rw [tCubeSum_nil]
  have hz : ∀ u < 2 ^ μ, mleZ μ f (bitsE u μ) = f u := fun u hu ↦ by
    unfold mleZ; exact sum_eqAt_bitsE hu _
  unfold relayGT relayKernL regSumL
  rw [Finset.sum_congr rfl fun u hu ↦ by rw [hz u (Finset.mem_range.mp hu), ← List.sum_map_mul_right],
    sum_list_swap]
  refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ ?_)
  split_ifs with hS
  · simp only [← List.sum_map_mul_right]
    rw [sum_list_swap]
    refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [← sum_range_eqAt μ _ (hw reg hreg (by simpa using hS) i (List.mem_range.mp hi)) f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  · simp

end Lvm.Typed

end ScopeLvmTypedSpecP
end BroadPackedBundle0151Part2

section BroadLvmQSigLeaf
-- New for lvm2 σ_LEAF (SLF-C, stage S2GS, lead decision D2 variant A): the node's own leaf signature walk. DEV (G0):
-- the gadget and its `BITS` classes; the soundness lemma comes after G0.



/-!
# `Q_sig` at S2GS: no `σ_leaf'` check, and a second WOTS walk (the node's own `σ_leaf`)

* **`qsigNoSl`**: `qsig` without `gSl` (the child's header no longer carries `σ_leaf'`).
* **`qsigW I pre`**: the WOTS walk of `qsig` alone (chains, checksum, path, the root `= vk`, `idx < 2^16`, the key
  leaf's and the path's messages and their equality with the `KS` input lanes `I.xs`), on `qsig`'s constants and table
  `pre`: no header, no statement hashes. Its `KS` rows: 399 chain steps, 32 key-leaf blocks, 16 path nodes (447).
* **`qsigS I I2 md`**: `qsigNoSl I`, then four constant cells holding the message `md` (the lanes of
  `traceDigest []`), then `qsigW` on `I2` with `I2.md` those cells.
* **`sigSpecsW`**: the walk's `BITS` classes (`idx`, `md`, `cs`, step inputs, chain ends and path halves).
-/

set_option autoImplicit false

namespace Lvm.QSig

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Bits Lvm.BitsTab

/-- **`Q_sig` without `σ_leaf'`'s check** (S2GS). -/
def qsigNoSl (I : SigIn) : BM SigOut := do
  let pre ← gPre I
  let cm ← loop [7] (chainM I pre.1.n pre.2.1.n)
  let cc ← forN 5 fun u => loop [] (chainC I pre.1.n pre.2.1.n u)
  let ck ← gCheck I pre.1 pre.2.1
  let pa ← loop [4] (pathTpl I)
  header I pre.1 pre.2.1
  assert0 (kc (I.bi + 17)) (kc I.flag)
  let px ← getPtr
  let msg ← gMsg I pre.1.n (Tbase pre)
  gXeq I px.k
  pure ⟨pre, cm, cc, ck, pa, msg, px.k⟩

/-- The walk's messages, in `KS` row order: 399 chain steps, the key leaf (544 lanes), 16 path nodes. -/
def gMsgW (I : SigIn) (Zn Tb : Nat) : BM MsgOut := do
  let xm ← loop [7] (stepsTpl I Zn (oS Tb 1) (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24)
  let xc ← forN 5 fun u => loop [] (stepsTpl I Zn (oA Zn)
    (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
    (I.bx + 24 * (128 + u)) 0)
  let la ← loop [] (leafA I)
  let lb ← loop [9] (leafB I)
  let lc ← loop [] (leafC I Zn)
  let xp ← loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16)
  pure ⟨xm, xc, la, lb, lc, xp, dLoop, dLoop⟩

/-- **The walk's message lanes are the `KS` inputs**: `x[x0 + j] = xs[j]`, gated, for `j < 7599 = 447·17`
(`4096 + 2048 + 1024 + 256 + 128 + 32 + 8 + 4 + 2 + 1`). -/
def gXeqW (I : SigIn) (x0 : Nat) : BM Unit := do
  let _ ← loop [12] (xeqTpl I x0 0)
  let _ ← loop [11] (xeqTpl I x0 4096)
  let _ ← loop [10] (xeqTpl I x0 6144)
  let _ ← loop [8] (xeqTpl I x0 7168)
  let _ ← loop [7] (xeqTpl I x0 7424)
  let _ ← loop [5] (xeqTpl I x0 7552)
  let _ ← loop [3] (xeqTpl I x0 7584)
  let _ ← loop [2] (xeqTpl I x0 7592)
  let _ ← loop [1] (xeqTpl I x0 7596)
  let _ ← loop [0] (xeqTpl I x0 7598)
  pure ()

/-- **The WOTS walk alone** on `qsig`'s constants and table `pre`: the chains, the checksum, the path, the root is
`vk`, `idx < 2^16`, the messages and their equality with `I.xs`. -/
def qsigW (I : SigIn) (pre : Cell × Cell × List LoopOut) : BM SigOut := do
  let cm ← loop [7] (chainM I pre.1.n pre.2.1.n)
  let cc ← forN 5 fun u => loop [] (chainC I pre.1.n pre.2.1.n u)
  let ck ← gCheck I pre.1 pre.2.1
  let pa ← loop [4] (pathTpl I)
  let g := kc I.flag
  let _ ← forN 4 fun l => assertEq (kc (I.yc + 64 + l)) (kc (I.vk + l)) g
  assert0 (kc (I.bi + 17)) g
  let px ← getPtr
  let msg ← gMsgW I pre.1.n (Tbase pre)
  gXeqW I px.k
  pure ⟨pre, cm, cc, ck, pa, msg, px.k⟩

/-- The four lanes of a digest (lane `l`: bytes `8l … 8l + 7`, little-endian). -/
def digLanes (d : RecursionFast.Digest) : List UInt64 :=
  (List.range 4).map fun l => (List.range 8).foldl (fun a t => a ||| ((d.toList.getD (8 * l + t) 0).toUInt64 <<< (8 * t).toUInt64)) 0

/-- The lanes of `traceDigest []`: the message of every right leaf's signature. -/
def mdLeaf : List UInt64 := digLanes (RecursionFast.traceDigest [])

/-- **`Q_sig` at S2GS**: `qsigNoSl I`; four constant cells `md`; the walk on `I2` (its `md` those cells). -/
def qsigS (I I2 : SigIn) (md : List UInt64) : BM (SigOut × SigOut) := do
  let o1 ← qsigNoSl I
  let ms ← forN 4 fun l => const .K (w64 (md.getD l 0)) (kc I.flag)
  let o2 ← qsigW { I2 with md := (ms.headD (kc 0)).n } o1.pre
  pure (o1, o2)

/-! ## The walk's `BITS` classes -/

section Specs

variable (I : SigIn) (o : SigOut) (pl : Nat → Bool × Nat)

/-- The one-byte shifts of the walk: the chain ends (532), the path halves (128). -/
def s8W : BSpec :=
  ⟨10, 660, [.shl 8, .shr 56], true,
    fun x => if x < 532 then endc o (x / 4) (x % 4)
      else (o.pa.cell (4 + 4 * ((x - 532) / 4 % 2) + (x - 532) % 4) ((x - 532) / 8)).n,
    fun j x => if x < 532 then I.be + 2 * x + j else I.bp + 2 * (x - 532) + j, pl, 2,
    by intros; split_ifs <;> omega⟩

/-- **The walk's `BITS` tables**, class `k` placed by `bpl k`: `idx`, `md`, `cs`, step inputs, `s8W`. -/
def sigSpecsW (bpl : Nat → Nat → Bool × Nat) : List BSpec :=
  [SigBits.sIdx I (bpl 0), SigBits.sMd I (bpl 1), SigBits.sCs I (bpl 2), SigBits.s24 I o (bpl 3), s8W I o (bpl 4)]

end Specs

/-! ## Variant C (DEV, G0 s-dev2): the walk specialised to the constant digits of `traceDigest []`

The 133 chains are taken in the order `permC` (digit `0` first, then `1`, `2`, `3`; `σ_leaf`'s chain values are
stored in that order). Group `d < 3` (`n_d` chains, padded to `2^gLogC d` iterations) hashes steps `d … 2` of each of
its chains: one loop whose template is `3 − d` step messages; step `t`'s input is the signed value (`t = 0`) or the
previous `KS` row's digest. No checksum, no digit bits, no muxes. `KS` rows: the groups' padded steps, the key
leaf (32), the path (16). -/

/-- `⌈log₂ n⌉`. -/
def clogC (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

/-- Group `d`'s iterations (log). -/
def gLogC (d : Nat) : Nat := clogC (grpC d).length

/-- Group `d`'s first `KS` row (from the walk's first row): `Σ_{e<d} 2^gLog e·(3 − e)`. -/
def gRowC (d : Nat) : Nat := ((List.range d).map fun e => 2 ^ gLogC e * (3 - e)).sum

/-- The steps' `KS` rows, padded (the key leaf's first row). -/
def nStepRowsC : Nat := gRowC 3

/-- Group `d`'s first step-input `BITS` output (from `I.bx`): `8·(3 − e)` per padded iteration of the groups before. -/
def gBxC (d : Nat) : Nat := ((List.range d).map fun e => 2 ^ gLogC e * 8 * (3 - e)).sum

/-- **The step messages of group `d`** (`3 − d` steps per iteration; chain index from the constants `cT`). -/
def gStepsTplC (I : SigIn) (Zn cT d : Nat) : List LRow :=
  (List.range (3 - d)).flatMap fun t =>
    stepLanes I Zn (oS (cT + gOffC d) 1) ((d + t).toUInt64 <<< (16 : Nat).toUInt64) (I.bx + gBxC d + 8 * t) (8 * (3 - d))

/-- The walk's message lanes are the `KS` inputs: `x[x0 + j] = xs[j]` for `j < n` (`n`'s binary digits, high first). -/
def gXeqN (I : SigIn) (x0 n : Nat) : BM Unit := do
  let bs := ((List.range 14).reverse).filter fun b => n / 2 ^ b % 2 == 1
  let _ ← forN bs.length fun q =>
    let b := bs.getD q 0
    let off := ((bs.take q).map fun c => 2 ^ c).sum
    loop [b] (xeqTpl I x0 off)
  pure ()

/-- What the specialised walk returns. -/
structure WalkC where
  cT : Nat
  pa : LoopOut
  gs : List LoopOut
  la : LoopOut
  lb : LoopOut
  lc : LoopOut
  xp : LoopOut
  x0 : Nat

/-- **The specialised walk**: the chain-index constants, the path, the root is `vk`, `idx < 2^16`, the messages
(groups' steps, key leaf, path), their equality with `I.xs`. -/
def qsigC (I : SigIn) (Zn : Nat) : BM WalkC := do
  let tc ← forN 133 fun k => const .K (w64 ((permC.getD k 0).toUInt64 <<< (8 : Nat).toUInt64)) (kc I.flag)
  let cT := (tc.headD (kc 0)).n
  let pa ← loop [4] (pathTpl I)
  let g := kc I.flag
  let _ ← forN 4 fun l => assertEq (kc (I.yc + 64 + l)) (kc (I.vk + l)) g
  assert0 (kc (I.bi + 17)) g
  let px ← getPtr
  let gs ← forN 3 fun d => loop [gLogC d] (gStepsTplC I Zn cT d)
  let la ← loop [] (leafA I)
  let lb ← loop [9] (leafB I)
  let lc ← loop [] (leafC I Zn)
  let xp ← loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16)
  gXeqN I px.k (17 * (nStepRowsC + 48))
  pure ⟨cT, pa, gs, la, lb, lc, xp, px.k⟩

/-- **`Q_sig` at S2GS, variant C**: `qsigNoSl I`, then the specialised walk on `I2`. -/
def qsigSC (I I2 : SigIn) : BM (SigOut × WalkC) := do
  let o1 ← qsigNoSl I
  let o2 ← qsigC I2 o1.pre.1.n
  pure (o1, o2)

/-- The cell of chain `i`'s end, lane `l` (`ys` the walk's digests from its first row): the last step's digest, or
the signed value (digit `3`). -/
def endC (I : SigIn) (ys i l : Nat) : Nat :=
  let d := dLeaf.getD i 0
  let k := posC i - gOffC d
  if d = 3 then I.sg + 1 + 4 * posC i + l else ys + 4 * (gRowC d + (3 - d) * k + (2 - d)) + l

/-- The real step inputs `(d, k, t)` in order. -/
def stepsC : List (Nat × Nat × Nat) :=
  (List.range 3).flatMap fun d => (List.range (grpC d).length).flatMap fun k =>
    (List.range (3 - d)).map fun t => (d, k, t)

/-- The real step input `x / 4` (`stepsC` order), lane `x % 4`: its word cell. -/
def s24wcC (I : SigIn) (ys : Nat) (S : Array (Nat × Nat × Nat)) (x : Nat) : Nat :=
  match S.getD (x / 4) (0, 0, 0) with
  | (d, k, t) => if t = 0 then I.sg + 1 + 4 * (gOffC d + k) + x % 4 else ys + 4 * (gRowC d + (3 - d) * k + t - 1) + x % 4

/-- Its first output cell. -/
def s24ocC (I : SigIn) (S : Array (Nat × Nat × Nat)) (x : Nat) : Nat :=
  match S.getD (x / 4) (0, 0, 0) with
  | (d, k, t) => I.bx + gBxC d + 8 * (3 - d) * k + 8 * t + 2 * (x % 4)

/-- **The specialised walk's `BITS` tables**: `idx`, the real steps' inputs (`shl 24`, `shr 40`), the chain ends and
path halves (`shl 8`, `shr 56`). -/
def sigSpecsC (I : SigIn) (ys : Nat) (pa : LoopOut) (bpl : Nat → Nat → Bool × Nat) : List BSpec :=
  let S := stepsC.toArray
  [SigBits.sIdx I (bpl 0),
   ⟨clogC (4 * S.size), 4 * S.size, [.shl 24, .shr 40], true, s24wcC I ys S, fun j x => s24ocC I S x + j, bpl 1, 2,
    by intros; omega⟩,
   ⟨10, 660, [.shl 8, .shr 56], true,
    fun x => if x < 532 then endC I ys (x / 4) (x % 4)
      else (pa.cell (4 + 4 * ((x - 532) / 4 % 2) + (x - 532) % 4) ((x - 532) / 8)).n,
    fun j x => if x < 532 then I.be + 2 * x + j else I.bp + 2 * (x - 532) + j, bpl 2, 2,
    by intros; split_ifs <;> omega⟩]

end Lvm.QSig
end BroadLvmQSigLeaf
