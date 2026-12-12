-- New for H6 (shape B): the sponge link at κ_s = hh + 1 over two halves of `2^hh` rows (H6-LOG G2; SPEC-B §3.2).
-- Half `t` (row bit `hh`) carries child `t`: its rows below the split `2^hh − 2^xl` take their message lanes from
-- child `t`'s stream `M t`, the rows from the split from `X` at `j' + 2^xl·t`. V's selector of the rows from the
-- split is `Π_{xl ≤ j < hh} ρ'_j` (bit `hh` free): `ksLinkProgE2H`. At shape B, `hh = 13`, `xl = 10`.
import LvmE2VKS

/-!
# The two-half `KS` link (`ksLinkProgE2H`, `ksLinkSpecE2H`)

* `msgH hh xl M X`: the message table of the two halves (`M t x l`: child `t`'s stream, row `x < split`;
  `X j l`: `X`'s row `j = j' + 2^xl·t`, `2^(xl+1)` rows).
* `selXHF hh xl pt = Π_{xl ≤ j < hh} pt_j`.
* `ksLinkProgE2H hh xl rows`: `ksLinkProgE2 (hh + 1) _ rows` with the selector `selXHF`.
* `KsClaimsE2H`: the four claims at `ρ'` (claims 42–45 of SPEC-B §4): `Y`, `in` as P17 at 14 variables; `M` as
  `Σ_t eq(ρ'_hh, t)·(P17's closed form on stream t)`; `X` at `ρ'_{<xl} ‖ ρ'_hh` (`xl + 1` variables).
* **`msgH_mle`**: the message table's extension at `ρ'` is `M`'s closed form plus the selector times `X`'s.
* **`ksLinkSpecE2H`**: from doom of the sponge link (messages `msgH`) and `R` to doom of `KsClaimsE2H` and `R`;
  the errors of `ksLinkSpecE2`. The proof runs `ksLinkSpecE2`'s argument at `xl := hh + 1` (no split: the whole
  table is "`X`"), then splits the table with `msgH_mle`.
-/

set_option autoImplicit false

namespace Lvm6.KsH

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V
open Lvm.KG (SpongeLink ksMsg ksSplitN)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Definitions -/

/-- **The two halves' message table**: row `k = x + 2^hh·t`, lane `l`: `M t x l` below the split, else `X`'s row
`x − split + 2^xl·t`. -/
def msgH (hh xl : ℕ) (M : ℕ → ℕ → ℕ → K) (X : ℕ → ℕ → K) (k l : ℕ) : K :=
  if k % 2 ^ hh < ksSplitN hh xl then M (k / 2 ^ hh) (k % 2 ^ hh) l
  else X (k % 2 ^ hh - ksSplitN hh xl + 2 ^ xl * (k / 2 ^ hh)) l

/-- **The two-half selector** `Π_{xl ≤ j < hh} pt_j` (bit `hh` free). -/
def selXHF {F : Type} [Field F] (hh xl : ℕ) (pt : List F) : F := selXF xl (pt.take hh)

/-- `link-in`: the four link values `Y, in, M, X` from the three sent (`Y, M, X`) and the shift rounds' final value
`fin`: `in = (fin + shift·Y)·eq⁻¹ + M + sel·X`, the check solved for it (characteristic 2). The check stays: at
`eq = 0` it reads `fin = shift·Y`. -/
def linkVals (sh eq sel fin : E2) (v3 : List E2) : List E2 :=
  [v3.getD 0 0, (fin + sh * v3.getD 0 0) * eq⁻¹ + v3.getD 1 0 + sel * v3.getD 2 0, v3.getD 1 0, v3.getD 2 0]

/-- **The two-half `KS` link at `E2`**: `ksLinkProgE2 (hh + 1)` with the selector `selXHF hh xl`; `link-in`: `Y, M, X`
read, `in` derived (`linkVals`). -/
def ksLinkProgE2H (hh xl : ℕ) (rows : List ℕ) : VerifierProgram (List E2 × (List E2 × E2) × List E2) :=
  e2Samples gC1 (hh + 1 + 5) >>= fun kchal ↦
  sumcheckE2 gC2 0 3 (List.replicate (hh + 1) none) >>= fun kshift ↦
  e2Reads 3 >>= fun v3 ↦
  let vals := linkVals (contShiftF rows (kchal.take (hh + 1)) kshift.1) (eqEvalF (kchal.take (hh + 1)) kshift.1) (selXHF hh xl kshift.1) kshift.2 v3
  VerifierProgram.require (kshift.2 =
    contShiftF rows (kchal.take (hh + 1)) kshift.1 * vals.getD 0 0 +
      eqEvalF (kchal.take (hh + 1)) kshift.1 * (vals.getD 1 0 + vals.getD 2 0 +
        selXHF hh xl kshift.1 * vals.getD 3 0)) >>= fun _ ↦
  pure (kchal, kshift, vals)

/-- **The four claims at `ρ'`** of the two-half link (SPEC-B §4 claims 42–45). -/
def KsClaimsE2H (hh xl : ℕ) (ks : ℕ → K) (Y : ℕ → ℕ → K) (M : ℕ → ℕ → ℕ → K) (X : ℕ → ℕ → K)
    (lam rho' vals : List E2) : Prop :=
  vals.getD 0 0 = ∑ l ∈ range 25, eqAtF lam l * stepMleF (hh + 1) rho' (fun x ↦ Y x l) ∧
  vals.getD 1 0 = ∑ l ∈ range 25, eqAtF lam l * stepMleF (hh + 1) rho' (fun x ↦ ks (x + 2 ^ (hh + 1) * l)) ∧
  vals.getD 2 0 = ∑ l ∈ range 17, eqAtF lam l * ∑ t ∈ range 2, eqAtF [rho'.getD hh 0] t *
    ∑ x ∈ range (ksSplitN hh xl), eqAtF (rho'.take hh) x * kF (M t x l) ∧
  vals.getD 3 0 = ∑ l ∈ range 17, eqAtF lam l *
    stepMleF (xl + 1) (rho'.take xl ++ [rho'.getD hh 0]) (fun j ↦ X j l)

/-! ## The split of the message table -/

section Alg

variable {F : Type} [Field F] [Algebra K F]

omit [Algebra K F] in
theorem eqAtF_cat (a b : List F) {u : ℕ} (hu : u < 2 ^ a.length) (v : ℕ) :
    eqAtF (a ++ b) (u + 2 ^ a.length * v) = eqAtF a u * eqAtF b v := by
  rw [eqAtF_append, eqAtF_mod a (u + _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hu, zero_add]

/-- Half `t`'s rows: `M t` below the split, the selector times `X` from it. -/
theorem half_mle (hh xl : ℕ) (hxl : xl ≤ hh) (M : ℕ → ℕ → ℕ → K) (X : ℕ → ℕ → K) (l t : ℕ)
    {a : List F} (ha : a.length = hh) :
    ∑ x ∈ range (2 ^ hh), eqAtF a x * kF (msgH hh xl M X (x + 2 ^ hh * t) l) =
      ∑ x ∈ range (ksSplitN hh xl), eqAtF a x * kF (M t x l) +
        selXF xl a * ∑ j ∈ range (2 ^ xl), eqAtF (a.take xl) j * kF (X (j + 2 ^ xl * t) l) := by
  rw [show range (2 ^ hh) = range (ksSplitN hh xl + 2 ^ xl) by rw [Lvm.KG.ksSplitN_add hxl],
    Finset.sum_range_add, Finset.mul_sum]
  have hp : 0 < 2 ^ hh := Nat.two_pow_pos hh
  have hs := Lvm.KG.ksSplitN_add hxl
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    have hle : ksSplitN hh xl ≤ 2 ^ hh := by rw [← hs]; exact Nat.le_add_right _ _
    have hlt : x < 2 ^ hh := lt_of_lt_of_le hx' hle
    simp only [msgH, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hlt, zero_add, if_pos hx']
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    have hlt : ksSplitN hh xl + j < 2 ^ hh := by rw [← hs]; exact Nat.add_lt_add_left hj' _
    simp only [msgH, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hlt, zero_add, if_neg (show ¬ ksSplitN hh xl + j < ksSplitN hh xl by omega),
      Nat.add_sub_cancel_left, eqAtF_split hxl ha hj']
    ring

/-- `X`'s two halves on `xl + 1` variables. -/
theorem xhalves_mle (xl : ℕ) (X : ℕ → K) {b : List F} (hb : b.length = xl) (c : F) :
    ∑ t ∈ range 2, eqAtF [c] t * ∑ j ∈ range (2 ^ xl), eqAtF b j * kF (X (j + 2 ^ xl * t)) =
      stepMleF (xl + 1) (b ++ [c]) X := by
  unfold stepMleF
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) (Finset.sum_congr rfl fun j hj ↦ ?_)
  · have hj' : j < 2 ^ b.length := by rw [hb]; exact Finset.mem_range.1 hj
    have h := eqAtF_cat b [c] hj' 0
    rw [mul_zero, add_zero] at h
    rw [h]; ring
  · have hj' : j < 2 ^ b.length := by rw [hb]; exact Finset.mem_range.1 hj
    have h := eqAtF_cat b [c] hj' 1
    rw [mul_one, hb] at h
    rw [add_comm (2 ^ xl) j, h, mul_one]; ring

/-- **The two halves' message table at `ρ'`** (lane `l`): `M`'s closed form over the halves, plus the selector
times `X`'s extension at `ρ'_{<xl} ‖ ρ'_hh`. -/
theorem msgH_mle (hh xl : ℕ) (hxl : xl ≤ hh) (M : ℕ → ℕ → ℕ → K) (X : ℕ → ℕ → K) (l : ℕ)
    {pt : List F} (hpt : pt.length = hh + 1) :
    stepMleF (hh + 1) pt (fun k ↦ msgH hh xl M X k l) =
      ∑ t ∈ range 2, eqAtF [pt.getD hh 0] t *
          ∑ x ∈ range (ksSplitN hh xl), eqAtF (pt.take hh) x * kF (M t x l) +
        selXHF hh xl pt * stepMleF (xl + 1) (pt.take xl ++ [pt.getD hh 0]) (fun j ↦ X j l) := by
  have ha : (pt.take hh).length = hh := by simp [hpt]
  have hsplit : pt = pt.take hh ++ [pt.getD hh 0] := by
    conv_lhs => rw [← List.take_append_drop hh pt]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega),
      List.getD_eq_getElem _ _ (by omega)]
  have htk : pt.take xl = (pt.take hh).take xl := by rw [List.take_take, min_eq_left hxl]
  rw [← xhalves_mle xl (fun j ↦ X j l) (by simp [hpt]; omega) (pt.getD hh 0), selXHF, Finset.mul_sum]
  unfold stepMleF
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have e0 : ∀ x ∈ range (2 ^ hh), eqAtF pt x * kF (msgH hh xl M X x l) =
      eqAtF [pt.getD hh 0] 0 * (eqAtF (pt.take hh) x * kF (msgH hh xl M X (x + 2 ^ hh * 0) l)) := by
    intro x hx
    have hx' : x < 2 ^ (pt.take hh).length := by rw [ha]; exact Finset.mem_range.1 hx
    conv_lhs => rw [hsplit]
    have h := eqAtF_cat (pt.take hh) [pt.getD hh 0] hx' 0
    rw [mul_zero, add_zero] at h
    rw [h, mul_zero, add_zero]; ring
  have e1 : ∀ x ∈ range (2 ^ hh), eqAtF pt (2 ^ hh + x) * kF (msgH hh xl M X (2 ^ hh + x) l) =
      eqAtF [pt.getD hh 0] 1 * (eqAtF (pt.take hh) x * kF (msgH hh xl M X (x + 2 ^ hh * 1) l)) := by
    intro x hx
    have hx' : x < 2 ^ (pt.take hh).length := by rw [ha]; exact Finset.mem_range.1 hx
    conv_lhs => rw [hsplit]
    have h := eqAtF_cat (pt.take hh) [pt.getD hh 0] hx' 1
    rw [mul_one, ha] at h
    rw [add_comm (2 ^ hh) x, h, mul_one]; ring
  rw [Finset.sum_congr rfl e0, Finset.sum_congr rfl e1, ← Finset.mul_sum, ← Finset.mul_sum,
    half_mle hh xl hxl M X l 0 ha, half_mle hh xl hxl M X l 1 ha, htk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, add_zero, mul_one]
  ring

end Alg

/-! ## The no-split instance of `ksMsg` -/

theorem ksSplitN_self (hk : ℕ) : ksSplitN hk hk = 0 := by simp [ksSplitN]

theorem ksMsg_self (hk : ℕ) (M T : ℕ → ℕ → K) : ksMsg (ksSplitN hk hk) M T = T := by
  funext i l; simp [ksMsg, ksSplitN_self]

/-! ## The specification -/

variable {β : Type} {C : List Ev → Set β} [Finite β] {T : ℝ≥0∞}

/-- **The two-half `KS` link** (`ksLinkSpecE2` at κ_s = `hh + 1` with two halves): from doom of the sponge link
with the two halves' messages and `R` to doom of the four claims `KsClaimsE2H` at `ρ'` and `R`. Lead `0`; the
coordinates `c = 1`, the shift rounds `c = 2`, the follower's `T` after the four scalars. -/
theorem ksLinkSpecE2H (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (hh xl : ℕ)
    (hxl : xl ≤ hh) (rows : List ℕ) (hnd : rows.Nodup)
    (hrows : ∀ i ∈ rows, 1 ≤ i ∧ i < 2 ^ (hh + 1)) (ks : β → ℕ → K) (Y : β → ℕ → ℕ → K)
    (M : β → ℕ → ℕ → ℕ → K) (X : β → ℕ → ℕ → K) (R : β → Prop) (hT : T ≤ εS) :
    Nonempty (Spec (ksLinkProgE2H hh xl rows)
      (Doomed C (fun q ↦ SpongeLink (hh + 1) rows (ks q) (Y q) (msgH hh xl (M q) (X q)) ∧ R q))
      (fun out hist ↦ out.2.1.1.length = hh + 1 ∧ Doomed C (fun q ↦
        KsClaimsE2H hh xl (ks q) (Y q) (M q) (X q) (out.1.drop (hh + 1)) out.2.1.1 out.2.2 ∧ R q) hist)
      εS 0 T) := by
  -- the whole table as `X` (no split): `xl' = (hh + 1)`
  let M0 : β → ℕ → ℕ → K := fun _ _ _ ↦ 0
  let T' : β → ℕ → ℕ → K := fun q ↦ msgH hh xl (M q) (X q)
  have h0 : 0 ∉ rows := fun h ↦ by have := hrows 0 h; omega
  have hz1 : ((1 : ℕ) : ℝ≥0∞) * errG gC1 1 + 0 ≤ εS := by
    rw [add_zero, errG_grpEpsE]; exact table_arch7_εS.1
  have hs2 : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + 0 ≤ εS := by
    rw [add_zero, errG_grpEpsE]; exact table_arch7_εS.2.1
  exact ⟨((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ ksDeltaF (hh + 1) (hh + 1) rows (ks q) (Y q) (M0 q) (T' q)) R (n := hh + 1 + 5) (m := (hh + 1) + 4)
      le_rfl hz1).mono
    (fun hist (hd : Doomed C (fun q ↦ SpongeLink (hh + 1) rows (ks q) (Y q)
        (msgH hh xl (M q) (X q)) ∧ R q) hist) ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦
      ⟨by have := spongeLink_of_zeroF (hh + 1) (hh + 1) rows (ks q) (Y q) (M0 q) (T' q) hz
          rwa [ksMsg_self] at this, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kchal ↦
  if hc : kchal.length = hh + 1 + 5 then
    ((sumcheckGSpec (T := 0) hst hcard R
        (FksF_plain (hh + 1) (hh + 1) rows (kchal.drop (hh + 1)) ks Y M0 T' (kchal.take (hh + 1))) (count := 3)
        (by norm_num) (by norm_num) (g := gC2) (by norm_num) hs2 (hh + 1) [] 0 (by simp)).mono
      (fun _ (hd : kchal.length = hh + 1 + 4 + 1 ∧ Doomed C (fun q ↦
          ZeroOnF (ksDeltaF (hh + 1) (hh + 1) rows (ks q) (Y q) (M0 q) (T' q)) kchal (hh + 1 + 5) ∧ R q) _) ↦
        Doomed.mono hd.2 fun q ⟨hcl, hR⟩ ↦
          ⟨ks_zero_of_claimF (hh + 1) (hh + 1) rows (ks q) (Y q) (M0 q) (T' q) h0
            (fun i hi ↦ (hrows i hi).2) hc hcl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kshift ↦
    if hs : kshift.1.length = (hh + 1) then
      ((e2ReadsSpec (T := T) hst
          (fun q ↦ kshift.2 = FksF (hh + 1) (hh + 1) rows (ks q) (Y q) (M0 q) (T' q) (kchal.drop (hh + 1))
            (kchal.take (hh + 1)) ([] ++ kshift.1) ∧ R q) hT 2).mono
        (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun v3 ↦
      let vals := linkVals (contShiftF rows (kchal.take (hh + 1)) kshift.1) (eqEvalF (kchal.take (hh + 1)) kshift.1) (selXHF hh xl kshift.1) kshift.2 v3
      (Spec.require (Post := fun _ hist ↦ Doomed C (fun q ↦
          KsClaimsE2H hh xl (ks q) (Y q) (M q) (X q) (kchal.drop (hh + 1)) kshift.1 vals ∧ R q) hist)
        (fun _ hd hcond ↦ Doomed.mono hd.2 fun q ⟨⟨h1, h2', h3, h4⟩, hR⟩ ↦ ⟨by
          have hm : ∀ l, stepMleF (hh + 1) kshift.1 (fun x ↦ T' q x l) =
              ∑ t ∈ range 2, eqAtF [kshift.1.getD hh 0] t *
                  ∑ x ∈ range (ksSplitN hh xl), eqAtF (kshift.1.take hh) x * kF (M q t x l) +
                selXHF hh xl kshift.1 *
                  stepMleF (xl + 1) (kshift.1.take xl ++ [kshift.1.getD hh 0]) (fun j ↦ X q j l) :=
            fun l ↦ msgH_mle hh xl hxl (M q) (X q) l hs
          have key : (∑ l ∈ range 17, eqAtF (kchal.drop (hh + 1)) l *
                stepMleF (hh + 1) kshift.1 (fun x ↦ T' q x l)) =
              (∑ l ∈ range 17, eqAtF (kchal.drop (hh + 1)) l * ∑ t ∈ range 2, eqAtF [kshift.1.getD hh 0] t *
                ∑ x ∈ range (ksSplitN hh xl), eqAtF (kshift.1.take hh) x * kF (M q t x l)) +
              selXHF hh xl kshift.1 * ∑ l ∈ range 17, eqAtF (kchal.drop (hh + 1)) l *
                stepMleF (xl + 1) (kshift.1.take xl ++ [kshift.1.getD hh 0]) (fun j ↦ X q j l) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hm l]; ring
          have hsel : selXF (hh + 1) kshift.1 = 1 := by
            rw [selXF, List.drop_of_length_le (by omega), prodF_eq_prod, List.prod_nil]
          have htk : kshift.1.take (hh + 1) = kshift.1 := List.take_of_length_le (by omega)
          have hz : (∑ l ∈ range 17, eqAtF (kchal.drop (hh + 1)) l *
              ∑ x ∈ range (ksSplitN (hh + 1) (hh + 1)), eqAtF kshift.1 x * kF (M0 q x l)) = 0 := by
            simp [ksSplitN_self]
          rw [List.nil_append, FksF_end (hh + 1) (hh + 1) rows (ks q) (Y q) (M0 q) (T' q) _ le_rfl hnd hrows
            (by simp [hc]) hs, hcond, h1, h2', h3, h4, hsel, htk, hz, key]
          ring, hR⟩)).bind' fun _ ↦
      (Spec.ret (kchal, kshift, vals)).mono (fun _ hd ↦ ⟨hs, hd⟩) (fun _ _ h ↦ h) le_rfl
        le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩

end Lvm6.KsH
