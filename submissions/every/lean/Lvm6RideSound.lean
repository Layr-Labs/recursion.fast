-- New for M-c2 (C6/C7 package 2): soundness of sumcheck riders on the tree batch's plain cubic rounds, at the
-- specification level (combined rounds, joins, splits at a rider's end and at a host-layer crossing, riders held
-- aside), the ledger, and the tie to the schedule data of `Lvm6RideSched17` (stage 2 `P2`; stage 1 `P1`).
import LvmE2VSample
import Lvm6FSGroup
import Lvm6RideSched17

/-!
# Riders: soundness at the specification level

The step's phases are proved as doom transfers (`Lvm6StmtPhase.DoomSpec`): one candidate (`Subsingleton`), an
arbitrary side predicate `R`, every group's escape at most `εI = 25·2^-133` (`Params17.admits c g`:
`32 c ≤ 25·2^g`). A rider schedule interleaves the tree, sponge and typed chains in one program. Its doom
predicate is the conjunction "every chain's current claim is true". A group that moves one chain sees the others as
the static side predicate `R` (`escape_frame`).

1. **Combined rounds** (`comb`, `comb_plain`, `stretchSpec`): the host's plain family plus `Σ ρ_j·(rider j)`.
   Each rider has its own join scalar, its own prefix of earlier challenges and degree `≤ 3`. The sum is a plain
   family of degree 3, so a host round carrying riders is `sumcheckGSpec` at the host's own unit `errG g 3`, the
   ledger's `(3, 2)`. An equality-mode rider rides as the plain family `eqPre r acc · Fm q acc` of degree `d + 1`
   (`eq_toPlain`, `eqPlain_nil`, `eqPlain_full`).
   A rider that pauses is never combined into a plain round: in characteristic 2 a constant `K` adds
   `K + K = 0` to `s(0) + s(1)` (`pause_plain_vanishes`). Riders are therefore held aside, as a conjunct of `R`,
   through the host's equality rounds, heads and closes. The schedule never combines a rider into a host round it
   does not bind (stretches are contiguous: `coversOK`).
2. **Joins** (`join_escape`, `joinSpec`): `(a, b) ↦ a + ρ·b` with a fresh scalar, unit `errG g 1`, the ledger's
   `(1, 1)`. A reused scalar loses doom with certainty (`reuse_breaks`), so every re-join needs a fresh draw.
   **Crossings** (`split_cross`, subtraction rule): at a host-layer close with riders in flight, the prover sends
   each rider's current claim `b_j`. The host's end value is `c + Σ ρ_j b_j` (= `c − Σ`), and `t₀` is derived
   from it as today. Doom moves without a challenge and without dividing, so the error term is 0; the riders'
   claims are held as part of `R` until their fresh re-join.
   The division rule (rider claim `(c − host(t))/ρ`) is sound only for `ρ ≠ 0` (`split_div`), and loses doom at
   `ρ = 0` (`div_rule_loses_doom`). Its join would then have two bad values, and `admits 2 1 = false`
   (`div_rule_join`).
3. **Ends** (`split_end`): the rider's end values `v` are sent, the host continues from `c + ρ·endF v`, and the
   rider's own end check `Fr = endF (V q)` is the interface each rider phase provides.
4. **Schedule** (`RideSchedOK`, `ledgerOf`, `P2_rideOK`, `P1_rideOK`, `ledger_le_εI`): covers, bounds, degrees,
   dependencies, the host degree after combining, and every group of the rider ledger admitted, by `decide`.
   `stage2A`/`stage1A` are the schedules with the subtraction crossing rule. Their compact proofs are package 1's
   145,152 / 148,864 B (`stageA_packed`).
-/

set_option autoImplicit false

namespace Lvm6.RideS

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V
open Polynomial
open scoped ENNReal NNReal

/-! ## Characteristic two -/

section Char2

variable {F : Type} [Field F] [CharP F 2]

theorem add_add_cancel (a b : F) : a + b + b = a := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem one_add_add_one (a : F) : 1 + a + 1 = a := by
  rw [add_comm (1 : F) a, add_add_cancel]

/-- **A paused rider cannot stay inside a plain round**: a constant contributes `K + K = 0` to `s(0) + s(1)`. -/
theorem pause_plain_vanishes (s : F → F) (K : F) : (s 0 + K) + (s 1 + K) = s 0 + s 1 := by
  rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]

end Char2

/-! ## Closure of plain families -/

section Families

variable {F : Type} [Field F] {β : Type} {Fm Gm : β → List F → F} {d d' N N' : ℕ}

theorem plain_add (hF : PlainFamilyF Fm d N) (hG : PlainFamilyF Gm d N) :
    PlainFamilyF (fun q acc ↦ Fm q acc + Gm q acc) d N := fun q acc h ↦
  ⟨(hF q acc h).1.add (hG q acc h).1, by
    show Fm q acc + Gm q acc = _
    rw [(hF q acc h).2, (hG q acc h).2]; ring⟩

theorem plain_const_mul (hF : PlainFamilyF Fm d N) (a : F) :
    PlainFamilyF (fun q acc ↦ a * Fm q acc) d N := fun q acc h ↦
  ⟨(hF q acc h).1.const_mul a, by
    show a * Fm q acc = _
    rw [(hF q acc h).2]; ring⟩

theorem plain_mono (hF : PlainFamilyF Fm d N) (hd : d ≤ d') : PlainFamilyF Fm d' N :=
  fun q acc h ↦ ⟨(hF q acc h).1.mono hd, (hF q acc h).2⟩

theorem plain_le (hF : PlainFamilyF Fm d N) (hN : N' ≤ N) : PlainFamilyF Fm d N' :=
  fun q acc h ↦ hF q acc (lt_of_lt_of_le h hN)

/-- A plain family after the challenges `pre` (a rider that already ran `|pre|` rounds on earlier stretches). -/
theorem plain_shift (hF : PlainFamilyF Fm d N) (pre : List F) :
    PlainFamilyF (fun q acc ↦ Fm q (pre ++ acc)) d (N - pre.length) := fun q acc h ↦ by
  have h' : (pre ++ acc).length < N := by rw [List.length_append]; omega
  obtain ⟨h1, h2⟩ := hF q (pre ++ acc) h'
  refine ⟨h1.congr fun x ↦ by rw [List.append_assoc], ?_⟩
  show Fm q (pre ++ acc) = Fm q (pre ++ (acc ++ [0])) + Fm q (pre ++ (acc ++ [1]))
  rw [h2, List.append_assoc, List.append_assoc]

theorem plain_addMul (hF : PlainFamilyF Fm d N) (hG : PlainFamilyF Gm d' N') (hd : d' ≤ d)
    (hN : N ≤ N') (a : F) : PlainFamilyF (fun q acc ↦ Fm q acc + a * Gm q acc) d N :=
  plain_add hF (plain_const_mul (plain_le (plain_mono hG hd) hN) a)

end Families

/-! ## Equality-mode riders in plain form -/

section EqPlain

variable {F : Type} [Field F] [CharP F 2] {β : Type}

/-- The equality weight of the bound prefix: `Π_{i < |acc|} (1 + r_i + acc_i)`. -/
def eqPre : List F → List F → F
  | r :: rs, a :: as => (1 + r + a) * eqPre rs as
  | _, _ => 1

theorem eqPre_nil_right (r : List F) : eqPre r [] = 1 := by
  cases r <;> rfl

theorem eqPre_snoc : ∀ (r acc : List F) (x : F) (h : acc.length < r.length),
    eqPre r (acc ++ [x]) = eqPre r acc * (1 + r.getD acc.length 0 + x)
  | [], acc, x, h => by simp at h
  | r :: rs, [], x, _ => by
    show (1 + r + x) * eqPre rs [] = eqPre (r :: rs) [] * (1 + r + x)
    rw [eqPre_nil_right, eqPre_nil_right]; ring
  | r :: rs, a :: as, x, h => by
    have h' : as.length < rs.length := by simp at h; omega
    show (1 + r + a) * eqPre rs (as ++ [x]) = (1 + r + a) * eqPre rs as * (1 + rs.getD as.length 0 + x)
    rw [eqPre_snoc rs as x h']; ring

/-- **The plain form of an equality-mode family**: `eq(r_<|acc|, acc) · Fm q acc`. -/
def eqPlain (r : List F) (Fm : β → List F → F) (q : β) (acc : List F) : F := eqPre r acc * Fm q acc

theorem eqPlain_nil (r : List F) (Fm : β → List F → F) (q : β) : eqPlain r Fm q [] = Fm q [] := by
  rw [eqPlain, eqPre_nil_right, one_mul]

theorem eqPlain_full (r : List F) (Fm : β → List F → F) (q : β) (pt : List F) :
    eqPlain r Fm q pt = eqPre r pt * Fm q pt := rfl

/-- **An equality-mode family at `r` is a plain family of one degree more**, valid for `|r|` rounds. -/
theorem eq_toPlain {Fm : β → List F → F} {r : List F} {d : ℕ} (hF : EqFamilyF Fm r d) :
    PlainFamilyF (eqPlain r Fm) (d + 1) r.length := by
  intro q acc h
  obtain ⟨h1, h2⟩ := hF q acc h
  have hg : r.getD acc.length 0 = r[acc.length] := List.getD_eq_getElem _ _ h
  refine ⟨?_, ?_⟩
  · have hm := (PolyLEF.const_mul (PolyLEF.affine (1 + r.getD acc.length 0) (1 : F)) (eqPre r acc)).mul h1
    refine (hm.congr fun x ↦ ?_).mono (by omega)
    show eqPre r acc * (1 + r.getD acc.length 0 + 1 * x) * Fm q (acc ++ [x]) =
      eqPre r (acc ++ [x]) * Fm q (acc ++ [x])
    rw [eqPre_snoc r acc x h, one_mul]
  · show eqPre r acc * Fm q acc =
      eqPre r (acc ++ [0]) * Fm q (acc ++ [0]) + eqPre r (acc ++ [1]) * Fm q (acc ++ [1])
    rw [eqPre_snoc r acc 0 h, eqPre_snoc r acc 1 h, add_zero, one_add_add_one, hg, h2]
    ring

end EqPlain

/-! ## Combined rounds -/

/-- A rider on a stretch: its join scalar, its family, the challenges it bound on earlier stretches, its degree
and its number of rounds. -/
structure RideAt (F β : Type) where
  ρ : F
  fam : β → List F → F
  pre : List F
  d : ℕ
  N : ℕ

/-- A rider fits a stretch of `n` host rounds: plain, at most cubic, with `n` rounds left. -/
abbrev RideOK {F β : Type} [Field F] (x : RideAt F β) (n : ℕ) : Prop :=
  PlainFamilyF x.fam x.d x.N ∧ x.d ≤ 3 ∧ n ≤ x.N - x.pre.length

section Comb

variable {F : Type} [Field F] {β : Type}

/-- **The combined family of a host round**: the host's (already on the stretch's local challenges) plus
`ρ_j · rider_j(pre_j ++ ·)` for every rider. -/
def comb (Fh : β → List F → F) : List (RideAt F β) → β → List F → F
  | [] => Fh
  | x :: xs => fun q a ↦ comb Fh xs q a + x.ρ * x.fam q (x.pre ++ a)

/-- **The combined-round lemma**: the host's cubic plain family with any number of riders, each of degree `≤ 3`
and with its own join scalar, is a cubic plain family on the stretch. -/
theorem comb_plain {Fh : β → List F → F} {n : ℕ} (hFh : PlainFamilyF Fh 3 n) :
    ∀ rs : List (RideAt F β), (∀ x ∈ rs, RideOK x n) → PlainFamilyF (comb Fh rs) 3 n
  | [], _ => hFh
  | x :: xs, h => by
    have hx : RideOK x n := h x (by simp)
    have ih := comb_plain hFh xs (fun y hy ↦ h y (by simp [hy]))
    exact plain_addMul ih (plain_shift hx.1 x.pre) hx.2.1 hx.2.2 x.ρ

end Comb

/-! ## Escapes and the frame -/

section Escapes

variable {β : Type}

/-- **A held-aside chain is a static side predicate**: a group's escape for `A → A'` is its escape for
`A ∧ R → A' ∧ R`. -/
theorem escape_frame {g : ℕ} {A : β → Prop} {A' : E2 → β → Prop} {e : ℝ≥0∞} (R : β → Prop)
    (hesc : ∀ q, ¬ A q → avgE (fun c ↦ indE (powOK g c ∧ A' (e2OfE c) q)) ≤ e) :
    ∀ q, ¬ (A q ∧ R q) → avgE (fun c ↦ indE (powOK g c ∧ (A' (e2OfE c) q ∧ R q))) ≤ e := by
  intro q hq
  by_cases hA : A q
  · have hR : ¬ R q := fun hR ↦ hq ⟨hA, hR⟩
    exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · exact (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1, h.2.1⟩).trans (hesc q hA)

/-- **The joining draw's escape**: a pair of claims of which one is false stays false under a fresh scalar except
at one value. -/
theorem join_escape {g : ℕ} (hg : g ≤ 64) (a b : E2) (Fa Fb : β → E2) (R : β → Prop) (q : β)
    (hq : ¬ (a = Fa q ∧ b = Fb q ∧ R q)) :
    avgE (fun c ↦ indE (powOK g c ∧ (a + e2OfE c * b = Fa q + e2OfE c * Fb q ∧ R q))) ≤ errG g 1 := by
  by_cases hR : R q
  · have hne : (C a + C b * X : E2[X]) ≠ C (Fa q) + C (Fb q) * X := by
      intro h
      have h0 : a = Fa q := by simpa using congrArg (eval 0) h
      have h1 : a + b = Fa q + Fb q := by simpa using congrArg (eval 1) h
      refine hq ⟨h0, ?_, hR⟩
      rw [h0] at h1
      exact add_left_cancel h1
    have hdeg : ∀ u v : E2, (C u + C v * X : E2[X]).natDegree ≤ 1 := fun u v ↦
      natDegree_add_le_of_degree_le ((natDegree_C _).trans_le (by norm_num))
        ((natDegree_C_mul_le _ _).trans (by simp))
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
      (sampleG_escape hg hne (hdeg _ _) (hdeg _ _))
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [mul_comm b, mul_comm (Fb q)]
    exact hc.2.1
  · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)

end Escapes

/-! ## Splits: a rider's end and a host-layer crossing (prover moves, no challenge) -/

section Splits

variable {β : Type} {C : List Ev → Set β} {h : List Ev}

/-- **End of a rider's chain**: its end values `v` are sent, the host continues from `c + ρ·endF v`; the rider's
own end check `Fr q = endF (V q)` is what its phase provides. -/
theorem split_end (R : β → Prop) (Fh Fr : β → E2) (endF : List E2 → E2) (V : β → List E2)
    (hV : ∀ q, Fr q = endF (V q)) (ρ c : E2) (v : List E2)
    (hd : Doomed C (fun q ↦ c = Fh q + ρ * Fr q ∧ R q) h) :
    Doomed C (fun q ↦ v = V q ∧ c + ρ * endF v = Fh q ∧ R q) h :=
  Doomed.mono hd fun q ⟨hv, hc, hR⟩ ↦ ⟨by rw [← hc, hV q, ← hv, add_add_cancel], hR⟩

/-- `Σ ρ_j · Fr_j q`. -/
def wsum (rs : List (E2 × (β → E2))) (q : β) : E2 := (rs.map fun r ↦ r.1 * r.2 q).sum

/-- `Σ ρ_j · b_j` over the sent claims. -/
def wsumB (rs : List (E2 × (β → E2))) (bs : List E2) : E2 := (List.zipWith (fun r b ↦ r.1 * b) rs bs).sum

/-- The sent rider claims are the true ones. -/
def Claims (rs : List (E2 × (β → E2))) (bs : List E2) (q : β) : Prop := List.Forall₂ (fun r b ↦ b = r.2 q) rs bs

theorem wsumB_of_claims {rs : List (E2 × (β → E2))} {bs : List E2} {q : β} (hb : Claims rs bs q) :
    wsumB rs bs = wsum rs q := by
  unfold Claims at hb
  induction hb with
  | nil => rfl
  | cons hx _ ih =>
    simp only [wsumB, wsum, List.zipWith_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [hx, ih]

/-- **The crossing lemma** (subtraction rule): at a host-layer close with riders `rs` in flight, the prover sends
their current claims `bs`; the host's end value is `c + Σ ρ_j b_j`. Doom moves with no challenge (error 0), the
riders' claims are held as part of the side predicate until each re-joins with a fresh scalar (`joinSpec`). -/
theorem split_cross (R : β → Prop) (Fh : β → E2) (rs : List (E2 × (β → E2))) (c : E2) (bs : List E2)
    (hd : Doomed C (fun q ↦ c = Fh q + wsum rs q ∧ R q) h) :
    Doomed C (fun q ↦ Claims rs bs q ∧ c + wsumB rs bs = Fh q ∧ R q) h :=
  Doomed.mono hd fun q ⟨hb, hc, hR⟩ ↦ ⟨by rw [← hc, wsumB_of_claims hb, add_add_cancel], hR⟩

/-- The division rule (rider claim `(c − H)/ρ` from the host's value `H`) moves doom only for `ρ ≠ 0`. -/
theorem split_div (R : β → Prop) (Fh Fr : β → E2) (ρ c H : E2) (hρ : ρ ≠ 0)
    (hd : Doomed C (fun q ↦ c = Fh q + ρ * Fr q ∧ R q) h) :
    Doomed C (fun q ↦ H = Fh q ∧ (c - H) / ρ = Fr q ∧ R q) h :=
  Doomed.mono hd fun q ⟨hH, hb, hR⟩ ↦ ⟨by
    have e : ρ * ((c - H) / ρ) = c - H := by field_simp
    rw [← hH, ← hb, e]; ring, hR⟩

end Splits

/-- **The division rule loses doom at `ρ = 0`**: a false combined claim, a true host value, and the derived rider
claim `(c − H)/0 = 0` equal to a true rider claim `0` (a zero test's honest claim is `0`). -/
theorem div_rule_loses_doom : ∃ c H Fr : E2, c ≠ H + 0 * Fr ∧ (c - H) / 0 = Fr :=
  ⟨1, 0, 0, by simp, by simp⟩

/-- **A reused scalar loses doom with certainty**: if `ρ` is known before the rider claim `b` is sent, a false host
claim `a` is hidden by `b = Fb + (a + Fa)/ρ`. Hence the fresh join at every re-join after a crossing. -/
theorem reuse_breaks (ρ a Fa Fb : E2) (hρ : ρ ≠ 0) : a + ρ * (Fb + (a + Fa) / ρ) = Fa + ρ * Fb := by
  have e : ρ * ((a + Fa) / ρ) = a + Fa := by field_simp
  rw [mul_add, e, show a + (ρ * Fb + (a + Fa)) = (a + a) + (Fa + ρ * Fb) by ring,
    CharTwo.add_self_eq_zero, zero_add]

/-- The division rule's join has two bad values (the root and `ρ = 0`): not admitted at `G 1`, admitted at `G 2`. -/
theorem div_rule_join : Lvm6.Params17.admits 2 1 = false ∧ Lvm6.Params17.admits 2 2 = true ∧
    Lvm6.Params17.admits 1 1 = true ∧ Lvm6.Params17.admits 3 2 = true ∧ Lvm6.Params17.admits 4 2 = false := by
  decide

/-! ## The specifications -/

section Doom

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **A rider joins** with a fresh scalar `ρ`: from doom of "`a` and `b` are both true" to doom of "`a + ρ·b` is the
combined true value". Lead `0`; the group is `L₀ · errG g 1 + T ≤ εmax`. -/
noncomputable def joinSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ} (hg : g ≤ 64)
    (a b : E2) (Fa Fb : β → E2) (R : β → Prop) (he : (L₀ : ℝ≥0∞) * errG g 1 + T ≤ εmax) :
    Spec (e2Sample g) (Doomed C (fun q ↦ a = Fa q ∧ b = Fb q ∧ R q))
      (fun ρ h ↦ Doomed C (fun q ↦ a + ρ * b = Fa q + ρ * Fb q ∧ R q) h) εmax 0 T :=
  doomE2SampleSpec hst hcard (fun q ↦ a = Fa q ∧ b = Fb q ∧ R q)
    (fun ρ q ↦ a + ρ * b = Fa q + ρ * Fb q ∧ R q) (errG g 1)
    (fun q hq ↦ join_escape hg a b Fa Fb R q hq) he

/-- **A stretch of host rounds carrying riders**: `m` cubic rounds (three values each, as the host sends today) of
the combined family, each group at the host's unit `L₀ · errG g 3 + T ≤ εmax`. -/
noncomputable def stretchSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    {Fh : β → List E2 → E2} {n : ℕ} (hFh : PlainFamilyF Fh 3 n) (rs : List (RideAt E2 β))
    (hrs : ∀ x ∈ rs, RideOK x n) {g : ℕ} (hg : g ≤ 64) (he : (L₀ : ℝ≥0∞) * errG g 3 + T ≤ εmax)
    (m : ℕ) (acc : List E2) (claim : E2) (hm : acc.length + m ≤ n) :
    Spec (sumcheckE2 g claim 4 (List.replicate m none))
      (Doomed C (fun q ↦ claim = comb Fh rs q acc ∧ R q))
      (fun res h ↦ res.1.length = m ∧ Doomed C (fun q ↦ res.2 = comb Fh rs q (acc ++ res.1) ∧ R q) h)
      εmax T T :=
  sumcheckGSpec hst hcard R (comb_plain hFh rs hrs) (by norm_num) (by norm_num) hg he m acc claim hm

/-- **Join, then a stretch** (a rider's life on one host stretch): the join's draw followed by `m` combined rounds,
from doom of "host and rider claims true" to doom of the combined claim at the stretch's point. -/
noncomputable def joinStretchSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (R : β → Prop)
    {g : ℕ} (hg : g ≤ 64) {Fh : β → List E2 → E2} {n : ℕ} (hFh : PlainFamilyF Fh 3 n)
    (Fr : β → List E2 → E2) (pre : List E2) {d N : ℕ} (hFr : PlainFamilyF Fr d N) (hd : d ≤ 3)
    (hn : n ≤ N - pre.length) (a b : E2) (he1 : (L₀ : ℝ≥0∞) * errG g 1 + T ≤ εmax)
    (he3 : (L₀ : ℝ≥0∞) * errG g 3 + T ≤ εmax) (m : ℕ) (hm : m ≤ n) :
    Spec (e2Sample g >>= fun ρ ↦ sumcheckE2 g (a + ρ * b) 4 (List.replicate m none))
      (Doomed C (fun q ↦ a = Fh q [] ∧ b = Fr q pre ∧ R q))
      (fun res h ↦ ∃ ρ : E2, res.1.length = m ∧
        Doomed C (fun q ↦ res.2 = Fh q res.1 + ρ * Fr q (pre ++ res.1) ∧ R q) h) εmax 0 T :=
  (joinSpec hst hcard hg a b (fun q ↦ Fh q []) (fun q ↦ Fr q pre) R he1).bind' fun ρ ↦
    (stretchSpec hst hcard R hFh [⟨ρ, Fr, pre, d, N⟩]
      (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨hFr, hd, hn⟩)
      hg he3 m [] (a + ρ * b) (by simpa using hm)).mono
      (fun _ hdm ↦ Doomed.mono hdm fun q ⟨hc, hR⟩ ↦ ⟨by rw [hc]; simp [comb], hR⟩)
      (fun res _ hp ↦ ⟨ρ, hp.1, Doomed.mono hp.2 fun q ⟨hc, hR⟩ ↦ ⟨by rw [hc]; simp [comb], hR⟩⟩)
      le_rfl le_rfl le_rfl

end Doom

end Lvm6.RideS

/-! ## The tie to the schedule data -/

namespace Lvm6.Ride

open Lvm.E2V
open scoped ENNReal NNReal

/-- The degree of a host round after combining: the host's 3 and every rider round's plain degree. -/
def hostDeg (rs : List (Rider × Nat)) : Nat := (rs.map fun rk ↦ rk.1.deg rk.2).foldl max 3

/-- **The rider ledger** of a placement: one join `(1, 1)` per stretch (a chain's first stretch and every re-join
after a crossing), and every hosting round at `(hostDeg, 2)`. Crossings and ends add no group. -/
def ledgerOf (P : List Stretch) : List (Nat × Nat) :=
  P.map (fun _ ↦ (1, 1)) ++ (hostTable P).map fun x ↦ (hostDeg x.2.2, 2)

def ledgerOK (P : List Stretch) : Bool := (ledgerOf P).all fun cg ↦ Lvm6.Params17.admits cg.1 cg.2

/-- The combined message keeps the host's format (three values, cubic). -/
def hostDegOK (P : List Stretch) : Bool := (hostTable P).all fun x ↦ decide (hostDeg x.2.2 ≤ 3)

/-- **What the soundness argument needs of a placement**, decidable: covers, bounds, degrees, dependencies, the
host degree after combining, the ledger. -/
def RideSchedOK (P : List Stretch) : Bool :=
  coversOK P && boundsOK P && degOK P && depsOK P && hostDegOK P && ledgerOK P

theorem P2_rideOK : RideSchedOK P2 = true ∧ (ledgerOf P2).length = 17 + 147 := by decide +kernel

theorem P1_rideOK : RideSchedOK P1 = true ∧ (ledgerOf P1).length = 4 + 41 := by decide +kernel

/-- **Every group of an admitted rider ledger is within `εI`.** -/
theorem ledger_le_εI (P : List Stretch) (h : ledgerOK P = true) :
    ∀ cg ∈ ledgerOf P, errG cg.2 cg.1 ≤ ((25 * (2 : ℝ≥0)⁻¹ ^ 133 : ℝ≥0) : ℝ≥0∞) := by
  intro cg hcg
  exact Lvm6.errG_le_εI (List.all_eq_true.mp h cg hcg)

/-! ## The schedules with the subtraction crossing rule -/

/-- The close with the subtraction rule: `t₀` (derived from `c + Σ ρ_j b_j`), `t₁ t₂`, and the `m` rider claims. -/
def closeOfA (P : List Stretch) (L : Nat) : Ent :=
  if inflight P L = 0 then .e [3, 0, 0] else .e (3 :: zs (2 + inflight P L))

def hostLayerA (P : List Stretch) (L : Nat) : List Ent :=
  [.e (3 :: zs 46), .i (.G 6)] ++ repE 14 [.e (zs 2), .i (.G 2)] ++
    (List.range 11).flatMap (fun h => joinsAt P L h ++ [.e (roundKinds L h), .i (.G 2)] ++ endsAt P L h) ++
    [closeOfA P L, .i (.G 2)]

def treeEA (P : List Stretch) (pre : List Ent) : List Ent :=
  headE ++ pre ++ (List.range 24).flatMap (hostLayerA P) ++ tendE

def stage1A : List Ent := s61E ++ treeEA P1 tauE ++ callerE ++ coreE ++ linkE ++ s65E ++ s66E

def stage2A : List Ent := s61E ++ treeEA P2 (tauE ++ callerE ++ coreHeadE ++ linkDrawsE) ++ s65E ++ s66E

/-- **The subtraction rule costs nothing in the compact proof**: package 1's sizes. -/
theorem stageA_packed : packedOf stage2A = 145152 ∧ packedOf stage1A = 148864 ∧
    storedW stage2A = 7211 ∧ storedW stage1A = 7675 := by
  decide +kernel


/-- The subtraction rule's other counts: raw `|π|` +16 B per crossing, queries, nonces, checkpoint as package 1's. -/
theorem stageA_counts :
    piLenS stage2A = 170368 ∧ qSS stage2A = 3241 ∧ noncesS stage2A = 762 ∧ derivedW stage2A = 196 ∧
    ckChainOf stage2A = 818 ∧ fillHiOf stage2A = 53816 ∧ tailLoOf stage2A = 65008 ∧
    V.fsLenOK L17 (itemsOf stage2A) = true ∧
    piLenS stage1A = 174920 ∧ qSS stage1A = 3334 ∧ noncesS stage1A = 855 ∧ derivedW stage1A = 208 ∧
    ckChainOf stage1A = 911 ∧ fillHiOf stage1A = 59328 ∧ tailLoOf stage1A = 69560 ∧
    V.fsLenOK L17 (itemsOf stage1A) = true := by
  decide +kernel

#print axioms P2_rideOK
#print axioms ledger_le_εI
#print axioms stageA_counts
#print axioms Lvm6.RideS.joinStretchSpec
#print axioms Lvm6.RideS.split_cross
#print axioms Lvm6.RideS.split_end
#print axioms Lvm6.RideS.eq_toPlain
#print axioms Lvm6.RideS.reuse_breaks
#print axioms Lvm6.RideS.div_rule_loses_doom

end Lvm6.Ride
