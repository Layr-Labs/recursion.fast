import Lvm6SpProg
import Lvm6Place
import Lvm6AsmSpec
import Lvm6QKFollow
import Lvm6KMultiSponge
import Lvm6KBridge
import Lvm6KNoCommit
import Lvm6AsmProg
import Lvm6KProgS6
import Lvm6KHead
import Lvm6KStmt
import LvmE2VKS
import Lvm6MultiaffPhases
import Lvm6MultiaffSponge

section
-- Lvm6PlaceSp
-- New for lvm6 (PORT17, package L2; P17-freeze §5 "not in any package": the sponge phase's placement). The sponge
-- phase's claims (`Lvm6SpProg`) read from the placement record (`Lvm6Place`); each equals the deployed definition
-- (`P17`) at `place17`, and `place18` gives the INT10 claims.

/-!
# The sponge phase's placement over `Place` (PORT17 L2)

`Lvm6SpProg` fixes (at `P17`) `SP` at slots 34–35 (`bitsF 17 5`), `Y` at `40·32 + ℓ` (11 bits), `SP`'s lanes at
`17·64 + ℓ`, the stream at `2^18·33` (24 bits) and `X` at `42·2^8 + ℓ` (14 bits). Here they are the record's:

* `SP`: selector `spSel` on `spSelBits` bits (`place17`: 17 on 5 bits, P17-freeze finding 4);
* `Y`, `SP`'s lanes: lane indices `yIdx + ℓ`, `spIdx + ℓ` on `M − yLog` bits (`place17`: `40·32`, `17·64`, 11 bits);
* the stream word `17x + ℓ` at `recOff` on `M` bits (`place17`: `33·2^18`, 24 bits);
* `X`: the first `xLog` coordinates of `ρ'`, lane index `xIdx + ℓ` on `M − xLog` bits (`place17`, fallback:
  `42·2^8`, 14 bits);
* the link's continuation rows at `B`, `K₁`, `K₂` (`place17`: `B = 3,217`).

`spongePhase6` itself is not restated: it reads `SpShapeOK sh` (`sh.M = 24 ∧ sh.spongePart = P18.spongePart`,
`P17`). Its generic form is `if SpShapeOK sh then spongeBodyP pl else fail` with the pin `sh.M = pl.M` (and
`pl.Fits sh`); `Lvm6SpPhase`'s proofs (`block25`, `claims_of_holds` at `bitsF 35 6`) are V1's.
-/

set_option autoImplicit false

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Finset

variable (pl : Place)

/-- **The continuation rows of check L3**: `[1, B) ∪ [K₁+1, K₁+32) ∪ [K₂+1, K₂+32)`. -/
def contRowsP : List ℕ :=
  ((List.range (pl.B - 1)).map (· + 1) ++ (List.range 31).map (pl.K₁ + 1 + ·)) ++
    (List.range 31).map (pl.K₂ + 1 + ·)

/-- Claim 16: `sp̃(r, ϱm) = c_out` on `SP` (selector `spSel` on `spSelBits` bits). -/
def cOutP (o : K.SpOut) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ o.2.2.1.ϱm ++ bitsF pl.spSel pl.spSelBits) pt, o.2.2.1.cout)

/-- Claim `17 + ℓ`: `Ỹ_ℓ(r) = v_ℓ` (lane `yIdx + ℓ` of `2^yLog` words). -/
def cTiedP (o : K.SpOut) (l : ℕ) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ bitsF (pl.yIdx + l) (pl.M - pl.yLog)) pt, o.2.1.getD l 0)

/-- Claim 42: `Σ_{ℓ<25} eq(λ, ℓ)·Ỹ_ℓ(ρ') = Y`. -/
def cYP (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop pl.yLog) l * eqPt (lk.2.1.1 ++ bitsF (pl.yIdx + l) (pl.M - pl.yLog)) pt,
    lk.2.2.getD 0 0)

/-- Claim 43: `Σ_{ℓ<25} eq(λ, ℓ)·sp̃(ρ', lane ℓ) = in` (lane `spIdx + ℓ`). -/
def cInP (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop pl.yLog) l * eqPt (lk.2.1.1 ++ bitsF (pl.spIdx + l) (pl.M - pl.yLog)) pt,
    lk.2.2.getD 1 0)

/-- Claim 44: `Σ_{ℓ<17} eq(λ, ℓ)·Σ_{x<split} eq(ρ', x)·M(x, ℓ) = M`, `M(x, ℓ)` the stream word `17x + ℓ`. -/
def cMP (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 17 ×ˢ range pl.split, eqAtF (lk.1.drop pl.yLog) i.1 * eqAtF lk.2.1.1 i.2 *
      eqPt (bitsF (17 * i.2 + i.1 + pl.recOff) pl.M) pt,
    lk.2.2.getD 2 0)

/-- Claim 45: `Σ_{ℓ<17} eq(λ, ℓ)·X̃_ℓ(ρ'_{<xLog}) = X` (lane `xIdx + ℓ` of `2^xLog` words). -/
def cXP (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop pl.yLog) l *
      eqPt (lk.2.1.1.take pl.xLog ++ bitsF (pl.xIdx + l) (pl.M - pl.xLog)) pt,
    lk.2.2.getD 3 0)

/-- **The sponge batch's output as `TreeOut`** (claims 16–45). -/
def spSP (o : K.SpOut) (lk : LinkOut) : TreeOut :=
  ⟨⟨o.2.2.2.pt ++ bitsF pl.spSel pl.spSelBits, fun z ↦ o.2.2.2.s.getD z 0⟩,
    cOutP pl o :: ((List.range 25).map (cTiedP pl o) ++ [cYP pl lk, cInP pl lk, cMP pl lk, cXP pl lk])⟩

/-- The multi-segment caller and core (`2^yLog` rows), the link (`xl = xLog`), the placement. -/
def spongeBodyP : VerifierProgram TreeOut :=
  KB.spCaller6Multi pl.yLog >>= fun o ↦ ksLinkProgE2 pl.yLog pl.xLog (contRowsP pl) >>= fun lk ↦ pure (spSP pl o lk)

/-! ## `place17` is today's sponge phase -/

theorem contRows6_eq : contRows6 = contRowsP place17 := rfl
theorem cOut_eq : cOut = cOutP place17 := rfl
theorem cTied_eq : cTied = cTiedP place17 := rfl
theorem cY_eq : cY = cYP place17 := rfl
theorem cIn_eq : cIn = cInP place17 := rfl
theorem cM_eq : cM = cMP place17 := rfl
theorem cX_eq : cX = cXP place17 := rfl
theorem spS_eq : spS = spSP place17 := rfl
theorem spongeBody_eq : spongeBody = spongeBodyP place17 := rfl

/-- **The `P17` Strike 2B constants** the sponge claims read. -/
theorem place17_sp : place17.spSel = 2 ∧ place17.spSelBits = 2 ∧ place17.yIdx = 736 ∧
    place17.spIdx = 512 ∧ place17.M - place17.yLog = 10 ∧ place17.recOff = 2 ^ 16 * 45 ∧ place17.M = 22 ∧
    place17.xLog = 10 ∧ place17.xIdx = 2848 ∧ place17.M - place17.xLog = 12 ∧ place17.yLog = 12 ∧
    contRowsP place17 = ((List.range (3021 - 1)).map (· + 1) ++ (List.range 31).map (3471 + 1 + ·)) ++
      (List.range 31).map (3936 + 1 + ·) := by
  refine ⟨by decide, rfl, by decide, by decide, rfl, by decide, rfl, rfl, by decide, rfl, rfl, rfl⟩

/-- **The sponge phase serves `P17`** (`spongePhase6 P17` runs the body). -/
theorem spShapeOK_P17 : SpShapeOK P17 := by decide +kernel

end Lvm6.SP

end

section
-- Lvm6KS6
section
-- Lvm6KTreeSpec
section
-- Lvm6KFront
-- New for lvm6 (Strike 2B): zero-midstate tree batch front (`D = 24, S = 1`, slots `0..7`, `M = κ + 4`):
-- `δ`, wiring point `ρ`, `D^b`, fold challenge `u` — 8 zero-test tables (no `tabG`, no `midAgreeV`).

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord roundsFrom)
open Lvm.E2V
open RecursionFast
open Finset Polynomial
open scoped ENNReal

/-! ## Column claims at structured points (`M = κ + 4`, slots `0..7` in lower half) -/

theorem stepMle_rowpt {N : ℕ} (Q : Stack) {ρ : List E2} (hρ : ρ.length = N) {o : ℕ} (ho : o < 8) :
    stepMleK (N + 1 + 4) (ρ ++ [0] ++ bitsF o 3 ++ [0]) Q =
      ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * o)) := by
  have h0 : (ρ ++ [(0 : E2)] ++ bitsF o 3).length = N + 1 + 3 := by simp [hρ]
  rw [stepMleK, show N + 1 + 4 = (N + 1 + 3) + 1 by omega, sum_eqAtF_append_zero h0]
  have ha : (ρ ++ [(0 : E2)]).length = N + 1 := by simp [hρ]
  rw [show N + 1 + 3 = N + 1 + (bitsF o 3 : List E2).length by simp,
    col_splitF ha, bitsF_length, sum_eqAtF_bitsF (by omega)]
  generalize 2 ^ (N + 1) * o = c
  have e := col_splitF (h := N) (a := ρ) (s := [(0 : E2)]) hρ (fun x ↦ kF (Q (x + c)))
  simp only [List.length_singleton] at e
  rw [e, pow_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp [eqAtF]

theorem stepMle_boolpt {κ : ℕ} (Q : Stack) {x o : ℕ} (hx : x < 2 ^ κ) (ho : o < 8) :
    stepMleK (κ + 4) (bitsF x κ ++ bitsF o 3 ++ [0] : List E2) Q = kF (Q (x + 2 ^ κ * o)) := by
  have h0 : (bitsF x κ ++ bitsF o 3 : List E2).length = κ + 3 := by simp
  rw [stepMleK, show κ + 4 = (κ + 3) + 1 by omega, sum_eqAtF_append_zero h0]
  rw [show κ + 3 = κ + (bitsF o 3 : List E2).length by simp,
    col_splitF (bitsF_length (F := E2) x κ), bitsF_length, sum_eqAtF_bitsF (F := E2) (by omega),
    sum_eqAtF_bitsF (F := E2) hx]

theorem stepMle_cons {N : ℕ} (u : E2) {ρ : List E2} (_hρ : ρ.length = N) (f : ℕ → K) :
    stepMleK (N + 1) (u :: ρ) f =
      (1 + u) * ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (f (2 * k)) +
        u * ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (f (2 * k + 1)) := by
  rw [stepMleK, sum_cube_succW, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (Finset.sum_congr rfl fun k _ ↦ ?_)
  · rw [eqAtF_succ, if_neg (by omega), show 2 * k / 2 = k by omega]; ring
  · rw [eqAtF_succ, if_pos (by omega), show (2 * k + 1) / 2 = k by omega]; ring

/-! ## The 8 tables of the zero-midstate front -/

/-- (R): row 0's slots `4 … 7` are the words of `h`. -/
def RootOk (κ : ℕ) (Q : Stack) (h : Digest) : Prop := ∀ m < 4, Q (2 ^ κ * (4 + m)) = K.ofLane (dLane h m)

/-- (W) left at slot `m`, with `δ_m` on row 0. -/
def tabL (κ : ℕ) (Q : Stack) (δ : List K) (m k : ℕ) : E2 :=
  kF (Q (k + 2 ^ κ * m)) + kF (outW κ Q (2 * k) m) + (if k = 0 then kF (δ.getD m 0) else 0)

/-- (W) right at slot `4 + m`. -/
def tabR (κ : ℕ) (Q : Stack) (m k : ℕ) : E2 := kF (Q (k + 2 ^ κ * (4 + m))) + kF (outW κ Q (2 * k + 1) m)

/-- The 8 tables (4 left + 4 right; no middle-state tables). -/
def wTabs (κ : ℕ) (Q : Stack) (δ : List K) : List (ℕ → E2) :=
  (List.range 4).map (tabL κ Q δ) ++ (List.range 4).map (tabR κ Q)

variable {β : Type}

/-- Alive after part of `ρ`. -/
def AliveR (κ : ℕ) (stk : β → Stack) (h : Digest) (R : β → Prop) (δ : List K) (pre : List E2)
    (q : β) : Prop :=
  pre.length ≤ κ - 1 ∧ (∀ t ∈ wTabs κ (stk q) δ, ZeroOnF t pre (κ - 1)) ∧ RootOk κ (stk q) h ∧ R q

/-- The 8 wiring claims at `(ρ, 0, slot, 0)` on `κ + 4` vars. -/
def WireOk (κ : ℕ) (Q : Stack) (δ : List K) (ρ dd : List E2) : Prop :=
  (∀ m < 4, stepMleK (κ + 4) (ρ ++ [0] ++ bitsF m 3 ++ [0]) Q = dd.getD m 0 + eqAtF ρ 0 * kF (δ.getD m 0)) ∧
    ∀ m < 4, stepMleK (κ + 4) (ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0]) Q = dd.getD (4 + m) 0

/-- Alive after `u` (no `midAgreeV`). -/
def AliveU (κ : ℕ) (stk : β → Stack) (h : Digest) (R : β → Prop) (δ : List K) (ρ dd : List E2)
    (u : E2) (q : β) : Prop :=
  WireOk κ (stk q) δ ρ dd ∧ RootOk κ (stk q) h ∧
    (∀ m < 4, stepMleK κ (u :: ρ) (fun x ↦ outW κ (stk q) x m) = (oLow u dd).getD m 0) ∧ R q

/-! ## Membership in the tables -/

theorem tabL_mem (κ : ℕ) (Q : Stack) (δ : List K) {m : ℕ} (hm : m < 4) : tabL κ Q δ m ∈ wTabs κ Q δ :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hm))

theorem tabR_mem (κ : ℕ) (Q : Stack) (δ : List K) {m : ℕ} (hm : m < 4) : tabR κ Q m ∈ wTabs κ Q δ :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hm))

theorem mem_wTabs {κ : ℕ} {Q : Stack} {δ : List K} {t : ℕ → E2} (ht : t ∈ wTabs κ Q δ) :
    (∃ m < 4, t = tabL κ Q δ m) ∨ (∃ m < 4, t = tabR κ Q m) := by
  simp only [wTabs, List.mem_append, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact Or.inl ⟨m, hm, rfl⟩
  · exact Or.inr ⟨m, hm, rfl⟩

theorem kF_inj {a b : K} (h : (kF a : E2) = kF b) : a = b := (algebraMap K E2).injective h

theorem eq_of_add_zero {a b : E2} (h : a + b = 0) : a = b := addF_eq_zero_iff.1 h

/-! ## The start: `TreeOkG` -/

/-- **Alive at the start is the tree relation.** -/
theorem treeOkG_of_aliveR {N : ℕ} {stk : β → Stack} {h : Digest} {R : β → Prop} {δ : List K} {q : β}
    (ha : AliveR (N + 1) stk h R δ [] q) : TreeOkG (N + 1) (stk q) h ∧ R q := by
  obtain ⟨-, hz, hroot, hR⟩ := ha
  have hz' : ∀ t ∈ wTabs (N + 1) (stk q) δ, ∀ v < 2 ^ N, t v = 0 := fun t ht ↦ by
    have := hz t ht
    rwa [Nat.add_sub_cancel, zeroOnF_nil] at this
  refine ⟨⟨fun k h1 hk m hm ↦ ?_, fun k hk m hm ↦ ?_, hroot⟩, hR⟩
  · rw [Nat.add_sub_cancel] at hk
    have := hz' _ (tabL_mem _ _ δ hm) k hk
    rw [tabL, if_neg (by omega), add_zero] at this
    exact kF_inj (eq_of_add_zero this)
  · rw [Nat.add_sub_cancel] at hk
    have := hz' _ (tabR_mem _ _ δ hm) k hk
    exact kF_inj (eq_of_add_zero this)

/-! ## Escapes -/

/-- **One coordinate of `ρ`** escapes at `errG 0 1`. -/
theorem aliveR_escape {N : ℕ} (stk : β → Stack) (h : Digest) (R : β → Prop) (δ : List K)
    (acc : List E2) (q : β) (hq : ¬ AliveR (N + 1) stk h R δ acc q) :
    avgE (fun c ↦ indE (powOK 0 c ∧ AliveR (N + 1) stk h R δ (acc ++ [e2OfE c]) q)) ≤ errG 0 1 := by
  have zero_bound : ∀ (P : E → Prop), (∀ c, ¬ P c) → avgE (fun c ↦ indE (P c)) ≤ errG 0 1 :=
    fun P hP ↦ (avgE_le_of_le fun c ↦ (indE_of_not (hP c)).le).trans zero_le
  have hN : N + 1 - 1 = N := by omega
  simp only [AliveR, hN] at hq ⊢
  by_cases hl : acc.length < N
  · by_cases hRR : RootOk (N + 1) (stk q) h ∧ R q
    · have : ¬ ∀ t ∈ wTabs (N + 1) (stk q) δ, ZeroOnF t acc N :=
        fun hz ↦ hq ⟨hl.le, hz, hRR.1, hRR.2⟩
      push_neg at this
      obtain ⟨t, ht, hnz⟩ := this
      exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.2.1 t ht⟩).trans
        (zeroOnG_escape (g := 0) (by norm_num) t hl hnz)
    · exact zero_bound _ fun c hc ↦ hRR ⟨hc.2.2.2.1, hc.2.2.2.2⟩
  · exact zero_bound _ fun c hc ↦ by
      have := hc.2.1
      rw [List.length_append, List.length_singleton] at this
      omega

/-- A nonzero affine polynomial `(1 + u)·a + u·b` vanishes at an accepted draw with probability at
most `errG g 1`. -/
theorem affine_escape {g : ℕ} (hg : g ≤ 64) {a b : E2} (hab : ¬ (a = 0 ∧ b = 0)) (P : E2 → Prop)
    (hP : ∀ u, P u → (1 + u) * a + u * b = 0) :
    avgE (fun c ↦ indE (powOK g c ∧ P (e2OfE c))) ≤ errG g 1 := by
  have hne : (C a + C (a + b) * X : E2[X]) ≠ 0 := by
    intro he
    have h0 : a = 0 := by have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa using this
    refine hab ⟨h0, ?_⟩
    have := congrArg (AddMonoidAlgebra.coeff · 1) he
    simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, if_false,
      coeff_zero] at this
    rw [h0, zero_add, mul_one] at this
    simpa using this
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
    (sampleG_escape hg hne (q := 0) (natDegree_add_le_of_degree_le
      ((natDegree_C _).trans_le (by norm_num)) ((natDegree_C_mul_le _ _).trans (by simp)))
      (by simp))
  simp only [eval_add, eval_C, eval_mul, eval_X, eval_zero]
  have := hP _ hc.2
  linear_combination this

theorem sum_eq_mul_ite (ρ : List E2) {N : ℕ} (x : E2) :
    ∑ k ∈ range (2 ^ N), eqAtF ρ k * (if k = 0 then x else 0) = eqAtF ρ 0 * x := by
  rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by rw [if_neg hk, mul_zero])
    (fun h0 ↦ absurd (Finset.mem_range.2 (Nat.two_pow_pos N)) h0), if_pos rfl]

theorem oLow_getD (u : E2) (dd : List E2) {m : ℕ} (hm : m < 4) :
    (oLow u dd).getD m 0 = (1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0 := by
  simp [oLow, List.getD_eq_getElem?_getD, hm]

/-- **The draw `u`** escapes at `errG g 1` from a candidate not alive after `ρ`. -/
theorem aliveU_escape {N g : ℕ} (hg : g ≤ 64) (stk : β → Stack) (h : Digest) (R : β → Prop)
    (δ : List K) {ρ : List E2} (hρ : ρ.length = N) (dd : List E2) (q : β)
    (hq : ¬ AliveR (N + 1) stk h R δ ρ q) :
    avgE (fun c ↦ indE (powOK g c ∧ AliveU (N + 1) stk h R δ ρ dd (e2OfE c) q)) ≤ errG g 1 := by
  have zero_bound : ∀ (P : E → Prop), (∀ c, ¬ P c) → avgE (fun c ↦ indE (P c)) ≤ errG g 1 :=
    fun P hP ↦ (avgE_le_of_le fun c ↦ (indE_of_not (hP c)).le).trans zero_le
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  by_cases hW : WireOk (N + 1) (stk q) δ ρ dd ∧ RootOk (N + 1) (stk q) h ∧ R q
  swap
  · exact zero_bound _ fun c hc ↦ hW ⟨hc.2.1, hc.2.2.1, hc.2.2.2.2⟩
  obtain ⟨⟨hWL, hWR⟩, hroot, hR⟩ := hW
  have hN : N + 1 - 1 = N := by omega
  have : ¬ ∀ t ∈ wTabs (N + 1) (stk q) δ, ZeroOnF t ρ N := fun hz ↦
    hq ⟨by rw [hρ]; omega, by rwa [hN], hroot, hR⟩
  push_neg at this
  obtain ⟨t, ht, hnz⟩ := this
  rw [zeroOnF_full _ hρ] at hnz
  set Q := stk q
  rcases mem_wTabs ht with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · -- (W) left
    set S := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * m))
    set D0 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW (N + 1) Q (2 * k) m)
    set D1 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW (N + 1) Q (2 * k + 1) m)
    have hsum : ∑ k ∈ range (2 ^ N), eqAtF ρ k * tabL (N + 1) Q δ m k =
        S + D0 + eqAtF ρ 0 * kF (δ.getD m 0) := by
      simp only [tabL, mul_add, Finset.sum_add_distrib, sum_eq_mul_ite, S, D0]
    have hS : S = dd.getD m 0 + eqAtF ρ 0 * kF (δ.getD m 0) := by
      rw [← hWL m hm, stepMle_rowpt Q hρ (by omega)]
    refine affine_escape hg (a := dd.getD m 0 + D0) (b := dd.getD (4 + m) 0 + D1)
      (fun hab ↦ hnz (by rw [hsum, hS]; linear_combination hab.1 + eqAtF ρ 0 * kF (δ.getD m 0) * h2))
      (fun u ↦ AliveU (N + 1) stk h R δ ρ dd u q) fun u hu ↦ ?_
    have := hu.2.2.1 m hm
    rw [stepMle_cons u hρ, oLow_getD u dd hm] at this
    linear_combination this + ((1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0) * h2
  · -- (W) right
    set S := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * (4 + m)))
    set D0 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW (N + 1) Q (2 * k) m)
    set D1 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW (N + 1) Q (2 * k + 1) m)
    have hsum : ∑ k ∈ range (2 ^ N), eqAtF ρ k * tabR (N + 1) Q m k = S + D1 := by
      simp only [tabR, mul_add, Finset.sum_add_distrib, S, D1]
    have hS : S = dd.getD (4 + m) 0 := by
      rw [← hWR m hm, stepMle_rowpt Q hρ (by omega)]
    refine affine_escape hg (a := dd.getD m 0 + D0) (b := dd.getD (4 + m) 0 + D1)
      (fun hab ↦ hnz (by rw [hsum, hS]; exact hab.2))
      (fun u ↦ AliveU (N + 1) stk h R δ ρ dd u q) fun u hu ↦ ?_
    have := hu.2.2.1 m hm
    rw [stepMle_cons u hρ, oLow_getD u dd hm] at this
    linear_combination this + ((1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0) * h2

end Lvm6.K

end

section
-- Lvm6KEnd
section
-- Lvm6KBits
-- New for lvm6 K1: the input lanes of the tree rows bit by bit (`nodeLanes`, `itemLanes`): input bit `j`
-- is the constant's bit `j` plus slot bit `j − 8` (the tag byte's shift), so a weighted sum of the
-- input bits is `C^t` plus the slot bits weighted by `w_{64o+z+8}` (BLUEPRINT §2.3 step 6, `pw^P`, `pw^L`).

/-!
# The tree rows' input bits

* `lanesU nw W c`: the uniform form of `nodeLanes` (`nw = 8`) and `itemLanes` (`nw = 4`): lane `ℓ` is
  `W (ℓ−1) >>> 56 ^^^ W ℓ <<< 8` on the words present, xor the constants `c ℓ`;
* `sbit_lanesU`: input bit `j < 1600` is `c`'s bit `j` xor slot bit `j − 8` (`8 ≤ j < 8 + 64·nw`);
* **`wsum_node`**, **`wsum_item`**: `Σ_j w_j·bit_j(In) = C^t + Σ_{o<nw} Σ_z w_{64o+z+8}·bit_z(W o)`.
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.KeccakGkr (sbit)
open Lvm.E2V
open Finset

/-! ## Words, bit by bit -/

theorem wb_shl8 (a : UInt64) {z : ℕ} (hz : z < 64) :
    (a <<< 8).toBitVec.getLsbD z = (decide (8 ≤ z) && a.toBitVec.getLsbD (z - 8)) := by
  simp only [UInt64.toBitVec_shiftLeft]
  by_cases h : z < 8
  · simp [h, hz, show ¬ 8 ≤ z by omega]
  · simp [h, hz, show 8 ≤ z by omega]
    exact (BitVec.getLsbD_eq_getElem (by omega)).symm

theorem wb_shr56 (a : UInt64) {z : ℕ} (hz : z < 64) :
    (a >>> 56).toBitVec.getLsbD z = (decide (z < 8) && a.toBitVec.getLsbD (z + 56)) := by
  simp only [UInt64.toBitVec_shiftRight]
  by_cases h : z < 8
  · simp [h, Nat.add_comm]
  · simp [h]
    exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem wb_xor (a b : UInt64) (z : ℕ) :
    (a ^^^ b).toBitVec.getLsbD z = (a.toBitVec.getLsbD z ^^ b.toBitVec.getLsbD z) := by
  rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor]

theorem wb_zero (z : ℕ) : (0 : UInt64).toBitVec.getLsbD z = false := by simp

/-! ## The uniform lanes -/

/-- Lane `ℓ` of a tagged, shifted block of `nw` words with constants `c`. -/
def laneU (nw : ℕ) (W : ℕ → UInt64) (c : ℕ → UInt64) (ℓ : ℕ) : UInt64 :=
  (if 1 ≤ ℓ ∧ ℓ ≤ nw then W (ℓ - 1) >>> 56 else 0) ^^^ (if ℓ < nw then W ℓ <<< 8 else 0) ^^^ c ℓ

/-- The parent constants by lane. -/
def cPl (ℓ : ℕ) : UInt64 :=
  if ℓ = 0 then 0x44 else if ℓ = 8 then 0x100 else if ℓ = 16 then 0x8000000000000000 else 0

/-- The leaf constants by lane. -/
def cLl (ℓ : ℕ) : UInt64 :=
  if ℓ = 0 then 0x48 else if ℓ = 4 then 0x100 else if ℓ = 16 then 0x8000000000000000 else 0

theorem lane_nodeLanes (W : ℕ → UInt64) {ℓ : ℕ} (hℓ : ℓ < 25) :
    Keccak.lane (Lvm6.nodeLanes W (fun m ↦ W (4 + m))) ℓ = laneU 8 W cPl ℓ := by
  interval_cases ℓ <;> simp [Lvm6.nodeLanes, Keccak.lane, laneU, cPl] <;> rw [UInt64.xor_comm]

theorem lane_itemLanes (W : ℕ → UInt64) {ℓ : ℕ} (hℓ : ℓ < 25) :
    Keccak.lane (Lvm6.itemLanes W) ℓ = laneU 4 W cLl ℓ := by
  interval_cases ℓ <;> simp [Lvm6.itemLanes, Keccak.lane, laneU, cLl] <;> rw [UInt64.xor_comm]

/-- Slot bit `i` of the words `W`: bit `i mod 64` of word `i / 64`. -/
def wbit (W : ℕ → UInt64) (i : ℕ) : Bool := (W (i / 64)).toBitVec.getLsbD (i % 64)

/-- **An input bit**: the constant's bit, xor slot bit `j − 8` inside the block. -/
theorem sbit_laneU {nw : ℕ} (W : ℕ → UInt64) (c : ℕ → UInt64) {a : KeccakState}
    (ha : ∀ ℓ < 25, Keccak.lane a ℓ = laneU nw W c ℓ) {j : ℕ} (hj : j < 1600) :
    sbit a j = ((c (j / 64)).toBitVec.getLsbD (j % 64) ^^
      (decide (8 ≤ j ∧ j < 8 + 64 * nw) && wbit W (j - 8))) := by
  have hz : j % 64 < 64 := Nat.mod_lt _ (by norm_num)
  rw [sbit, ha _ (by omega), laneU, wb_xor, wb_xor]
  have hA : (if 1 ≤ j / 64 ∧ j / 64 ≤ nw then W (j / 64 - 1) >>> 56 else 0).toBitVec.getLsbD (j % 64) =
      (decide (j % 64 < 8 ∧ 1 ≤ j / 64 ∧ j / 64 ≤ nw) && wbit W (j - 8)) := by
    split_ifs with h
    · rw [wb_shr56 _ hz]
      by_cases h8 : j % 64 < 8
      · have e1 : (j - 8) / 64 = j / 64 - 1 := by omega
        have e2 : (j - 8) % 64 = j % 64 + 56 := by omega
        simp [h8, h, wbit, e1, e2]
      · simp [h8]
    · simp only [wb_zero]
      by_cases h' : j % 64 < 8 ∧ 1 ≤ j / 64 ∧ j / 64 ≤ nw
      · exact absurd ⟨h'.2.1, h'.2.2⟩ h
      · simp [h']
  have hB : (if j / 64 < nw then W (j / 64) <<< 8 else 0).toBitVec.getLsbD (j % 64) =
      (decide (8 ≤ j % 64 ∧ j / 64 < nw) && wbit W (j - 8)) := by
    split_ifs with h
    · rw [wb_shl8 _ hz]
      by_cases h8 : 8 ≤ j % 64
      · have e1 : (j - 8) / 64 = j / 64 := by omega
        have e2 : (j - 8) % 64 = j % 64 - 8 := by omega
        simp [h8, h, wbit, e1, e2]
      · simp [h8]
    · simp only [wb_zero]
      by_cases h' : 8 ≤ j % 64 ∧ j / 64 < nw
      · exact absurd h'.2 h
      · simp [h']
  rw [hA, hB]
  have hr : (8 ≤ j ∧ j < 8 + 64 * nw) ↔
      ((j % 64 < 8 ∧ 1 ≤ j / 64 ∧ j / 64 ≤ nw) ∨ (8 ≤ j % 64 ∧ j / 64 < nw)) := by omega
  by_cases h1 : j % 64 < 8 ∧ 1 ≤ j / 64 ∧ j / 64 ≤ nw
  · have h2 : ¬ (8 ≤ j % 64 ∧ j / 64 < nw) := by omega
    simp [h1, h2, hr.2 (Or.inl h1), Bool.xor_comm, Bool.xor_assoc]
  · by_cases h2 : 8 ≤ j % 64 ∧ j / 64 < nw
    · simp [h1, h2, hr.2 (Or.inr h2), Bool.xor_comm]
    · have h3 : ¬ (8 ≤ j ∧ j < 8 + 64 * nw) := fun h ↦ (hr.1 h).elim h1 h2
      simp [h1, h2, h3]

/-! ## The constants' bits -/

theorem bit_0x44 {z : ℕ} (hz : z < 64) :
    ((0x44 : UInt64)).toBitVec.getLsbD z = decide (z = 2 ∨ z = 6) := by
  interval_cases z <;> rfl

theorem bit_0x48 {z : ℕ} (hz : z < 64) :
    ((0x48 : UInt64)).toBitVec.getLsbD z = decide (z = 3 ∨ z = 6) := by
  interval_cases z <;> rfl

theorem bit_0x100 {z : ℕ} (hz : z < 64) : ((0x100 : UInt64)).toBitVec.getLsbD z = decide (z = 8) := by
  interval_cases z <;> rfl

theorem bit_0x80 {z : ℕ} (hz : z < 64) :
    ((0x8000000000000000 : UInt64)).toBitVec.getLsbD z = decide (z = 63) := by
  interval_cases z <;> rfl

theorem cPl_bit {j : ℕ} (hj : j < 1600) :
    (cPl (j / 64)).toBitVec.getLsbD (j % 64) = decide (j ∈ cPbits) := by
  have hz : j % 64 < 64 := Nat.mod_lt _ (by norm_num)
  simp only [cPl, cPbits, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs with h0 h8 h16
  · rw [bit_0x44 hz]; congr 1; apply propext; omega
  · rw [bit_0x100 hz]; congr 1; apply propext; omega
  · rw [bit_0x80 hz]; congr 1; apply propext; omega
  · rw [wb_zero]; symm; simp only [decide_eq_false_iff_not]; omega

theorem cLl_bit {j : ℕ} (hj : j < 1600) :
    (cLl (j / 64)).toBitVec.getLsbD (j % 64) = decide (j ∈ cLbits) := by
  have hz : j % 64 < 64 := Nat.mod_lt _ (by norm_num)
  simp only [cLl, cLbits, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs with h0 h8 h16
  · rw [bit_0x48 hz]; congr 1; apply propext; omega
  · rw [bit_0x100 hz]; congr 1; apply propext; omega
  · rw [bit_0x80 hz]; congr 1; apply propext; omega
  · rw [wb_zero]; symm; simp only [decide_eq_false_iff_not]; omega

/-! ## Weighted sums of the input bits -/

variable {F : Type} [Field F] [CharP F 2]

/-- `C^t = Σ_j w_j` over the set bits (`cW` over any field). -/
def cW' (w : List F) (bits : List ℕ) : F := (bits.map fun j ↦ w.getD j 0).sum

theorem cW_eq (w : List E2) (bits : List ℕ) : cW w bits = cW' w bits := rfl

/-- The constants' share: `Σ_j w_j·[j ∈ bits]` over four distinct bits below 1600. -/
theorem wsum_const (w : List F) {a b c d : ℕ} (hd : [a, b, c, d].Nodup) (ha : a < 1600)
    (hb : b < 1600) (hc : c < 1600) (hd' : d < 1600) :
    ∑ j ∈ range 1600, w.getD j 0 * bitF (decide (j ∈ [a, b, c, d])) =
      ([a, b, c, d].map fun j ↦ w.getD j 0).sum := by
  classical
  have e : ∀ j, w.getD j 0 * bitF (decide (j ∈ [a, b, c, d])) =
      if j ∈ [a, b, c, d].toFinset then w.getD j 0 else 0 := by
    intro j
    by_cases h : j ∈ [a, b, c, d]
    · rw [if_pos (List.mem_toFinset.2 h), decide_eq_true h, bitF_true, mul_one]
    · rw [if_neg (fun h' ↦ h (List.mem_toFinset.1 h')), decide_eq_false h, bitF_false, mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (fun x hx ↦ by
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [Finset.mem_range]; omega),
    List.sum_toFinset _ hd]

omit [CharP F 2] in
/-- The slot bits' share: `Σ_j w_j·[8 ≤ j < 8 + 64·nw]·bit(j − 8) = Σ_{o<nw} Σ_z w_{64o+z+8}·bit_z(W o)`. -/
theorem wsum_slots (w : List F) {nw : ℕ} (hnw : 8 + 64 * nw ≤ 1600) (W : ℕ → UInt64) :
    ∑ j ∈ range 1600, w.getD j 0 * bitF (decide (8 ≤ j ∧ j < 8 + 64 * nw) && wbit W (j - 8)) =
      ∑ o ∈ range nw, ∑ z ∈ range 64, w.getD (64 * o + z + 8) 0 * bitF ((W o).toBitVec.getLsbD z) := by
  obtain ⟨m, hm⟩ : ∃ m, 1600 = 8 + (64 * nw + m) := ⟨1600 - 8 - 64 * nw, by omega⟩
  rw [hm, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ j ∈ range 8, w.getD j 0 * bitF (decide (8 ≤ j ∧ j < 8 + 64 * nw) && wbit W (j - 8)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.1 hj
      simp [show ¬ 8 ≤ j by omega]
  have h3 : ∑ j ∈ range m, w.getD (8 + (64 * nw + j)) 0 * bitF (decide (8 ≤ 8 + (64 * nw + j) ∧
      8 + (64 * nw + j) < 8 + 64 * nw) && wbit W (8 + (64 * nw + j) - 8)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [h1, h3, zero_add, add_zero, mul_comm 64 nw, sum_range_mulK]
  refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have e1 : (64 * o + z) / 64 = o := by omega
  have e2 : (64 * o + z) % 64 = z := by omega
  have hlt : 64 * o + z < 64 * nw := by
    have := Finset.mem_range.1 ‹o ∈ range nw›; nlinarith
  rw [show 8 + (64 * o + z) = 64 * o + z + 8 by omega]
  simp [wbit, e1, e2, show 64 * o + z + 8 < 8 + nw * 64 by omega]

/-- **The parent rows' input**: `Σ_j w_j·bit_j(nodeLanes) = C^P + Σ_{o<8} Σ_z w_{64o+z+8}·bit_z(W o)`. -/
theorem wsum_node (w : List F) (W : ℕ → UInt64) :
    ∑ j ∈ range 1600, w.getD j 0 * bitF (sbit (Lvm6.nodeLanes W (fun m ↦ W (4 + m))) j) =
      cW' w cPbits + ∑ o ∈ range 8, ∑ z ∈ range 64,
        w.getD (64 * o + z + 8) 0 * bitF ((W o).toBitVec.getLsbD z) := by
  have e : ∀ j ∈ range 1600, w.getD j 0 * bitF (sbit (Lvm6.nodeLanes W (fun m ↦ W (4 + m))) j) =
      w.getD j 0 * bitF (decide (j ∈ cPbits)) +
        w.getD j 0 * bitF (decide (8 ≤ j ∧ j < 8 + 64 * 8) && wbit W (j - 8)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [sbit_laneU W cPl (fun ℓ hℓ ↦ lane_nodeLanes W hℓ) hj', cPl_bit hj', bitF_xor, mul_add]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, wsum_slots w (by norm_num) W, cPbits,
    wsum_const w (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rfl

/-- **The leaf rows' input**: `Σ_j w_j·bit_j(itemLanes) = C^L + Σ_{o<4} Σ_z w_{64o+z+8}·bit_z(W o)`. -/
theorem wsum_item (w : List F) (W : ℕ → UInt64) :
    ∑ j ∈ range 1600, w.getD j 0 * bitF (sbit (Lvm6.itemLanes W) j) =
      cW' w cLbits + ∑ o ∈ range 4, ∑ z ∈ range 64,
        w.getD (64 * o + z + 8) 0 * bitF ((W o).toBitVec.getLsbD z) := by
  have e : ∀ j ∈ range 1600, w.getD j 0 * bitF (sbit (Lvm6.itemLanes W) j) =
      w.getD j 0 * bitF (decide (j ∈ cLbits)) +
        w.getD j 0 * bitF (decide (8 ≤ j ∧ j < 8 + 64 * 4) && wbit W (j - 8)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [sbit_laneU W cLl (fun ℓ hℓ ↦ lane_itemLanes W hℓ) hj', cLl_bit hj', bitF_xor, mul_add]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, wsum_slots w (by norm_num) W, cLbits,
    wsum_const w (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rfl

end Lvm6.K

end

-- New for lvm6 (Strike 2B-RMFE): zero-midstate `16:1` packed RMFE row 10 of `FORMAT6.md` §6.2
-- (`treeEnd6`, `Shape.tape`, `D = 24, S = 1`): constants off the claim, 8 plain rounds (4 low row
-- bits + top row bit + 3 slot bits for slots `0..7`), 64 slices, final check with `μ̃ · treeWt`;
-- slice point `ϱ.take 4 ++ claim.point.take P ++ ϱ.drop 4 ++ [0]` on `M = P + 9 = κ + 4`.

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (Shape statesOfS stAt sbit)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## The tree inputs' bits -/

/-- Bit `z` of the stack's word `y`, in `E2`. -/
def cb (q : Stack) (z y : ℕ) : E2 := bitF ((q y).toBitVec.getLsbD z)

/-- The byte shift's pull-back is `w_{64o+z+8}` in both branches (`z < 64`). -/
theorem shW_eq (w : List E2) (o : ℕ) {z : ℕ} (hz : z < 64) : shW w o z = w.getD (64 * o + z + 8) 0 := by
  unfold shW
  split_ifs with h
  · rfl
  · congr 1; omega

/-- The input-map weight of the top half `t` (`pw^P` for `t = 0`, `pw^L` for `t = 1`). -/
def pwT (w : List E2) (t o z : ℕ) : E2 := if t = 0 then pwP w o z else pwL w o z

theorem pwT_zero (w : List E2) : pwT w 0 = pwP w := by funext o z; simp [pwT]
theorem pwT_one (w : List E2) : pwT w 1 = pwL w := by funext o z; simp [pwT]

/-- The input constant of the top half `t`. -/
def cT (w : List E2) (t : ℕ) : E2 := if t = 0 then cW w cPbits else cW w cLbits

/-- The weighted input bits of row `x`. -/
def Gs (κ : ℕ) (q : Stack) (w : List E2) (x : ℕ) : E2 :=
  ∑ j ∈ range 1600, w.getD j 0 * bitF (sbit (inTree κ q x) j)

/-- The top-half bit of row `x` (`0` on parent rows `x < 2^N`, `1` on leaf rows). -/
def tOf (N x : ℕ) : ℕ := if x < 2 ^ N then 0 else 1

/-- Row `x`'s slot bits weighted by `pwT` over slots `0..7`. -/
def Hx (N : ℕ) (q : Stack) (w : List E2) (t x : ℕ) : E2 :=
  ∑ o ∈ range 8, ∑ z ∈ range 64, pwT w t o z * cb q z (x + 2 ^ (N + 1) * o)

/-- The input map: the constant `C^t` plus the slot bits under `pw^t` (`slots 0..7`). -/
theorem Gs_eq (N : ℕ) (q : Stack) (w : List E2) (x : ℕ) :
    Gs (N + 1) q w x = cT w (tOf N x) + Hx N q w (tOf N x) x := by
  rw [Gs, inTree, Nat.add_sub_cancel, Hx, tOf]
  by_cases hx : x < 2 ^ N
  · rw [ite_eq_left hx, ite_eq_left hx, cT, pwT_zero, ite_eq_left rfl]
    have e : wordsAt (N + 1) q x 4 = fun m ↦ wordsAt (N + 1) q x 0 (4 + m) := by
      funext m; simp only [wordsAt, Nat.zero_add]
    rw [e]
    refine (wsum_node w (wordsAt (N + 1) q x 0)).trans (congrArg (cW w cPbits + ·) ?_)
    refine Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    rw [pwP, ite_eq_left (Finset.mem_range.1 ho), shW_eq _ _ (Finset.mem_range.1 hz)]
    simp only [cb, wordsAt, Nat.zero_add]
    rfl
  · rw [ite_eq_right hx, ite_eq_right hx, cT, pwT_one, ite_eq_right one_ne_zero]
    refine (wsum_item w (wordsAt (N + 1) q x 0)).trans (congrArg (cW w cLbits + ·) ?_)
    rw [show (8 : ℕ) = 4 + 4 from rfl, Finset.sum_range_add]
    have hhi : ∑ o ∈ range 4, ∑ z ∈ range 64, pwL w (4 + o) z * cb q z (x + 2 ^ (N + 1) * (4 + o)) = 0 :=
      Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun z _ ↦ by
        rw [pwL, ite_eq_right (by omega), zero_mul]
    rw [hhi, add_zero]
    refine Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    rw [pwL, ite_eq_left (Finset.mem_range.1 ho), shW_eq _ _ (Finset.mem_range.1 hz)]
    simp only [cb, wordsAt, Nat.zero_add]
    rfl

/-! ## Sums -/

theorem list_sum_getD : ∀ l : List E2, l.sum = ∑ i ∈ range l.length, l.getD i 0
  | [] => by simp
  | a :: l => by
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', list_sum_getD l]
    simp [add_comm]

/-- A point `a ++ [e] ++ s` splits the index into `x + 2^α·t + 2^(α+1)·o`. -/
theorem split3 {α : ℕ} (a : List E2) (ha : a.length = α) (e : E2) (s : List E2) (G : ℕ → E2) :
    ∑ n ∈ range (2 ^ (α + 1 + s.length)), eqAtF (a ++ [e] ++ s) n * G n =
      ∑ o ∈ range (2 ^ s.length), eqAtF s o * ∑ t ∈ range 2, eqAtF [e] t *
        ∑ x ∈ range (2 ^ α), eqAtF a x * G (x + 2 ^ α * t + 2 ^ (α + 1) * o) := by
  have h1 : (a ++ [e]).length = α + 1 := by simp [ha]
  rw [col_splitF h1]
  refine Finset.sum_congr rfl fun o _ ↦ congrArg _ ?_
  exact col_splitF (s := [e]) ha (fun x ↦ G (x + 2 ^ (α + 1) * o))

theorem sum_two (f : ℕ → E2) : ∑ t ∈ range 2, f t = f 0 + f 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]

theorem eq1_zero (r : E2) : eqAtF [r] 0 = 1 + r := by simp [eqAtF]
theorem eq1_one (r : E2) : eqAtF [r] 1 = r := by simp [eqAtF]

/-! ## The claim side (`Shape.tape`, `P` middle row bits, `κ = P + 5`) -/

/-- The claim's sum without the constants, over `(t, y, i)` (`x = i + 16·y + 2^(P+4)·t`). -/
def Tsum (P : ℕ) (q : Stack) (rm : List E2) (rt : E2) (mu w : List E2) : E2 :=
  ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
    ∑ i ∈ range 16, mu.getD i 0 * Hx (P + 4) q w t (i + 16 * y + 2 ^ (P + 4) * t)

theorem tOf_idx {P i y t : ℕ} (hi : i < 16) (hy : y < 2 ^ P) (ht : t < 2) :
    tOf (P + 4) (i + 16 * y + 2 ^ (P + 4) * t) = t := by
  have e : 2 ^ (P + 4) = 16 * 2 ^ P := by rw [show P + 4 = 4 + P by ring, pow_add]; rfl
  rw [tOf, e]
  interval_cases t
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]

/-- **The claim at depth 24 on the tree inputs** (`Shape.tape`): the constants' share plus `Tsum`. -/
theorem claimSum_tree {P : ℕ} (q : Stack) (rm : List E2) (hrm : rm.length = P) (rt : E2)
    {mu : List E2} (hmu : mu.length = 16) (w : List E2) :
    claimSumF (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P (rm ++ [rt]) mu w =
      sumF mu * ((1 + rt) * cW w cPbits + rt * cW w cLbits) + Tsum P q rm rt mu w := by
  have hs := col_splitF (s := [rt]) hrm (fun z ↦ ∑ i ∈ range 16, mu.getD i 0 *
    ∑ j ∈ range 1600, w.getD j 0 * bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P z i j))
  simp only [List.length_singleton, pow_one] at hs
  rw [claimSumF, hs]
  have hG : ∀ t ∈ range 2, ∀ y ∈ range (2 ^ P), ∀ i ∈ range 16,
      ∑ j ∈ range 1600, w.getD j 0 *
          bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P (y + 2 ^ P * t) i j) =
        cT w t + Hx (P + 4) q w t (i + 16 * y + 2 ^ (P + 4) * t) := by
    intro t ht y hy i hi
    have hidx : i + 16 * (y + 2 ^ P * t) = i + 16 * y + 2 ^ (P + 4) * t := by
      rw [show P + 4 = 4 + P by ring, pow_add]; ring
    have heq : (∑ j ∈ range 1600, w.getD j 0 *
        bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P (y + 2 ^ P * t) i j)) =
        Gs (P + 4 + 1) q w (i + 16 * y + 2 ^ (P + 4) * t) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [stAt_statesOfS_tape, Nat.sub_self, hidx]
      rfl
    rw [heq, Gs_eq, tOf_idx (Finset.mem_range.1 hi) (Finset.mem_range.1 hy) (Finset.mem_range.1 ht)]
  have hstep : ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
      ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
        bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P (y + 2 ^ P * t) i j) =
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
        ∑ i ∈ range 16, mu.getD i 0 * (cT w t + Hx (P + 4) q w t (i + 16 * y + 2 ^ (P + 4) * t)) :=
    Finset.sum_congr rfl fun t ht ↦ congrArg _ (Finset.sum_congr rfl fun y hy ↦
      congrArg _ (Finset.sum_congr rfl fun i hi ↦ congrArg _ (hG t ht y hy i hi)))
  rw [hstep]
  have hsplit : ∀ (c : ℕ → E2) (H : ℕ → ℕ → ℕ → E2),
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
        ∑ i ∈ range 16, mu.getD i 0 * (c t + H t y i) =
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
        ∑ i ∈ range 16, mu.getD i 0 * c t +
      ∑ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
        ∑ i ∈ range 16, mu.getD i 0 * H t y i := by
    intro c H
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit (fun t ↦ cT w t) (fun t y i ↦ Hx (P + 4) q w t (i + 16 * y + 2 ^ (P + 4) * t)), Tsum]
  refine congrArg (· + _) ?_
  have hsy := sum_eqAtF rm
  rw [hrm] at hsy
  have hk : ∀ t ∈ range 2, eqAtF [rt] t * ∑ y ∈ range (2 ^ P), eqAtF rm y *
      ∑ i ∈ range 16, mu.getD i 0 * cT w t = eqAtF [rt] t * (cT w t * mu.sum) := by
    intro t _
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsy, one_mul, list_sum_getD, hmu]
    ring
  rw [Finset.sum_congr rfl hk, sum_two, eq1_zero, eq1_one, cT, cT, ite_eq_left rfl,
    ite_eq_right one_ne_zero, sumF_eq_sum]
  ring

/-! ## The sumcheck family (8 variables: 4 low row bits + top row bit + 3 slot bits) -/

/-- The weight of slice `z` at the sumcheck index `n = i + 16·t + 32·o` (`i < 16`, `t < 2`, `o < 8`). -/
def aE (rt : E2) (mu w : List E2) (z n : ℕ) : E2 :=
  mu.getD (n % 16) 0 * eqAtF [rt] (n / 16 % 2) * pwT w (n / 16 % 2) (n / 32) z

/-- Slice `z` at the sumcheck index `n = i + 16·t + 32·o`, the middle row bits bound to `rm`. -/
def bE (P : ℕ) (q : Stack) (rm : List E2) (z n : ℕ) : E2 :=
  ∑ y ∈ range (2 ^ P), eqAtF rm y *
    cb q z (n % 16 + 16 * y + 2 ^ (P + 4) * (n / 16 % 2) + 2 ^ (P + 5) * (n / 32))

/-- **The input end's sumcheck family** over 8 variables (4 low row bits, top row bit, 3 slot bits). -/
def FeF (P : ℕ) (q : Stack) (rm : List E2) (rt : E2) (mu w : List E2) (acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ ∑ z ∈ range 64, (∑ n ∈ range (2 ^ 8), eqAtF pt n * aE rt mu w z n) *
    ∑ n ∈ range (2 ^ 8), eqAtF pt n * bE P q rm z n) 8 acc

/-- The family has degree 2 in each variable. -/
theorem FeF_plain {β : Type} (P : ℕ) (stk : β → Stack) (rm : List E2) (rt : E2) (mu w : List E2) :
    PlainFamilyF (fun q acc ↦ FeF P (stk q) rm rt mu w acc) 2 8 :=
  cube_plainFamilyF (fun q pt ↦ ∑ z ∈ range 64,
      (∑ n ∈ range (2 ^ 8), eqAtF pt n * aE rt mu w z n) *
        ∑ n ∈ range (2 ^ 8), eqAtF pt n * bE P (stk q) rm z n) 8
    fun _ pre post ↦ PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ _ _ pre post

/-- The 8 sumcheck variables as `i + 16·t + 32·o`. -/
theorem sum8 (G : ℕ → E2) : ∑ u ∈ range (2 ^ 8), G u =
    ∑ o ∈ range 8, ∑ t ∈ range 2, ∑ i ∈ range 16, G (i + 16 * t + 32 * o) := by
  rw [show 2 ^ 8 = 32 * 8 from rfl, sum_range_mulW]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [show 32 = 16 * 2 from rfl, sum_range_mulW]

theorem idx8 {i t : ℕ} (o : ℕ) (hi : i < 16) (ht : t < 2) :
    (i + 16 * t + 32 * o) % 16 = i ∧ (i + 16 * t + 32 * o) / 16 % 2 = t ∧
      (i + 16 * t + 32 * o) / 32 = o :=
  ⟨by omega, by omega, by omega⟩

/-- Reordering five nested sums. -/
theorem perm5 (g : ℕ → ℕ → ℕ → ℕ → ℕ → E2) (A B C D E : Finset ℕ) :
    ∑ o ∈ D, ∑ t ∈ A, ∑ i ∈ C, ∑ z ∈ E, ∑ y ∈ B, g t y i o z =
      ∑ t ∈ A, ∑ y ∈ B, ∑ i ∈ C, ∑ o ∈ D, ∑ z ∈ E, g t y i o z := by
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
  have h1 : ∀ o i, ∑ z ∈ E, ∑ y ∈ B, g t y i o z = ∑ y ∈ B, ∑ z ∈ E, g t y i o z :=
    fun _ _ ↦ Finset.sum_comm
  simp only [h1]
  refine Finset.sum_comm.trans ?_
  have h2 : ∀ i, ∑ o ∈ D, ∑ y ∈ B, ∑ z ∈ E, g t y i o z = ∑ y ∈ B, ∑ o ∈ D, ∑ z ∈ E, g t y i o z :=
    fun _ ↦ Finset.sum_comm
  simp only [h2]
  exact Finset.sum_comm

/-- **Before the rounds**: the family's sum over the cube is `Tsum`. -/
theorem FeF_nil (P : ℕ) (q : Stack) (rm : List E2) (rt : E2) (mu w : List E2) :
    FeF P q rm rt mu w [] = Tsum P q rm rt mu w := by
  rw [FeF, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 8), ∑ z ∈ range 64,
      (∑ n ∈ range (2 ^ 8), eqAtF (bitsF u 8) n * aE rt mu w z n) *
        ∑ n ∈ range (2 ^ 8), eqAtF (bitsF u 8) n * bE P q rm z n =
      ∑ z ∈ range 64, aE rt mu w z u * bE P q rm z u := fun u hu ↦
    Finset.sum_congr rfl fun z _ ↦ by
      rw [sum_eqAtF_bitsF (Finset.mem_range.1 hu), sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu, sum8]
  have hab : ∀ o ∈ range 8, ∀ t ∈ range 2, ∀ i ∈ range 16,
      ∑ z ∈ range 64, aE rt mu w z (i + 16 * t + 32 * o) * bE P q rm z (i + 16 * t + 32 * o) =
      ∑ z ∈ range 64, ∑ y ∈ range (2 ^ P), eqAtF [rt] t * (eqAtF rm y * (mu.getD i 0 *
        (pwT w t o z * cb q z (i + 16 * y + 2 ^ (P + 4) * t + 2 ^ (P + 5) * o)))) := by
    intro o _ t ht i hi
    obtain ⟨e1, e2, e3⟩ := idx8 o (Finset.mem_range.1 hi) (Finset.mem_range.1 ht)
    simp only [aE, bE, e1, e2, e3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun t ht ↦
    Finset.sum_congr rfl fun i hi ↦ hab o ho t ht i hi, perm5]
  simp only [Tsum, Hx, Finset.mul_sum]

/-! ## At the last point -/

/-- The last point as `(ϱ_low, ϱ_top, ϱ_slot)`. -/
theorem rho_split {ϱ : List E2} (hϱ : ϱ.length = 8) : ϱ = ϱ.take 4 ++ [ϱ.getD 4 0] ++ ϱ.drop 5 := by
  match ϱ, hϱ with
  | _ :: _ :: _ :: _ :: _ :: _, _ => rfl

theorem rho_drop4 {ϱ : List E2} (hϱ : ϱ.length = 8) : ϱ.drop 4 = [ϱ.getD 4 0] ++ ϱ.drop 5 := by
  match ϱ, hϱ with
  | _ :: _ :: _ :: _ :: _ :: _, _ => rfl

theorem split_rho {ϱ : List E2} (hϱ : ϱ.length = 8) (G : ℕ → E2) :
    ∑ n ∈ range (2 ^ 8), eqAtF ϱ n * G n =
      ∑ o ∈ range 8, eqAtF (ϱ.drop 5) o * ∑ t ∈ range 2, eqAtF [ϱ.getD 4 0] t *
        ∑ x ∈ range 16, eqAtF (ϱ.take 4) x * G (x + 16 * t + 32 * o) := by
  have h4 : (ϱ.take 4).length = 4 := by simp [hϱ]
  have h3 : (ϱ.drop 5).length = 3 := by simp [hϱ]
  have hs := split3 (ϱ.take 4) h4 (ϱ.getD 4 0) (ϱ.drop 5) G
  rw [← rho_split hϱ, h3] at hs
  exact hs

/-- **The weights at the last point** are the verifier's `μ̃ · treeWt`. -/
theorem aE_full {ϱ : List E2} (hϱ : ϱ.length = 8) (rt : E2) (mu w : List E2) (z : ℕ) :
    ∑ n ∈ range (2 ^ 8), eqAtF ϱ n * aE rt mu w z n =
      MuTF mu (ϱ.take 4) * treeWt rt (ϱ.getD 4 0) w (ϱ.drop 5) z := by
  rw [split_rho hϱ]
  have hin : ∀ o t, t < 2 → ∑ x ∈ range 16, eqAtF (ϱ.take 4) x * aE rt mu w z (x + 16 * t + 32 * o) =
      eqAtF [rt] t * pwT w t o z * MuTF mu (ϱ.take 4) := by
    intro o t ht
    rw [MuTF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨e1, e2, e3⟩ := idx8 o (Finset.mem_range.1 hx) ht
    rw [aE, e1, e2, e3]
    ring
  rw [Finset.sum_congr rfl fun o _ ↦ congrArg _ (Finset.sum_congr rfl fun t ht ↦
    congrArg _ (hin o t (Finset.mem_range.1 ht)))]
  rw [treeWt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [sum_two, eq1_zero, eq1_one, eq1_zero, eq1_one, pwT_zero, pwT_one]
  ring

/-- **The slices at the last point**: slice `z` at `ϱ.take 4 ++ rm ++ ϱ.drop 4 ++ [0]` on `M = P + 9`. -/
theorem bE_full {P : ℕ} (q : Stack) {rm : List E2} (hrm : rm.length = P)
    {ϱ : List E2} (hϱ : ϱ.length = 8) (z : ℕ) :
    ∑ n ∈ range (2 ^ 8), eqAtF ϱ n * bE P q rm z n =
      ∑ x ∈ range (2 ^ (P + 5 + 4)), eqAtF (ϱ.take 4 ++ rm ++ ϱ.drop 4 ++ [0]) x *
        bitF ((q x).toBitVec.getLsbD z) := by
  have hlen : (ϱ.take 4 ++ rm ++ ϱ.drop 4).length = P + 8 := by simp [hrm, hϱ]; omega
  rw [show P + 5 + 4 = (P + 8) + 1 by omega, sum_eqAtF_append_zero hlen]
  have h4 : (ϱ.take 4).length = 4 := by simp [hϱ]
  have h3 : (ϱ.drop 5).length = 3 := by simp [hϱ]
  have h4m : (ϱ.take 4 ++ rm).length = 4 + P := by simp [hϱ, hrm]
  have hs2 := split3 (ϱ.take 4 ++ rm) h4m (ϱ.getD 4 0) (ϱ.drop 5) (cb q z)
  rw [h3, show 4 + P + 1 + 3 = P + 8 by ring] at hs2
  have hpt : ϱ.take 4 ++ rm ++ ϱ.drop 4 = ϱ.take 4 ++ rm ++ [ϱ.getD 4 0] ++ ϱ.drop 5 := by
    simp only [rho_drop4 hϱ, List.append_assoc]
  show _ = ∑ x ∈ range (2 ^ (P + 8)), eqAtF (ϱ.take 4 ++ rm ++ ϱ.drop 4) x * cb q z x
  rw [hpt, hs2, split_rho hϱ]
  refine Finset.sum_congr rfl fun o _ ↦ congrArg _ (Finset.sum_congr rfl fun t ht ↦ congrArg _ ?_)
  have hc := col_splitF (s := rm) h4 (fun x ↦ cb q z (x + 2 ^ (4 + P) * t + 2 ^ (4 + P + 1) * o))
  rw [hrm] at hc
  rw [hc]
  simp only [bE, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨e1, e2, e3⟩ := idx8 o (Finset.mem_range.1 hx) (Finset.mem_range.1 ht)
  rw [e1, e2, e3]
  have ex : x + 16 * y + 2 ^ (P + 4) * t + 2 ^ (P + 5) * o =
      x + 2 ^ 4 * y + 2 ^ (4 + P) * t + 2 ^ (4 + P + 1) * o := by
    rw [show P + 4 = 4 + P by ring, show P + 5 = 4 + P + 1 by ring]; rfl
  rw [ex]
  ring

/-! ## The two ends of the rounds -/

theorem take_succ_getD (l : List E2) {n : ℕ} (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  rfl

/-- The claim's point as `(r_mid, r_top)`. -/
theorem point_split {P : ℕ} {l : List E2} (hl : l.length = P + 1) :
    l = l.take P ++ [l.getD P 0] := by
  have h1 : l.take (P + 1) = l := List.take_of_length_le (by omega)
  rw [take_succ_getD l (by omega)] at h1
  exact h1.symm

/-- **The rounds' first claim**: if `value'` is the family's sum, the claim holds. -/
theorem claimTrue_of_treeV' {P : ℕ} (q : Stack) (claim : KClaim E2)
    (hshape : ClaimShapeF P claim)
    (h : treeV' (P + 5) claim =
      FeF P q (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights []) :
    ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P claim := by
  have hm : (claim.point.take P).length = P := by simp [hshape.2.1]
  have hcs := claimSum_tree q _ hm (claim.point.getD P 0) hshape.1 claim.weights
  rw [← point_split hshape.2.1] at hcs
  rw [FeF_nil, treeV', Nat.add_sub_cancel] at h
  rw [ClaimTrueF, hcs, ← h]
  have h2 := CharTwo.add_self_eq_zero (sumF claim.mu *
    ((1 + claim.point.getD P 0) * cW claim.weights cPbits +
      claim.point.getD P 0 * cW claim.weights cLbits))
  calc claim.value
      = claim.value + (sumF claim.mu * ((1 + claim.point.getD P 0) * cW claim.weights cPbits +
          claim.point.getD P 0 * cW claim.weights cLbits) +
        sumF claim.mu * ((1 + claim.point.getD P 0) * cW claim.weights cPbits +
          claim.point.getD P 0 * cW claim.weights cLbits)) := by rw [h2, add_zero]
    _ = _ := by ring

/-- **The final check**: with true slices at the slice point, the check gives the family at `ϱ`. -/
theorem final_tree {P : ℕ} (q : Stack) (claim : KClaim E2)
    (hshape : ClaimShapeF P claim) {ϱ s : List E2} (hϱ : ϱ.length = 8) (value : E2)
    (hs : SlicesTrue6 (P + 5 + 4) q (ϱ.take 4 ++ claim.point.take P ++ ϱ.drop 4 ++ [0]) s)
    (hc : multilinearEvalF claim.mu (ϱ.take 4) * ∑ z ∈ range 64, treeWt (claim.point.getD P 0)
      (ϱ.getD 4 0) claim.weights (ϱ.drop 5) z * s.getD z 0 = value) :
    value = FeF P q (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights ϱ := by
  have hrm : (claim.point.take P).length = P := by simp [hshape.2.1]
  rw [← hc, FeF, cubeSumF_full _ hϱ, multilinearEvalF_mu hshape.1 (by simp [hϱ]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [aE_full hϱ, bE_full q hrm hϱ, hs.2.2 z (Finset.mem_range.1 hz)]
  ring

/-! ## The input end in the doom calculus -/

/-- **Row 10 of the tree batch** (`treeEnd6`, `Shape.tape` `16:1` RMFE): from doom of the claim at
depth 24 on the tree inputs `inTree` to doom of the 64 slice claims at
`ϱ.take 4 ++ claim.point.take P ++ ϱ.drop 4 ++ [0]`. -/
noncomputable def treeEndSpec {β : Type} {C : List Ev → Set β} [Finite β] (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (stk : β → Stack) (P : ℕ)
    (claim : KClaim E2) (hshape : ClaimShapeF P claim) {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (treeEnd6 (P + 5) claim)
      (Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) (stk q) x) 24) P claim ∧ R q))
      (fun en hist ↦ en.ϱ.length = 8 ∧ en.pt.length = P + 5 + 4 ∧ en.s.length = 64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (P + 5 + 4) (stk q) en.pt en.s ∧ R q) hist) εS 0 T :=
  ((sumcheckGSpec (T := 0) hst hcard R
      (FeF_plain P stk (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights)
      (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num)
      errG_c2 8 [] (treeV' (P + 5) claim) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨claimTrue_of_treeV' (stk q) claim hshape hv, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = 8 then
    ((e2ReadsSpec (T := T) hst _ hT 63).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun s ↦
    (Spec.require
      (Pre := fun h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦ lv.2 = FeF P (stk q)
        (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights ([] ++ lv.1) ∧ R q) h)
      (Post := fun _ h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦ SlicesTrue6 (P + 5 + 4) (stk q)
        (lv.1.take 4 ++ claim.point.take (P + 5 - 5) ++ lv.1.drop 4 ++ [0]) s ∧ R q) h)
      fun _ hd hc ↦ ⟨hd.1, Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
        rw [Nat.add_sub_cancel] at hs hc
        rw [List.nil_append]
        exact final_tree (stk q) claim hshape hy _ hs hc, hR⟩⟩).bind' fun _ ↦
    (Spec.ret (⟨lv.1, lv.1.take 4 ++ claim.point.take (P + 5 - 5) ++ lv.1.drop 4 ++ [0], s⟩ : EndOut)).mono
      (fun _ hd ↦ ⟨hy, by simp [hy, hshape.2.1]; omega, hd.1, hd.2⟩) (fun _ _ h' ↦ h') le_rfl
      le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

end Lvm6.K

end

-- New for lvm6 (Strike 2B): T2 `treeSpec` — zero-midstate tree batch (`D = 24, S = 1`, `M = κ + 4`)
-- assembled from `Lvm6KFront`, `headSpec`, and `treeEndSpec`.

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord roundsFrom)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open RecursionFast
open Finset
open scoped ENNReal

variable {β : Type} {C : List Ev → Set β} [Finite β]

/-- `n + 1` `K` words keep doom; lead `0`. -/
noncomputable def kReadsSpec (hst : Stable C) (A : β → Prop) {T : ℝ≥0∞} (hT : T ≤ εS) :
    (n : ℕ) → Spec (kReads (n + 1)) (Doomed C A) (fun xs h ↦ xs.length = n + 1 ∧ Doomed C A h) εS 0 T
  | 0 => (doomRead hst A hT).bind' fun x ↦
      (Spec.ret (Post := fun xs h ↦ xs = [] ∧ Doomed C A h) []).mono
        (fun _ hd ↦ ⟨rfl, hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun xs ↦
          (Spec.ret (x.limb 0 :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl
            le_rfl le_rfl
  | n + 1 => (doomRead (T := 0) hst A zero_le).bind' fun x ↦
      ((kReadsSpec hst A hT n).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl).bind'
        fun xs ↦ (Spec.ret (x.limb 0 :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], h.2⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- The wiring point's group fits `εS` for `κ ≤ 26`. -/
theorem grp_rho {c : ℕ} (hc : c ≤ 25) : grpEps 1 c 5 ≤ epsS := by
  unfold grpEps epsS
  have : (c : ℚ) ≤ 25 := by exact_mod_cast hc
  calc (1 : ℚ) * c / 2 ^ (128 + 5) ≤ 1 * 25 / 2 ^ (128 + 5) := by gcongr
    _ ≤ 25 / 2 ^ 133 := by norm_num

/-- `treeProg (P + 5)` with the arithmetic done. -/
def treeProgFlat (P : ℕ) : VerifierProgram TreeOut :=
  kReads (3 + 1) >>= fun δ ↦
  gPoint gRho (P + 3) >>= fun ρ ↦
  e2Reads (7 + 1) >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads (20 + 1) >>= fun o' ↦
  kHead6 (P + 5) (u :: ρ) (oLow u dd ++ o') >>= fun hd ↦
  treeEnd6 (P + 5) hd.claim >>= fun en ↦
  pure ⟨δ, ρ, dd, u, oLow u dd ++ o', hd, en⟩

theorem treeProg_flat (P : ℕ) : treeProg (P + 5) = treeProgFlat P := by
  simp only [treeProg, treeProgFlat, show P + 5 - 2 = P + 3 by omega]

theorem oLow_append_getD (u : E2) (dd o' : List E2) {m : ℕ} (hm : m < 4) :
    (oLow u dd ++ o').getD m 0 = (oLow u dd).getD m 0 := by
  rw [List.getD_append _ _ _ _ (by simp [oLow, hm])]

theorem treeCols_inv {N : ℕ} {Q : Stack} {h : Digest} {out : TreeOut}
    (hc : ∀ c ∈ treeCols (N + 1) h out, ColTrue (N + 1 + 4) Q c) :
    WireOk (N + 1) Q out.δ out.ρ out.dd ∧ RootOk (N + 1) Q h := by
  have hL : ∀ m < 4, stepMleK (N + 1 + 4) (out.ρ ++ [0] ++ bitsF m 3 ++ [0]) Q =
      out.dd.getD m 0 + eqAtF out.ρ 0 * kF (out.δ.getD m 0) := fun m hm ↦
    (hc (out.ρ ++ [0] ++ bitsF m 3 ++ [0], out.dd.getD m 0 + eqAtF out.ρ 0 * kF (out.δ.getD m 0))
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩)))).2
  have hR : ∀ m < 4, stepMleK (N + 1 + 4) (out.ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0]) Q = out.dd.getD (4 + m) 0 :=
    fun m hm ↦ (hc (out.ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0], out.dd.getD (4 + m) 0)
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩)))).2
  have hB : ∀ m < 4, stepMleK (N + 1 + 4) (bitsF 0 (N + 1) ++ bitsF (4 + m) 3 ++ [0] : List E2) Q =
      kF (K.ofLane (dLane h m)) := fun m hm ↦
    (hc ((bitsF 0 (N + 1) ++ bitsF (4 + m) 3 ++ [0] : List E2), kF (K.ofLane (dLane h m)))
      (List.mem_append_right _ (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩))).2
  refine ⟨⟨hL, hR⟩, fun m hm ↦ ?_⟩
  have := hB m hm
  rw [stepMle_boolpt (κ := N + 1) Q (Nat.two_pow_pos _) (by omega), zero_add] at this
  exact kF_inj this

open Classical in
/-- **T2 at `2^(P + 5)` rows (zero-midstate `16:1` RMFE `Shape.tape`, `M = P + 9`).** -/
noncomputable def treeSpecW (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (h : Digest) (R : β → Prop) {T : ℝ≥0∞} (hT : T ≤ εS) (P : ℕ) (h21 : P ≤ 21) :
    Spec (treeProg (P + 5)) (Doomed C (fun q ↦ TreeOkG (P + 5) (stk q) h ∧ R q))
      (fun out hist ↦ TreeShape (P + 5) out ∧
        Doomed C (fun q ↦ TreeClaims (P + 5) (stk q) h out ∧ R q) hist) εS 0 T :=
  Spec.congr (treeProg_flat P).symm <|
  ((kReadsSpec (T := 0) hst (fun q ↦ TreeOkG (P + 5) (stk q) h ∧ R q) zero_le 3).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun δ ↦
  if hδ : δ.length = 3 + 1 then
  ((gPointSpec (T := 0) hst hcard (g := gRho) (by norm_num) (P + 3)
      (AliveR (P + 5) stk h R δ) (errG 0 1)
      (fun acc q hq ↦ aliveR_escape (N := P + 4) stk h R δ acc q hq)
      εS_lt_one (grp_le (grp_rho (by omega)))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ha ↦ treeOkG_of_aliveR (N := P + 4) ha)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun ρ ↦
  if hρ : ρ.length = P + 4 then
  ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveR (P + 5) stk h R δ ρ q) zero_le 7).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun dd ↦
  if hdd : dd.length = 7 + 1 then
  ((doomE2SampleSpec (T := 0) hst hcard (g := gU) (fun q ↦ AliveR (P + 5) stk h R δ ρ q)
      (fun u q ↦ AliveU (P + 5) stk h R δ ρ dd u q) (errG gU 1)
      (fun q hq ↦ aliveU_escape (N := P + 4) (by norm_num) stk h R δ hρ dd q hq) errG_c1).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun u ↦
  ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveU (P + 5) stk h R δ ρ dd u q) zero_le 20).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun o' ↦
  if ho' : o'.length = 20 + 1 then
  let R' : β → Prop := fun q ↦ WireOk (P + 5) (stk q) δ ρ dd ∧ RootOk (P + 5) (stk q) h ∧ R q
  ((headSpec (T := 0) hst hcard R' (fun q ↦ inTree (P + 5) (stk q)) P
      (inst := u :: ρ) (output := oLow u dd ++ o')
      (by simp [hρ]) (by simp [oLow, ho']) errG_c2').mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, hW, hroot, hR⟩ ↦
      ⟨hW, hroot, fun m hm ↦ by
        have := hout m (by omega)
        rw [oLow_append_getD u dd o' hm] at this
        exact this, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun hd ↦
  if hhd : hd.lanes.length = 5 ∧ ClaimShapeF P hd.claim then
  ((treeEndSpec hst hcard R' stk P hd.claim hhd.2 hT).mono
    (fun _ hd' ↦ Doomed.mono hd'.2.2 fun q ⟨hct, hR'⟩ ↦ ⟨hct, hR'⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
  (Spec.ret (Post := fun out hist ↦ TreeShape (P + 5) out ∧
      Doomed C (fun q ↦ TreeClaims (P + 5) (stk q) h out ∧ R q) hist)
    (⟨δ, ρ, dd, u, oLow u dd ++ o', hd, en⟩ : TreeOut)).mono
    (fun _ hd' ↦ ⟨⟨hδ, by simp [hρ], hdd, by simp [oLow, ho'], hhd.1, by simpa using hhd.2, hd'.1,
        hd'.2.1, hd'.2.2.1⟩,
      Doomed.mono hd'.2.2.2 fun q ⟨⟨hcols, hsl⟩, hR⟩ ↦ by
        obtain ⟨hW, hroot⟩ := treeCols_inv (N := P + 4) (out := ⟨δ, ρ, dd, u, oLow u dd ++ o', hd, en⟩) hcols
        exact ⟨hsl, hW, hroot, hR⟩⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hhd ⟨hd'.1, hd'.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ ho' hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hdd hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hρ (hd'.1.trans (by omega))) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hδ hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- **T2, `treeSpec`**: the zero-midstate `16:1` RMFE tree batch for `5 ≤ κ ≤ 26` (`P17`: `κ = 18`). -/
theorem treeSpec (κ : ℕ) (h5 : 5 ≤ κ) (h26 : κ ≤ 26) : TreeSpecStmt κ := by
  intro β _ C hst hcard stk h R T hT
  obtain ⟨P, rfl⟩ : ∃ P, κ = P + 5 := ⟨κ - 5, by omega⟩
  exact ⟨treeSpecW hst hcard stk h R hT P (by omega)⟩

/-! ## In WP S's form (`Stmt.treeSpec`) -/

/-- The tree phase in WP S's form for the shapes `treeSpec` covers (`M = logN + 5`,
`4 ≤ logN ≤ 25`; `P17`: `logN = 17, M = 22`). -/
def treeProgS29 (sh : Lvm6.Shape) (x : Lvm6.Hdr) : VerifierProgram Lvm6.TreeOut :=
  if sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25 then
    treeProg (sh.logN + 1) >>= fun out ↦ pure (toS (sh.logN + 1) x.h out)
  else VerifierProgram.fail

/-- **T2 in WP S's form**: `Stmt.treeSpec treeProgS29`. -/
theorem treeSpecS : Stmt.treeSpec treeProgS29 := by
  intro sh x
  by_cases hs : sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25
  · simp only [treeProgS29, if_pos hs]
    have hμ : sh.M = sh.logN + 1 + 4 := by omega
    refine doomSpec_of fun {β} _ C hst hcard stk R ↦ ?_
    obtain ⟨S⟩ := treeSpec (sh.logN + 1) (by omega) (by omega) C hst hcard stk x.h R 0 zero_le
    refine ⟨(S.mono (fun _ hd ↦ Doomed.mono hd fun q ⟨hq, hR⟩ ↦
      ⟨treeOkG_treeOkAt sh.logN (stk q) x.h hq, hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
        fun out ↦ (Spec.ret (Post := fun o hist ↦
          Doomed C (fun q ↦ o.Holds sh.M (stk q) ∧ R q) hist) (toS (sh.logN + 1) x.h out)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hh, hR⟩ ↦
        ⟨treeClaims_of_holds (by omega) hd.1 x.h (stk q) (hμ ▸ hh), hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩
  · simp only [treeProgS29, if_neg hs]
    intro C R G _ _
    exact ⟨Spec.fail⟩

end Lvm6.K

end

-- New for lvm6 K2: the tree phase of `prog6` (`treeProgS6`): its doom transfer (from K1's `treeSpecS`), its
-- schedule (ASM's `PhasesFollow.tree`: it follows `Shape.treePart`) and that it commits nothing.

/-!
# `treeProgS6`: spec, schedule, no commitment

* **`treeSpecS6 : Stmt.treeSpec treeProgS6`**: on the shapes where the four constants hold,
  `treeProgS6` is `treeProgS29` (`treeProgS6_eq`, by definition), so K1's `treeSpecS`; elsewhere it
  rejects.
* **`treeProgS6_follows sh x : Follows (treeProgS6 sh x) (opsOf sh.levs sh.treePart)`**, ASM's
  `PhasesFollow.tree` field. The program side is computed by `FollowsQ` (`Follows` with a property
  of the returned value: the lengths of `ρ`, `r_seg :: r_lane` and the claim's point fix the number
  of pack rounds in each layer); `treePart_ops` computes `opsOf` of `Shape.treePart` under the four
  shape facts.
* **`treeProgS6_noCommit sh x : Stmt.noCommit (treeProgS6 sh x)`**.
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.KPack

/-! ## The spec -/

theorem treeProgS6_eq (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    treeProgS6 sh x = if TreeShapeOK sh then treeProgS29 sh x else VerifierProgram.fail := rfl

/-- **T2 for `prog6`'s tree phase**: `Stmt.treeSpec treeProgS6`. -/
theorem treeSpecS6 : Stmt.treeSpec treeProgS6 := by
  intro sh x
  rw [treeProgS6_eq]
  split_ifs
  · exact treeSpecS sh x
  · intro C R G _ _
    exact ⟨Spec.fail⟩

/-! ## No commitment -/

/-- **The tree phase commits nothing.** -/
theorem treeProgS6_noCommit (sh : Lvm6.Shape) (x : Lvm6.Hdr) : Stmt.noCommit (treeProgS6 sh x) := by
  have h : (treeProgS6 sh x).NoCommit := by
    unfold treeProgS6
    split_ifs
    · exact nc_bind' (nc_treeProg _) fun _ ↦ nc_ret _
    · trivial
    · trivial
  exact fun _ _ hl ↦ h.reach_commits hl

/-! ## `Follows` with a property of the result -/

/-- **`p` follows `os`, and every value it returns satisfies `Q`.** -/
def FollowsQ {α : Type} (Q : α → Prop) : VerifierProgram α → List Op → Prop
  | .ret a, os => os = [] ∧ Q a
  | .fail, _ => True
  | .grind _ _, _ => False
  | .read k, os => os.head? = some .rd ∧ ∀ x, FollowsQ Q (k x) os.tail
  | .sample k, os => os.head? = some .smp ∧ ∀ c, FollowsQ Q (k c) os.tail
  | .commit ht w k, os => os.head? = some (.cap ht w) ∧ FollowsQ Q k os.tail
  | .query i _ k, os => os.head? = some (.opn i) ∧ ∀ r, FollowsQ Q (k r) os.tail

section FollowsQ

variable {α β : Type}

theorem FollowsQ.follows {Q : α → Prop} :
    ∀ {p : VerifierProgram α} {os : List Op}, FollowsQ Q p os → Follows p os
  | .ret _, _, h => h.1
  | .fail, _, _ => trivial
  | .grind _ _, _, h => h.elim
  | .read _, _, h => ⟨h.1, fun x ↦ (h.2 x).follows⟩
  | .sample _, _, h => ⟨h.1, fun c ↦ (h.2 c).follows⟩
  | .commit _ _ _, _, h => ⟨h.1, h.2.follows⟩
  | .query _ _ _, _, h => ⟨h.1, fun r ↦ (h.2 r).follows⟩

theorem FollowsQ.bind {Q : α → Prop} {R : β → Prop} {p : VerifierProgram α}
    {f : α → VerifierProgram β} {o₁ o₂ : List Op} (hp : FollowsQ Q p o₁)
    (hf : ∀ a, Q a → FollowsQ R (f a) o₂) : FollowsQ R (p >>= f) (o₁ ++ o₂) := by
  show FollowsQ R (p.bind f) (o₁ ++ o₂)
  induction p generalizing o₁ with
  | ret a =>
    have h : o₁ = [] ∧ Q a := hp
    obtain ⟨h1, h2⟩ := h
    subst h1; exact hf a h2
  | fail => trivial
  | grind _ _ _ => exact hp.elim
  | read k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, fun x ↦ ih x (h2 x)⟩
  | sample k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, fun c ↦ ih c (h2 c)⟩
  | commit ht w k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, ih h2⟩
  | query i ps k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, fun r ↦ ih r (h2 r)⟩

theorem FollowsQ.cast {Q : α → Prop} {p : VerifierProgram α} {o o' : List Op}
    (h : FollowsQ Q p o) (e : o = o') : FollowsQ Q p o' := e ▸ h

theorem fq_ret {Q : α → Prop} (a : α) (h : Q a) : FollowsQ Q (pure a) [] := ⟨rfl, h⟩

theorem FollowsQ.bind_pure {Q : α → Prop} {R : β → Prop} {p : VerifierProgram α} {g : α → β}
    {o : List Op} (hp : FollowsQ Q p o) (hg : ∀ a, Q a → R (g a)) :
    FollowsQ R (p >>= fun a ↦ pure (g a)) o :=
  (hp.bind (o₂ := []) fun a ha ↦ fq_ret (g a) (hg a ha)).cast (List.append_nil o)

theorem fq_require (c : Prop) [Decidable c] :
    FollowsQ (fun _ ↦ True) (VerifierProgram.require c) [] := by
  unfold VerifierProgram.require
  split
  · exact ⟨rfl, trivial⟩
  · trivial

end FollowsQ

/-! ## The tree program's operations -/

theorem fq_readScalar : FollowsQ (fun _ ↦ True) VerifierProgram.readScalar [.rd] :=
  ⟨rfl, fun _ ↦ ⟨rfl, trivial⟩⟩

theorem fq_sample : FollowsQ (fun _ ↦ True) VerifierProgram.sampleChallenge [.smp] :=
  ⟨rfl, fun _ ↦ ⟨rfl, trivial⟩⟩

theorem fq_e2Read : FollowsQ (fun _ ↦ True) e2Read [.rd] := by
  unfold e2Read
  exact fq_readScalar.bind_pure fun _ _ ↦ trivial

theorem fq_kRead : FollowsQ (fun _ ↦ True) kRead [.rd] := by
  unfold kRead
  exact fq_readScalar.bind_pure fun _ _ ↦ trivial

theorem fq_dDraw : FollowsQ (fun _ ↦ True) dDraw [.smp] := by
  unfold dDraw
  exact fq_sample.bind_pure fun _ _ ↦ trivial

theorem fq_e2Reads : ∀ n, FollowsQ (fun xs : List E2 ↦ xs.length = n) (e2Reads n) (List.replicate n .rd)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    unfold e2Reads
    exact fq_e2Read.bind fun _ _ ↦ (fq_e2Reads n).bind_pure fun xs h ↦ by simp [h]

theorem fq_kReads : ∀ n, FollowsQ (fun _ ↦ True) (kReads n) (List.replicate n .rd)
  | 0 => ⟨rfl, trivial⟩
  | n + 1 => by
    unfold kReads
    exact fq_kRead.bind fun _ _ ↦ (fq_kReads n).bind_pure fun _ _ ↦ trivial

theorem fq_dDraws : ∀ n, FollowsQ (fun xs : List E2 ↦ xs.length = n) (dDraws n) (List.replicate n .smp)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    unfold dDraws
    exact fq_dDraw.bind fun _ _ ↦ (fq_dDraws n).bind_pure fun xs h ↦ by simp [h]

theorem fq_e2Sample (g : ℕ) : FollowsQ (fun _ ↦ True) (e2Sample g) [.rd, .smp] := by
  unfold e2Sample
  exact fq_readScalar.bind fun _ _ ↦ fq_sample.bind fun _ _ ↦
    (fq_require _).bind fun _ _ ↦ fq_ret _ trivial

theorem fq_gPoint (g n : ℕ) : FollowsQ (fun xs : List E2 ↦ xs.length = n + 1) (gPoint g n)
    (.rd :: .smp :: List.replicate n .smp) := by
  unfold gPoint
  exact (fq_e2Sample g).bind fun _ _ ↦ (fq_dDraws n).bind_pure fun cs h ↦ by simp [h]

/-- A plain round of count `c + 2`: `c + 1` scalars. -/
theorem fq_roundNone (c : ℕ) (claim : E2) :
    FollowsQ (fun _ ↦ True) (roundPolyE2 (c + 2) claim none) (List.replicate (c + 1) .rd) := by
  simp only [roundPolyE2]
  exact (fq_e2Read.bind fun _ _ ↦ (fq_e2Reads _).bind_pure fun _ _ ↦ trivial).cast
    (by simp [List.replicate_succ])

/-- An equality-mode round of count 3: 2 scalars. -/
theorem fq_roundSome (claim r : E2) :
    FollowsQ (fun _ ↦ True) (roundPolyE2 3 claim (some r)) (List.replicate 2 .rd) := by
  simp only [roundPolyE2]
  exact (fq_e2Reads _).bind_pure fun _ _ ↦ trivial

/-- The operations of `n` plain rounds of count `c + 2`. -/
def scOps (c n : ℕ) : List Op := (List.replicate n (List.replicate (c + 1) .rd ++ [.rd, .smp])).flatten

theorem fq_sumcheckE2 (g c : ℕ) : ∀ (n : ℕ) (claim : E2),
    FollowsQ (fun _ ↦ True) (sumcheckE2 g claim (c + 2) (List.replicate n none)) (scOps c n)
  | 0, _ => ⟨rfl, trivial⟩
  | n + 1, claim => by
    simp only [List.replicate_succ, sumcheckE2]
    exact ((fq_roundNone c claim).bind fun msg _ ↦ (fq_e2Sample g).bind fun x _ ↦
      (fq_sumcheckE2 g c n _).bind_pure fun _ _ ↦ trivial).cast (List.append_assoc _ _ _).symm

/-- The operations of `n` equality-mode rounds. -/
def prOps (n : ℕ) : List Op := (List.replicate n (List.replicate 2 .rd ++ [.rd, .smp])).flatten

theorem fq_packRoundsN (g : ℕ) : ∀ (rs : List E2) (value : E2),
    FollowsQ (fun res : E2 × List E2 ↦ res.2.length = rs.length) (packRoundsN g rs value)
      (prOps rs.length)
  | [], _ => ⟨rfl, rfl⟩
  | r :: rs, value => by
    simp only [packRoundsN]
    exact ((fq_roundSome value r).bind fun msg _ ↦ (fq_e2Sample g).bind fun x _ ↦
      (fq_packRoundsN g rs _).bind_pure fun res h ↦ by simp [h]).cast (List.append_assoc _ _ _).symm

theorem fq_layerTail (claim : KClaim E2) (s : E2) (point : List E2) (lv : List E2 × E2) (n : ℕ)
    (h : point.length = n) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = n) (layerTailE2N claim s point lv)
      (List.replicate 3 .rd ++ [.rd, .smp]) := by
  unfold layerTailE2N
  exact (fq_e2Reads 3).bind fun _ _ ↦ (fq_require _).bind fun _ _ ↦
    (fq_e2Sample _).bind_pure fun _ _ ↦ h

/-- The operations of one `16:1` RMFE `Shape.tape` layer whose claim has an `n`-coordinate point. -/
def layerOps (n : ℕ) : List Op :=
  List.replicate 47 .rd ++ ([.rd, .smp] ++ (prOps n ++ (scOps 2 11 ++ (List.replicate 3 .rd ++ [.rd, .smp]))))

theorem fq_layer6 (κ step : ℕ) (claim : KClaim E2) (n : ℕ) (h : claim.point.length = n) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = n) (layer6 κ step claim) (layerOps n) := by
  subst h
  unfold layer6
  exact (fq_e2Reads 47).bind fun prod _ ↦ (fq_require _).bind fun _ _ ↦
    (fq_e2Sample _).bind fun s _ ↦ (fq_packRoundsN _ claim.point _).bind fun vp hvp ↦
      (fq_sumcheckE2 _ 2 11 vp.1).bind fun lv _ ↦ fq_layerTail claim s vp.2 lv _ hvp

theorem fq_layers6 (κ : ℕ) : ∀ (steps : List ℕ) (claim : KClaim E2) (n : ℕ),
    claim.point.length = n → FollowsQ (fun c : KClaim E2 ↦ c.point.length = n)
      (layers6 κ steps claim) (List.replicate steps.length (layerOps n)).flatten
  | [], _, _, h => ⟨rfl, h⟩
  | step :: steps, claim, n, h => by
    simp only [layers6]
    exact (fq_layer6 κ step claim n h).bind fun c hc ↦ fq_layers6 κ steps c n hc

theorem scOps_add (c k m : ℕ) : scOps c (k + m) = scOps c k ++ scOps c m := by
  simp only [scOps, List.replicate_add, List.flatten_append]

/-- K1b: the vacuous rounds read and draw as plain rounds do. -/
theorem fq_vacRoundsE2 (g c : ℕ) (claim : E2) : ∀ (n : ℕ),
    FollowsQ (fun _ ↦ True) (vacRoundsE2 g claim (c + 2) n) (scOps c n)
  | 0 => ⟨rfl, trivial⟩
  | n + 1 => by
    simp only [vacRoundsE2]
    exact ((fq_roundNone c claim).bind fun msg _ ↦ (fq_e2Sample g).bind fun x _ ↦
      (fq_vacRoundsE2 g c claim n).bind_pure fun _ _ ↦ trivial).cast (List.append_assoc _ _ _).symm

theorem fq_sumcheckVacE2 (g c k m : ℕ) (claim : E2) :
    FollowsQ (fun _ ↦ True) (sumcheckVacE2 g claim (c + 2) k m) (scOps c (k + m)) := by
  unfold sumcheckVacE2
  exact ((fq_sumcheckE2 g c k claim).bind fun r _ ↦
    (fq_vacRoundsE2 g c r.2 m).bind_pure fun _ _ ↦ trivial).cast (scOps_add c k m).symm

/-- K1b: `layer6K` has `layer6`'s operations. -/
theorem fq_layer6K (κ step : ℕ) (claim : KClaim E2) (n : ℕ) (h : claim.point.length = n) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = n) (layer6K κ step claim) (layerOps n) := by
  subst h
  unfold layer6K
  exact (fq_e2Reads 47).bind fun prod _ ↦ (fq_require _).bind fun _ _ ↦
    (fq_e2Sample _).bind fun s _ ↦ (fq_packRoundsN _ claim.point _).bind fun vp hvp ↦
      (fq_sumcheckVacE2 _ 2 8 3 vp.1).bind fun lv _ ↦ fq_layerTail claim s vp.2 lv _ hvp

/-- The operations of rows 6–8 (`kHead6`, zero-midstate `16:1` RMFE `D = 24, S = 1`): `G(3) D(4)`, 24 layers. -/
def headOps (κ : ℕ) : List Op :=
  (.rd :: .smp :: List.replicate 4 .smp) ++ (List.replicate 24 (layerOps (κ - 4))).flatten

theorem fq_kHead6 (κ : ℕ) (inst output : List E2) (hinst : inst.length = κ) :
    FollowsQ (fun _ ↦ True) (kHead6 κ inst output) (headOps κ) := by
  have h23 := fq_layers6 κ (List.range' 1 23)
  simp only [List.length_range'] at h23
  unfold kHead6
  exact ((fq_gPoint _ 4).bind fun _ _ ↦
    (fq_layer6K κ 0 _ (κ - 4) (by simp only [firstClaimT, List.length_drop, hinst])).bind fun c0 hc0 ↦
      (h23 c0 (κ - 4) hc0).bind_pure fun _ _ ↦ trivial).cast (by
        simp only [headOps, List.replicate_succ, List.flatten_cons, List.append_assoc])

/-- The operations of row 10 (`treeEnd6`, zero-midstate `16:1` RMFE): 8 rounds, 64 slices. -/
def endOps : List Op := scOps 1 8 ++ (List.replicate 64 .rd ++ [])

theorem fq_treeEnd6 (κ : ℕ) (claim : KClaim E2) :
    FollowsQ (fun _ ↦ True) (treeEnd6 κ claim) endOps := by
  unfold treeEnd6
  exact (fq_sumcheckE2 _ 1 8 _).bind fun lv _ ↦ (fq_e2Reads 64).bind fun s _ ↦
    (fq_require _).bind_pure fun _ _ ↦ trivial

/-- The operations of `treeProg (N + 1)` (§6.2, zero-midstate `16:1` RMFE, `1 ≤ N`). -/
def treeOps (N : ℕ) : List Op :=
  List.replicate 4 .rd ++ ((.rd :: .smp :: List.replicate (N - 1) .smp) ++ (List.replicate 8 .rd ++
    ([.rd, .smp] ++ (List.replicate 21 .rd ++ (headOps (N + 1) ++ endOps)))))

theorem fq_treeProg (N : ℕ) (hN : 1 ≤ N) : FollowsQ (fun _ ↦ True) (treeProg (N + 1)) (treeOps N) := by
  unfold treeProg
  rw [show N + 1 - 2 = N - 1 by omega]
  exact (fq_kReads 4).bind fun _ _ ↦ (fq_gPoint _ (N - 1)).bind fun ρ hρ ↦
    (fq_e2Reads 8).bind fun _ _ ↦ (fq_e2Sample _).bind fun u _ ↦ (fq_e2Reads 21).bind fun _ _ ↦
      (fq_kHead6 (N + 1) (u :: ρ) _ (by simp only [List.length_cons]; omega)).bind fun hd _ ↦
        (fq_treeEnd6 (N + 1) hd.claim).bind_pure fun _ _ ↦ trivial

/-! ## The operations of `Shape.treePart` -/

theorem opsOf_cons' (L : List Lvm6.V.Lev) (it : Lvm6.V.Item) (s : List Lvm6.V.Item) :
    opsOf L (it :: s) = PO.item L it ++ opsOf L s := rfl

theorem item_E (L : List Lvm6.V.Lev) (k : ℕ) : PO.item L (.E k) = List.replicate k .rd := po_rep_rd 16 k

theorem item_K (L : List Lvm6.V.Lev) (k : ℕ) : PO.item L (.K k) = List.replicate k .rd := po_rep_rd 8 k

theorem item_G (L : List Lvm6.V.Lev) (g : ℕ) : PO.item L (.G g) = [.rd, .smp] := rfl

theorem item_D (L : List Lvm6.V.Lev) (k : ℕ) : PO.item L (.D k) = List.replicate k .smp :=
  po_rep_draw _ _ k

theorem opsOf_rep (L : List Lvm6.V.Lev) (l : List Lvm6.V.Item) :
    ∀ n, opsOf L (Lvm6.rep n l) = (List.replicate n (opsOf L l)).flatten
  | 0 => rfl
  | n + 1 => by
    show opsOf L (l ++ Lvm6.rep n l) = opsOf L l ++ (List.replicate n (opsOf L l)).flatten
    rw [opsOf_append, opsOf_rep L l n]

/-- **`opsOf` of `Shape.treePart`** under the five `16:1` RMFE `Shape.tape` shape facts (`logN = N`). -/
theorem treePart_ops (sh : Lvm6.Shape) (h : TreeShapeOK sh) :
    opsOf sh.levs sh.treePart = treeOps sh.logN := by
  obtain ⟨hκ, hl, hp, ht, hr⟩ := h
  simp only [Lvm6.Shape.treePart, Lvm6.Shape.keccakCoreTape, Lvm6.Shape.layerTape, hκ, hl, hp, ht, hr,
    Lvm6.rnd, opsOf_append, opsOf_rep, opsOf_cons', opsOf_nil, item_E, item_K, item_G, item_D,
    treeOps, headOps, endOps, layerOps, scOps, prOps, ↓reduceIte, List.replicate_one,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

/-- **ASM's `PhasesFollow.tree`**: the tree phase follows `Shape.treePart` at every shape. -/
theorem treeProgS6_follows (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    Follows (treeProgS6 sh x) (opsOf sh.levs sh.treePart) := by
  unfold treeProgS6
  split_ifs with h1 h2
  · rw [treePart_ops sh h1]
    exact ((fq_treeProg sh.logN (by omega)).bind_pure (R := fun _ ↦ True) fun _ _ ↦ trivial).follows
  · trivial
  · trivial

/-- `PhasesFollow.tree` for ASM's `phases6` (its tree phase is `treeProgS6`). -/
theorem phases6_tree_follows
    (typed : Lvm6.Shape → Lvm6.Hdr → VerifierProgram (List StackClaim6))
    (ring : Lvm6.Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Lvm6.Shape → StackClaim6 → VerifierProgram Bool) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    Follows ((phases6 typed ring whir).tree sh x) (opsOf sh.levs sh.treePart) :=
  treeProgS6_follows sh x

end Lvm6.K

end

-- New for lvm6 (WP SPH): the sponge phase `SP.spongePhase6` meets ASM's obligations: its doom transfer
-- `Stmt.spongeSpec6` (K1's `spongeSpec6` for the caller and core, season 1's `ksLinkSpecE2` for the
-- link), `PhasesFollow.sponge` against `Shape.spongePart`, and `Stmt.noCommit`.

/-!
# The sponge phase: specification, schedule, no commitment

* Placements on the stack (FORMAT6 v2.6 §6.3, §6.5, §T; P17-freeze §3.3 with `X` at slot 42): `spOf q` (the
  sponge block `SP`, slots 34–35, from `2^19·17`), `yOf q ℓ` (`Y`'s lane `ℓ`, slot 40), `mOf q` (the stream words
  of slot 33, `17x + ℓ + 2^18·33`), `xOf q` (`X`, slot 42, words `ℓ·2^10 + i`). **`placements_place17`**: each is
  the placement record's (`Lvm6Place.place17`: `spOff`, `yIdx`/`yLog`, `recOff`, `xIdx`/`xLog`).
* **`SGood6 q`**: the sponge relation on the stack: K1's `RegionValid 13` and `OutRel 13 25` (25 tied lanes) on
  `SP` and `Y`, and season 1's `SpongeLink 13 contRows6` with the message `ksMsg 7168 M X`.
* The claim lemmas are generic in the number `m` of stack variables (`eqPtN`, `stepMleN`, `pt_holds`,
  `sum_holds`, `blockN`, `stepMleK_bits`); the continuation rows' facts are the placement record's
  (`contRowsP_bounds`, `contRowsP_nodup`).
* **`spongeSpecS6 : Stmt.spongeSpec6 spongePhase6 (fun _ ↦ SGood6)`**: K1's `spongeSpec6 13 25`
  (caller and core; the link relation carried), then `ksLinkSpecE2 13 10 contRows6` (the caller's
  claims carried), then `spS`: S's claims at 24 variables (`P17`) give K1's `SpongeClaims` and the link's
  `KsClaimsE2` (`claims_of_holds`; block claims by `col_splitF` and `sum_eqAtF_bitsF`). Season 1's
  doom shape becomes S's `DoomSpec` by K1's `doomSpec_of`.
* **`spongePhase6_follows`** (ASM's `PhasesFollow.sponge`), **`spongePhase6_noCommit`**.
* **`phases6_follows`**, **`phases6_specs`**: ASM's `PhasesFollow` and `PhaseSpecs` for `phases6` from
  the typed, ring and opening owners' facts only (commitment, tree and sponge are discharged here).
-/

set_option autoImplicit false

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open LeanVM.Protocol.KeccakGkr (RegionValid)
open Lvm.E2V Lvm6.K
open Lvm.ASM (εS)
open Finset

/-! ## Placements and the sponge relation -/

/-- The sponge block `SP` (`2^20` words from `2^21`; active sub-slots `0..199` of `2^12`). -/
def spOf (q : Stack) (x : ℕ) : K := q (x + 2 ^ 21)

/-- `Y`'s lane `l` at row `x` (block `736 + l` of `2^12` words). -/
def yOf (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 12 * (736 + l))

/-- The message lanes below the split: stream word `17x + l` (at `45·2^16`). -/
def mOf (q : Stack) (x l : ℕ) : K := q (17 * x + l + 2 ^ 16 * 45)

/-- `X(i, l)`, the message lanes from the split (block `2848 + l` of `2^10`). -/
def xOf (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 10 * (2848 + l))

/-- **The placements are the record's** (`place17`): `SP` at `spOff`, `Y`'s lane `ℓ` at `2^yLog·(yIdx + ℓ)`, the
stream at `recOff`, `X`'s lane `ℓ` at `2^xLog·(xIdx + ℓ)`; `SP`'s lane `ℓ` (claim 43) at `2^yLog·(spIdx + ℓ)`. -/
theorem placements_place17 (q : Stack) :
    (∀ x, spOf q x = q (x + place17.spOff)) ∧
      (∀ l x, spOf q (x + 2 ^ 12 * l) = q (x + 2 ^ place17.yLog * (place17.spIdx + l))) ∧
      (∀ l x, yOf q l x = q (x + 2 ^ place17.yLog * (place17.yIdx + l))) ∧
      (∀ x l, mOf q x l = q (17 * x + l + place17.recOff)) ∧
      (∀ i l, xOf q i l = q (i + 2 ^ place17.xLog * (place17.xIdx + l))) := by
  obtain ⟨hrec, hsp, -, -, -, -, hy, hspi, hx, -⟩ := place17_offsets
  have hyl : place17.yLog = 12 := rfl
  have hxl : place17.xLog = 10 := rfl
  refine ⟨fun x ↦ ?_, fun l x ↦ ?_, fun l x ↦ ?_, fun x l ↦ ?_, fun i l ↦ ?_⟩
  · rw [spOf, hsp]; norm_num
  · rw [spOf, hyl, hspi]; exact congrArg q (by ring)
  · rw [yOf, hyl, hy]
  · rw [mOf, hrec]; norm_num
  · rw [xOf, hxl, hx]

/-- The sponge link on the stack (season 1's `SpongeLink` over `contRows6`). -/
def LinkRel (q : Stack) : Prop :=
  Lvm.KG.SpongeLink 12 contRows6 (spOf q) (fun i l ↦ yOf q l i)
    (Lvm.KG.ksMsg (Lvm.KG.ksSplitN 12 10) (mOf q) (xOf q))

/-- **The sponge relation** of the stack (`ASM`'s `SGood`, multi-segment `D = 3, S = 8`). -/
def SGood6 (q : Stack) : Prop :=
  KB.RegionValidB 12 (spOf q) ∧ Lvm.KG.OutRel 12 25 (spOf q) (yOf q) ∧ LinkRel q

/-! ## The continuation rows -/

/-- The continuation rows of any placement lie in `[1, 2^12)` when the row ranges end below `2^12`. -/
theorem contRowsP_bounds (pl : Place) (hB : pl.B ≤ 2 ^ 12) (hK₁ : pl.K₁ + 32 ≤ 2 ^ 12)
    (hK₂ : pl.K₂ + 32 ≤ 2 ^ 12) : ∀ i ∈ contRowsP pl, 1 ≤ i ∧ i < 2 ^ 12 := by
  intro i hi
  simp only [contRowsP, List.mem_append, List.mem_map, List.mem_range] at hi
  rcases hi with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;> omega

/-- The continuation rows of any placement are distinct when the three row ranges are in order. -/
theorem contRowsP_nodup (pl : Place) (h₁ : pl.B ≤ pl.K₁ + 1) (h₂ : pl.K₁ + 31 ≤ pl.K₂) :
    (contRowsP pl).Nodup := by
  have h1 : ((List.range (pl.B - 1)).map (· + 1)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  have h2 : ((List.range 31).map (pl.K₁ + 1 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  have h3 : ((List.range 31).map (pl.K₂ + 1 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  unfold contRowsP
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro a ha b hb
    simp only [List.mem_map, List.mem_range] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    obtain ⟨y, hy, rfl⟩ := hb
    rcases ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> omega

theorem contRows6_bounds : ∀ i ∈ contRows6, 1 ≤ i ∧ i < 2 ^ 12 := by
  rw [contRows6_eq]
  exact contRowsP_bounds place17 (by decide) (by decide) (by decide)

theorem contRows6_nodup : contRows6.Nodup := by
  rw [contRows6_eq]
  exact contRowsP_nodup place17 (by decide) (by decide)

/-! ## Claims at `m` variables -/

theorem stepMleF_eq (w : ℕ) (pt : List E2) (f : ℕ → K) : stepMleF w pt f = stepMleK w pt f := rfl

theorem eqPtN {m : ℕ} {p : List E2} (hp : p.length = m) (x : ℕ) : eqPt p (boolPt m x) = eqAtF p x := by
  have e := K.eqPt_boolPt p x
  rwa [hp] at e

theorem stepMleN {m : ℕ} {p : List E2} (hp : p.length = m) (q : Stack) :
    ∑ x : Fin (2 ^ m), eqPt p (boolPt m x) * algebraMap K E2 (q x) = stepMleK m p q := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqPt p (boolPt m x) * algebraMap K E2 (q x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eqPtN hp]

/-- A point claim at `m` variables. -/
theorem pt_holds {m : ℕ} {p : List E2} (hp : p.length = m) {v : E2} {q : Stack}
    (hH : StackClaim6.Holds m (fun pt ↦ eqPt p pt, v) q) : stepMleK m p q = v := by
  unfold StackClaim6.Holds at hH
  dsimp only at hH
  rw [← hH, stepMleN hp]

/-- A combination of point claims at `m` variables. -/
theorem sum_holds {m : ℕ} {ι : Type} (s : Finset ι) (a : ι → E2) (p : ι → List E2)
    (hp : ∀ i ∈ s, (p i).length = m) {v : E2} {q : Stack}
    (hH : StackClaim6.Holds m (fun pt ↦ ∑ i ∈ s, a i * eqPt (p i) pt, v) q) :
    ∑ i ∈ s, a i * stepMleK m (p i) q = v := by
  unfold StackClaim6.Holds at hH
  dsimp only at hH
  rw [← hH]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← stepMleN (hp i hi), Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- **A block claim**: the high coordinates are the block index's bits. -/
theorem sum_block {h k o : ℕ} {a : List E2} (ha : a.length = h) (ho : o < 2 ^ k) (G : ℕ → E2) :
    ∑ n ∈ range (2 ^ (h + k)), eqAtF (a ++ bitsF o k) n * G n =
      ∑ x ∈ range (2 ^ h), eqAtF a x * G (x + 2 ^ h * o) := by
  have e := col_splitF (s := (bitsF o k : List E2)) ha G
  rw [bitsF_length] at e
  rw [e]
  exact sum_eqAtF_bitsF ho (fun o ↦ ∑ x ∈ range (2 ^ h), eqAtF a x * G (x + 2 ^ h * o))

theorem blockN {m h k o : ℕ} {a : List E2} (ha : a.length = h) (hk : h + k = m) (ho : o < 2 ^ k)
    (q : ℕ → K) : stepMleK m (a ++ bitsF o k) q = stepMleK h a (fun x ↦ q (x + 2 ^ h * o)) := by
  unfold stepMleK
  rw [← hk]
  exact sum_block ha ho (fun n ↦ kF (q n))

theorem stepMleK_bits {m w : ℕ} (hw : w < 2 ^ m) (q : ℕ → K) :
    stepMleK m (bitsF w m : List E2) q = kF (q w) := by
  unfold stepMleK
  exact sum_eqAtF_bitsF hw (fun n ↦ kF (q n))

theorem ksSplit_eq : Lvm.KG.ksSplitN 12 10 = 3072 := by
  unfold Lvm.KG.ksSplitN; norm_num

/-- **S's sponge claims give the multi-segment sponge claims and the link's** at `P17`'s 22 stack variables. -/
theorem claims_of_holds {o : K.SpOut} (hs : KB.SpongeShapeB 12 o) {lk : LinkOut}
    (hρ : lk.2.1.1.length = 12) {q : Stack} (hH : (spS o lk).Holds 22 q) :
    KsClaimsE2 12 10 (spOf q) (fun x l ↦ yOf q l x) (mOf q) (xOf q) (lk.1.drop 12) lk.2.1.1
        lk.2.2 ∧ KB.SpongeClaimsB 12 25 (spOf q) (yOf q) o := by
  obtain ⟨hr, -, -, -, hϱ, -, hpt, hsl⟩ := hs
  have hC : ∀ c ∈ (spS o lk).claims, c.Holds 22 q := hH.2
  have hmem : ∀ c ∈ [cY lk, cIn lk, cM lk, cX lk], c ∈ (spS o lk).claims := fun c hc ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, fun i hi ↦ ?_⟩, fun l hl ↦ ?_⟩
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 12) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (736 + l) 10) (fun l _ ↦ by simp [hρ])
      (hC (cY lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 22) hρ rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 12) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (512 + l) 10) (fun l _ ↦ by simp [hρ])
      (hC (cIn lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 22) hρ rfl (by norm_num; omega), stepMleF_eq]
    congr 2
    funext x
    unfold spOf
    congr 1
    ring
  · have h := sum_holds (range 17 ×ˢ range 3072)
      (fun i ↦ eqAtF (lk.1.drop 12) i.1 * eqAtF lk.2.1.1 i.2)
      (fun i ↦ bitsF (17 * i.2 + i.1 + 2 ^ 16 * 45) 22) (fun i _ ↦ by simp)
      (hC (cM lk) (hmem _ (by simp)))
    rw [← h, Finset.sum_product, ksSplit_eq]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [stepMleK_bits (by norm_num; omega)]
    unfold mOf
    ring
  · have h := sum_holds (range 17) (fun l ↦ eqAtF (lk.1.drop 12) l)
      (fun l ↦ lk.2.1.1.take 10 ++ bitsF (2848 + l) 12) (fun l _ ↦ by simp [hρ])
      (hC (cX lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 22) (by simp [hρ]) rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · simp [hr, hϱ]
  · have h := pt_holds (p := o.1 ++ o.2.2.1.ϱm ++ bitsF 2 2) (by simp [hr, hϱ])
      (hC _ List.mem_cons_self)
    rw [blockN (m := 22) (h := 20) (by simp [hr, hϱ]) rfl (by norm_num)] at h
    rw [show 2 ^ 20 * 2 = 2 ^ 21 by norm_num] at h
    exact h
  · exact hpt
  · exact hsl
  · have h1 := hH.1 ⟨i, hi⟩
    simp only [spS] at h1
    rw [← h1, Fin.sum_univ_eq_sum_range
      (fun x ↦ eqPt (o.2.2.2.pt ++ bitsF 2 2) (boolPt 22 x) * bitE (q x) i)]
    have hlen : (o.2.2.2.pt ++ bitsF 2 2 : List E2).length = 22 := by simp [hpt]
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [eqPtN hlen]]
    refine (sum_block hpt (by norm_num : 2 < 2 ^ 2) (fun n ↦ bitE (q n) i)).trans ?_
    exact Finset.sum_congr rfl fun x _ ↦ by rw [show 2 ^ 20 * 2 = 2 ^ 21 by norm_num, K.bitE_eq]; rfl
  · have h := pt_holds (p := o.1 ++ bitsF (736 + l) 10) (by simp [hr])
      (hC _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))))
    rw [blockN (m := 22) hr rfl (by norm_num; omega)] at h
    exact h

/-! ## The doom transfer -/

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The sponge body in season 1's doom shape**: multi-segment caller and core with the link relation
carried, the link with the caller's claims carried, then the placement. -/
noncomputable def bodySpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec spongeBody (Doomed C (fun q ↦ SGood6 (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ out.Holds 22 (stk q) ∧ R q) hist) εS 0 0 :=
  ((KB.spongeSpecMulti 12 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOf (stk q))
      (fun q ↦ yOf (stk q)) (fun q ↦ LinkRel (stk q) ∧ R q) 0 zero_le).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : KB.SpongeShapeB 12 o then
    ((ksLinkSpecE2 hst hcard 12 10 (by norm_num) contRows6 contRows6_nodup contRows6_bounds
        (fun q ↦ spOf (stk q)) (fun q x l ↦ yOf (stk q) l x) (fun q ↦ mOf (stk q))
        (fun q ↦ xOf (stk q)) (fun q ↦ KB.SpongeClaimsB 12 25 (spOf (stk q)) (yOf (stk q)) o ∧ R q)
        (T := 0) zero_le).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lk ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ out.Holds 22 (stk q) ∧ R q) hist)
        (spS o lk)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claims_of_holds hs hd.1 hH).1, (claims_of_holds hs hd.1 hH).2, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **ASM's sponge obligation**: `Stmt.spongeSpec6 spongePhase6` with the relation `SGood6`. -/
theorem spongeSpecS6 : Stmt.spongeSpec6 spongePhase6 (fun _ q ↦ SGood6 q) := by
  intro sh x
  unfold spongePhase6
  split_ifs with hs
  · rw [hs.1]
    exact K.doomSpec_of fun {β} _ C hst hcard stk R ↦ ⟨bodySpec hst hcard stk R⟩
  · intro C R G _ _
    exact ⟨Spec.fail⟩

/-! ## The schedule and no commitment -/

theorem spongePart_P17 : P17.spongePart = KB.spItemsB 12 ++ QK.linkItems 12 := by
  decide +kernel

theorem spongeBody_follows (L : List V.Lev) :
    Follows spongeBody (opsOf L (KB.spItemsB 12 ++ QK.linkItems 12)) := by
  rw [opsOf_append, ← List.append_nil (opsOf L (QK.linkItems 12))]
  exact Follows.bind' (KB.spCaller6Multi_follows L 12 (by norm_num)) fun _ ↦
    Follows.bind' (QK.ksLink_follows L 12 10 contRows6) fun _ ↦ rfl

/-- **ASM's `PhasesFollow.sponge`**: the sponge phase follows `Shape.spongePart` at every shape. -/
theorem spongePhase6_follows (sh : Shape) (x : Hdr) :
    Follows (spongePhase6 sh x) (opsOf sh.levs sh.spongePart) := by
  unfold spongePhase6
  split_ifs with hs
  · rw [hs.2, spongePart_P17]
    exact spongeBody_follows sh.levs
  · trivial

/-- **The sponge phase commits nothing.** -/
theorem spongePhase6_noCommit (sh : Shape) (x : Hdr) : Stmt.noCommit (spongePhase6 sh x) := by
  unfold spongePhase6
  split_ifs
  · refine QK.nc_of_follows (spongeBody_follows []) (QK.ops_nocap [] _ ?_)
    refine QK.allS_append ?_ ?_
    · rw [KB.spItemsB_eq]
      exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
        (QK.allS_append (by simp [QK.AllS, QK.simpleB])
          (QK.allS_append (KB.allS_headB 12) (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _)
            (by simp [QK.AllS, QK.simpleB]))))
    · rw [QK.linkItems_eq]
      exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
        (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _) (by simp [QK.AllS, QK.simpleB]))
  · intro _ _ hl
    exact VerifierProgram.NoCommit.reach_commits (show VerifierProgram.NoCommit VerifierProgram.fail from trivial) hl

/-- `PhasesFollow.sponge` for ASM's `phases6`. -/
theorem phases6_sponge_follows
    (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (sh : Shape) (x : Hdr) :
    Follows ((phases6 typed ring whir).sponge sh x) (opsOf sh.levs sh.spongePart) :=
  spongePhase6_follows sh x

/-- `PhaseSpecs.sponge` and `PhaseSpecs.ncSponge` for ASM's `phases6`. -/
theorem phases6_sponge_spec
    (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) :
    Stmt.spongeSpec6 (phases6 typed ring whir).sponge (fun _ q ↦ SGood6 q) ∧
      ∀ sh x, Stmt.noCommit ((phases6 typed ring whir).sponge sh x) :=
  ⟨spongeSpecS6, spongePhase6_noCommit⟩

/-- **`PhasesFollow` for `phases6`** from the typed, ring and opening phases' facts. -/
theorem phases6_follows {typed : Shape → Hdr → VerifierProgram (List StackClaim6)}
    {ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {sh : Shape}
    (hty : ∀ x, Follows (typed sh x) (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus)))
    (hr : ∀ sl st, Follows (ring sh sl st) (opsOf sh.levs sh.ringPart))
    (hw : ∀ cl, Follows (whir sh cl) (opsOf sh.levs sh.openPart)) :
    PhasesFollow (phases6 typed ring whir) sh :=
  ⟨commit6_follows sh, treeProgS6_follows sh, spongePhase6_follows sh, hty, hr, hw⟩

/-- **`PhaseSpecs` for `phases6`** (sponge relation `SGood6`) from the commitment's, typed, ring
and opening phases' statements; the multiaffinity of the commitment's, tree's and sponge's claims is
WP MA's (`commit6_ma`, `treeProgS6_ma`, `spongePhase6_ma`), the typed phases' a hypothesis (WP MA's
`typedPhase6_ma_at` for `Ty.typedPhase6`). -/
theorem phases6_specs {typed : Shape → Hdr → VerifierProgram (List StackClaim6)}
    {ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {I : Shape → OpeningIface}
    {TGood : Hdr → Stack → Prop}
    (hc : Stmt.commitSpec6 I commit6) (hty : Stmt.typedSpecE typed TGood)
    (hr : Stmt.ringSpec6 ring) (ho : Stmt.openSpec6 I whir) (hL : ∀ sh, (I sh).L₀ ≤ sh.L₀)
    (ncT : ∀ sh x, Stmt.noCommit (typed sh x)) (ncR : ∀ sh sl st, Stmt.noCommit (ring sh sl st))
    (maT : Stmt.typedMA typed) :
    PhaseSpecs (phases6 typed ring whir) I (fun _ q ↦ SGood6 q) TGood :=
  ⟨hc, treeSpecS6, spongeSpecS6, hty, hr, ho, hL, treeProgS6_noCommit, spongePhase6_noCommit,
    ncT, ncR, commit6_ma, treeProgS6_ma, spongePhase6_ma, maT⟩

end Lvm6.SP
