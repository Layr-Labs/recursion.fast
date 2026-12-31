import PackedBundle0231
import PackedBundle0224
import PackedBundle0131

section BroadPackedBundle0232
section ScopeLvm6XDescExp
-- lvm6 X8a (F-X7b-3, IDX): level 0's `K → E2` expansion. A level-0 row is 46 `K` words, word `t` = slot `45 − t`
-- (FORMAT6 §5); W1 reads lane `s` of the 64-lane row `replicate 18 0 ++ row` at `63 − s` (IDX: the same word for
-- `s < 46`, `getD_pad_shift`). The program `expIR` writes the position-major `E2` word `foldIR` reads: lane `s` of
-- position `p` at `buf + 2 (64 p + s)` is `(row_p[45 − s], 0)` for `s < 46` and `0` for the 18 padding lanes. New.

/-!
# Level 0's expansion

* **`getD_pad_shift`** (IDX): `(replicate 18 z ++ r).getD (63 − s) z = r.getD (45 − s) z` for `s < 46`.
* **`expIR h base buf`**: zero `[buf, buf + 128·2^h)`, then for `p < 2^h`, `s < 46`: `M[buf + 128 p + 2 s] :=
  M[base + 46 p + 45 − s]` (two nested `loopK`, the source read backwards). **`expIR_sem`**: the values, the frame,
  `Inv`; **`cost_expIR`** `= 37 + 1955·2^h`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

/-! ## The program -/

/-- The source pointer. -/ def xS : ℕ := 190
/-- The destination pointer. -/ def xD : ℕ := 191
/-- A word. -/ def xV : ℕ := 192
/-- `2`. -/ def x2 : ℕ := 193
/-- `92`. -/ def x92 : ℕ := 194
/-- `36`. -/ def x36 : ℕ := 195
/-- The position loop's counter. -/ def xC1 : ℕ := 196
/-- Its count. -/ def xN1 : ℕ := 197
/-- The slot loop's counter. -/ def xC2 : ℕ := 198
/-- Its count. -/ def xN2 : ℕ := 199

/-- One slot: `M[xD] := M[xS]`, `xS −= 1`, `xD += 2`. -/
def expIn : XIR := .seq (sIR [.ld xV xS]) (.seq (.store xD xV) (sIR [.op .sub xS xS cOne, .op .add xD xD x2]))

/-- One position: 32 slots, then the pointers to the next position (`xS += 64`, `xD += 0`). -/
def expOut : XIR := .seq (sIR [.cst xN2 (toWord 32)])
  (.seq (.loopK xC2 xN2 (toWord 32) expIn) (sIR [.op .add xS xS x92, .op .add xD xD x36]))

/-- The prologue. -/
def expPre (h base buf : ℕ) : List SOp := [.cst xS (toWord (base + 31)), .cst xD (toWord buf), .cst x2 (toWord 2),
  .cst x92 (toWord 64), .cst x36 (toWord 0), .cst xN1 (toWord (2 ^ h))]

/-- **Level 0's expansion**: `2^h` positions of 32 `K` words at `base` to `E2` lanes at `buf` (32 lanes each). -/
def expIR (h base buf : ℕ) : XIR :=
  .seq (zeroIR (64 * 2 ^ h) buf) (.seq (sIR (expPre h base buf)) (.loopK xC1 xN1 (toWord (2 ^ h)) expOut))

/-! ## The slot loop -/

theorem expA_run (H f : ℕ → Word) {A : ℕ} (hS : f xS = toWord A) (hA : A < 2 ^ 64) (hAr : regs ≤ A) :
    sLd H [.ld xV xS] f ∧ sRun H [.ld xV xS] f xV = H A := by
  replace hS : f 190 = toWord A := hS
  simp only [regs] at hAr
  refine ⟨?_, ?_⟩ <;> simp [sLd, sRun, SOp.LdOk, SOp.step, xV, xS, hS, toNat_toWord hA, regs] <;> omega

theorem expB_run (H f : ℕ → Word) {A D : ℕ} (hS : f xS = toWord A) (hD : f xD = toWord D) (h2 : f x2 = toWord 2)
    (h1 : f cOne = 1) (hA : A < 2 ^ 64) (hA1 : 1 ≤ A) :
    sLd H [.op .sub xS xS cOne, .op .add xD xD x2] f ∧
      sRun H [.op .sub xS xS cOne, .op .add xD xD x2] f xS = toWord (A - 1) ∧
      sRun H [.op .sub xS xS cOne, .op .add xD xD x2] f xD = toWord (D + 2) := by
  replace hS : f 190 = toWord A := hS
  replace hD : f 191 = toWord D := hD
  replace h2 : f 193 = toWord 2 := h2
  replace h1 : f 0 = 1 := h1
  refine ⟨by simp [sLd, SOp.LdOk], ?_, ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xS, xD, x2, cOne, hS, hD, h2, h1]
    exact sub_toWord hA hA1
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xS, xD, x2, cOne, hS, hD, h2, h1,
      add_toWord]

/-! ## The positions -/

end Lvm6.X

end ScopeLvm6XDescExp

section ScopeTerminalHorner

set_option maxRecDepth 1024

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

/-- Evaluate one complete block of novel-basis coefficients by splitting its highest index bit. -/
def novelFoldG (z : C2) (factors coeffs : List C2) : ℕ → ℕ → BM C2
  | 0, base => pure (coeffs.getD base z)
  | bits + 1, base => do
    let low ← novelFoldG z factors coeffs bits base
    let high ← novelFoldG z factors coeffs bits (base + 2 ^ bits)
    g2Mul (factors.getD bits z) high low

theorem novelAt_two_pow_add (a : K) {bits j : ℕ} (hb : bits < 64) (hj : j < 2 ^ bits) :
    novelAt (2 ^ bits + j) a = novelAt j a * normVanishingAt bits a := by
  rw [← eval_novel, Lvm6.X.novel_two_pow_add hb hj, Polynomial.eval_mul, eval_novel]
  simp [normVanishing, normVanishingAt, mul_comm, mul_left_comm, mul_assoc]

theorem hs_novelFoldG {z : C2} (hz : ev2 M z = 0) (a : K) (factors coeffs : List C2)
    (bits base : ℕ) (hb : bits ≤ 64)
    (hf : ∀ i < bits, ev2 M (factors.getD i z) = algebraMap K E2 (normVanishingAt i a)) :
    Hs c M (novelFoldG z factors coeffs bits base) fun out ↦ ev2 M out =
      ∑ j ∈ Finset.range (2 ^ bits),
        (coeffs.map (ev2 M)).getD (base + j) 0 * algebraMap K E2 (novelAt j a) := by
  induction bits generalizing base with
  | zero =>
    simp only [novelFoldG]
    apply hs_pure
    have he : novelAt 0 a = 1 := by simp [novelAt]
    rw [ev2_getDz (l := coeffs) rfl hz]
    simp [he]
  | succ bits ih =>
    have hlt : bits < 64 := by omega
    have hf' : ∀ i < bits, ev2 M (factors.getD i z) = algebraMap K E2 (normVanishingAt i a) :=
      fun i hi ↦ hf i (by omega)
    unfold novelFoldG
    refine hs_bind (ih base (by omega) hf') fun low hlo ↦
      hs_bind (ih (base + 2 ^ bits) (by omega) hf') fun high hhi ↦
      hs_mono (hs2_mul _ _ _) fun out ho ↦ ?_
    rw [ho, hlo, hhi, hf bits (by omega), pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, add_comm]
    apply congrArg (fun y : E2 ↦ (∑ j ∈ Finset.range (2 ^ bits),
      (coeffs.map (ev2 M)).getD (base + j) 0 * algebraMap K E2 (novelAt j a)) + y)
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [novelAt_two_pow_add a hlt (Finset.mem_range.mp hj), map_mul, Nat.add_assoc]
    ring

end Lvm6.QC

end ScopeTerminalHorner

section ScopeLvm6XDescGood
-- lvm6 X9 (X8a §3 item 2): the algebraic step from the builder's `GoodB` (on the machine) to X4's `goodAt d Tc W`
-- (the extractor's agreement predicate over `E2`): `encRow` is `encN` (`fwdRun_enc`), the columns and the word
-- are the `E2` coordinates (`encN_coord`, `ysF_coord`). Hence `sbSpec = agreeS (goodAt …)`. New.

/-!
# The builder's predicate is the extractor's

* **`encRow_eq`**: lane `q`'s encoding (`fwdNIR` of the zero-padded first `d + 1` column words) is
  `encN ptK (column q, first d + 1)` at every position `j < 2^ℓ`.
* **`goodB_iff_goodAt`**: with the round's word position-major at `buf` (`HoldsW`, table entry `(buf, 2·2^m)`) and
  column `2⟨u⟩ + i` holding coordinate `i` of `Tc u`, `GoodB … j ↔ goodAt d Tc W j` for `j < 2^ℓ`.
* **`sbSpec_eq_goodAt`**: hence `sbSpec … = agreeS ℓ (d + 1) (goodAt d Tc W)`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

/-- A zero-padded message's `encN` is the short message's. -/
theorem encN_pad (f : ℕ → BF64) {k n : ℕ} (hk : k ≤ n) (hf : ∀ x, k ≤ x → f x = 0) (j : ℕ) :
    encN ptK (fun x : Fin n ↦ f x) j = encN ptK (fun x : Fin k ↦ f x) j := by
  simp only [encN]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ f x * algebraMap BF64 BF64 ((novelX ptK x).eval (ptK j))) n,
    Fin.sum_univ_eq_sum_range (fun x ↦ f x * algebraMap BF64 BF64 ((novelX ptK x).eval (ptK j))) k,
    ← Finset.sum_range_add_sum_Ico _ hk,
    Finset.sum_eq_zero (s := Ico k n) (fun x hx ↦ by rw [hf x (Finset.mem_Ico.1 hx).1, zero_mul]), add_zero]

theorem coord_ext {z w : E2} (h : ∀ i : Fin 2, basisE2.coord i z = basisE2.coord i w) : z = w :=
  basisE2.ext_elem fun i ↦ by rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply]; exact h i

end Lvm6.X

end ScopeLvm6XDescGood

section ScopeLvm6XDescSbW
-- lvm6 X9 (X8a F-X8a-3): the builder `sbIR` meets `SbOkW` with `S = sbSpec`. X8a's one-piece proof timed out;
-- here it is four lemmas: the head (prologue, table, flag clear), the lane loop, the output, the assembly. New.

/-!
# The builder meets `SbOkW`

* **`sbHead_sem`**: after the prologue, `wtabNIR` and the flag clear: `q = 0`, the word's base and row stride in
  `bBase`/`bOcc`, the sources kept (`SrcEq`), the basis table (`TabOk`), every flag zero.
* **`sbLanes_sem`**: the lane loop (`loopK_runLe` over `laneB_sem`) runs `occ ≤ K` lanes: `FlagInv … occ`.
* **`sbIR_okW`**: with the listing (`scanIR_sem`) and `sbSpec_eq`, the builder meets
  `SbOkW I (sbIR …) B ℓ (sbSpec M₀ …) (PreB M₀ B ℓ r)`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

/-- The builder's head: prologue, basis table, flag clear. -/
def sbHead (N ℓ B tS : ℕ) : XIR := .seq (sIR (sbPro tS)) (.seq (wtabNIR N (tbA' B ℓ)) (zeroIR (2 ^ ℓ) (flA B ℓ)))

theorem semXIR_sbIR (I : Array Word) (N ℓ B colB str d tS K : ℕ) (s : St) :
    semXIR I (sbIR N ℓ B colB str d tS K) s = semXIR I (scanIR ℓ B d)
      (semXIR I (.loopK bC1 bOcc (toWord K) (laneB N ℓ B colB str d)) (semXIR I (sbHead N ℓ B tS) s)) := by
  simp only [sbIR, sbHead, semXIR_seq]

theorem hasOut_sbIR (N ℓ B colB str d tS K : ℕ) : hasOut (sbIR N ℓ B colB str d tS K) = false := by
  simp [sbIR, laneB, scanIR, scanBody, cmpBody, sbPro, hasOut, hasOut_sIR, mcpLoop, mcpBody, zeroIR, zeroBody,
    hasOut_wtabNIR', hasOut_fwdNIR']

/-- **The head**: `q = 0`, base and row stride loaded, sources kept, the table written, the flags zero. -/
theorem sbHead_sem (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B tS r : ℕ} (M₀ : Mem) (hN : N ≤ 64)
    (hN1 : 1 ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ s.M.size)
    (hNN : N * N ≤ 8 * 2 ^ ℓ) (hR : rd s.M xR = toWord r) (hS : SrcEq M₀ B ℓ s.M)
    (hT1 : OutB B ℓ (tS + 2 * r)) (hT2 : OutB B ℓ (tS + 2 * r + 1)) (hT3 : tS + 2 * r + 1 < 2 ^ 64) :
    let t := semXIR I (sbHead N ℓ B tS) s
    Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M bQ = toWord 0 ∧ rd t.M bBase = toWord (tbBase M₀ tS r) ∧
      rd t.M bOcc = toWord (tbOcc M₀ tS r) ∧ SrcEq M₀ B ℓ t.M ∧ TabOk N B ℓ t.M ∧
      ∀ j < 2 ^ ℓ, rd t.M (flA B ℓ + j) = 0 := by
  intro t
  have hs := hM.1
  have eS : sA B = B + 4096 := rfl
  have eF : flA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eT : tbA' B ℓ = B + 4096 + 2 ^ ℓ + 2 * 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hL : 2 ^ ℓ < 2 ^ 64 := by omega
  simp only [regs] at hB hs
  have hT1' := hT1
  simp only [OutB, regs] at hT1'
  obtain ⟨p0, p1, p2, p3⟩ := sbPro_run (tS := tS) (rd s.M) (rd s.M) hR (hM.2 0 (by decide)) (by omega)
    (by simp only [regs]; omega)
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s.M) (sbPro tS) s (rd s.M) hM (ok_sbPro tS) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) p0
  have eB : rd s.M (r + r + tS) = toWord (tbBase M₀ tS r) := by
    rw [show r + r + tS = tS + 2 * r by ring, hS _ hT1.1 hT1.2, tbBase, toWord_toNat]
  have eO : rd s.M (r + r + tS + 1) = toWord (tbOcc M₀ tS r) := by
    rw [show r + r + tS + 1 = tS + 2 * r + 1 by ring, hS _ hT2.1 hT2.2, tbOcc, toWord_toNat]
  have hBa1 := (a1 bBase (trkB (by decide) (by decide))).trans (p1.trans eB)
  have hO1 := (a1 bOcc (trkB (by decide) (by decide))).trans (p2.trans eO)
  have hQ1 := (a1 bQ (trkB (by decide) (by decide))).trans p3
  have z1 := size_sIR I (sbPro tS) s
  simp only [t, sbHead, semXIR_seq]
  generalize semXIR I (sIR (sbPro tS)) s = s1 at a1 a2 a3 hBa1 hO1 hQ1 z1
  obtain ⟨w1, w2, w3, w4⟩ := wtabNIR_sem I s1 a3 hN hN1 (tb := tbA' B ℓ) (by simp only [regs]; omega)
    (by omega) (by omega)
  have k2 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (wtabNIR N (tbA' B ℓ)) s1).M x = rd s1.M x := fun x h1 h2 ↦
    keepHi I (wf_wtabNIR ..) (allBelow_wtabNIR ..) s1 a3 h1 h2
  generalize semXIR I (wtabNIR N (tbA' B ℓ)) s1 = s2 at w1 w2 w3 w4 k2
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s2 w3 (n := 2 ^ ℓ) (dst := flA B ℓ) hL (by simp only [regs]; omega)
    (by omega) (by omega)
  have k3 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2).M x = rd s2.M x :=
    fun x h1 h2 ↦ keepHi I (wf_zeroIR ..) (allBelow_mono (by decide) (allBelow_zeroIR ..)) s2 w3 h1 h2
  have z3 := size_sem I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2
  generalize semXIR I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2 = s3 at c1 c2 c3 k3 z3
  have g3 : ∀ x, 190 ≤ x → x < 256 → rd s3.M x = rd s1.M x := fun x h1 h2 ↦ by
    rw [k3 x (by omega) h2, k2 x (by omega) h2]
  refine ⟨c3, by rw [z3, w4, z1], ?_, ?_, ?_, fun x hx hx' ↦ ?_, fun v hv i hi ↦ ?_, fun j hj ↦ c1 j hj⟩
  · rw [g3 _ (by decide) (by decide), hQ1]
  · rw [g3 _ (by decide) (by decide), hBa1]
  · rw [g3 _ (by decide) (by decide), hO1]
  · simp only [regs] at hx
    rw [c2 x (by simp only [regs]; omega) (by omega), w2 x (by simp only [regs]; omega) (by omega),
      a2 x (by simp only [regs]; omega), hS x (by simp only [regs]; omega) hx']
  · have := w1 v hv i hi
    simp only [rdK] at this ⊢
    rw [c2 _ (by simp only [regs]; omega) (by omega), this]

/-- **The lane loop**: from the head's state, `occ ≤ K` lanes; afterwards flag `j` is zero iff every lane agrees. -/
theorem sbLanes_sem (I : Array Word) (t : St) (hM : Inv t.M) {N ℓ B colB str d tS r K : ℕ} (M₀ : Mem)
    (hN : N ≤ 64) (hℓN : ℓ ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ t.M.size)
    (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 1 ≤ 2 ^ ℓ) (hK : K < 2 ^ 64) (hoK : tbOcc M₀ tS r ≤ K)
    (hW : ∀ q < tbOcc M₀ tS r, ∀ j < 2 ^ ℓ, OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ q < tbOcc M₀ tS r, (∀ x < d + 1, OutB B ℓ (colB + str * q + x)) ∧ colB + str * q + (d + 1) < 2 ^ 64)
    (hQ : rd t.M bQ = toWord 0) (hBa : rd t.M bBase = toWord (tbBase M₀ tS r))
    (hO : rd t.M bOcc = toWord (tbOcc M₀ tS r)) (hS : SrcEq M₀ B ℓ t.M) (hT : TabOk N B ℓ t.M)
    (hF : ∀ j < 2 ^ ℓ, rd t.M (flA B ℓ + j) = 0) :
    let t' := semXIR I (.loopK bC1 bOcc (toWord K) (laneB N ℓ B colB str d)) t
    Inv t'.M ∧ t'.M.size = t.M.size ∧ SrcEq M₀ B ℓ t'.M ∧
      FlagInv M₀ N ℓ B colB str d tS r (tbOcc M₀ tS r) t'.M := by
  intro t'
  have hs := hM.1
  simp only [regs] at hB hs
  let Q : ℕ → St → Prop := fun q u ↦ Inv u.M ∧ u.M.size = t.M.size ∧ rd u.M bQ = toWord q ∧
    rd u.M bBase = toWord (tbBase M₀ tS r) ∧ rd u.M bOcc = toWord (tbOcc M₀ tS r) ∧ SrcEq M₀ B ℓ u.M ∧
    TabOk N B ℓ u.M ∧ FlagInv M₀ N ℓ B colB str d tS r q u.M
  have hE0 : ∀ i, i ≠ bC1 → i ≠ cTmp → rd (entryK bC1 bOcc (toWord K) t.M) i = rd t.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hH0 : ∀ x, regs ≤ x → rd (entryK bC1 bOcc (toWord K) t.M) x = rd t.M x := fun x hx ↦
    hE0 x (by simp only [regs, bC1] at hx ⊢; omega) (by simp only [regs, cTmp] at hx ⊢; omega)
  have h0 : Q 0 ⟨entryK bC1 bOcc (toWord K) t.M, t.o⟩ := by
    refine ⟨inv_entryK hM (by decide), by simp only [size_entryK], ?_, ?_, ?_, hS.of_heap hH0,
      hT.of_heap (by simp only [regs]; omega) hH0, fun j hj ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), hQ]
    · rw [hE0 _ (by decide) (by decide), hBa]
    · rw [hE0 _ (by decide) (by decide), hO]
    · refine ⟨fun _ q' hq' ↦ absurd hq' (Nat.not_lt_zero _), fun _ ↦ ?_⟩
      rw [hH0 _ (by simp only [regs, flA, yA]; omega), hF j hj]
  have hstep : ∀ q u, q < tbOcc M₀ tS r → Q q u →
      Q (q + 1) (decS bC1 (semXIR I (laneB N ℓ B colB str d) u)) := by
    rintro q u hq ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := laneB_sem I u i1 M₀ hN hℓN (by simp only [regs]; omega) hE
      (by omega) hNN hd (hW q hq) (hC q hq).1 (hC q hq).2 i3 i4 i5 i6 i7 i8
    have hh : ∀ x, regs ≤ x → rd (decS bC1 (semXIR I (laneB N ℓ B colB str d) u)).M x =
        rd (semXIR I (laneB N ℓ B colB str d) u).M x := fun x hx ↦
      rd_decS (by simp only [regs, bC1] at hx ⊢; omega) _
    refine ⟨inv_decS l1 (by decide), by rw [size_decS, size_sem, i2], ?_, ?_, ?_, l5.of_heap hh,
      l6.of_heap (by simp only [regs]; omega) hh, l7.of_heap (by simp only [regs]; omega) hh⟩
    · rw [rd_decS (by decide), l2]
    · rw [rd_decS (by decide), l3, i4]
    · rw [rd_decS (by decide), l4, i5]
  obtain ⟨g1, g2, -, -, -, g6, -, g8⟩ := loopK_runLe I (laneB N ℓ B colB str d) Q t hM (c := bC1) (n := bOcc)
    (m := tbOcc M₀ tS r) (K := K) (by decide) (by decide) (by decide) (by decide) hO hoK hK h0 hstep
  exact ⟨g1, g2, g6, g8⟩

open Classical in
/-- **The agreement-set builder meets `SbOkW`** with `S = sbSpec M₀ …` (the first `d + 3` positions where every
lane `q < occ` encodes to the round's folded word), from `PreB M₀ B ℓ r`: the round's table entry, the folded word
and the columns lie outside the scratch, `occ ≤ K`, `d + 3 ≤ 2^ℓ`, the basis table fits the scratch. -/
theorem sbIR_okW (I : Array Word) {N ℓ B colB str d tS K r : ℕ} (M₀ : Mem) (hN : N ≤ 64) (hN1 : 1 ≤ N)
    (hℓN : ℓ ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 3 ≤ 2 ^ ℓ)
    (hK : K < 2 ^ 64) (hoK : tbOcc M₀ tS r ≤ K)
    (hT1 : OutB B ℓ (tS + 2 * r)) (hT2 : OutB B ℓ (tS + 2 * r + 1)) (hT3 : tS + 2 * r + 1 < 2 ^ 64)
    (hW : ∀ q < tbOcc M₀ tS r, ∀ j < 2 ^ ℓ, OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ q < tbOcc M₀ tS r, (∀ x < d + 1, OutB B ℓ (colB + str * q + x)) ∧ colB + str * q + (d + 1) < 2 ^ 64) :
    SbOkW I (sbIR N ℓ B colB str d tS K) B ℓ (sbSpec M₀ N ℓ colB str d tS r) (PreB M₀ B ℓ r) := by
  rintro s ⟨hR, hS⟩ hM hsz
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := sbHead_sem I s hM M₀ hN hN1 hB hE hsz hNN hR hS hT1 hT2 hT3
    (N := N) (ℓ := ℓ) (tS := tS)
  have hsz1 : fdEnd B ℓ ≤ (semXIR I (sbHead N ℓ B tS) s).M.size := by rw [a2]; exact hsz
  obtain ⟨g1, g2, g6, g8⟩ := sbLanes_sem I _ a1 M₀ hN hℓN hB hE hsz1 hNN (by omega) hK hoK hW hC a3 a4 a5 a6 a7
    a8 (colB := colB) (str := str) (d := d)
  have hsz2 : fdEnd B ℓ ≤ (semXIR I (.loopK bC1 bOcc (toWord K) (laneB N ℓ B colB str d))
      (semXIR I (sbHead N ℓ B tS) s)).M.size := by rw [g2]; exact hsz1
  have hG : ∀ j < 2 ^ ℓ, rd (semXIR I (.loopK bC1 bOcc (toWord K) (laneB N ℓ B colB str d))
      (semXIR I (sbHead N ℓ B tS) s)).M (flA B ℓ + j) = 0 ↔
      (fun j ↦ @decide (GoodB M₀ N ℓ colB str d tS r j) (Classical.propDecidable _)) j = true := fun j hj ↦
    (g8 j hj).trans (@decide_eq_true_iff (GoodB M₀ N ℓ colB str d tS r j) (Classical.propDecidable _)).symm
  obtain ⟨d1, d2, d3⟩ := scanIR_sem I _ g1 _ hB hE hsz2 hd hG
  rw [sbSpec_eq, semXIR_sbIR]
  refine ⟨d2, d1, ?_, fun x hx hx' ↦ ?_⟩
  · rw [← semXIR_sbIR]; exact sem_o I _ s (hasOut_sbIR ..)
  · have hdE : sA B + (d + 3) ≤ fdEnd B ℓ := by simp only [sA, fdEnd]; omega
    rw [d3 x hx (by omega), g6 x hx hx', hS x hx hx']

end Lvm6.X

end ScopeLvm6XDescSbW

section ScopeLvm6XDescTr
-- lvm6 X9 (X8a §3 item 4, M4): a level's transition `trIR`: the fold chain (`foldIR` per round, buffer `k` to
-- buffer `k + 1`, W1's `foldQ` at `domE`) and the round tables the loaders (`ldF`, table `tb`) and the builder
-- (`sbIR`, table `tS`) read; `levelX_sem_tr` discharges `levelX_sem`'s transition hypothesis. New.

/-!
# A level's transition: the fold chain and the round tables

* **`foldsIR h m j bf ch`**: `j` folds, fold `k` reads buffer `bf k` (a word on `m + j − k` lane variables,
  position-major, `HoldsW`) and the challenge pair at `ch k`, and writes buffer `bf (k + 1)`.
  **`ChainW`**: buffer `k` holds the word folded by the first `k` challenges (the shape of X4's `foldsQX`).
  **`foldsIR_sem`**: `ChainW` after the chain, `Inv`, no output, the heap outside buffers `1..j` kept.
* **`wrsIR`** (stores of constants), **`tabsIR`**: round `r`'s entries (decode order: round `0` is the most folded
  word): `tb + 2r ↦ (bf (j−1−r), 2·2^(m+1+r))` (the unfolded word, for `ldF`), `tS + 2r ↦ (bf (j−r), 2·2^(m+r))` (the
  folded word, for `sbIR`). **`TabW`**, **`tabsIR_sem`**, **`TabW.entries`** (the entries as `tbBase`/`tbOcc`).
* **`trIR`** `= foldsIR ; tabsIR`; **`trIR_sem`**; **`levelX_sem_tr`**: `levelX_sem` with `L.tr = trIR …` and
  `M₀` = the heap after the transition, from `Q 0` of any state with the chain and the tables.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

attribute [local irreducible] entryK storeM

/-! ## Words under a heap frame -/

theorem rdE2_of_frame {M M' : Mem} {a : ℕ} (h0 : rd M' a = rd M a) (h1 : rd M' (a + 1) = rd M (a + 1)) :
    rdE2 M' a = rdE2 M a := by
  simp only [rdE2, rdK, h0, h1]

theorem HoldsW.of_frame {M M' : Mem} {buf h m : ℕ} {W : Wd E2 (2 ^ h) m} (hW : HoldsW M buf h m W)
    (hf : ∀ x, buf ≤ x → x < buf + 2 * 2 ^ (h + m) → rd M' x = rd M x) : HoldsW M' buf h m W := by
  intro p u
  have hu := bitsToNat_lt u
  have hp := p.isLt
  have hk : (p : ℕ) * 2 ^ m + bitsToNat u < 2 ^ (h + m) := by
    rw [pow_add]
    have : ((p : ℕ) + 1) * 2 ^ m ≤ 2 ^ h * 2 ^ m := Nat.mul_le_mul_right _ hp
    rw [Nat.add_mul, one_mul] at this
    omega
  rw [← hW p u]
  exact rdE2_of_frame (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))

/-! ## The fold chain -/

/-- **`j` folds**: buffer `bf k` (on `m + j − k` lane variables) to `bf (k + 1)`, challenge pair at `ch k`. -/
def foldsIR (h : ℕ) : (m j : ℕ) → (bf ch : ℕ → ℕ) → XIR
  | _, 0, _, _ => .blk []
  | m, j + 1, bf, ch => .seq (foldIR h (m + j) (bf 0) (bf 1) (ch 0))
      (foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1)))

/-- **The chain's words**: buffer `k` holds the word folded by the first `k` challenges (X4's `foldsQX`). -/
def ChainW (M : Mem) (h : ℕ) (hh : h ≤ 64) : (m j : ℕ) → (bf : ℕ → ℕ) → List (E2 × E2) →
    Wd E2 (2 ^ h) (m + j) → Prop
  | m, 0, bf, _, W => HoldsW M (bf 0) h m W
  | m, j + 1, bf, ch, W => HoldsW M (bf 0) h (m + j + 1) W ∧
      ChainW M h hh m j (fun k ↦ bf (k + 1)) ch.tail (foldQ (domE h hh) (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 W)

/-- Buffer `k`'s size (words) in a chain of `j` folds down to `m` lane variables. -/
def bsz (h m j k : ℕ) : ℕ := 2 * 2 ^ (h + (m + j - k))

theorem bsz_zero (h m j : ℕ) : bsz h m (j + 1) 0 = 4 * 2 ^ (h + (m + j)) := by
  rw [bsz, show h + (m + (j + 1) - 0) = h + (m + j) + 1 by omega, pow_succ]; ring

theorem bsz_one (h m j : ℕ) : bsz h m (j + 1) 1 = 2 * 2 ^ (h + (m + j)) := by
  rw [bsz, show m + (j + 1) - 1 = m + j by omega]

theorem bsz_succ (h m j k : ℕ) : bsz h m (j + 1) (k + 1) = bsz h m j k := by
  rw [bsz, bsz, show m + (j + 1) - (k + 1) = m + j - k by omega]

theorem getD_tail' {α : Type} (l : List α) (d : α) (k : ℕ) : l.tail.getD k d = l.getD (k + 1) d := by
  cases l <;> simp

theorem headD_eq_getD {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by
  cases l <;> simp

/-- **The fold chain on the machine.** -/
theorem foldsIR_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) (m : ℕ) :
    ∀ (j : ℕ) (bf ch : ℕ → ℕ) (l : List (E2 × E2)) (W : Wd E2 (2 ^ h) (m + j)) (s : St), Inv s.M →
      m + j < 64 →
      (∀ k ≤ j, regs ≤ bf k ∧ bf k + bsz h m j k < 2 ^ 64 ∧ bf k + bsz h m j k ≤ s.M.size) →
      (∀ k < j, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64) →
      (∀ k ≤ j, ∀ k' ≤ j, k ≠ k' → bf k + bsz h m j k ≤ bf k' ∨ bf k' + bsz h m j k' ≤ bf k) →
      (∀ k < j, ∀ k', 1 ≤ k' → k' ≤ j → ch k + 4 ≤ bf k' ∨ bf k' + bsz h m j k' ≤ ch k) →
      HoldsW s.M (bf 0) h (m + j) W →
      (∀ k < j, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) →
      ChainW (semXIR I (foldsIR h m j bf ch) s).M h hh m j bf l W ∧ Inv (semXIR I (foldsIR h m j bf ch) s).M ∧
        (semXIR I (foldsIR h m j bf ch) s).o = s.o ∧
        (semXIR I (foldsIR h m j bf ch) s).M.size = s.M.size ∧
        ∀ x, regs ≤ x → (∀ k, 1 ≤ k → k ≤ j → x < bf k ∨ bf k + bsz h m j k ≤ x) →
          rd (semXIR I (foldsIR h m j bf ch) s).M x = rd s.M x
  | 0, bf, ch, l, W, s, hM, _, _, _, _, _, hW, _ => ⟨hW, hM, rfl, rfl, fun _ _ _ ↦ rfl⟩
  | j + 1, bf, ch, l, W, s, hM, hm, hB, hC, hD, hDC, hW, hch => by
    have hs := hM.1
    simp only [regs] at hs
    obtain ⟨b0, b0', b0s⟩ := hB 0 (by omega)
    obtain ⟨b1, b1', b1s⟩ := hB 1 (by omega)
    rw [bsz_zero] at b0' b0s
    rw [bsz_one] at b1' b1s
    obtain ⟨c0, c0'⟩ := hC 0 (by omega)
    have d01 := hD 0 (by omega) 1 (by omega) (by omega)
    rw [bsz_zero, bsz_one] at d01
    have dc := hDC 0 (by omega) 1 le_rfl (by omega)
    rw [bsz_one] at dc
    obtain ⟨hα, hβ⟩ := hch 0 (by omega)
    rw [← headD_eq_getD] at hα hβ
    -- the first fold
    have H1 := foldIR_holds I s hM hh (m := m + j) (by omega) b0 (by omega) c0 c0' b1 b1' b1s (by omega) dc hW hα hβ
    obtain ⟨-, f2, f3, f4⟩ := foldIR_sem I s hM (h := h) (m := m + j) (inB := bf 0) (outB := bf 1) (chA := ch 0)
      (by omega) b0 (by omega) c0 c0' b1 b1' b1s (by omega) dc
    have z1 := size_sem I (foldIR h (m + j) (bf 0) (bf 1) (ch 0)) s
    simp only [foldsIR, semXIR_seq]
    generalize semXIR I (foldIR h (m + j) (bf 0) (bf 1) (ch 0)) s = s1 at H1 f2 f3 f4 z1
    -- the rest
    obtain ⟨g1, g2, g3, g4, g5⟩ := foldsIR_sem I hh m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1)) l.tail _ s1 f3
      (by omega)
      (fun k hk ↦ by
        obtain ⟨x1, x2, x3⟩ := hB (k + 1) (by omega)
        rw [bsz_succ] at x2 x3
        exact ⟨x1, x2, by rw [z1]; exact x3⟩)
      (fun k hk ↦ hC (k + 1) (by omega))
      (fun k hk k' hk' hne ↦ by
        have := hD (k + 1) (by omega) (k' + 1) (by omega) (by omega)
        rwa [bsz_succ, bsz_succ] at this)
      (fun k hk k' hk1 hk' ↦ by
        have := hDC (k + 1) (by omega) (k' + 1) (by omega) (by omega)
        rwa [bsz_succ] at this)
      H1
      (fun k hk ↦ by
        obtain ⟨e1, e2⟩ := hch (k + 1) (by omega)
        have hd := hDC (k + 1) (by omega) 1 le_rfl (by omega)
        rw [bsz_one] at hd
        obtain ⟨x1, -⟩ := hC (k + 1) (by omega)
        simp only [regs] at x1
        rw [getD_tail']
        refine ⟨(rdE2_of_frame (f2 _ (by simp only [regs]; omega) (by omega))
          (f2 _ (by simp only [regs]; omega) (by omega))).trans e1,
          (rdE2_of_frame (f2 _ (by simp only [regs]; omega) (by omega))
          (f2 _ (by simp only [regs]; omega) (by omega))).trans e2⟩)
    have hfr : ∀ x, regs ≤ x → (∀ k, 1 ≤ k → k ≤ j + 1 → x < bf k ∨ bf k + bsz h m (j + 1) k ≤ x) →
        rd (semXIR I (foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1))) s1).M x = rd s.M x := by
      intro x hx hk
      rw [g5 x hx (fun k h1 h2 ↦ by have := hk (k + 1) (by omega) (by omega); rwa [bsz_succ] at this)]
      have := hk 1 le_rfl (by omega)
      rw [bsz_one] at this
      exact f2 x hx this
    have e2 : 2 ^ (h + (m + (j + 1))) = 2 * 2 ^ (h + (m + j)) := by
      rw [show h + (m + (j + 1)) = h + (m + j) + 1 by omega, pow_succ]; ring
    have hc : ChainW (semXIR I (foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1))) s1).M h hh m (j + 1) bf l
        W := by
      rw [ChainW]
      refine ⟨hW.of_frame fun x h1 h2 ↦ hfr x (by simp only [regs] at b0 ⊢; omega) fun k hk1 hk2 ↦ ?_, g1⟩
      have := hD 0 (by omega) k (by omega) (by omega)
      rw [bsz_zero] at this
      rw [e2] at h2
      omega
    exact ⟨hc, g2, g3.trans f4, g4.trans (by rw [z1]), hfr⟩

/-! ## Stores of constants -/

/-- A store register. -/ def tA : ℕ := 236
/-- A store register. -/ def tV : ℕ := 237

/-- `M[a] := v`. -/
def wrIR (a v : ℕ) : XIR := .seq (sIR [.cst tA (toWord a), .cst tV (toWord v)]) (.store tA tV)

theorem wrIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {a v : ℕ} (ha : regs ≤ a) (ha2 : a < 2 ^ 64)
    (hsz : a < s.M.size) :
    rd (semXIR I (wrIR a v) s).M a = toWord v ∧
      (∀ x, regs ≤ x → x ≠ a → rd (semXIR I (wrIR a v) s).M x = rd s.M x) ∧ Inv (semXIR I (wrIR a v) s).M ∧
      (semXIR I (wrIR a v) s).M.size = s.M.size ∧ (semXIR I (wrIR a v) s).o = s.o := by
  obtain ⟨a1, a2, a3, a4⟩ := sIR_sem I (rd s.M) [.cst tA (toWord a), .cst tV (toWord v)] s (rd s.M) hM
    (by simp +decide [SOp.Ok, regs, tA, tV]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by simp [sLd, SOp.LdOk])
  have r1 : rd (semXIR I (sIR [.cst tA (toWord a), .cst tV (toWord v)]) s).M tA = toWord a := by
    rw [a1 _ ((show Trk tA from ⟨by decide, Or.inr (by decide)⟩))]
    simp [sRun, SOp.step, Function.update_apply, tA, tV]
  have r2 : rd (semXIR I (sIR [.cst tA (toWord a), .cst tV (toWord v)]) s).M tV = toWord v := by
    rw [a1 _ ((show Trk tV from ⟨by decide, Or.inr (by decide)⟩))]
    simp [sRun, SOp.step, Function.update_apply, tA, tV]
  have z1 := size_sIR I [.cst tA (toWord a), .cst tV (toWord v)] s
  rw [wrIR, semXIR_seq]
  generalize semXIR I (sIR [.cst tA (toWord a), .cst tV (toWord v)]) s = s1 at a1 a2 a3 a4 r1 r2 z1
  obtain ⟨w1, w2, w3⟩ := store_sem I s1 a3 (p := tA) (v := tV) (x := a) (by decide) (by decide) r1 ha ha2
    (by rw [z1]; exact hsz)
  refine ⟨w1.trans r2, fun x hx hxa ↦ ?_, w3, by rw [size_sem, z1], a4⟩
  rw [w2 x hxa (by simp only [regs, cTmp] at hx ⊢; omega), a2 x hx]

/-- Stores of constants, in order. -/
def wrsIR : List (ℕ × ℕ) → XIR
  | [] => .blk []
  | (a, v) :: t => .seq (wrIR a v) (wrsIR t)

theorem wrsIR_sem (I : Array Word) : ∀ (l : List (ℕ × ℕ)) (s : St), Inv s.M →
    (∀ p ∈ l, regs ≤ p.1 ∧ p.1 < 2 ^ 64 ∧ p.1 < s.M.size) → (l.map Prod.fst).Nodup →
    (∀ p ∈ l, rd (semXIR I (wrsIR l) s).M p.1 = toWord p.2) ∧
      (∀ x, regs ≤ x → x ∉ l.map Prod.fst → rd (semXIR I (wrsIR l) s).M x = rd s.M x) ∧
      Inv (semXIR I (wrsIR l) s).M ∧ (semXIR I (wrsIR l) s).M.size = s.M.size ∧ (semXIR I (wrsIR l) s).o = s.o
  | [], s, hM, _, _ => ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ _ _ ↦ rfl, hM, rfl, rfl⟩
  | (a, v) :: t, s, hM, hl, hnd => by
    obtain ⟨ha, ha2, has⟩ := hl (a, v) List.mem_cons_self
    obtain ⟨w1, w2, w3, w4, w5⟩ := wrIR_sem I s hM (v := v) ha ha2 has
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [wrsIR, semXIR_seq]
    generalize semXIR I (wrIR a v) s = s1 at w1 w2 w3 w4 w5
    obtain ⟨b1, b2, b3, b4, b5⟩ := wrsIR_sem I t s1 w3
      (fun p hp ↦ by obtain ⟨x1, x2, x3⟩ := hl p (List.mem_cons_of_mem _ hp); exact ⟨x1, x2, by rw [w4]; exact x3⟩)
      hnd.2
    refine ⟨fun p hp ↦ ?_, fun x hx hxl ↦ ?_, b3, b4.trans w4, b5.trans w5⟩
    · rcases List.mem_cons.1 hp with e | hp'
      · subst e; rw [b2 a ha hnd.1, w1]
      · exact b1 p hp'
    · rw [List.map_cons, List.mem_cons, not_or] at hxl
      rw [b2 x hx hxl.2, w2 x hx hxl.1]

/-! ## The round tables -/

/-- Round `r`'s entries: `tb + 2r` the unfolded word (buffer `j − 1 − r`), `tS + 2r` the folded one (`j − r`). -/
def tabL (j m tb tS : ℕ) (bf : ℕ → ℕ) (r : ℕ) : List (ℕ × ℕ) :=
  [(tb + 2 * r, bf (j - 1 - r)), (tb + 2 * r + 1, 2 * 2 ^ (m + 1 + r)), (tS + 2 * r, bf (j - r)),
    (tS + 2 * r + 1, 2 * 2 ^ (m + r))]

/-- The tables of rounds `r < n`. -/
def tabsIR (j m tb tS : ℕ) (bf : ℕ → ℕ) : ℕ → XIR
  | 0 => .blk []
  | n + 1 => .seq (tabsIR j m tb tS bf n) (wrsIR (tabL j m tb tS bf n))

/-- **The tables hold rounds `r < n`.** -/
def TabW (M : Mem) (j m tb tS : ℕ) (bf : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ r < n, rd M (tb + 2 * r) = toWord (bf (j - 1 - r)) ∧ rd M (tb + 2 * r + 1) = toWord (2 * 2 ^ (m + 1 + r)) ∧
    rd M (tS + 2 * r) = toWord (bf (j - r)) ∧ rd M (tS + 2 * r + 1) = toWord (2 * 2 ^ (m + r))

theorem tabsIR_sem (I : Array Word) {j m tb tS : ℕ} {bf : ℕ → ℕ} (htb : regs ≤ tb) (htS : regs ≤ tS)
    (hd : tb + 2 * j ≤ tS ∨ tS + 2 * j ≤ tb) (h64 : tb + 2 * j < 2 ^ 64) (h64' : tS + 2 * j < 2 ^ 64) :
    ∀ n ≤ j, ∀ s : St, Inv s.M → tb + 2 * j ≤ s.M.size → tS + 2 * j ≤ s.M.size →
      TabW (semXIR I (tabsIR j m tb tS bf n) s).M j m tb tS bf n ∧ Inv (semXIR I (tabsIR j m tb tS bf n) s).M ∧
        (semXIR I (tabsIR j m tb tS bf n) s).M.size = s.M.size ∧ (semXIR I (tabsIR j m tb tS bf n) s).o = s.o ∧
        ∀ x, regs ≤ x → (x < tb ∨ tb + 2 * n ≤ x) → (x < tS ∨ tS + 2 * n ≤ x) →
          rd (semXIR I (tabsIR j m tb tS bf n) s).M x = rd s.M x
  | 0, _, s, hM, _, _ => ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), hM, rfl, rfl, fun _ _ _ _ ↦ rfl⟩
  | n + 1, hn, s, hM, hs1, hs2 => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := tabsIR_sem I htb htS hd h64 h64' n (by omega) s hM hs1 hs2
    simp only [regs] at htb htS
    simp only [tabsIR, semXIR_seq]
    generalize semXIR I (tabsIR j m tb tS bf n) s = s1 at a1 a2 a3 a4 a5
    obtain ⟨b1, b2, b3, b4, b5⟩ := wrsIR_sem I (tabL j m tb tS bf n) s1 a2
      (by simp only [tabL, List.mem_cons, List.mem_nil_iff, or_false]; rintro p (rfl | rfl | rfl | rfl) <;>
        simp only [regs] <;> omega)
      (by simp only [tabL, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
        or_false, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]; omega)
    have hnot : ∀ x, x < tb ∨ tb + 2 * (n + 1) ≤ x → x < tS ∨ tS + 2 * (n + 1) ≤ x →
        x ∉ (tabL j m tb tS bf n).map Prod.fst := fun x h1 h2 ↦ by
      simp only [tabL, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false]; omega
    refine ⟨fun r hr ↦ ?_, b3, b4.trans a3, b5.trans a4, fun x hx h1 h2 ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hrn
      · obtain ⟨e1, e2, e3, e4⟩ := a1 r hr
        have hn1 : ∀ y, (y = tb + 2 * r ∨ y = tb + 2 * r + 1 ∨ y = tS + 2 * r ∨ y = tS + 2 * r + 1) →
            y ∉ (tabL j m tb tS bf n).map Prod.fst := fun y hy ↦ by
          simp only [tabL, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false]; omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [b2 _ (by simp only [regs]; omega) (hn1 _ (by omega)), e1]
        · rw [b2 _ (by simp only [regs]; omega) (hn1 _ (by omega)), e2]
        · rw [b2 _ (by simp only [regs]; omega) (hn1 _ (by omega)), e3]
        · rw [b2 _ (by simp only [regs]; omega) (hn1 _ (by omega)), e4]
      · rw [hrn]
        exact ⟨b1 (tb + 2 * n, bf (j - 1 - n)) (by simp [tabL]), b1 (tb + 2 * n + 1, 2 * 2 ^ (m + 1 + n))
          (by simp [tabL]), b1 (tS + 2 * n, bf (j - n)) (by simp [tabL]),
          b1 (tS + 2 * n + 1, 2 * 2 ^ (m + n)) (by simp [tabL])⟩
    · rw [b2 x hx (hnot x h1 h2), a5 x hx (by omega) (by omega)]

/-- **The tables as the loaders and the builder read them** (`tbBase`/`tbOcc`). -/
theorem TabW.entries {M : Mem} {j m tb tS n : ℕ} {bf : ℕ → ℕ} (hT : TabW M j m tb tS bf n)
    (hbf : ∀ k ≤ j, bf k < 2 ^ 64) (hmj : m + j < 63) {r : ℕ} (hr : r < n) (hrj : r < j) :
    Lvm6.X.tbBase M tb r = bf (j - 1 - r) ∧ tbOcc M tb r = 2 * 2 ^ (m + 1 + r) ∧
      Lvm6.X.tbBase M tS r = bf (j - r) ∧ tbOcc M tS r = 2 * 2 ^ (m + r) := by
  obtain ⟨e1, e2, e3, e4⟩ := hT r hr
  have p1 : 2 * 2 ^ (m + 1 + r) < 2 ^ 64 := by
    rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have p2 : 2 * 2 ^ (m + r) < 2 ^ 64 := by
    rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  simp only [Lvm6.X.tbBase, tbOcc, e1, e2, e3, e4, toNat_toWord (hbf (j - 1 - r) (by omega)),
    toNat_toWord (hbf (j - r) (by omega)), toNat_toWord p1, toNat_toWord p2, and_self]

/-! ## The transition -/

/-- **A level's transition**: the fold chain, then the round tables. -/
def trIR (h m j : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR := .seq (foldsIR h m j bf ch) (tabsIR j m tb tS bf j)

/-- **The transition on the machine**: the chain's words and the tables. -/
theorem trIR_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) {m j : ℕ} {bf ch : ℕ → ℕ} {tb tS : ℕ}
    (l : List (E2 × E2)) (W : Wd E2 (2 ^ h) (m + j)) (s : St) (hM : Inv s.M) (hm : m + j < 64)
    (hB : ∀ k ≤ j, regs ≤ bf k ∧ bf k + bsz h m j k < 2 ^ 64 ∧ bf k + bsz h m j k ≤ s.M.size)
    (hC : ∀ k < j, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64)
    (hD : ∀ k ≤ j, ∀ k' ≤ j, k ≠ k' → bf k + bsz h m j k ≤ bf k' ∨ bf k' + bsz h m j k' ≤ bf k)
    (hDC : ∀ k < j, ∀ k', 1 ≤ k' → k' ≤ j → ch k + 4 ≤ bf k' ∨ bf k' + bsz h m j k' ≤ ch k)
    (htb : regs ≤ tb) (htS : regs ≤ tS) (hd : tb + 2 * j ≤ tS ∨ tS + 2 * j ≤ tb) (h64 : tb + 2 * j < 2 ^ 64)
    (h64' : tS + 2 * j < 2 ^ 64) (hs1 : tb + 2 * j ≤ s.M.size) (hs2 : tS + 2 * j ≤ s.M.size)
    (hDT : ∀ k ≤ j, (tb + 2 * j ≤ bf k ∨ bf k + bsz h m j k ≤ tb) ∧
      (tS + 2 * j ≤ bf k ∨ bf k + bsz h m j k ≤ tS))
    (hW : HoldsW s.M (bf 0) h (m + j) W)
    (hch : ∀ k < j, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) :
    let s' := semXIR I (trIR h m j bf ch tb tS) s
    ChainW s'.M h hh m j bf l W ∧ TabW s'.M j m tb tS bf j ∧ Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
      ∀ x, regs ≤ x → (∀ k, 1 ≤ k → k ≤ j → x < bf k ∨ bf k + bsz h m j k ≤ x) →
        (x < tb ∨ tb + 2 * j ≤ x) → (x < tS ∨ tS + 2 * j ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  obtain ⟨a1, a2, a3, a4, a5⟩ := foldsIR_sem I hh m j bf ch l W s hM hm hB hC hD hDC hW hch
  simp only [s', trIR, semXIR_seq]
  generalize semXIR I (foldsIR h m j bf ch) s = s1 at a1 a2 a3 a4 a5
  obtain ⟨b1, b2, b3, b4, b5⟩ := tabsIR_sem I (m := m) (bf := bf) htb htS hd h64 h64' j le_rfl s1 a2
    (by rw [a4]; exact hs1) (by rw [a4]; exact hs2)
  refine ⟨?_, b1, b2, b4.trans a3, b3.trans a4, fun x hx hk h1 h2 ↦ by rw [b5 x hx h1 h2, a5 x hx hk]⟩
  -- the chain survives the tables: its buffers lie outside them
  have keep : ∀ (j' : ℕ) (bf' : ℕ → ℕ) (l' : List (E2 × E2)) (W' : Wd E2 (2 ^ h) (m + j')),
      (∀ k ≤ j', ∀ x, bf' k ≤ x → x < bf' k + bsz h m j' k →
        rd (semXIR I (tabsIR j m tb tS bf j) s1).M x = rd s1.M x) →
      ChainW s1.M h hh m j' bf' l' W' → ChainW (semXIR I (tabsIR j m tb tS bf j) s1).M h hh m j' bf' l' W' := by
    intro j'
    induction j' with
    | zero =>
      intro bf' l' W' hk hc
      rw [ChainW] at hc ⊢
      exact HoldsW.of_frame hc fun x h1 h2 ↦ hk 0 le_rfl x h1 (by simpa [bsz] using h2)
    | succ j' ih =>
      intro bf' l' W' hk hc
      rw [ChainW] at hc ⊢
      refine ⟨HoldsW.of_frame hc.1 fun x h1 h2 ↦ hk 0 (by omega) x h1 ?_, ih _ _ _ (fun k hk' x h1 h2 ↦
        hk (k + 1) (by omega) x h1 (by rwa [bsz_succ])) hc.2⟩
      rw [bsz_zero]; rw [show h + (m + j' + 1) = h + (m + j') + 1 by omega, pow_succ] at h2; omega
  refine keep j bf l W (fun k hk x h1 h2 ↦ b5 x ?_ ?_ ?_) a1
  · have := (hB k hk).1; simp only [regs] at this ⊢; omega
  · have := (hDT k hk).1; omega
  · have := (hDT k hk).2; omega

/-! ## The transition as a part (`PartOk … trCap`) -/

theorem wf_foldsIR (h : ℕ) : ∀ m j (bf ch : ℕ → ℕ), WF (foldsIR h m j bf ch)
  | _, 0, _, _ => by simp [foldsIR, WF]
  | m, j + 1, bf, ch => ⟨wf_foldIR .., wf_foldsIR h m j _ _⟩

theorem noLoopT_foldsIR (h : ℕ) : ∀ m j (bf ch : ℕ → ℕ), NoLoopT (foldsIR h m j bf ch)
  | _, 0, _, _ => by simp [foldsIR, NoLoopT]
  | m, j + 1, bf, ch => ⟨noLoopT_foldIR .., noLoopT_foldsIR h m j _ _⟩

theorem outs_foldsIR (h t : ℕ) : ∀ m j (bf ch : ℕ → ℕ), outs (foldsIR h m j bf ch) t = 0
  | _, 0, _, _ => by simp [foldsIR, outs]
  | m, j + 1, bf, ch => by simp only [foldsIR, outs, outs_foldIR, outs_foldsIR h t m j, Nat.add_zero]

theorem cost_foldsIR_le (h t : ℕ) : ∀ m j (bf ch : ℕ → ℕ), h + (m + j) < 64 →
    cost (foldsIR h m j bf ch) t ≤ 1 + j * (43 + 152 * 2 ^ (h + (m + j)))
  | _, 0, _, _, _ => by simp [foldsIR, cost, blkSteps]
  | m, j + 1, bf, ch, hj => by
    have ih := cost_foldsIR_le h t m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1)) (by omega)
    have hf := cost_foldIR h (m + j) (bf 0) (bf 1) (ch 0) t
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hp : 2 ^ (h + (m + j)) ≤ 2 ^ (h + (m + (j + 1))) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_le_mul_left j (show 43 + 152 * 2 ^ (h + (m + j)) ≤ 43 + 152 * 2 ^ (h + (m + (j + 1))) by omega)
    simp only [foldsIR, cost]
    rw [Nat.add_mul, one_mul]
    omega

theorem wf_wrsIR : ∀ l : List (ℕ × ℕ), WF (wrsIR l)
  | [] => by simp [wrsIR, WF]
  | (a, v) :: t => ⟨⟨wf_sIR _ (by simp +decide [SOp.Ok, regs, tA, tV]), by simp only [WF]; decide⟩, wf_wrsIR t⟩

theorem noLoopT_wrsIR : ∀ l : List (ℕ × ℕ), NoLoopT (wrsIR l)
  | [] => by simp [wrsIR, NoLoopT]
  | (a, v) :: t => ⟨⟨noLoopT_sIR _, trivial⟩, noLoopT_wrsIR t⟩

theorem outs_wrsIR (t : ℕ) : ∀ l : List (ℕ × ℕ), outs (wrsIR l) t = 0
  | [] => by simp [wrsIR, outs]
  | (a, v) :: l => by simp only [wrsIR, wrIR, outs, outs_sIR, outs_wrsIR t l, Nat.add_zero]

theorem cost_wrsIR (t : ℕ) : ∀ l : List (ℕ × ℕ), cost (wrsIR l) t = 1 + 11 * l.length
  | [] => by simp [wrsIR, cost, blkSteps]
  | (a, v) :: l => by
    simp only [wrsIR, wrIR, cost, cost_sIR, cost_wrsIR t l, List.length_cons, sCost, SOp.ir, blkSteps,
      List.length_cons, List.length_nil]
    norm_num
    ring

theorem part_tabsIR (j m tb tS : ℕ) (bf : ℕ → ℕ) (t : ℕ) : ∀ n,
    WF (tabsIR j m tb tS bf n) ∧ NoLoopT (tabsIR j m tb tS bf n) ∧ outs (tabsIR j m tb tS bf n) t = 0 ∧
      cost (tabsIR j m tb tS bf n) t = 1 + 46 * n
  | 0 => by simp [tabsIR, WF, NoLoopT, outs, cost, blkSteps]
  | n + 1 => by
    obtain ⟨a1, a2, a3, a4⟩ := part_tabsIR j m tb tS bf t n
    refine ⟨⟨a1, wf_wrsIR _⟩, ⟨a2, noLoopT_wrsIR _⟩, ?_, ?_⟩
    · simp only [tabsIR, outs, a3, outs_wrsIR, Nat.add_zero]
    · simp only [tabsIR, cost, a4, cost_wrsIR, tabL, List.length_cons, List.length_nil]
      ring

/-- **The transition within `trCap`** (`h + (m + j) ≤ 27`, `j ≤ 6`: level 0 has `21 + 6`). -/
theorem trIR_part (h m j : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hc : h + (m + j) ≤ 27) (hj : j ≤ 6) :
    PartOk (trIR h m j bf ch tb tS) trCap where
  wf := ⟨wf_foldsIR .., (part_tabsIR j m tb tS bf 0 j).1⟩
  noLoopT := ⟨noLoopT_foldsIR .., (part_tabsIR j m tb tS bf 0 j).2.1⟩
  outs t := by simp only [trIR, outs, outs_foldsIR, (part_tabsIR j m tb tS bf t j).2.2.1, Nat.add_zero]
  cost t := by
    have c1 := cost_foldsIR_le h t m j bf ch (by omega)
    have c2 := (part_tabsIR j m tb tS bf t j).2.2.2
    have hp : 2 ^ (h + (m + j)) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) hc
    have := Nat.mul_le_mul hj (show 43 + 152 * 2 ^ (h + (m + j)) ≤ 43 + 152 * 2 ^ 27 by omega)
    simp only [trIR, cost, trCap]
    have e : (2 : ℕ) ^ 38 = 274877906944 := by norm_num
    have e' : (2 : ℕ) ^ 27 = 134217728 := by norm_num
    rw [e]; rw [e'] at this
    omega

end Lvm6.X

end ScopeLvm6XDescTr

end BroadPackedBundle0232

section BroadLvm6XBExp
-- Shape B (`A3b`, `M = 21` / `M_32 = 22`) expands each authenticated level-0 row (32 packed `u64` words =
-- 64 `u32` lanes = 256 B `2p` L0) into 64 `E2` lanes via the 79-gate `Subfield32` basis circuit (`gates.drop 77`).
-- Slot `s < 64` reads `u32` lane `63 - s` (high 32 bits of word `31 - s/2` for even `s`, low 32 bits for odd `s`),
-- encoded into `Subfield32.low ⊂ K ⊂ E2`.

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
open Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine

attribute [local irreducible] entryK storeM

/-! ## 79-gate `Subfield32` basis circuit for 32-bit inputs (`v < 2^32`) -/

/-- The 79 gates with `bit < 32`; the first 77 gates of `Subfield32.gates` all have `bit ≥ 32` and act as the identity on `< 2^32`. -/
def gates32 : List Shear := gates.drop 77

/-! ## Extra registers (`187..189`, disjoint from `cOne = 0`, `cTmp = 4`, `basisCode` scratch `7, 8`, and `xS..xN2 = 190..199`) -/

def xW  : ℕ := 187
def xSh : ℕ := 188
def xMk : ℕ := 189

/-! ## The program -/

/-- One packed `u64` word (`2` `u32` lanes): load `xW := M[xS]`, encode `hi32 := xW >>> 32` into `M[xD]`,
`xD += 2`, encode `lo32 := xW &&& 0xFFFFFFFF` into `M[xD]`, `xS -= 1`, `xD += 2`. -/
def expInB : XIR :=
  .seq (.load xW xS)
  (.seq (.blk [.op .shr xV xW xSh])
  (.seq (basisCode xV gates32)
  (.seq (.store xD xV)
  (.seq (.blk [.op .add xD xD x2, .op .and xV xW xMk])
  (.seq (basisCode xV gates32)
  (.seq (.store xD xV)
        (.blk [.op .sub xS xS cOne, .op .add xD xD x2])))))))

/-- One position: `32` `u64` words (`64` `u32` lanes), then `xS += 64` (already `xD += 128`). -/
def expOutB : XIR :=
  .seq (.blk [.const xN2 (toWord 32)])
  (.seq (.loopK xC2 xN2 (toWord 32) expInB)
        (.blk [.op .add xS xS x92]))

/-- The prologue for `expIRB`. -/
def expPreB (h base buf : ℕ) : List Prim :=
  [.const xS (toWord (base + 31)), .const xD (toWord buf), .const x2 (toWord 2),
   .const x92 (toWord 64), .const xSh (toWord 32), .const xMk (toWord (2 ^ 32 - 1)),
   .const xN1 (toWord (2 ^ h))]

/-- **Level 0's expansion (`A3b`)**: `2^h` positions of `32` packed `u64` words at `base` into `64` `E2` lanes
at `buf` (`Subfield32.encode` on each `u32`, high 32 bits before low 32 bits, reversed word order). -/
def expIRB (h base buf : ℕ) : XIR :=
  .seq (zeroIR (128 * 2 ^ h) buf)
  (.seq (.blk (expPreB h base buf))
        (.loopK xC1 xN1 (toWord (2 ^ h)) expOutB))

end Lvm6.XB
end BroadLvm6XBExp
