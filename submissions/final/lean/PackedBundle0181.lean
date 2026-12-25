import PackedBundle0172Part2
import PackedBundle0136
import PackedBundle0135
import PackedBundle0179
import LvmE2VFastK
import PackedBundle0178Part1
import LvmKeccakCallerTape
import LvmQKeccakConst
import PackedBundle0138Part1

section ScopeLvmQAsmProg
-- New for lvm (WP-16a): the node program `Q = Q_link ++ Q_sig ++ Q_arith` (BLUEPRINT A19) and its
-- lvm tables (WP-9's `lvmTabs`, INT-2's `lvmTabsC`) from a placement record.





/-!
# The node program

* `qarith C`: Q_arith, the child's `decideF` (`Lvm.Har.phases47` then `Lvm.Har.qarithRest`, decideProg's order).
* **`Q C = toProgram (nK C) 0 (qlink; qsig; qarith)`** (`LvmNodeSoundCirc.qprog`'s order).
* Its tables, arrays and placement record: `LvmQAsmTabs`.
-/

set_option autoImplicit false

namespace Lvm.QAsm

open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm.QSig Lvm.Bits Lvm.BitsTab Lvm.M3 Lvm.SigBits

/-! ## Q_arith (WP-16a: the phases wired so far, in `decideProg`'s order) -/

/-- The byte offset of phase `ph`'s first trace entry (`phaseFirst`; `0` if the phase has none). -/
def phaseByte (p : Params) (ph : Phase) : Nat :=
  ((phaseFirst p).find? (·.1 == ph)).elim 0 (·.2.2)

/-- The reader's positions (`ent + msg`, `decideProg`'s reading) at the steps the circuit wires:
`CH`'s point (after the table phase's `tableEvals` pending scalars, lvm2 B1's typed schedule; the bus path's
was A23's one zero scalar), its 25 lanes, its GKR, the `CH`
link; the same for `KS` (no pending scalars), the `KS` link. A value at position `P` is at byte
`P + 40` (`readE`, `answerAt`), lane `(P + 40)/8`. -/
def arithPos (p : Params) : List Nat :=
  let tp := phaseByte p .tape + 24 * p.tableEvals
  let ks := phaseByte p .ks
  [tp, tp + 72 * p.logN, tp + 72 * p.logN + 24 * lanes, phaseByte p .wire,
   ks, ks + 72 * p.ksLog, ks + 72 * p.ksLog + 24 * lanes, phaseByte p .ksLink]

/-- The lane of position `k` of `arithPos`. -/
def aLane (p : Params) (k : Nat) : Nat := ((arithPos p).getD k 0 + 40) / 8

/-- `2^D` `E` cells loaded from the stream lanes `a + st·i` (three lanes each, `feAt`). -/
def loadEs (D a st : Nat) : BM LoopOut :=
  loop [D] [⟨.loadE, .E, [.abs ⟨.K, a, [st]⟩, .abs ⟨.K, a + 1, [st]⟩, .abs ⟨.K, a + 2, [st]⟩]⟩]

/-- **Q_arith** (WP-16a's phases 4–7, `Lvm.Har.phases47`; HAR's phases 2–3, rings, claims and
openings, `Lvm.Har.qarithRest`). -/
def qarith (C : QCfg) : BM Unit := Lvm.Har.phases47 C >>= Lvm.Har.qarithRest C

/-- The node program's segments: Q_link, Q_sig, Q_arith. -/
def qprogC (C : QCfg) : BM Unit := do
  qlink C.p (lay C)
  let _ ← qsig (sigIn C)
  qarith C

/-- **The node program.** -/
def Q (C : QCfg) : Program := toProgram (nK C) 0 (qprogC C)

/-- The node program's segments with Q_arith built from the record `D` (HAR; the assembler's
fixed-point iteration). -/
def qprogT (C : QCfg) (D : QData) : BM Unit := do
  qlink C.p (lay C)
  let _ ← qsig (sigIn C)
  Lvm.Har.phases47 C >>= Lvm.Har.qarithT C D

/-- **The node program on the record `D`**; `Q C = QT C (dataOf C)`. -/
def QT (C : QCfg) (D : QData) : Program := toProgram (nK C) 0 (qprogT C D)

theorem Q_eq_QT (C : QCfg) : Q C = QT C (Lvm.Har.dataOf C) := rfl

end Lvm.QAsm

end ScopeLvmQAsmProg

section ScopeLvmE2VGkrBase
-- New for lvm2 S1 (E2-F, E2F-V): the Keccak GKR's list algebra, linear transpose and RMFE embedding over a
-- field `F` of characteristic two (`LvmKeccakMultilinear`'s `eqKernel`/`dot`, `LvmKeccakLinear`'s transpose,
-- `LvmKeccakRmfe`'s `embP`/`projE`), generic in `F`, for `LvmE2VProg`'s `E2` layer.





/-!
# The GKR's base algebra over `F`

* bits: `bitF_xor`, `bitF_and`, `bitF_not`; lists: `sumF_filterMap_range`, `sumF_zip_filterMap`,
  `powersF_getD`, `eqKernelF_getD`, `dot_eqKernelF`, `sum_eqAtF`;
* the transpose: `linearTransposeF_getD`, `linearTransposeF_length`, **`transpose_bitsF`**;
* the RMFE: `embPF`, `projF`, **`projF_bilin`**, `instWeightsF_getD`, **`projected_eqF`**.

The RMFE identity is the `Bool`-level kernel check `rmfeOk_at` (`LvmKeccakRmfeLit`, field
independent); over `F` (characteristic two) a coefficient of a product of `0/1` polynomials is the
parity of the carry-less product's.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset Polynomial
open LeanVM.Protocol.KeccakGkr (Lb chiB colB thetaB iotaB rhoPiSrc rhoPiDst rhoPiSrc_lt rhoPiDst_lt
  rhoPiSrc_dst rhoPiDst_src parityL mulGF2 xorL bitsFrom bitsFrom_getD rmfeOk_at)

/-- `LvmE2VProg`'s tables (`Lvm.*`, `LvmDecideKeccak`) are the verifier language's. -/
theorem rmfeEmbed_eqV : Lvm.rmfeEmbed = LeanVM.Protocol.Verifier.rmfeEmbed := congrArg Prod.fst Lvm.Q1.rmfe_eq_V

theorem rmfeProject_eqV : Lvm.rmfeProject = LeanVM.Protocol.Verifier.rmfeProject :=
  congrArg Prod.snd Lvm.Q1.rmfe_eq_V

theorem keccakPi_eqV : Lvm.keccakPi = LeanVM.Parameters.keccakPi := rfl
theorem keccakRho_eqV : Lvm.keccakRho = LeanVM.Parameters.keccakRho := rfl
theorem keccakAlong_eqV : Lvm.keccakAlong = LeanVM.Protocol.Verifier.keccakAlong := rfl
theorem keccakRC_eqV : Lvm.keccakRC = LeanVM.Parameters.keccakRC := rfl

section

variable {F : Type} [Field F]

/-! ## Bits -/

@[simp] theorem bitF_true : (bitF true : F) = 1 := rfl
@[simp] theorem bitF_false : (bitF false : F) = 0 := rfl

theorem bitF_and (a b : Bool) : (bitF (a && b) : F) = bitF a * bitF b := by
  cases a <;> cases b <;> simp [bitF]

/-! ## Lists -/

theorem sumF_filterMap_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → F) :
    sumF ((List.range n).filterMap fun b ↦ if p b then some (f b) else none) =
      ∑ b ∈ range n, if p b then f b else 0 := by
  rw [sumF_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.sum_append, ih, Finset.sum_range_succ]
    by_cases h : p n <;> simp [h]

theorem list_sum_getDF (l : List F) : l.sum = ∑ i ∈ range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']; simp [add_comm]

theorem sumF_zip_filterMap (p : ℕ → Prop) [DecidablePred p] :
    ∀ (l₁ : List F) (l₂ : List ℕ), l₁.length = l₂.length →
      sumF ((List.zip l₁ l₂).filterMap fun x ↦ if p x.2 then some x.1 else none) =
        ∑ i ∈ range l₁.length, if p (l₂.getD i 0) then l₁.getD i 0 else 0
  | [], [], _ => by simp [sumF]
  | x :: l₁, y :: l₂, h => by
    rw [List.zip_cons_cons, List.length_cons, Finset.sum_range_succ']
    have ih := sumF_zip_filterMap p l₁ l₂ (by simpa using h)
    rw [sumF_eq_sum] at ih ⊢
    by_cases hp : p y
    · simp only [List.filterMap_cons, hp, ite_true, List.sum_cons, ih, List.getD_cons_succ,
        List.getD_cons_zero]
      ring
    · simp only [List.filterMap_cons, hp, ite_false, ih, List.getD_cons_succ, List.getD_cons_zero,
        add_zero]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem powersFromF_getD (acc base : F) : ∀ (n b : ℕ), b < n →
    (powersFromF acc base n).getD b 0 = acc * base ^ b
  | n + 1, 0, _ => by simp [powersFromF]
  | n + 1, b + 1, h => by
    rw [powersFromF, List.getD_cons_succ, powersFromF_getD _ base n b (by omega), pow_succ]
    ring

theorem powersF_getD (base : F) {n b : ℕ} (h : b < n) : (powersF base n).getD b 0 = base ^ b := by
  rw [powersF, powersFromF_getD 1 base n b h, one_mul]

/-! ## `eq_kernel` and `dot` -/

theorem eqKernelF_append (pt : List F) (r : F) :
    eqKernelF (pt ++ [r]) = (eqKernelF pt).map (· * (1 + r)) ++ (eqKernelF pt).map (· * r) := by
  unfold eqKernelF
  rw [List.foldl_concat]

theorem eqKernelF_length : ∀ pt : List F, (eqKernelF pt).length = 2 ^ pt.length := by
  intro pt
  induction pt using List.reverseRecOn with
  | nil => rfl
  | append_singleton pt r ih =>
    rw [eqKernelF_append, List.length_append, List.length_map, List.length_map, ih,
      List.length_append, List.length_singleton, pow_succ]
    ring

theorem getD_map_mulF (l : List F) (c : F) (w : ℕ) :
    (l.map (· * c)).getD w 0 = l.getD w 0 * c := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[w]? <;> simp

/-- **`eq_kernel` lists the equality weights.** -/
theorem eqKernelF_getD : ∀ (pt : List F) (w : ℕ),
    (eqKernelF pt).getD w 0 = if w < 2 ^ pt.length then eqAtF pt w else 0 := by
  intro pt
  induction pt using List.reverseRecOn with
  | nil =>
    intro w
    rcases w with _ | w
    · rfl
    · simp [eqKernelF, List.getD_eq_getElem?_getD]
  | append_singleton pt r ih =>
    intro w
    have hlen := eqKernelF_length pt
    rw [eqKernelF_append, List.length_append, List.length_singleton, eqAtF_append]
    by_cases hw : w < 2 ^ pt.length
    · rw [List.getD_append _ _ _ _ (by simpa [hlen] using hw), getD_map_mulF, ih,
        ite_eq_left hw, ite_eq_left (by rw [pow_succ]; omega), Nat.div_eq_of_lt hw]
      simp [eqAtF]
    · rw [List.getD_append_right _ _ _ _ (by simp [hlen]; omega), List.length_map, hlen,
        getD_map_mulF, ih]
      by_cases hw2 : w < 2 ^ (pt.length + 1)
      · have hq : w / 2 ^ pt.length = 1 :=
          Nat.div_eq_of_lt_le (by rw [pow_succ] at hw2; omega) (by omega)
        rw [ite_eq_left hw2, hq, ite_eq_left (by rw [pow_succ] at hw2; omega), eqAtF_mod pt w,
          eqAtF_mod pt (w - 2 ^ pt.length), ← Nat.mod_eq_sub_mod (by omega)]
        simp [eqAtF]
      · rw [ite_eq_right hw2, ite_eq_right (by rw [pow_succ] at hw2; omega), zero_mul]

theorem dotF_eq : ∀ (a b : List F), a.length = b.length →
    dotF a b = ∑ j ∈ range a.length, a.getD j 0 * b.getD j 0 := by
  intro a b h
  unfold dotF
  rw [← sumF, sumF_eq_sum]
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    rcases b with _ | ⟨y, b⟩
    · simp at h
    · simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
      rw [ih b (by simpa using h)]
      simp [add_comm]

/-- **The verifier's `dot(eq[:n], w)`**: the equality-weighted sum of `w`. -/
theorem dot_eqKernelF (pt w : List F) (hn : w.length ≤ 2 ^ pt.length) :
    dotF ((eqKernelF pt).take w.length) w = ∑ j ∈ range w.length, eqAtF pt j * w.getD j 0 := by
  rw [dotF_eq _ _ (by simp [eqKernelF_length, hn]), List.length_take, eqKernelF_length,
    min_eq_left hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj', ← List.getD_eq_getElem?_getD,
    eqKernelF_getD, ite_eq_left (by omega)]

/-! ## The linear map's transpose -/

/-- A θ column sum. -/
def colLF (v : ℕ → F) (x z : ℕ) : F := ∑ y ∈ range 5, v (64 * (x + 5 * y) + z)

/-- θ on vectors. -/
def thetaLF (v : ℕ → F) (p : ℕ) : F :=
  v p + colLF v ((p / 64 % 5 + 4) % 5) (p % 64) + colLF v ((p / 64 % 5 + 1) % 5) ((p % 64 + 63) % 64)

/-- `L = π ∘ ρ ∘ θ` on vectors. -/
def LlinF (v : ℕ → F) (j : ℕ) : F := thetaLF v (rhoPiSrc j)

/-- The transpose of θ. -/
def thetaTF (g : ℕ → F) (p : ℕ) : F :=
  g p + colLF g ((p / 64 % 5 + 1) % 5) (p % 64) + colLF g ((p / 64 % 5 + 4) % 5) ((p % 64 + 1) % 64)

theorem sum_regroupF (G : ℕ → F) :
    ∑ p ∈ range 1600, G p = ∑ x ∈ range 5, ∑ z ∈ range 64, ∑ y ∈ range 5, G (64 * (x + 5 * y) + z) := by
  rw [show 1600 = 25 * 64 from rfl, sum_range_mulB]
  rw [show 25 = 5 * 5 from rfl, sum_range_mulB, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1; ring

theorem sum_colF (g : ℕ → F) (H : ℕ → ℕ → F) :
    ∑ p ∈ range 1600, g p * H (p / 64 % 5) (p % 64) =
      ∑ x ∈ range 5, ∑ z ∈ range 64, H x z * colLF g x z := by
  rw [sum_regroupF]
  refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  rw [colLF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  simp only [Finset.mem_range] at hx hz hy
  have h1 : (64 * (x + 5 * y) + z) / 64 % 5 = x := by omega
  have h2 : (64 * (x + 5 * y) + z) % 64 = z := by omega
  rw [h1, h2, mul_comm]

theorem sum_permF (n : ℕ) (σ τ : ℕ → ℕ) (hσ : ∀ x < n, σ x < n) (hτ : ∀ x < n, τ x < n)
    (hστ : ∀ x < n, σ (τ x) = x) (hτσ : ∀ x < n, τ (σ x) = x) (G : ℕ → F) :
    ∑ x ∈ range n, G (σ x) = ∑ x ∈ range n, G x :=
  Finset.sum_nbij' σ τ (fun x hx ↦ by simpa using hσ x (by simpa using hx))
    (fun x hx ↦ by simpa using hτ x (by simpa using hx))
    (fun x hx ↦ hτσ x (by simpa using hx)) (fun x hx ↦ hστ x (by simpa using hx))
    fun _ _ ↦ rfl

theorem theta_transposeF (g v : ℕ → F) :
    ∑ p ∈ range 1600, g p * thetaLF v p = ∑ p ∈ range 1600, thetaTF g p * v p := by
  simp only [thetaLF, thetaTF, mul_add, add_mul, Finset.sum_add_distrib]
  have t2 : ∑ p ∈ range 1600, g p * colLF v ((p / 64 % 5 + 4) % 5) (p % 64) =
      ∑ p ∈ range 1600, colLF g ((p / 64 % 5 + 1) % 5) (p % 64) * v p := by
    rw [sum_colF g (fun x z ↦ colLF v ((x + 4) % 5) z)]
    rw [show (∑ p ∈ range 1600, colLF g ((p / 64 % 5 + 1) % 5) (p % 64) * v p) =
      ∑ p ∈ range 1600, v p * colLF g ((p / 64 % 5 + 1) % 5) (p % 64) from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    rw [sum_colF v (fun x z ↦ colLF g ((x + 1) % 5) z)]
    rw [← sum_permF 5 (fun x ↦ (x + 1) % 5) (fun x ↦ (x + 4) % 5) (by omega) (by omega)
      (by omega) (by omega)]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Finset.mem_range] at hx
    have : ((x + 1) % 5 + 4) % 5 = x := by omega
    rw [this, mul_comm]
  have t3 : ∑ p ∈ range 1600, g p * colLF v ((p / 64 % 5 + 1) % 5) ((p % 64 + 63) % 64) =
      ∑ p ∈ range 1600, colLF g ((p / 64 % 5 + 4) % 5) ((p % 64 + 1) % 64) * v p := by
    rw [sum_colF g (fun x z ↦ colLF v ((x + 1) % 5) ((z + 63) % 64))]
    rw [show (∑ p ∈ range 1600, colLF g ((p / 64 % 5 + 4) % 5) ((p % 64 + 1) % 64) * v p) =
      ∑ p ∈ range 1600, v p * colLF g ((p / 64 % 5 + 4) % 5) ((p % 64 + 1) % 64) from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    rw [sum_colF v (fun x z ↦ colLF g ((x + 4) % 5) ((z + 1) % 64))]
    rw [← sum_permF 5 (fun x ↦ (x + 4) % 5) (fun x ↦ (x + 1) % 5) (by omega) (by omega)
      (by omega) (by omega)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← sum_permF 64 (fun z ↦ (z + 1) % 64) (fun z ↦ (z + 63) % 64) (by omega) (by omega)
      (by omega) (by omega)]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp only [Finset.mem_range] at hx hz
    have e1 : ((x + 4) % 5 + 1) % 5 = x := by omega
    have e2 : ((z + 1) % 64 + 63) % 64 = z := by omega
    rw [e1, e2, mul_comm]
  rw [t2, t3]

theorem array_getD_toArrayF (l : List F) (i : ℕ) : l.toArray.getD i 0 = l.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem setIfInBounds_getDF (a : Array F) (i p : ℕ) (x : F) :
    (a.setIfInBounds i x).getD p 0 = if i = p ∧ i < a.size then x else a.getD p 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split_ifs <;> simp_all
  omega

theorem flatMap_getDF (G : ℕ → ℕ → F) (m : ℕ) :
    ∀ (n x z : ℕ), x < n → z < m →
      ((List.range n).flatMap fun x ↦ (List.range m).map (G x)).getD (m * x + z) 0 = G x z
  | 0, _, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | n + 1, x, z, hx, hz => by
    have hlen : ((List.range n).flatMap fun x ↦ (List.range m).map (G x)).length = n * m := by
      simp [List.length_flatMap, List.sum_replicate]
    rw [List.range_succ, List.flatMap_append]
    by_cases hxn : x < n
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith)]
      exact flatMap_getDF G m n x z hxn hz
    · have : x = n := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; nlinarith), hlen]
      simp [Nat.mul_comm, hz, List.getD_eq_getElem?_getD]

theorem flatMap_lengthF (G : ℕ → ℕ → F) (m n : ℕ) :
    ((List.range n).flatMap fun x ↦ (List.range m).map (G x)).length = n * m := by
  simp [List.length_flatMap, List.sum_replicate]

/-- θ's input weights after ρπ. -/
def gOfF (w : List F) (p : ℕ) : F := w.getD (rhoPiDst p) 0

theorem inner_loopF (W : ℕ → F) (lane : ℕ) (g : Array F) :
    ∀ Z, ((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (W z)) g).size =
        g.size ∧
      ∀ p, ((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (W z)) g).getD p 0 =
        if 64 * lane ≤ p ∧ p < 64 * lane + Z ∧ p < g.size then W (p - 64 * lane)
        else g.getD p 0
  | 0 => ⟨rfl, fun p ↦ by simp; omega⟩
  | Z + 1 => by
    obtain ⟨hs, hg⟩ := inner_loopF W lane g Z
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [hs], fun p ↦ ?_⟩
    rw [setIfInBounds_getDF, hg p, hs]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

theorem outer_loopF (w : List F) :
    ∀ L, L ≤ 25 →
      ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)).size = 1600 ∧
      ∀ p, ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)).getD p 0 = if p < 64 * L then gOfF w p else 0
  | 0, _ => ⟨by simp [keccakBits], fun p ↦ by
      simp [Array.getD_eq_getD_getElem?, keccakBits, Array.getElem?_replicate]
      split_ifs <;> rfl⟩
  | L + 1, hL => by
    obtain ⟨hs, hg⟩ := outer_loopF w L (by omega)
    rw [List.range_succ (n := L), List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hs', hg'⟩ := inner_loopF
      (fun z ↦ w.toArray.getD (64 * keccakPi L + (z + keccakRho.getD L 0) % 64) 0) L
      ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
        g.setIfInBounds (64 * lane + z)
          (w.toArray.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
        (Array.replicate keccakBits 0)) 64
    refine ⟨hs'.trans hs, fun p ↦ ?_⟩
    rw [hg' p, hg p, hs]
    by_cases h1 : 64 * L ≤ p ∧ p < 64 * L + 64 ∧ p < 1600
    · rw [ite_eq_left h1, ite_eq_left (by omega), array_getD_toArrayF, gOfF, rhoPiDst]
      have e1 : p / 64 = L := by omega
      have e2 : p % 64 = p - 64 * L := by omega
      rw [e1, e2, keccakPi_eqV, keccakRho_eqV]
    · rw [ite_eq_right h1]
      by_cases h2 : p < 64 * L
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem columns_getDF (A : Array F) {x z : ℕ} (hx : x < 5) (hz : z < 64) :
    ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
        sumF ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
      (64 * x + z) 0 = colLF (fun p ↦ A.getD p 0) x z := by
  rw [array_getD_toArrayF, flatMap_getDF (fun x z ↦
    sumF ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)) 64 5 x z hx hz]
  rw [sumF_map_range]
  rfl

theorem transposeList_getDF (A : Array F) (g : ℕ → F) (hA : ∀ p < 1600, A.getD p 0 = g p)
    {p : ℕ} (hp : p < 1600) :
    ((List.range 25).flatMap fun lane ↦ (List.range 64).map fun z ↦
      A.getD (64 * lane + z) 0 +
        ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
          sumF ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
          (64 * ((lane % 5 + 1) % 5) + z) 0 +
        ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
          sumF ((List.range 5).map fun y ↦ A.getD (64 * (x + 5 * y) + z) 0)).toArray.getD
          (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0).getD p 0 = thetaTF g p := by
  have hp' : p = 64 * (p / 64) + p % 64 := by omega
  conv_lhs => rw [hp']
  rw [flatMap_getDF _ 64 25 (p / 64) (p % 64) (by omega) (Nat.mod_lt _ (by omega))]
  rw [columns_getDF _ (by omega) (Nat.mod_lt _ (by omega)),
    columns_getDF _ (by omega) (Nat.mod_lt _ (by omega)), ← hp', hA p hp]
  have hcol : ∀ x z, x < 5 → z < 64 → colLF (fun p ↦ A.getD p 0) x z = colLF g x z := by
    intro x z hx hz
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [Finset.mem_range] at hy
    exact hA _ (by omega)
  rw [hcol _ _ (by omega) (Nat.mod_lt _ (by omega)), hcol _ _ (by omega) (Nat.mod_lt _ (by omega))]
  rfl

/-- **`linear_transpose` in closed form.** -/
theorem linearTransposeF_getD (w : List F) {p : ℕ} (hp : p < 1600) :
    (linearTransposeF w).getD p 0 = thetaTF (gOfF w) p := by
  obtain ⟨-, hg⟩ := outer_loopF w 25 le_rfl
  exact transposeList_getDF _ (gOfF w) (fun q hq ↦ by rw [hg, ite_eq_left (by omega)]) hp

theorem linearTransposeF_length (w : List F) : (linearTransposeF w).length = 1600 := by
  unfold linearTransposeF
  simp only []
  rw [flatMap_lengthF]

/-- **The transpose.** -/
theorem transposeF (w : List F) (v : ℕ → F) :
    ∑ j ∈ range 1600, w.getD j 0 * LlinF v j =
      ∑ j ∈ range 1600, (linearTransposeF w).getD j 0 * v j := by
  have h1 : ∑ j ∈ range 1600, w.getD j 0 * LlinF v j =
      ∑ p ∈ range 1600, gOfF w p * thetaLF v p :=
    Finset.sum_nbij' rhoPiSrc rhoPiDst (fun _ _ ↦ Finset.mem_range.2 rhoPiSrc_lt)
      (fun p hp ↦ Finset.mem_range.2 (rhoPiDst_lt (Finset.mem_range.1 hp)))
      (fun j hj ↦ rhoPiDst_src (Finset.mem_range.1 hj))
      (fun p hp ↦ rhoPiSrc_dst (Finset.mem_range.1 hp))
      fun j hj ↦ by rw [LlinF, gOfF, rhoPiDst_src (Finset.mem_range.1 hj)]
  rw [h1, theta_transposeF]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [linearTransposeF_getD w (Finset.mem_range.1 hp)]

/-! ## Characteristic two -/

variable [CharP F 2]

theorem bitF_xor (a b : Bool) : (bitF (a ^^ b) : F) = bitF a + bitF b := by
  cases a <;> cases b <;> simp [bitF, CharTwo.add_self_eq_zero]

theorem bitF_not (a : Bool) : (bitF (!a) : F) = 1 + bitF a := by
  cases a <;> simp [bitF, CharTwo.add_self_eq_zero]

theorem bitF_colB (f : ℕ → Bool) (x z : ℕ) :
    (bitF (colB f x z) : F) = colLF (fun p ↦ bitF (f p)) x z := by
  simp only [colB, bitF_xor, colLF, Finset.sum_range_succ, Finset.sum_range_zero]
  ring_nf

theorem bitF_Lb (f : ℕ → Bool) (j : ℕ) : (bitF (Lb f j) : F) = LlinF (fun p ↦ bitF (f p)) j := by
  simp only [Lb, thetaB, bitF_xor, bitF_colB, LlinF, thetaLF]

/-- The transpose on bits. -/
theorem transpose_bitsF (w : List F) (f : ℕ → Bool) :
    ∑ j ∈ range 1600, w.getD j 0 * bitF (Lb f j) =
      ∑ j ∈ range 1600, (linearTransposeF w).getD j 0 * bitF (f j) := by
  simp only [bitF_Lb]
  exact transposeF w _

/-- The equality weights sum to one. -/
theorem sum_eqAtF : ∀ pt : List F, ∑ w ∈ range (2 ^ pt.length), eqAtF pt w = 1
  | [] => by simp
  | r :: rs => by
    rw [List.length_cons, sum_cube_succW, ← sum_eqAtF rs, Finset.sum_congr rfl fun w _ ↦ ?_]
    rw [eqAtF_succ, eqAtF_succ]
    have h1 : 2 * w % 2 = 0 := by omega
    have h2 : (2 * w + 1) % 2 = 1 := by omega
    have h3 : 2 * w / 2 = w := by omega
    have h4 : (2 * w + 1) / 2 = w := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false]
    rw [← add_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero, one_mul]

/-! ## The RMFE over `F` -/

/-- A binary polynomial, coefficient list lowest first, over `F`. -/
noncomputable def polyOfBitsF : List Bool → F[X]
  | [] => 0
  | b :: l => C (bitF b) + X * polyOfBitsF l

theorem coeff_polyOfBitsF : ∀ (l : List Bool) (c : ℕ),
    (polyOfBitsF l : F[X]).coeff c = bitF (l.getD c false)
  | [], c => by simp [polyOfBitsF]
  | b :: l, 0 => by simp [polyOfBitsF]
  | b :: l, c + 1 => by simp [polyOfBitsF, coeff_polyOfBitsF l c]

theorem polyOfBitsF_xorL : ∀ A B : List Bool,
    (polyOfBitsF (xorL A B) : F[X]) = polyOfBitsF A + polyOfBitsF B
  | [], l => by simp [xorL, polyOfBitsF]
  | x :: xs, [] => by simp [xorL, polyOfBitsF]
  | x :: xs, y :: ys => by
    simp only [xorL, polyOfBitsF, polyOfBitsF_xorL xs ys, bitF_xor, C_add]
    ring

theorem polyOfBitsF_mulGF2 : ∀ A B : List Bool,
    (polyOfBitsF (mulGF2 A B) : F[X]) = polyOfBitsF A * polyOfBitsF B
  | [], B => by simp [mulGF2, polyOfBitsF]
  | a :: A, B => by
    rw [mulGF2, polyOfBitsF_xorL]
    cases a <;> simp [polyOfBitsF, polyOfBitsF_mulGF2 A B] <;> ring

/-- `emb_a` over `F`. -/
noncomputable def embPF (a : ℕ) : F[X] := polyOfBitsF (bitsFrom (rmfeEmbed.getD a 0) 24)

theorem embPF_coeff (a c : ℕ) :
    (embPF a : F[X]).coeff c = if c < 24 then bitF ((rmfeEmbed.getD a 0).testBit c) else 0 := by
  rw [embPF, coeff_polyOfBitsF, bitsFrom_getD]
  by_cases h : c < 24 <;> simp [h]

theorem embPF_natDegree (a : ℕ) : (embPF a : F[X]).natDegree ≤ 23 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro c hc
  rw [embPF_coeff, ite_eq_right (by exact_mod_cast (show ¬ c < 24 by omega))]

/-- The projection to bit `mask`. -/
noncomputable def projF (mask : ℕ) (P : F[X]) : F :=
  ∑ c ∈ range 47, if mask.testBit c then P.coeff c else 0

theorem projF_add (mask : ℕ) (P Q : F[X]) : projF mask (P + Q) = projF mask P + projF mask Q := by
  simp only [projF, coeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp

theorem projF_C_mul (mask : ℕ) (a : F) (P : F[X]) : projF mask (C a * P) = a * projF mask P := by
  simp only [projF, coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp

theorem projF_sum {ι : Type} (mask : ℕ) (s : Finset ι) (P : ι → F[X]) :
    projF mask (∑ i ∈ s, P i) = ∑ i ∈ s, projF mask (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [projF]
  | insert a s ha ih => rw [Finset.sum_insert ha, projF_add, ih, Finset.sum_insert ha]

theorem sum_bitF_xor (f : ℕ → Bool) (n : ℕ) :
    ∑ c ∈ range n, (bitF (f c) : F) = bitF ((List.range n).foldl (fun acc c ↦ acc ^^ f c) false) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.foldl_concat, bitF_xor]

/-- **The embedding lemma over `F`**. -/
theorem projF_embP_mul {i a b : ℕ} (hi : i < 16) (ha : a < 16) (hb : b < 16) :
    projF (rmfeProject.getD i 0) (embPF a * embPF b : F[X]) = if i = a ∧ a = b then 1 else 0 := by
  rw [embPF, embPF, ← polyOfBitsF_mulGF2]
  unfold projF
  simp_rw [coeff_polyOfBitsF]
  have h : ∀ c, (if (rmfeProject.getD i 0).testBit c then
      (bitF ((mulGF2 (bitsFrom (rmfeEmbed.getD a 0) 24) (bitsFrom (rmfeEmbed.getD b 0) 24)).getD
        c false) : F) else 0) =
      bitF ((rmfeProject.getD i 0).testBit c &&
        (mulGF2 (bitsFrom (rmfeEmbed.getD a 0) 24) (bitsFrom (rmfeEmbed.getD b 0) 24)).getD
          c false) := by
    intro c
    cases (rmfeProject.getD i 0).testBit c <;> simp
  simp_rw [h]
  rw [sum_bitF_xor]
  have := rmfeOk_at ha hb hi
  rw [← rmfeEmbed_eqV, ← rmfeProject_eqV] at this
  unfold parityL at this
  rw [this]
  by_cases h2 : a = b
  · subst h2
    by_cases h1 : i = a
    · subst h1; simp
    · have h3 : (i == a) = false := by simpa using h1
      simp [h3, h1]
  · have : (a == b) = false := by simpa using h2
    simp [this, h2]

/-- **Bilinearity** over `F`. -/
theorem projF_bilin {i : ℕ} (hi : i < 16) (u v : ℕ → F) :
    projF (rmfeProject.getD i 0)
      ((∑ a ∈ range 16, C (u a) * embPF a) * (∑ b ∈ range 16, C (v b) * embPF b)) = u i * v i := by
  rw [Finset.sum_mul_sum, projF_sum]
  have h : ∀ a ∈ range 16, projF (rmfeProject.getD i 0)
      (∑ b ∈ range 16, C (u a) * embPF a * (C (v b) * embPF b)) =
        if a = i then u i * v i else 0 := by
    intro a ha
    rw [projF_sum]
    have h2 : ∀ b ∈ range 16, projF (rmfeProject.getD i 0) (C (u a) * embPF a * (C (v b) * embPF b)) =
        u a * v b * (if i = a ∧ a = b then 1 else 0) := by
      intro b hb
      rw [show C (u a) * embPF a * (C (v b) * embPF b) = C (u a * v b) * (embPF a * embPF b) by
        rw [C_mul]; ring, projF_C_mul, projF_embP_mul hi (Finset.mem_range.1 ha)
          (Finset.mem_range.1 hb)]
    rw [Finset.sum_congr rfl h2]
    by_cases hai : a = i
    · subst hai
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb]) (fun h ↦ absurd ha h)]
      simp
    · rw [ite_eq_right hai]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hai]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' (range 16) i, ite_eq_left (Finset.mem_range.2 hi)]

theorem embPF_eval (a : ℕ) (s : F) :
    (embPF a).eval s = ∑ b ∈ range 24, if (rmfeEmbed.getD a 0).testBit b then s ^ b else 0 := by
  rw [eval_eq_sum_range' (n := 24) (by have := embPF_natDegree (F := F) a; omega)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [embPF_coeff, ite_eq_left (Finset.mem_range.1 hb)]
  cases (rmfeEmbed.getD a 0).testBit b <;> simp

theorem instWeightsF_length (s : F) : (instWeightsF s).length = 16 := by
  simp [instWeightsF, rmfeEmbed_eqV, LeanVM.Protocol.KeccakGkr.rmfeEmbed_length]

/-- **The instance weights at `s`** are `emb_a(s)`. -/
theorem instWeightsF_getD (s : F) {a : ℕ} (ha : a < 16) :
    (instWeightsF s).getD a 0 = (embPF a).eval s := by
  have hl : a < rmfeEmbed.length := by rw [rmfeEmbed_eqV, LeanVM.Protocol.KeccakGkr.rmfeEmbed_length]; exact ha
  rw [embPF_eval, instWeightsF, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hl, List.getD_eq_getElem _ 0 hl]
  simp only [Option.map_some, Option.getD_some]
  rw [sumF_filterMap_range, show embedBits = 24 from rfl]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [powersF_getD s (Finset.mem_range.1 hb)]

/-- **The verifier's projected value** over `F`. -/
theorem projected_eqF (mu product : List F) (hmu : mu.length = 16) (G : F[X])
    (hG : ∀ c < 47, product.getD c 0 = G.coeff c) :
    sumF ((List.range productBits).map fun c ↦
      sumF ((List.zip mu rmfeProject).filterMap fun (m, mask) ↦
        if mask.testBit c then some m else none) * product.getD c 0) =
      ∑ i ∈ range 16, mu.getD i 0 * projF (rmfeProject.getD i 0) G := by
  rw [sumF_map_range]
  have h : ∀ c ∈ range productBits, sumF ((List.zip mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0 =
        ∑ i ∈ range 16, mu.getD i 0 * (if (rmfeProject.getD i 0).testBit c then G.coeff c else 0) := by
    intro c hc
    have e : (fun (x : F × ℕ) ↦ match x with | (m, mask) => if mask.testBit c then some m else none) =
        fun x ↦ if x.2.testBit c then some x.1 else none := by
      funext x; rfl
    rw [e, sumF_zip_filterMap (fun mask ↦ mask.testBit c) mu rmfeProject
      (by rw [hmu, rmfeProject_eqV, LeanVM.Protocol.KeccakGkr.rmfeProject_length]), hmu, Finset.sum_mul,
      hG c (Finset.mem_range.1 hc)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [projF, Finset.mul_sum]
  rfl

end

end Lvm.E2V

end ScopeLvmE2VGkrBase

section ScopeLvmVFastQ
-- New for lvm (V-PERF): the node program and Q_link's static table built in linear time.



-- (GOLF2: 17 declarations that `certified` does not use moved verbatim to `LvmE2QNodeChkGOff`, outside its import closure.)

/-!
# The node program and `qltData`, built once in linear time

A compiled Lean program evaluates every closed constant of its import closure at start-up, so
`M3.Q20 = QAsm.Q cfg20` is built at every badge start (≈ 4.6 s): `mkLoop` resolves each operand
`cur t` with `lrank τ tpl t` and `ltw τ tpl`, list scans of the template (QA1's Keccak layer:
2,395 rows, ≈ 2 s per GKR gadget); `qltData` calls `eLane`/`ansLane`, which rescan the plan, per
FS entry (≈ 4.7 s per table build). Here the scans become prefix sums (`psums`) read from arrays:

* `mkLoopF`, `loopF` (`loopF_eq : loopF = loop`); `gkrGadgetF` (QA1's `gkrGadget` with `loopF`;
  `gkrGadgetF_eq`), `toProgramF` (the glue run's length carried; `toProgramF_eq`), `qarithF`, `qprogF`,
  **`QF C`** with **`QF_eq : QF C = QAsm.Q C`**; `QTF C D` (`QTF_eq : QTF C D = QAsm.QT C D`, the assembler's);
* `eLaneF`, `ansLaneF` on the plan's offsets (`eLaneF_eq`, `ansLaneF_eq`), **`qltDataF`** with
  **`qltDataF_eq : qltDataF p lay = qltData p lay`**.
-/

set_option autoImplicit false

namespace Lvm.VF

open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm.QAsm Lvm.M3 Lvm.Q1

theorem toArray_getD {α : Type} (l : List α) (i : Nat) (d : α) : l.toArray.getD i d = l.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-! ## `mkLoop` with prefix sums -/

/-- A template's ranks (`psums` of the widths), widths and rows as arrays. -/
structure TC where
  /-- `lrank .K tpl t` for `t ≤ |tpl|`. -/
  rK : Array Nat
  /-- `lrank .E tpl t` for `t ≤ |tpl|`. -/
  rE : Array Nat
  /-- `ltw .K tpl`. -/
  wK : Nat
  /-- `ltw .E tpl`. -/
  wE : Nat
  /-- The rows. -/
  rows : Array LRow

/-- The arrays of a template. -/
def tcOf (tpl : List LRow) : TC :=
  ⟨(psums (tpl.map (LRow.w .K)) 0).toArray, (psums (tpl.map (LRow.w .E)) 0).toArray,
    ltw .K tpl, ltw .E tpl, tpl.toArray⟩

/-- `lrank τ tpl t` from prefix sums `R` (the scan past the end). -/
def rankA (R : Array Nat) (τ : Ty) (tpl : List LRow) (t : Nat) : Nat :=
  if t < R.size then R.getD t 0 else lrank τ tpl t

theorem rankA_eq (τ : Ty) (tpl : List LRow) (t : Nat) :
    rankA (psums (tpl.map (LRow.w τ)) 0).toArray τ tpl t = lrank τ tpl t := by
  unfold rankA
  by_cases h : t < (psums (tpl.map (LRow.w τ)) 0).toArray.size
  · rw [if_pos h]
    simp only [List.size_toArray, length_psums, List.length_map] at h
    rw [toArray_getD, psums_getD _ _ _ (by simp only [List.length_map]; omega), lrank, List.map_take]
    simp
  · rw [if_neg h]

/-- The rank of memory `τ`. -/
def TC.rank (c : TC) (tpl : List LRow) : Ty → Nat → Nat
  | .K, t => rankA c.rK .K tpl t
  | .E, t => rankA c.rE .E tpl t

/-- The width of memory `τ`. -/
def TC.tw (c : TC) : Ty → Nat
  | .K => c.wK
  | .E => c.wE

theorem tcOf_rank (tpl : List LRow) (τ : Ty) (t : Nat) : (tcOf tpl).rank tpl τ t = lrank τ tpl t := by
  cases τ <;> exact rankA_eq _ _ _

theorem tcOf_tw (tpl : List LRow) (τ : Ty) : (tcOf tpl).tw τ = ltw τ tpl := by
  cases τ <;> rfl

/-- `curAddr` on the arrays. -/
def curAddrF (c : TC) (p : Ptr) (dims : List Nat) (tpl : List LRow) (t : Nat) : Addr :=
  let τ := (c.rows.getD t default).ty
  ⟨τ, p.at τ + c.rank tpl τ t, Build.scaledStrides dims (c.tw τ)⟩

theorem curAddrF_eq (p : Ptr) (dims : List Nat) (tpl : List LRow) (t : Nat) :
    curAddrF (tcOf tpl) p dims tpl t = curAddr p dims tpl t := by
  unfold curAddrF curAddr
  simp only [tcOf_rank, tcOf_tw]
  rw [show (tcOf tpl).rows = tpl.toArray from rfl, toArray_getD]

/-- `Opd.resolve` on the arrays. -/
def resolveF (c : TC) (p : Ptr) (dims : List Nat) (tpl : List LRow) : Opd → Addr
  | .abs a => a
  | .cur t => curAddrF c p dims tpl t
  | .prev t =>
    let a := curAddrF c p dims tpl t
    { a with base := a.base - c.tw a.ty }

theorem resolveF_eq (p : Ptr) (dims : List Nat) (tpl : List LRow) :
    resolveF (tcOf tpl) p dims tpl = Opd.resolve p dims tpl := by
  funext o
  cases o with
  | abs a => rfl
  | cur t => exact curAddrF_eq p dims tpl t
  | prev t => simp only [resolveF, Opd.resolve, curAddrF_eq, tcOf_tw]

/-- `mkLoop` with the template's arrays built once. -/
def mkLoopF (p : Ptr) (dims : List Nat) (tpl : List LRow) : Block :=
  let c := tcOf tpl
  ⟨dims, tpl.map fun r => ⟨r.op, r.ty, r.args.map (resolveF c p dims tpl)⟩⟩

theorem mkLoopF_eq (p : Ptr) (dims : List Nat) (tpl : List LRow) : mkLoopF p dims tpl = mkLoop p dims tpl := by
  unfold mkLoopF mkLoop
  dsimp only
  rw [resolveF_eq]

/-- `loop` with `mkLoopF`. -/
def loopF (dims : List Nat) (tpl : List LRow) : BM LoopOut := fun p =>
  (⟨p, dims, tpl⟩, [.blk (mkLoopF p dims tpl)])

theorem loopF_eq : loopF = loop := by
  funext dims tpl p
  unfold loopF loop
  rw [mkLoopF_eq]

/-! ## `toProgram` with the glue run's length carried -/

/-- `groupAux` with the current glue run's length (`groupAux` recomputes it per row: quadratic in the
run, ≈ 1.5 s on Q_arith's table and opening glue). -/
def groupAuxN : List Seg → List Row × Nat × List Block
  | [] => ([], 0, [])
  | .row r :: δ =>
    let g := groupAuxN δ
    if decide (glueCap ≤ g.2.1) then
      ([r], 1, if g.1.isEmpty then g.2.2 else ⟨[], g.1⟩ :: g.2.2)
    else (r :: g.1, g.2.1 + 1, g.2.2)
  | .blk B :: δ =>
    let g := groupAuxN δ
    ([], 0, B :: (if g.1.isEmpty then g.2.2 else ⟨[], g.1⟩ :: g.2.2))

theorem groupAuxN_eq : ∀ δ : List Seg,
    groupAuxN δ = ((groupAux δ).1, (groupAux δ).1.length, (groupAux δ).2)
  | [] => rfl
  | .row r :: δ => by
    simp only [groupAuxN, groupAux, groupAuxN_eq δ]
    split_ifs <;> simp
  | .blk B :: δ => by
    simp only [groupAuxN, groupAux, groupAuxN_eq δ]
    simp

/-- `groupAuxN`'s step: `groupAuxN δ = δ.foldr gStepN ([], 0, [])` (`groupAuxN_foldr`). -/
def gStepN : Seg → List Row × Nat × List Block → List Row × Nat × List Block
  | .row r, g =>
    if decide (glueCap ≤ g.2.1) then
      ([r], 1, if g.1.isEmpty then g.2.2 else ⟨[], g.1⟩ :: g.2.2)
    else (r :: g.1, g.2.1 + 1, g.2.2)
  | .blk B, g => ([], 0, B :: (if g.1.isEmpty then g.2.2 else ⟨[], g.1⟩ :: g.2.2))

theorem groupAuxN_foldr : ∀ δ : List Seg, groupAuxN δ = δ.foldr gStepN ([], 0, [])
  | [] => rfl
  | .row r :: δ => by rw [groupAuxN, List.foldr_cons, ← groupAuxN_foldr δ]; rfl
  | .blk B :: δ => by rw [groupAuxN, List.foldr_cons, ← groupAuxN_foldr δ]; rfl

/-- `group` on `groupAuxN`, as a loop (MBF: `Array.foldr` over the segments; `groupAuxN`'s recursion is one
stack frame per segment and overflowed the default 8 MB stack at start-up, `progR` under `mbT6`). -/
def groupF (δ : List Seg) : List Block :=
  let g := δ.toArray.foldr gStepN ([], 0, [])
  if g.1.isEmpty then g.2.2 else ⟨[], g.1⟩ :: g.2.2

theorem groupF_eq : groupF = group := by
  funext δ
  unfold groupF group
  rw [List.foldr_toArray, ← groupAuxN_foldr, groupAuxN_eq]

/-- `toProgram` with `groupF`. -/
def toProgramF {α : Type} (nInK nInE : Nat) (m : BM α) : Program :=
  let bs := groupF (m ⟨nInK, nInE⟩).2
  ⟨nInK, nInE, bs, (List.range bs.length).filter fun b => (bs.getD b default).dims.isEmpty⟩

theorem toProgramF_eq : @toProgramF = @toProgram := by
  funext α nInK nInE m
  unfold toProgramF toProgram
  rw [groupF_eq]

/-! ## The node program -/

/-- QA1's `gkrGadget` with `loopF` (its text otherwise). -/
def gkrGadgetF (P qs : Nat) (inst out : Nat → Cell) (b : Cell) : BM GkrOut :=
  getPtr >>= fun p =>
  loopF [] (tplOf (cstIns (gkS b))) >>= fun _ =>
  loopF [] (tplOf (preTB P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).2) >>= fun pre =>
  let F := (preTB P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).1
  loopF [] (tplOf (cpIns (F.carried.map (Src.gkOut pre)))) >>= fun _ =>
  loopF [4] (layTpl P (qs + 57) p.k) >>= fun lay =>
  let cb := cbOf P
  let qO := gkrQO P qs
  scGadget 3 2 qO .plain (F.com.gkCell pre) >>= fun sc1 =>
  scGadget 2 2 (qO + 93) .plain (lay.cell cb 11) >>= fun sc2 =>
  scGadget 3 2 (qO + 153) .plain (sc2.cell 5 3) >>= fun sc3 =>
  let G := fin1TB qO (gkS b) ((List.range 6).map fun i => gkS (sc1.cell 2 i))
    ((List.range 6).map fun i => gkS (sc3.cell 2 i)) ((List.range 6).map fun i => gkS (lay.cell (cb + 44 + P + i) 11))
    (F.seg.gkOut pre) (gkS (sc1.cell 5 5)) (F.lanes.map (Src.gkOut pre))
  loopF [] (tplOf (G 0).2) >>= fun f1 =>
  loopF [6] (tplOf (rotIns ((G 0).1.ea.map (Src.gkOut f1)) f1.p.e ((G 0).1.z.gkOut f1))) >>= fun rot =>
  loopF [] (tplOf (fin2TB (gkS b) ((G 0).1.z.gkOut f1)
    ((List.range 25).map fun l => gkS (lay.cell (cb + 19 + P + l) 11))
    (fun s => gkS (rot.cell 63 ((64 - s) % 64))) ((G 0).1.e3.map (Src.gkOut f1))
    (gkS (lay.cell (cb + 18 + P) 11)) ((List.range 16).map fun i => gkS (lay.cell (cb + 1 + i) 11))
    ((List.range 4).map fun i => gkS (sc2.cell 2 i)) (gkS (sc3.cell 5 5)) 0).2) >>= fun _ =>
  pure ⟨(List.range (P + 4)).map inst ++ (List.range 6).map (fun i => sc1.cell 2 i),
    (G 0).1.word.gkCell f1,
    (List.range 4).map (fun i => sc2.cell 2 i) ++ (List.range P).map (fun i => lay.cell (cb + 18 + i) 11) ++
      (List.range 6).map (fun i => sc3.cell 2 i),
    (List.range 64).map fun k => ((G 0).1.sl.getD k default).gkCell f1⟩

theorem gkrGadgetF_eq : gkrGadgetF = gkrGadget := by
  funext P qs inst out b
  unfold gkrGadgetF
  rw [loopF_eq]
  rfl

/-- `tapeGadget` with `loopF` (the 24 layers' template: two `mkLoop`s over QA1's layer rows). -/
def tapeGadgetF (P qs : Nat) (inst out : Nat → Cell) (b : Cell) : BM TapeOut :=
  getPtr >>= fun p =>
  loopF [] (tplOf (cstInsT (gkS b))) >>= fun _ =>
  loopF [] (tplOf (preTBT P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).2) >>= fun pre =>
  let F := (preTBT P qs (fun i => gkS (inst i)) (fun l => gkS (out l)) (gkS b) 0).1
  loopF [] (tplOf (cpIns (F.carried.map (Src.gkOut pre)))) >>= fun _ =>
  loopF [4] (layTpl P (tapeQ qs) p.k) >>= fun _ =>
  loopF [3] (layTpl P (tapeQ qs + 16 * (lay0 P).str) (p.k + 16 * 16)) >>= fun lay =>
  pure ⟨fun j => lay.cell (cbOf P + j) 7⟩

theorem tapeGadgetF_eq : tapeGadgetF = tapeGadget := by
  funext P qs inst out b
  unfold tapeGadgetF
  rw [loopF_eq]
  rfl

/-- `Lvm.Har.phases47` with `tapeGadgetF`, `gkrGadgetF`. -/
def phases47F (C : QCfg) : BM Lvm.Har.P47Out := do
  let g := kc (pbB C)
  let p := C.p
  let r ← Lvm.Har.loadEs (clog2 p.logN) (Lvm.Har.aLane p 0) 9
  let v ← Lvm.Har.loadEs 5 (Lvm.Har.aLane p 1) 3
  let tp ← tapeGadgetF (p.logN - 5) (Lvm.Har.aLane p 2) (fun i => r.cell 0 i) (fun l => v.cell 0 l) g
  let z ← const .E 0 (kc 0)
  let one ← const .E 1 (kc 0)
  let mb ← Lvm.Har.borrow ((sigIn C).bn + 2) one.n p.logN
  let wo ← Lvm.Q1.wireGadget (p.logN - 5) (Lvm.Har.aLane p 3) tp.cv mb (Lvm.Har.sbCells C) g z.n
  let rk ← Lvm.Har.loadEs (clog2 p.ksLog) (Lvm.Har.aLane p 4) 9
  let vk ← Lvm.Har.loadEs 5 (Lvm.Har.aLane p 5) 3
  let kko ← gkrGadgetF (p.ksLog - 4) (Lvm.Har.aLane p 6) (fun i => rk.cell 0 i) (fun l => vk.cell 0 l) g
  Lvm.Q1.ksLinkGadget p (clog2 p.ksLog) (Lvm.Har.aLane p 7) g
  pure ⟨(List.range p.logN).map (r.cell 0), (List.range 25).map (v.cell 0), tp, mb, wo,
    (List.range p.ksLog).map (rk.cell 0), (List.range 25).map (vk.cell 0), kko⟩

/-- `QAsm.qarith` with `gkrGadgetF` (HAR mirrors every change of `qarith` here). -/
def qarithF (C : QCfg) : BM Unit := phases47F C >>= Lvm.Har.qarithRest C

/-- `QAsm.qprogC` with `qarithF`. -/
def qprogF (C : QCfg) : BM Unit := do
  qlink C.p (lay C)
  let _ ← Lvm.QSig.qsig (sigIn C)
  qarithF C

/-- **The node program, built in linear time.** -/
def QF (C : QCfg) : Program := toProgramF (nK C) 0 (qprogF C)

/-- **It is the node program.** -/
theorem QF_eq (C : QCfg) : QF C = QAsm.Q C := by
  unfold QF QAsm.Q qprogF qprogC qarithF qarith phases47F Lvm.Har.phases47
  rw [tapeGadgetF_eq, gkrGadgetF_eq, toProgramF_eq]

/-! ## The pieces and the program cache in linear time -/

/-! ## `qltData` with shared offsets -/

/-- The plan's entry offsets `bOff p i` for `i ≤ |plan|`. -/
def offs (p : Params) : Array Nat := (psums ((lens p).map (40 + ·)) 1).toArray

/-- `eLane` from the offsets (the scan past the end). -/
def eLaneF (O : Array Nat) (p : Params) (i : Nat) : Nat :=
  if i < O.size then O.getD i 0 / 8 else eLane p i

theorem eLaneF_eq (p : Params) : eLaneF (offs p) p = eLane p := by
  funext i
  unfold eLaneF offs
  by_cases h : i < (psums ((lens p).map (40 + ·)) 1).toArray.size
  · rw [if_pos h]
    simp only [List.size_toArray, length_psums, List.length_map] at h
    rw [toArray_getD, psums_getD _ _ _ (by simp only [List.length_map]; omega), eLane, bOff, slenS,
      List.map_take]
  · rw [if_neg h]

theorem eLaneF_eq' (p : Params) (i : Nat) : eLaneF (offs p) p i = eLane p i := by rw [eLaneF_eq]

/-- `ansLane` from the offsets and the plan as an array. -/
def ansLaneF (O : Array Nat) (PA : Array Replay.PE) (p : Params) (i : Nat) : Nat :=
  if i = 0 then 2 else eLaneF O p i + 1 + (PA.getD i default).len / 8

theorem ansLaneF_eq (p : Params) : ansLaneF (offs p) (plan p).toArray p = ansLane p := by
  funext i
  unfold ansLaneF ansLane
  rw [eLaneF_eq, toArray_getD]

theorem ansLaneF_eq' (p : Params) (i : Nat) : ansLaneF (offs p) (plan p).toArray p i = ansLane p i := by
  rw [ansLaneF_eq]

/-- `qltEntries` on the shared offsets. -/
def qltEntriesF (p : Params) (lay : Layout) : List (Nat × Nat × Nat) :=
  let O := offs p
  let PA := (plan p).toArray
  [(lay.sb, lay.sb + 1, lane0C), (lay.sb + 1, lay.sb + 2, lane1C)] ++
  ((plan p).zipIdx.filterMap fun x => match x.1.k with
    | .fs st => some (lay.sb + eLaneF O p x.2, lay.sb + ansLaneF O PA p st, x.1.len)
    | _ => none) ++
  ((List.range (17 * nBlk (hashedLen p) - hashedLen p / 8)).map fun k =>
    let q := hashedLen p / 8 + k
    (lay.sb + q, lay.sb + q + 1, padLane (hashedLen p) q))

theorem qltEntriesF_eq (p : Params) (lay : Layout) : qltEntriesF p lay = qltEntries p lay := by
  unfold qltEntriesF qltEntries
  simp only [ansLaneF_eq', eLaneF_eq']
  rfl

/-- **`qltData`, built once.** -/
def qltDataF (p : Params) (lay : Layout) : List FK :=
  let E := qltEntriesF p lay
  tblOf (E ++ List.replicate (2 ^ lay.aQ - E.length) (lay.sb, lay.sb + 1, lane0C))

theorem qltDataF_eq (p : Params) (lay : Layout) : qltDataF p lay = qltData p lay := by
  unfold qltDataF qltData qltPadded
  rw [qltEntriesF_eq]

end Lvm.VF

end ScopeLvmVFastQ

section ScopeLvmE2VGkrLayer
-- New for lvm2 S1 (E2-F, E2F-V): one Keccak GKR layer's algebra over a field `F` of characteristic two
-- (`LvmKeccakLayerAlg`'s product polynomial and projection, `LvmKeccakLayerSum`'s round families and
-- batched claim), generic in `F`, for `LvmE2VProg`'s `verifyKeccakLayerE2`.


/-!
# A layer over `F`

The twins of `LvmKeccakLayerAlg`/`LvmKeccakLayerSum` with `E` replaced by `F`:
* `claimSumF`, `ClaimTrueF`, `ClaimShapeF` (moved from `LvmE2VSpecTape`), `claimSumF_roundS`, `iota_eqSF`, `GpolyF`,
  `eval_GpolyF`, `natDegree_GpolyF`;
* the pack rounds' family `FPF` (`FPF_eqFamily`, `FPF_nil`, `FPF_full`), the position rounds'
  `FXF` (`FXF_plainFamily`, `FXF_nil`, `FXF_full`), `dot_weightsF`, `kappa_eqF`;
* **`batch_eqF`**: the batched claim is the claim's sum on the states before the round.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Semantics Finset Polynomial
open LeanVM.Protocol.KeccakGkr (States stAt Lb chiB iotaB roundB Shape layerRCS afterRoundS
  keccakAlong_zero keccakAlong_along keccakAlong_lt)

local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong

section

variable {F : Type} [Field F] [CharP F 2]

/-! ## Claims -/

/-- A claim's sum on the states (`claimSum`). -/
def claimSumF (st : States) (P : ℕ) (point mu w : List F) : F :=
  ∑ z ∈ range (2 ^ (P + 1)), eqAtF point z * ∑ i ∈ range 16, mu.getD i 0 *
    ∑ j ∈ range 1600, w.getD j 0 * bitF (stAt st P z i j)

/-- **A true claim** on the states (`ClaimTrue`). -/
def ClaimTrueF (st : States) (P : ℕ) (c : KClaim F) : Prop :=
  c.value = claimSumF st P c.point c.mu c.weights

/-- A claim's shape (`ClaimShape`). -/
def ClaimShapeF (P : ℕ) (c : KClaim F) : Prop :=
  c.mu.length = 16 ∧ c.point.length = P + 1 ∧ c.weights.length = 1600

omit [CharP F 2] in
theorem claimSumF_congr {st st' : States} (P : ℕ)
    (h : ∀ m x j, m < 2 → j < 1600 → st m x j = st' m x j) (point mu w : List F) :
    claimSumF st P point mu w = claimSumF st' P point mu w := by
  unfold claimSumF
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hm : z / 2 ^ P < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have := Finset.mem_range.1 hz
    rw [pow_succ] at this
    linarith
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun i _ ↦ congrArg (HMul.hMul _)
    (Finset.sum_congr rfl fun j hj ↦ ?_))
  rw [stAt, stAt, h _ _ _ hm (Finset.mem_range.1 hj)]

/-! ## The product polynomial -/

/-- A pack's bits entering χ at position `j`, embedded. -/
noncomputable def SPF (T : States) (P z j : ℕ) : F[X] :=
  ∑ i ∈ range 16, C (bitF (Lb (stAt T P z i) j)) * embPF i

/-- `κ = emb(1, …, 1)`. -/
noncomputable def kPF : F[X] := ∑ i ∈ range 16, C 1 * embPF i

/-- χ on the packs' embeddings at position `j`. -/
noncomputable def GtermF (T : States) (P z j : ℕ) : F[X] :=
  kPF * SPF T P z j + (kPF + SPF T P z (kAlong j 1)) * SPF T P z (kAlong j 2)

/-- **The honest product polynomial** over `F`. -/
noncomputable def GpolyF (T : States) (P : ℕ) (point w : List F) : F[X] :=
  ∑ z ∈ range (2 ^ (P + 1)), C (eqAtF point z) *
    ∑ j ∈ range 1600, C (w.getD j 0) * GtermF T P z j

theorem kPF_add_SPF (T : States) (P z j : ℕ) :
    (kPF : F[X]) + SPF T P z j = ∑ i ∈ range 16, C (1 + bitF (Lb (stAt T P z i) j)) * embPF i := by
  rw [kPF, SPF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [C_add]; ring

theorem projF_Gterm (T : States) (P z j : ℕ) {i : ℕ} (hi : i < 16) :
    projF (rmfeProject.getD i 0) (GtermF T P z j : F[X]) = bitF (chiB (Lb (stAt T P z i)) j) := by
  rw [GtermF, projF_add, kPF_add_SPF, kPF, SPF, SPF, projF_bilin hi, projF_bilin hi, chiB, bitF_xor,
    bitF_and, bitF_not, one_mul]

theorem projF_Gpoly (T : States) (P : ℕ) (point w : List F) {i : ℕ} (hi : i < 16) :
    projF (rmfeProject.getD i 0) (GpolyF T P point w) =
      ∑ z ∈ range (2 ^ (P + 1)), eqAtF point z *
        ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (stAt T P z i)) j) := by
  rw [GpolyF, projF_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [projF_C_mul, projF_sum]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [projF_C_mul, projF_Gterm T P z j hi]

theorem natDegree_SPF (T : States) (P z j : ℕ) : (SPF T P z j : F[X]).natDegree ≤ 23 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le _ _).trans (embPF_natDegree i)

theorem natDegree_kPF : (kPF : F[X]).natDegree ≤ 23 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le _ _).trans (embPF_natDegree i)

theorem natDegree_GtermF (T : States) (P z j : ℕ) : (GtermF T P z j : F[X]).natDegree ≤ 46 := by
  unfold GtermF
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact natDegree_mul_le_of_le natDegree_kPF (natDegree_SPF T P z j)
  · exact natDegree_mul_le_of_le (natDegree_add_le_of_degree_le natDegree_kPF (natDegree_SPF _ _ _ _))
      (natDegree_SPF T P z _)

theorem natDegree_GpolyF (T : States) (P : ℕ) (point w : List F) :
    (GpolyF T P point w).natDegree ≤ 46 :=
  natDegree_sum_le_of_forall_le _ _ fun z _ ↦ (natDegree_C_mul_le _ _).trans
    (natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_le _ _).trans
      (natDegree_GtermF T P z j))

/-! ## The projection check -/

/-- ι's weight: `Σ_{z < 64, RC bit z} w_z`. -/
def iotaWF (rc : UInt64) (w : List F) : F :=
  ∑ z ∈ range 64, if rc.toNat.testBit z then w.getD z 0 else 0

omit [CharP F 2] in
theorem sum_iotaBF (rc : UInt64) (w : List F) :
    ∑ j ∈ range 1600, w.getD j 0 * bitF (iotaB rc j) = iotaWF rc w := by
  rw [show 1600 = 64 + 1536 from rfl, Finset.sum_range_add]
  have h2 : ∑ x ∈ range 1536, w.getD (64 + x) 0 * (bitF (iotaB rc (64 + x)) : F) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [iotaB, bitF]
  rw [h2, add_zero, iotaWF]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have e : rc.toNat.testBit z = rc.toBitVec.getLsbD z := rfl
  rw [iotaB, e]
  cases rc.toBitVec.getLsbD z <;> simp [hz', bitF]

/-- A sum over the (pack, segment) indices of a function of the segment. -/
theorem sum_segmentF {P : ℕ} {point : List F} (hpt : point.length = P + 1) (f : ℕ → F) :
    ∑ z ∈ range (2 ^ (P + 1)), eqAtF point z * f (z / 2 ^ P) =
      ∑ m ∈ range 2, eqAtF (point.drop P) m * f m := by
  have hsplit : point = point.take P ++ point.drop P := (List.take_append_drop P point).symm
  have htl : (point.take P).length = P := by simp [hpt]
  rw [pow_succ, mul_comm, sum_range_mulB]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have h1 : ∀ y ∈ range (2 ^ P), eqAtF point (2 ^ P * m + y) * f ((2 ^ P * m + y) / 2 ^ P) =
      eqAtF (point.take P) y * (eqAtF (point.drop P) m * f m) := by
    intro y hy
    have hy' := Finset.mem_range.1 hy
    have hd : (2 ^ P * m + y) / 2 ^ P = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy', zero_add]
    conv_lhs => rw [hsplit]
    rw [eqAtF_append, htl, hd, eqAtF_mod (point.take P), htl,
      Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
    ring
  have hs : ∑ y ∈ range (2 ^ P), eqAtF (point.take P) y = 1 := by
    have := sum_eqAtF (point.take P); rwa [htl] at this
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hs, one_mul]

/-- The claim's sum after the round at a shape: the projection of `G` and ι's known bits. -/
theorem claimSumF_roundS (sh : Shape) (T : States) (step P : ℕ) (point mu w : List F)
    (hpt : point.length = P + 1) :
    claimSumF (afterRoundS sh T step) P point mu w =
      ∑ i ∈ range 16, mu.getD i 0 * projF (rmfeProject.getD i 0) (GpolyF T P point w) +
        (∑ m ∈ range 2, eqAtF (point.drop P) m * iotaWF (layerRCS sh step m) w) *
          ∑ i ∈ range 16, mu.getD i 0 := by
  have hb : ∀ z i j, (bitF (stAt (afterRoundS sh T step) P z i j) : F) =
      bitF (chiB (Lb (stAt T P z i)) j) + bitF (iotaB (layerRCS sh step (z / 2 ^ P)) j) := by
    intro z i j
    rw [stAt, afterRoundS, roundB, bitF_xor]
    rfl
  have e1 : claimSumF (afterRoundS sh T step) P point mu w =
      ∑ z ∈ range (2 ^ (P + 1)), eqAtF point z * ∑ i ∈ range 16, mu.getD i 0 *
        ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (stAt T P z i)) j) +
      ∑ z ∈ range (2 ^ (P + 1)), eqAtF point z * (∑ i ∈ range 16, mu.getD i 0) *
        iotaWF (layerRCS sh step (z / 2 ^ P)) w := by
    rw [claimSumF, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have : ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
          (bitF (stAt (afterRoundS sh T step) P z i j) : F) =
        ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
          bitF (chiB (Lb (stAt T P z i)) j) +
        (∑ i ∈ range 16, mu.getD i 0) * iotaWF (layerRCS sh step (z / 2 ^ P)) w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hb, mul_add, Finset.sum_add_distrib, sum_iotaBF]
    rw [this]
    ring
  have p1 : ∑ i ∈ range 16, mu.getD i 0 * projF (rmfeProject.getD i 0) (GpolyF T P point w) =
      ∑ z ∈ range (2 ^ (P + 1)), eqAtF point z * ∑ i ∈ range 16, mu.getD i 0 *
        ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (stAt T P z i)) j) := by
    have h : ∀ i ∈ range 16, mu.getD i 0 * projF (rmfeProject.getD i 0) (GpolyF T P point w) =
        mu.getD i 0 * ∑ z ∈ range (2 ^ (P + 1)), eqAtF point z *
          ∑ j ∈ range 1600, w.getD j 0 * bitF (chiB (Lb (stAt T P z i)) j) :=
      fun i hi ↦ by rw [projF_Gpoly T P point w (Finset.mem_range.1 hi)]
    rw [Finset.sum_congr rfl h]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have p2 : ∑ z ∈ range (2 ^ (P + 1)), eqAtF point z * (∑ i ∈ range 16, mu.getD i 0) *
        iotaWF (layerRCS sh step (z / 2 ^ P)) w =
      (∑ m ∈ range 2, eqAtF (point.drop P) m * iotaWF (layerRCS sh step m) w) *
        ∑ i ∈ range 16, mu.getD i 0 := by
    rw [← sum_segmentF hpt (fun m ↦ iotaWF (layerRCS sh step m) w), Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [e1, p1, p2]

/-- **The verifier's `iota` at a shape** (`iota_eqS`). -/
theorem iota_eqSF {sh : Shape} (hsh : sh.Ok) (step P : ℕ) (claim : KClaim F)
    (hpt : claim.point.length = P + 1) :
    iotaSF sh (sh.logSteps P) step claim =
      ∑ m ∈ range 2, eqAtF (claim.point.drop P) m * iotaWF (layerRCS sh step m) claim.weights := by
  have hsum : ∀ c : UInt64, sumF ((List.range 64).filterMap fun z ↦
      if c.toNat.testBit z then some (claim.weights.getD z 0) else none) = iotaWF c claim.weights :=
    fun c ↦ by rw [sumF_filterMap_range]; rfl
  have hl : (claim.point.drop P).length = 1 := by simp [hpt]
  unfold iotaSF
  simp only []
  rw [sumF_map_range]
  rcases hsh.1 with h1 | h2
  · have hd : claim.point.drop (sh.logSteps P - 4) = [] := by
      rw [Shape.logSteps, if_pos h1]; exact List.drop_eq_nil_of_le (by rw [hpt]; omega)
    have hseg : ∀ m, layerRCS sh step m = keccakRC.getD (sh.depth * (0 + 1) - step - 1) 0 :=
      fun m ↦ by rw [layerRCS, Shape.seg, if_pos h1, keccakRC_eqV]
    have h2 : ∑ m ∈ range 2, eqAtF (claim.point.drop P) m = 1 := by
      simpa [hl] using sum_eqAtF (claim.point.drop P)
    simp only [hseg]
    rw [← Finset.sum_mul, h2, one_mul, h1, Finset.sum_range_one, hd, eqKernelF_getD, hsum]
    simp
  · have hlog : sh.logSteps P - 4 = P := by rw [Shape.logSteps, if_neg (by omega)]; omega
    rw [hlog, h2]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.1 hm
    rw [eqKernelF_getD, hl, ite_eq_left (by simpa using hm'), hsum, layerRCS, Shape.seg,
      if_neg (by omega), keccakRC_eqV]

/-! ## The value at the evaluation point -/

/-- A pack's state entering χ at `s`. -/
noncomputable def Shat0F (T : States) (P : ℕ) (s : F) (z j : ℕ) : F :=
  ∑ i ∈ range 16, (embPF i).eval s * bitF (Lb (stAt T P z i) j)

/-- `κ(s)`. -/
noncomputable def kappaAtF (s : F) : F := ∑ i ∈ range 16, (embPF i).eval s

omit [CharP F 2] in
theorem eval_GpolyF_aux (T : States) (P : ℕ) (point w : List F) (s : F) (n : ℕ) :
    (∑ z ∈ range (2 ^ (P + 1)), C (eqAtF point z) *
      ∑ j ∈ range n, C (w.getD j 0) * GtermF T P z j).eval s =
      ∑ z ∈ range (2 ^ (P + 1)), eqAtF point z * ∑ j ∈ range n, w.getD j 0 *
        (kappaAtF s * Shat0F T P s z j + (kappaAtF s + Shat0F T P s z (kAlong j 1)) *
          Shat0F T P s z (kAlong j 2)) := by
  have hS : ∀ z j, (SPF T P z j).eval s = Shat0F T P s z j := fun z j ↦ by
    simp only [SPF, Shat0F, eval_finsetSum, eval_mul, eval_C]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hk : (kPF : F[X]).eval s = kappaAtF s := by
    simp only [kPF, kappaAtF, eval_finsetSum, eval_mul, eval_C, one_mul]
  simp only [GtermF, eval_finsetSum, eval_mul, eval_C, eval_add, hS, hk]

omit [CharP F 2] in
theorem eval_GpolyF (T : States) (P : ℕ) (point w : List F) (s : F) :
    (GpolyF T P point w).eval s =
      ∑ z ∈ range (2 ^ (P + 1)), eqAtF point z * ∑ j ∈ range 1600, w.getD j 0 *
        (kappaAtF s * Shat0F T P s z j + (kappaAtF s + Shat0F T P s z (kAlong j 1)) *
          Shat0F T P s z (kAlong j 2)) :=
  eval_GpolyF_aux T P point w s 1600

/-! ## The pack and segment rounds -/

variable (T : States) (P : ℕ) (s : F) (w : List F)

/-- The packs' states at `s`, extended multilinearly in the (pack, segment) point. -/
noncomputable def ShatF (j : ℕ) (c : List F) : F :=
  ∑ z ∈ range (2 ^ (P + 1)), eqAtF c z * Shat0F T P s z j

/-- χ of the packs' states at the point `c`. -/
noncomputable def gtF (c : List F) : F :=
  ∑ j ∈ range 1600, w.getD j 0 * (kappaAtF s * ShatF T P s j c +
    (kappaAtF s + ShatF T P s (kAlong j 1) c) * ShatF T P s (kAlong j 2) c)

/-- The pack and segment rounds' family at the claim's point `r`. -/
noncomputable def FPF (r acc : List F) : F :=
  ∑ z ∈ range (2 ^ (P + 1 - acc.length)), eqAtF (r.drop acc.length) z *
    gtF T P s w (acc ++ bitsF z (P + 1 - acc.length))

theorem Shat_bitsF (j : ℕ) {z : ℕ} (hz : z < 2 ^ (P + 1)) :
    ShatF T P s j (bitsF z (P + 1)) = Shat0F T P s z j :=
  sum_eqAtF_bitsF hz _

theorem FPF_nil (r : List F) : FPF T P s w r [] = (GpolyF T P r w).eval s := by
  rw [eval_GpolyF, FPF]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gtF]
  have hz' := Finset.mem_range.1 hz
  simp only [Shat_bitsF T P s _ hz']

omit [CharP F 2] in
theorem FPF_full (r acc : List F) (hr : r.length = P + 1) (h : acc.length = P + 1) :
    FPF T P s w r acc = gtF T P s w acc := by
  rw [FPF, h, Nat.sub_self, List.drop_eq_nil_of_le (by omega)]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_Shat (pre post : List F) (j : ℕ) :
    PolyLEF 1 fun x ↦ ShatF T P s j (pre ++ x :: post) :=
  polyLEF_mle pre post _ _

omit [CharP F 2] in
theorem polyLEF_gt (pre post : List F) : PolyLEF 2 fun x ↦ gtF T P s w (pre ++ x :: post) := by
  refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
  refine PolyLEF.add ((PolyLEF.const_mul (polyLEF_Shat T P s pre post j) _).mono (by norm_num)) ?_
  exact (PolyLEF.mul ((PolyLEF.add (PolyLEF.const 1 _) (polyLEF_Shat T P s pre post _)))
    (polyLEF_Shat T P s pre post _))

omit [CharP F 2] in
/-- **The pack and segment rounds' family**: degree two, split by the equality weights. -/
theorem FPF_eqFamily {β : Type} (Tq : β → States) (r : List F) (hr : r.length = P + 1) :
    EqFamilyF (fun q acc ↦ FPF (Tq q) P s w r acc) r 2 := by
  intro q acc hacc
  have hm : P + 1 - acc.length = (P + 1 - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FPF (Tq q) P s w r (acc ++ [x]) =
        ∑ z ∈ range (2 ^ (P + 1 - (acc.length + 1))), eqAtF (r.drop (acc.length + 1)) z *
          gtF (Tq q) P s w (acc ++ x :: bitsF z (P + 1 - (acc.length + 1))) := by
      intro x
      simp only [FPF, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ ∑ z ∈ range (2 ^ (P + 1 - (acc.length + 1))),
      eqAtF (r.drop (acc.length + 1)) z *
        gtF (Tq q) P s w (acc ++ x :: bitsF z (P + 1 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.sum _ fun z _ ↦ PolyLEF.const_mul (polyLEF_gt (Tq q) P s w acc _) _
  · simp only [FPF, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [eqAtF_succ, eqAtF_succ, bitsF_two_mul, bitsF_two_mul_add_one]
    have h1 : 2 * z % 2 = 0 := by omega
    have h2 : (2 * z + 1) % 2 = 1 := by omega
    have h3 : 2 * z / 2 = z := by omega
    have h4 : (2 * z + 1) / 2 = z := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc,
      List.singleton_append]
    ring

/-! ## The position rounds -/

/-- The packs' state at `c`, `k` columns along, extended over the position bits. -/
noncomputable def TkF (c : List F) (k : ℕ) (p : List F) : F :=
  ∑ j ∈ range 1600, eqAtF p j * ShatF T P s (kAlong j k) c

/-- The position weights, extended over the position bits. -/
noncomputable def WtF (p : List F) : F := ∑ j ∈ range 1600, eqAtF p j * w.getD j 0

/-- The position rounds' summand. -/
noncomputable def phiF (c p : List F) : F :=
  WtF w p * (kappaAtF s * TkF T P s c 0 p + (kappaAtF s + TkF T P s c 1 p) * TkF T P s c 2 p)

/-- The position rounds' family. -/
noncomputable def FXF (c : List F) (scale : F) (acc : List F) : F :=
  scale * ∑ u ∈ range (2 ^ (11 - acc.length)), phiF T P s w c (acc ++ bitsF u (11 - acc.length))

omit T P s w in
theorem sum1600_bitsF {u : ℕ} (hu : u < 2 ^ 11) (f : ℕ → F) :
    ∑ j ∈ range 1600, eqAtF (bitsF u 11) j * f j = if u < 1600 then f u else 0 := by
  have h : ∀ j ∈ range 1600, eqAtF (bitsF u 11) j * f j = if u = j then f j else 0 := by
    intro j hj
    rw [eqAtF_bitsF_lt hu (by have := Finset.mem_range.1 hj; omega)]
    by_cases h : j = u
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  simp

theorem FXF_nil (c : List F) (scale : F) : FXF T P s w c scale [] = scale * gtF T P s w c := by
  unfold FXF
  refine congrArg (HMul.hMul _) ?_
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  rw [show 2 ^ 11 = 1600 + 448 from rfl, Finset.sum_range_add]
  have hrest : ∑ x ∈ range 448, phiF T P s w c (bitsF (1600 + x) 11) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [phiF, WtF, sum1600_bitsF (by omega), ite_eq_right (by omega), zero_mul]
  rw [hrest, add_zero, gtF]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [phiF, WtF, TkF, TkF, TkF, sum1600_bitsF (by omega), sum1600_bitsF (by omega),
    sum1600_bitsF (by omega), sum1600_bitsF (by omega), ite_eq_left hu', ite_eq_left hu',
    ite_eq_left hu', ite_eq_left hu', keccakAlong_zero hu']

omit [CharP F 2] in
theorem FXF_full (c : List F) (scale : F) (acc : List F) (h : acc.length = 11) :
    FXF T P s w c scale acc = scale * phiF T P s w c acc := by
  rw [FXF, h, Nat.sub_self]
  simp [bitsF]

omit [CharP F 2] in
theorem polyLEF_phi (c pre post : List F) :
    PolyLEF 3 fun x ↦ phiF T P s w c (pre ++ x :: post) := by
  unfold phiF WtF TkF
  refine PolyLEF.mul (d := 1) (d' := 2) (polyLEF_mle pre post _ _) ?_
  refine PolyLEF.add ((PolyLEF.const_mul (polyLEF_mle pre post _ _) _).mono (by norm_num)) ?_
  exact PolyLEF.mul (PolyLEF.add (PolyLEF.const 1 _) (polyLEF_mle pre post _ _))
    (polyLEF_mle pre post _ _)

omit [CharP F 2] in
/-- **The position rounds' family**: degree three, plain. -/
theorem FXF_plainFamily {β : Type} (Tq : β → States) (c : List F) (scale : F) :
    PlainFamilyF (fun q acc ↦ FXF (Tq q) P s w c scale acc) 3 11 := by
  intro q acc hacc
  have hm : 11 - acc.length = (11 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FXF (Tq q) P s w c scale (acc ++ [x]) =
        scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
          phiF (Tq q) P s w c (acc ++ x :: bitsF u (11 - (acc.length + 1))) := by
      intro x
      simp only [FXF, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLEF.congr (f := fun x ↦ scale * ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
      phiF (Tq q) P s w c (acc ++ x :: bitsF u (11 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLEF.const_mul (PolyLEF.sum _ fun u _ ↦ polyLEF_phi (Tq q) P s w c acc _) scale
  · simp only [FXF, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [bitsF_two_mul, bitsF_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

omit [CharP F 2] T P s in
/-- **The final check's weight**: `dot(eq[:1600], w)` is `W`. -/
theorem dot_weightsF (p : List F) (hp : p.length = 11) (hw : w.length = 1600) :
    dotF ((eqKernelF p).take keccakBits) w = WtF w p := by
  rw [show keccakBits = w.length from hw.symm, dot_eqKernelF p w (by rw [hp, hw]; norm_num), hw]
  rfl

omit T P w in
theorem kappa_eqF : sumF (instWeightsF s) = kappaAtF s := by
  rw [sumF_eq_sum, list_sum_getDF, instWeightsF_length, kappaAtF]
  exact Finset.sum_congr rfl fun i hi ↦ instWeightsF_getD s (Finset.mem_range.1 hi)

omit [CharP F 2] in
theorem Tk_shiftF (c p : List F) {k k' : ℕ} (hk : k + k' = 5) :
    TkF T P s c k p = ∑ j ∈ range 1600, eqAtF p (kAlong j k') * ShatF T P s j c := by
  unfold TkF
  calc ∑ j ∈ range 1600, eqAtF p j * ShatF T P s (kAlong j k) c
      = ∑ j ∈ range 1600, eqAtF p (kAlong (kAlong j k) k') *
          ShatF T P s (kAlong j k) c :=
        Finset.sum_congr rfl fun j _ ↦ by rw [keccakAlong_along hk]
    _ = _ := sum_permF 1600 (fun j ↦ kAlong j k) (fun j ↦ kAlong j k')
        (fun j hj ↦ keccakAlong_lt k hj) (fun j hj ↦ keccakAlong_lt k' hj)
        (fun j _ ↦ keccakAlong_along (by omega)) (fun j _ ↦ keccakAlong_along hk)
        (fun j ↦ eqAtF p (kAlong j k') * ShatF T P s j c)

omit T P s w [CharP F 2] in
/-- The verifier's batched weights (`verifyKeccakLayerE2`'s `weights`). -/
def batchWF (p : List F) (beta : F) : List F :=
  (List.range keccakBits).map fun j ↦ (eqKernelF p).getD j 0 +
    beta * ((eqKernelF p).getD (keccakAlong j 4) 0 + beta * (eqKernelF p).getD (keccakAlong j 3) 0)

omit T P s w [CharP F 2] in
theorem batchWF_getD (p : List F) (hp : p.length = 11) (beta : F) {j : ℕ} (hj : j < 1600) :
    (batchWF p beta).getD j 0 =
      eqAtF p j + beta * (eqAtF p (kAlong j 4) + beta * eqAtF p (kAlong j 3)) := by
  have hA : ∀ k, (eqKernelF p).getD (keccakAlong j k) 0 = eqAtF p (kAlong j k) :=
    fun k ↦ by rw [eqKernelF_getD, hp, keccakAlong_eqV,
      ite_eq_left (by have := keccakAlong_lt k hj; omega)]
  rw [batchWF, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simpa [keccakBits] using hj)]
  simp only [Option.map_some, Option.getD_some]
  rw [hA 4, hA 3, eqKernelF_getD, hp, ite_eq_left (by omega)]

/-- **The batched claim**: `T_0 + β(T_1 + βT_2)` at the position point is the claim's sum on the
states before the round. -/
theorem batch_eqF (c p : List F) (hp : p.length = 11) (beta : F) :
    TkF T P s c 0 p + beta * (TkF T P s c 1 p + beta * TkF T P s c 2 p) =
      claimSumF T P c (instWeightsF s) (linearTransposeF (batchWF p beta)) := by
  have h0 : TkF T P s c 0 p = ∑ j ∈ range 1600, eqAtF p j * ShatF T P s j c :=
    Finset.sum_congr rfl fun j hj ↦ by rw [keccakAlong_zero (Finset.mem_range.1 hj)]
  have hcomb : TkF T P s c 0 p + beta * (TkF T P s c 1 p + beta * TkF T P s c 2 p) =
      ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatF T P s j c := by
    rw [h0, Tk_shiftF T P s c p (show 1 + 4 = 5 from rfl),
      Tk_shiftF T P s c p (show 2 + 3 = 5 from rfl)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [batchWF_getD p hp beta (Finset.mem_range.1 hj)]
    ring
  have step1 : ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * ShatF T P s j c =
      ∑ z ∈ range (2 ^ (P + 1)), eqAtF c z * ∑ i ∈ range 16, (embPF i).eval s *
        ∑ j ∈ range 1600, (batchWF p beta).getD j 0 * bitF (Lb (stAt T P z i) j) := by
    simp only [ShatF, Shat0F, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb, step1, claimSumF]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _)
    (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [transpose_bitsF, instWeightsF_getD s (Finset.mem_range.1 hi)]

end

end Lvm.E2V

end ScopeLvmE2VGkrLayer

section ScopeLvm6BuildF
-- New for lvm6 (WP ST-5, STARTUP): a fast builder monad and its one bridge to `BM`. Additive: no existing
-- definition or statement changes.



/-!
# A fast builder (`Lvm6.BF`, WP ST-5)

`BM α = Ptr → α × List Seg` computes, in every `bind`, the pointer after the first gadget from its segments
(`Ptr.adv`, two passes) and appends its segments (`++`, one copy). A segment is therefore traversed once per
enclosing `bind` in which it is on the left, and `mapB f (a :: as)` puts `mapB f as` on the left: the build is
quadratic in every `mapB` list and linear in the nesting depth.

* **`FM α = St → α × St`**: the state monad over `St` = the pointer, the blocks closed so far and the open glue
  run; `bind` is the state monad's, so a segment is pushed once (grouped on the spot, `out_pushAll`) and the
  pointer advanced by its own width.
* **`lift m`**: run a `BM` gadget and push its segments (one pass). **`mapBF`**: `mapB` as a loop.
* **`Rep mF m`** (`mF` *represents* `m`): `mF` from any state returns `m`'s output and the state with `m`'s
  segments pushed. **The bridge**: `rep_lift`, `rep_pure`, `rep_bind`, `rep_getPtr`, `rep_mapB` (the monad
  homomorphism, proved once) and `toProgramB_eq : Rep mF m → toProgramB nK nE mF = toProgramF nK nE m`.
  A fast twin is `m`'s text with `lift` at the leaves; its `Rep` follows from these lemmas (no gadget semantics
  is reproved).
* **`toProgramB`**: `toProgramF` on the state's blocks (no grouping pass).

Everything here is a loop or tail-recursive (the badge's stack is the default 8 MB).
-/

set_option autoImplicit false

namespace Lvm6.BF

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2

/-! ## The state and the monad -/

/-- `groupAuxN`'s step (`groupF` = `close` of the right fold of `gStep`). -/
def gStep : Seg → List Row × Nat × List Block → List Row × Nat × List Block
  | .row r, g =>
    if decide (glueCap ≤ g.2.1) then
      ([r], 1, if g.1.isEmpty then g.2.2 else ⟨[], g.1⟩ :: g.2.2)
    else (r :: g.1, g.2.1 + 1, g.2.2)
  | .blk B, g => ([], 0, B :: (if g.1.isEmpty then g.2.2 else ⟨[], g.1⟩ :: g.2.2))

/-- The blocks of a fold state: the open glue run (if any) first. -/
def close (g : List Row × Nat × List Block) : List Block := if g.1.isEmpty then g.2.2 else ⟨[], g.1⟩ :: g.2.2

/-- **The glue blocks of a run of rows** given newest first (`groupF` of the run, by a left fold). -/
def flush (run : List Row) : List Block := close (run.foldl (fun g r ↦ gStep (.row r) g) ([], 0, []))

/-- The builder state: the allocation pointer, the blocks closed so far, and the current glue run (newest row
first). Segments are grouped as they are pushed (`groupF`'s blocks, no second pass). -/
structure St where
  /-- The next free cells. -/
  p : Ptr
  /-- The blocks before the current glue run. -/
  blks : Array Block
  /-- The current glue run's rows, newest first. -/
  run : List Row

/-- Push one segment: advance the pointer by its widths; a row joins the run, a block closes it. -/
@[inline] def St.push (s : St) (x : Seg) : St :=
  match x with
  | .row r => ⟨⟨s.p.k + x.w .K, s.p.e + x.w .E⟩, s.blks, r :: s.run⟩
  | .blk B => ⟨⟨s.p.k + x.w .K, s.p.e + x.w .E⟩, (s.blks ++ flush s.run).push B, []⟩

/-- The blocks of a state (the run closed). -/
def St.out (s : St) : List Block := s.blks.toList ++ flush s.run

/-- Push the segments in order (tail-recursive). -/
def pushAll : St → List Seg → St
  | s, [] => s
  | s, x :: xs => pushAll (s.push x) xs

/-- **The fast builder**: a state transformer over `St`. -/
def FM (α : Type) : Type := St → α × St

/-- The state monad's `bind`. -/
@[inline] def FM.bind {α β : Type} (m : FM α) (f : α → FM β) : FM β := fun s =>
  let r := m s
  f r.1 r.2

instance : Monad FM where
  pure x := fun s => (x, s)
  bind := FM.bind

/-- **A `BM` gadget in `FM`**: run it at the state's pointer and push its segments. -/
@[inline] def lift {α : Type} (m : BM α) : FM α := fun s =>
  let r := m s.p
  (r.1, pushAll s r.2)

/-- The current pointer. -/
@[inline] def getPtrF : FM Ptr := fun s => (s.p, s)

/-- `mapB` as a loop: `f` on every element in order, the outputs collected (reversed, then reversed back). -/
def mapBGo {α β : Type} (f : α → FM β) : List α → List β → St → List β × St
  | [], acc, s => (acc.reverse, s)
  | a :: as, acc, s =>
    let r := f a s
    mapBGo f as (r.1 :: acc) r.2

/-- **`mapB` in `FM`.** -/
@[inline] def mapBF {α β : Type} (f : α → FM β) (l : List α) : FM (List β) := mapBGo f l []

/-! ## Representation -/

/-- **`mF` represents `m`**: from every state, `m`'s output and the state with `m`'s segments pushed. -/
def Rep {α : Type} (mF : FM α) (m : BM α) : Prop :=
  ∀ s : St, mF s = ((m s.p).1, pushAll s (m s.p).2)

theorem pushAll_append : ∀ (s : St) (l₁ l₂ : List Seg), pushAll s (l₁ ++ l₂) = pushAll (pushAll s l₁) l₂
  | _, [], _ => rfl
  | s, x :: xs, l₂ => pushAll_append (s.push x) xs l₂

theorem pushAll_p : ∀ (s : St) (l : List Seg), (pushAll s l).p = s.p.adv l
  | s, [] => by simp [pushAll]
  | s, x :: xs => by
    rw [pushAll, pushAll_p (s.push x) xs, Ptr.adv_cons]
    have h : (s.push x).p = s.p.adv [x] := by
      cases x <;> simp only [St.push, Ptr.adv, segsW_eq_sum, List.map_singleton, List.sum_singleton]
    rw [h]

theorem bind_def {α β : Type} (m : FM α) (f : α → FM β) (s : St) : (m >>= f) s = f (m s).1 (m s).2 := rfl

theorem pure_def {α : Type} (a : α) (s : St) : (pure a : FM α) s = (a, s) := rfl

/-! ## The homomorphism (proved once) -/

theorem rep_lift {α : Type} (m : BM α) : Rep (lift m) m := fun _ ↦ rfl

theorem rep_pure {α : Type} (a : α) : Rep (pure a : FM α) (pure a : BM α) := fun _ ↦ rfl

theorem rep_getPtr : Rep getPtrF getPtr := fun _ ↦ rfl

theorem rep_bind {α β : Type} {mF : FM α} {m : BM α} {fF : α → FM β} {f : α → BM β} (hm : Rep mF m)
    (hf : ∀ a, Rep (fF a) (f a)) : Rep (mF >>= fF) (m >>= f) := by
  intro s
  rw [bind_def, hm s, hf _ _, bind_apply, pushAll_p, pushAll_append]

theorem rep_mapBGo {α β : Type} {fF : α → FM β} {f : α → BM β} (hf : ∀ a, Rep (fF a) (f a)) :
    ∀ (l : List α) (acc : List β) (s : St),
      mapBGo fF l acc s = (acc.reverse ++ (mapB f l s.p).1, pushAll s (mapB f l s.p).2)
  | [], acc, s => by simp [mapBGo, mapB, pure_apply, pushAll]
  | a :: as, acc, s => by
    have e1 : mapBGo fF (a :: as) acc s = mapBGo fF as ((fF a s).1 :: acc) (fF a s).2 := rfl
    rw [e1, hf a s, rep_mapBGo hf as, pushAll_p]
    simp only [mapB, bind_apply, pure_apply, List.append_nil, pushAll_append, List.reverse_cons,
      List.append_assoc, List.singleton_append]

theorem rep_mapB {α β : Type} {fF : α → FM β} {f : α → BM β} (hf : ∀ a, Rep (fF a) (f a)) (l : List α) :
    Rep (mapBF fF l) (mapB f l) := by
  intro s
  rw [mapBF, rep_mapBGo hf]
  simp

/-- `Rep` is closed under equal gadgets (to move along a definition's equation). -/
theorem Rep.of_eq {α : Type} {mF : FM α} {m m' : BM α} (h : Rep mF m) (e : m = m') : Rep mF m' := e ▸ h

/-! ## `BM`'s monad laws (function equalities) -/

theorem bm_bind_assoc {α β γ : Type} (m : BM α) (f : α → BM β) (g : β → BM γ) :
    (m >>= f) >>= g = m >>= fun x ↦ f x >>= g := by
  funext p
  simp only [bind_apply, List.append_assoc, Ptr.adv_append]

theorem bm_pure_bind {α β : Type} (a : α) (f : α → BM β) : ((pure a : BM α) >>= f) = f a := by
  funext p
  simp only [bind_apply, pure_apply, Ptr.adv_nil, List.nil_append]

theorem bm_bind_pure {α : Type} (m : BM α) : (m >>= fun x ↦ (pure x : BM α)) = m := by
  funext p
  simp only [bind_apply, pure_apply, List.append_nil]

theorem bm_bind_pure_unit (m : BM Unit) : (m >>= fun _ ↦ (pure () : BM Unit)) = m := by
  funext p
  simp only [bind_apply, pure_apply, List.append_nil]

/-! ## Left-recursive loops (`L (n + 1) = L n >>= …`) as forward loops -/

/-- `step i, …, step (i + k − 1)`, right-nested. -/
def stepsR (step : ℕ → BM Unit) (i : ℕ) : ℕ → BM Unit
  | 0 => pure ()
  | k + 1 => step i >>= fun _ ↦ stepsR step (i + 1) k

theorem stepsR_snoc (step : ℕ → BM Unit) : ∀ (k i : ℕ),
    (stepsR step i k >>= fun _ ↦ step (i + k)) = stepsR step i (k + 1)
  | 0, i => by simp only [stepsR, bm_pure_bind, Nat.add_zero, bm_bind_pure_unit]
  | k + 1, i => by
    rw [stepsR, bm_bind_assoc, show i + (k + 1) = i + 1 + k by omega]
    simp only [stepsR_snoc step k (i + 1)]
    rfl

/-- **A left-recursive `Unit` loop is the forward sequence of its steps.** -/
theorem leftU_eq {L : ℕ → BM Unit} {step : ℕ → BM Unit} (h0 : L 0 = pure ())
    (hs : ∀ n, L (n + 1) = L n >>= fun _ ↦ step n) : ∀ n, L n = stepsR step 0 n
  | 0 => h0
  | n + 1 => by rw [hs, leftU_eq h0 hs n, ← stepsR_snoc step n 0, Nat.zero_add]

/-- `k` steps from `i` as a loop. -/
def forUGo (step : ℕ → FM Unit) : ℕ → ℕ → St → Unit × St
  | 0, _, s => ((), s)
  | k + 1, i, s => forUGo step k (i + 1) (step i s).2

/-- **`step 0, …, step (n − 1)` in `FM`.** -/
@[inline] def forUF (step : ℕ → FM Unit) (n : ℕ) : FM Unit := forUGo step n 0

theorem rep_stepsR {step : ℕ → BM Unit} {stepF : ℕ → FM Unit} (hf : ∀ i, Rep (stepF i) (step i)) :
    ∀ (k i : ℕ), Rep (forUGo stepF k i) (stepsR step i k)
  | 0, _ => rep_pure ()
  | k + 1, i => rep_bind (hf i) fun _ ↦ rep_stepsR hf k (i + 1)

theorem rep_forU {L : ℕ → BM Unit} {step : ℕ → BM Unit} {stepF : ℕ → FM Unit} (h0 : L 0 = pure ())
    (hs : ∀ n, L (n + 1) = L n >>= fun _ ↦ step n) (hf : ∀ i, Rep (stepF i) (step i)) (n : ℕ) :
    Rep (forUF stepF n) (L n) := (rep_stepsR hf n 0).of_eq (leftU_eq h0 hs n).symm

theorem mapB_append {α β : Type} (f : α → BM β) : ∀ (l₁ l₂ : List α),
    mapB f (l₁ ++ l₂) = mapB f l₁ >>= fun a ↦ mapB f l₂ >>= fun b ↦ pure (a ++ b)
  | [], l₂ => by simp only [List.nil_append, mapB, bm_pure_bind, bm_bind_pure]
  | x :: xs, l₂ => by
    simp only [List.cons_append, mapB, mapB_append f xs l₂, bm_bind_assoc, bm_pure_bind]

/-- **A left-recursive accumulation (`ps ++ [p]`) is `mapB` over the range.** -/
theorem leftAcc_eq {β : Type} {L : ℕ → BM (List β)} {step : ℕ → BM β} (h0 : L 0 = pure [])
    (hs : ∀ n, L (n + 1) = L n >>= fun ps ↦ step n >>= fun p ↦ pure (ps ++ [p])) :
    ∀ n, L n = mapB step (List.range n)
  | 0 => h0
  | n + 1 => by
    rw [hs, leftAcc_eq h0 hs n, List.range_succ, mapB_append]
    simp only [mapB, bm_bind_assoc, bm_pure_bind]

theorem rep_leftAcc {β : Type} {L : ℕ → BM (List β)} {step : ℕ → BM β} {stepF : ℕ → FM β}
    (h0 : L 0 = pure []) (hs : ∀ n, L (n + 1) = L n >>= fun ps ↦ step n >>= fun p ↦ pure (ps ++ [p]))
    (hf : ∀ i, Rep (stepF i) (step i)) (n : ℕ) : Rep (mapBF stepF (List.range n)) (L n) :=
  (rep_mapB hf _).of_eq (leftAcc_eq h0 hs n).symm

/-! ## The program -/

theorem groupAuxN_foldr : ∀ δ : List Seg, Lvm.VF.groupAuxN δ = δ.foldr gStep ([], 0, [])
  | [] => rfl
  | .row r :: δ => by rw [Lvm.VF.groupAuxN, List.foldr_cons, ← groupAuxN_foldr δ]; rfl
  | .blk B :: δ => by rw [Lvm.VF.groupAuxN, List.foldr_cons, ← groupAuxN_foldr δ]; rfl

theorem groupF_foldr (δ : List Seg) : Lvm.VF.groupF δ = close (δ.foldr gStep ([], 0, [])) := by
  unfold Lvm.VF.groupF close
  rw [List.foldr_toArray, ← Lvm.VF.groupAuxN_foldr, groupAuxN_foldr]

theorem gStep_row_tail (r : Row) (g : List Row × Nat × List Block) (X : List Block) :
    gStep (.row r) (g.1, g.2.1, g.2.2 ++ X) =
      ((gStep (.row r) g).1, (gStep (.row r) g).2.1, (gStep (.row r) g).2.2 ++ X) := by
  obtain ⟨a, n, b⟩ := g
  simp only [gStep]
  split_ifs <;> simp

/-- Rows fold into the third component's front only: what lies behind it is carried. -/
theorem rows_foldr_tail (X : List Block) : ∀ rows : List Row,
    (rows.map Seg.row).foldr gStep ([], 0, X) =
      (((rows.map Seg.row).foldr gStep ([], 0, [])).1, ((rows.map Seg.row).foldr gStep ([], 0, [])).2.1,
        ((rows.map Seg.row).foldr gStep ([], 0, [])).2.2 ++ X)
  | [] => rfl
  | r :: rows => by
    simp only [List.map_cons, List.foldr_cons]
    rw [rows_foldr_tail X rows]
    exact gStep_row_tail _ _ _

theorem close_tail (g : List Row × Nat × List Block) (X : List Block) :
    close (g.1, g.2.1, g.2.2 ++ X) = close g ++ X := by
  unfold close
  split_ifs <;> simp

theorem flush_eq (run : List Row) : flush run = Lvm.VF.groupF (run.reverse.map Seg.row) := by
  rw [groupF_foldr, flush, List.foldr_map, List.foldr_reverse]

/-- **A block closes the run**: `groupF (rows ++ B :: δ) = groupF rows ++ B :: groupF δ`. -/
theorem groupF_rows_blk (rows : List Row) (B : Block) (δ : List Seg) :
    Lvm.VF.groupF (rows.map Seg.row ++ .blk B :: δ) =
      Lvm.VF.groupF (rows.map Seg.row) ++ B :: Lvm.VF.groupF δ := by
  rw [groupF_foldr, groupF_foldr, groupF_foldr, List.foldr_append, List.foldr_cons]
  have e : gStep (.blk B) (δ.foldr gStep ([], 0, [])) = ([], 0, B :: close (δ.foldr gStep ([], 0, []))) := rfl
  rw [e, rows_foldr_tail, close_tail]

/-- **Grouping as you push**: the state's blocks after pushing `δ` are its blocks before with the run and
`δ` grouped. -/
theorem out_pushAll : ∀ (δ : List Seg) (s : St),
    (pushAll s δ).out = s.blks.toList ++ Lvm.VF.groupF (s.run.reverse.map Seg.row ++ δ)
  | [], s => by simp [pushAll, St.out, flush_eq]
  | .row r :: δ, s => by
    rw [pushAll, out_pushAll δ]
    simp [St.push, List.reverse_cons, List.map_append, List.append_assoc]
  | .blk B :: δ, s => by
    rw [pushAll, out_pushAll δ, groupF_rows_blk]
    simp [St.push, flush_eq, List.append_assoc]

/-- **`toProgramF` on a fast gadget.** -/
def toProgramB {α : Type} (nInK nInE : Nat) (m : FM α) : Program :=
  let bs := (m ⟨⟨nInK, nInE⟩, #[], []⟩).2.out
  ⟨nInK, nInE, bs, (List.range bs.length).filter fun b => (bs.getD b default).dims.isEmpty⟩

/-- **The bridge**: a fast gadget representing `m` builds `m`'s program. -/
theorem toProgramB_eq {α : Type} {mF : FM α} {m : BM α} (h : Rep mF m) (nInK nInE : Nat) :
    toProgramB nInK nInE mF = Lvm.VF.toProgramF nInK nInE m := by
  unfold toProgramB Lvm.VF.toProgramF
  rw [h, out_pushAll]
  simp

end Lvm6.BF

end ScopeLvm6BuildF
