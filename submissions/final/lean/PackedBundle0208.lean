import PackedBundle0204
import LvmXKeccak
import Lvm6WhirST
import PackedBundle0205
import PackedBundle0172
import Lvm6KMultiShapeB
import PackedBundle0149

section ScopeLvm6XNode
-- lvm6 X5 (BLUEPRINT v3 §2.1, §3 step 3; X2 §4 item 1): the node witness's output program (at `P17`): the tag,
-- `c'` from the header, `L = leafStmt h n` (season 1's `LvmXKeccak`), X3's left child over the `STREAM` lanes,
-- X2's right child. The emitters are season 1's `LvmXTop.emitIR`/`tcpIR` (parked), on registers 232–235.

/-!
# `nodeOutIR`: the node witness at `P17` (PORT17 X1; the names keep `18` until C1's rename)

* **`lensD`**: CD's plan of `P17` without `q₀` (`(planOf P17).drop 1`), the query lengths of trace entries
  `1 … qS − 1` (4,105 entries; `6 + lanesOf lensD = 64,866` stream words, FORMAT6 v2.6 §T). **`leafLsD = [368, 256]`**:
  the leaf lengths (`leafLsD_spec`: every leaf entry of the plan has one, no other entry does).
* The layout (`colB6`, `stride6 = 2^18`): the decoded stack, slot `m`'s word at row `r` at `colB6 + m·2^18 + r`; the
  `STREAM` window is slot 33, so CD's bases are `tB6 = colB6 + 33·2^18`, `sB6 = tB6 + 2^17`, `sLB6 = sB6 + 597`.
* **`nodeOutIR`** (tape words: `n` 7, `h` 8–11, `c'` 12–15, the header's `§2` offsets 16, 24, 56):
  `1`, `c'`, `leafStmt h n`, `leftOutIR leftSegD tB6 sB6`, `rightOutIR 2^17 colB6 2^18 sLB6`.
  **`nodeOutIR_sem`**: it appends `witWords (nodeWit6 lensD leafLsD c' (leafStmt h n) 2^17 cols (rd M) tB6 sB6
  sLB6)` and writes registers only. **`cost_nodeOutIR` = 7,481,987** (exact), `outs_nodeOutIR ≤ 619,166`,
  **`sizeIR_nodeOutIR` = 26,849** (X6a, F-X5 fixed: the left segment `leftSegD` is `rep`s over runs and blocks;
  1,536,419 unrolled per entry).
* `leftOf6_congr`, `sigOf_congr`: the children read only the window's words (shifted congruence).
-/

namespace Lvm6.X

open RecursionFast Lvm Lvm.X

/-- The decoded stack's base `2^26`. -/ def colB6 : ℕ := 67108864
/-- The trace stream's base: `colB6 + 45 * 2^16` (CD `recOff = 45 * 2^16`). -/ def tB6 : ℕ := 70057984
/-! ## Emitters (season 1's `emitIR`, `tcpIR`) -/

/-- The word emitted. -/ def oW6 : ℕ := 232
/-- The tape position. -/ def oP6 : ℕ := 233
/-- The loop count. -/ def oN6 : ℕ := 234
/-- The loop counter. -/ def oC6 : ℕ := 235

/-- Output the constant `w`. -/
def emit6IR (w : Word) : XIR := .seq (.blk [.const oW6 w]) (.out oW6)

theorem wf_emit6IR (w : Word) : WF (emit6IR w) := by
  simp +decide [emit6IR, WF, Prim.dst, oW6]

theorem emit6IR_sem (I : Array Word) (s : St) (hM : Inv s.M) (w : Word) :
    (semXIR I (emit6IR w) s).o.toList = s.o.toList ++ [w] ∧
    (∀ y, y ≠ oW6 → rd (semXIR I (emit6IR w) s).M y = rd s.M y) := by
  have hs := hM.1
  simp only [regs] at hs
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [emit6IR, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push]
    rw [rd_set_self (by simp only [oW6]; (clear * - s hs; omega))]
  · simp only [emit6IR, semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_ne (Ne.symm hy)

/-- One word: `out I[oP6]`, `oP6 += 1`. -/
def tcp6Body : XIR := .seq (.input oW6 oP6) (.seq (.out oW6) (.blk [.op .add oP6 oP6 cOne]))

/-- **Output tape words `a … a + n − 1`.** -/
def tcp6IR (a n : ℕ) : XIR :=
  .seq (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) (.loopK oC6 oN6 (toWord n) tcp6Body)

theorem wf_tcp6IR (a n : ℕ) : WF (tcp6IR a n) := by
  simp +decide [tcp6IR, tcp6Body, WF, Writes, Prim.dst, oW6, oP6, oN6, oC6, cTmp, regs]

theorem tcp6Body_sem (I : Array Word) (s : St) (hM : Inv s.M) {p : ℕ} (hp : rd s.M oP6 = toWord p)
    (hp2 : p < 2 ^ 64) :
    (semXIR I tcp6Body s).o.toList = s.o.toList ++ [I.getD p 0] ∧
    rd (semXIR I tcp6Body s).M oP6 = toWord (p + 1) ∧
    (∀ y, y ≠ oW6 → y ≠ oP6 → rd (semXIR I tcp6Body s).M y = rd s.M y) ∧
    (semXIR I tcp6Body s).M.size = s.M.size := by
  have hs := hM.1
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  simp only [regs] at hs
  simp only [tcp6Body, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push]
  refine ⟨?_, ?_, fun y h1 h2 => ?_, by simp⟩
  · rw [rd_set_self (by simp only [oW6]; (clear * - s p hs; omega)), hp, toNat_toWord hp2]
  · simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [rd_set_self, rd_set_ne]
    rw [hp, h1]
    exact add_one_toWord p
  · rw [rd_set_ne (Ne.symm h2), rd_set_ne (Ne.symm h1)]

/-- **The tape copy**: `n` tape words from `a` are output; only `oW6, oP6, oN6, oC6, cTmp` change. -/
theorem tcp6IR_sem (I : Array Word) (s : St) (hM : Inv s.M) {a n : ℕ} (h : a + n < 2 ^ 64) :
    (semXIR I (tcp6IR a n) s).o.toList = s.o.toList ++ (List.range n).map (fun j => I.getD (a + j) 0) ∧
    (∀ y, y ≠ oW6 → y ≠ oP6 → y ≠ oN6 → y ≠ oC6 → y ≠ cTmp → rd (semXIR I (tcp6IR a n) s).M y = rd s.M y) ∧
    Inv (semXIR I (tcp6IR a n) s).M ∧ (semXIR I (tcp6IR a n) s).M.size = s.M.size := by
  have hs := hM.1
  simp only [regs] at hs
  have hwf := wf_tcp6IR a n
  have hM1 : Inv (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).M := inv_sem I hwf.1 hM
  have p1 : rd (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).M oP6 = toWord a := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [rd_set_self, rd_set_ne]
  have n1 : rd (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).M oN6 = toWord n := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [rd_set_self, rd_set_ne]
  have f1 : ∀ y, y ≠ oP6 → y ≠ oN6 →
      rd (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).M y = rd s.M y :=
    fun y a b => rd_runPrims_of_not_writes (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro q (rfl | rfl)
      · exact Ne.symm a
      · exact Ne.symm b) _
  have z1 := size_sem I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s
  have o1 : (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).o = s.o := rfl
  rw [tcp6IR, semXIR_seq]
  generalize semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s = s1 at hM1 p1 n1 f1 z1 o1
  let Q : ℕ → St → Prop := fun j t => Inv t.M ∧ rd t.M oP6 = toWord (a + j) ∧
    (∀ y, y ≠ oW6 → y ≠ oP6 → y ≠ oN6 → y ≠ oC6 → y ≠ cTmp → rd t.M y = rd s.M y) ∧ t.M.size = s.M.size
  have h0 : Q 0 ⟨entryK oC6 oN6 (toWord n) s1.M, s1.o⟩ := by
    dsimp only [Q]
    refine ⟨inv_of_frame hM1 (size_entryK oC6 oN6 (toWord n) s1.M) fun i hi => entryK_frame _ (by simp only [oC6]; (clear * - i s a n s1 hi; omega))
        (by simp only [cTmp]; (clear * - i s a n s1 hi; omega)), ?_, fun y a b c d e => ?_, by rw [size_entryK, z1]⟩
    · rw [entryK_frame _ (by decide) (by decide), p1, Nat.add_zero]
    · rw [entryK_frame _ (Ne.symm d) (Ne.symm e), f1 y b c]
  have hf : ∀ j t, j < n → Q j t → (semXIR I tcp6Body t).o.toList = t.o.toList ++ [I.getD (a + j) 0] ∧
      Q (j + 1) (decS oC6 (semXIR I tcp6Body t)) := by
    intro j t hj ⟨q1, q2, q3, q4⟩
    obtain ⟨b1, b2, b3, b4⟩ := tcp6Body_sem I t q1 q2 (by (clear * - a j s n h s1 t hj; omega))
    refine ⟨b1, inv_of_frame (inv_sem I hwf.2.2.2.2 q1) (size_decS ..) fun i hi =>
      rd_decS (by simp only [oC6]; (clear * - i I s a n s1 j t hi; omega)) _, by rw [rd_decS (by decide), b2, Nat.add_assoc],
      fun y a b c d e => by rw [rd_decS (Ne.symm d), b3 y a b, q3 y a b c d e], by rw [size_decS, b4, q4]⟩
  obtain ⟨l1, l2⟩ := loopK_emit I (b := tcp6Body) Q (fun j => [I.getD (a + j) 0]) s1 hM1 (by decide)
    (by decide) (by decide) (by (clear * - n s a h s1; omega)) n1 h0 hf
  refine ⟨?_, l2.2.2.1, l2.1, l2.2.2.2⟩
  rw [l1, o1, flatMap_single]

/-! ## The children read only the window -/

/-- **`sigOf` reads 597 words** (shifted congruence). -/
theorem sigOf_congr {W W' : ℕ → Word} {b b' : ℕ} (h : ∀ j < 597, W (b + j) = W' (b' + j)) :
    sigOf W b = sigOf W' b' := by
  have hw : ∀ o, o + 4 ≤ 597 → wsAt W (b + o) 4 = wsAt W' (b' + o) 4 := fun o ho => by
    simp only [wsAt]
    exact List.map_congr_left fun j hj => by
      have := List.mem_range.mp hj
      rw [Nat.add_assoc, Nat.add_assoc, h _ (by omega)]
  have h0 : W b = W' b' := by simpa using h 0 (by norm_num)
  have hl : wotsLen = 133 := rfl
  have hp : sigHeight = 16 := rfl
  have e1 : (List.range wotsLen).map (fun e => digW (wsAt W (b + 1 + 4 * e) 4)) =
      (List.range wotsLen).map (fun e => digW (wsAt W' (b' + 1 + 4 * e) 4)) :=
    List.map_congr_left fun e he => by
      have := List.mem_range.mp he
      rw [show b + 1 + 4 * e = b + (1 + 4 * e) by ring, show b' + 1 + 4 * e = b' + (1 + 4 * e) by ring,
        hw _ (by omega)]
  have e2 : (List.range sigHeight).map (fun e => digW (wsAt W (b + 1 + 4 * wotsLen + 4 * e) 4)) =
      (List.range sigHeight).map (fun e => digW (wsAt W' (b' + 1 + 4 * wotsLen + 4 * e) 4)) :=
    List.map_congr_left fun e he => by
      have := List.mem_range.mp he
      rw [show b + 1 + 4 * wotsLen + 4 * e = b + (1 + 4 * wotsLen + 4 * e) by ring,
        show b' + 1 + 4 * wotsLen + 4 * e = b' + (1 + 4 * wotsLen + 4 * e) by ring, hw _ (by omega)]
  unfold sigOf
  rw [h0, e1, e2]

end Lvm6.X

end ScopeLvm6XNode

section ScopeLvm6WhirSL
-- New for L14 (the slack package on shape B): the WHIR ladder with threshold groups and two OOD points per level
-- transition (`Lvm6WhirLadder`'s `MidLv`/`FinLv`/`Lad`/`MidOK`/`FinOK`/`LadOK`/`ball`, `Lvm6WhirGW`'s
-- `OpenSem`; the final level binds `I.sep` after the final scalars), with thresholds `Tf`, `TO`, `TQ`, `Tq` in place
-- of the grinds, `tailP2`/`TailOut2`/`glued2`/`gluedC2` in place of `tailP`/`TailOut`/`glued`/`gluedC`, and the escapes
-- `eRoundT`, `eOod2T`, `eQry2T`, `eFinT`.

/-!
# The slack ladder (B_FRAC, B_OOD2)

* `finT_escape_le`: the final position group's escape at a threshold is `eFinT` (`card_posBad_le`).
* `MidLvS`, `FinLvS`, **`LadS`**: a level with a next one (thresholds `Tf, TO, TQ`, the glue `wGlue` on `TailOut2`),
  the final level (thresholds `Tf, Tq`), the ladder.
* `MidOKS`, `FinOKS`, `LadOKS`: the hypotheses (`MidOK`, `FinOK`, `LadOK` with `T ≤ 2^64` for `g ≤ gmax`, the
  threshold escapes, and `den_wGlue` meaning `glued2`).
* `ballS`; `OpenSemS` (the opening's facts for the extractor: rounds `GoodRs`, mid `TailFacts2`, final agreement and
  claim).
* `finPS`, **`ladPS`**; **`finSpecS`**, **`ladSpecS`**, **`openSpecLS`** (doom), **`ladSpecUS`** (unconditional:
  `OpenSemS` on acceptance).
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The final position group's escape at threshold `T`** is at most `eFinT` (`card_posBad_le`). -/
theorem finT_escape_le {n : ℕ} (Fv : FinIface F n) (T A : ℕ) (P : Tup F 0) (f : Wd F n 0) :
    grpTE F T Fv.kq (fun u ↦ ¬ PosOK Fv A P f u) ≤ eFinT Fv T A := by
  classical
  rw [grpTE_eq, eFinT]
  refine mul_le_mul' le_rfl ?_
  have hq : (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) ≠ 0 := pow_ne_zero _ (card_pos_ne F)
  have hqt : (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  calc _ ≤ (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ Fv.t /
        (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) := by
        gcongr
        exact card_posBad_le Fv A P f
    _ = _ := by rw [mul_comm]; exact ENNReal.mul_div_cancel_right hq hqt

/-! ## The levels -/

section Lv

variable {WI : WtIface F}

/-- **A level with a next one** (`n` columns, `ℓ` lane variables; the next `n'`, `ℓ'`). -/
structure MidLvS (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F)
    (n ℓ n' ℓ' : ℕ) where
  L : TailIface F n n' (0 + ℓ')
  /-- The thresholds: fold pairs, the next level's pair OOD group, the position group, and post-opening `λ`. -/
  Tf : ℕ
  TO : ℕ
  TQ : ℕ
  TLam : ℕ
  /-- The raw-leaf Fiat-Shamir binding count (`16 * L.t`) and encoder. -/
  nBind : ℕ
  rowBind : List (List K) → List F
  /-- The next commitment's shape, this level's commitment index, the first round's index. -/
  ht : ℕ
  wd : ℕ
  i : ℕ
  t₀ : ℕ
  par : ℕ → RoundPar
  /-- The next level's threshold. -/
  A' : ℕ
  vals : List (Rnd F) → List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F
  /-- The verifier's glued weight. -/
  wGlue : WI.Wt 0 → TailOut2 F L.ko L.t n → WI.Wt (0 + ℓ')
  /-- The level's word, read from the commitments. -/
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  /-- The weights (as the verifier holds them) the level admits. -/
  WOK : WI.Wt (0 + ℓ) → Prop

/-- **The final level** (`n` columns, `ℓ` lane variables). -/
structure FinLvS (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) (n ℓ : ℕ) where
  Fv : FinIface F n
  /-- The thresholds: fold pairs, the position group. -/
  Tf : ℕ
  Tq : ℕ
  i : ℕ
  t₀ : ℕ
  par : ℕ → RoundPar
  fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F
  chk : WI.Wt 0 → F → List F → VerifierProgram Bool
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  WOK : WI.Wt (0 + ℓ) → Prop

/-- **The ladder of levels.** -/
inductive LadS (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) :
    ℕ → ℕ → Type 1 where
  | fin {n ℓ : ℕ} (V : FinLvS F WI n ℓ) : LadS F WI n ℓ
  | mid {n ℓ n' ℓ' : ℕ} (M : MidLvS F WI n ℓ n' ℓ') (rest : LadS F WI n' ℓ') : LadS F WI n ℓ

namespace LadS

variable {n ℓ : ℕ}

/-- The first level's domain. -/
def dom : LadS F WI n ℓ → (Fin n ↪ F)
  | .fin V => V.Fv.dom
  | .mid M _ => M.L.dom

/-- The first level's degree. -/
def d : LadS F WI n ℓ → ℕ
  | .fin V => V.Fv.d
  | .mid M _ => M.L.d

/-- The first level's commitment index. -/
def i : LadS F WI n ℓ → ℕ
  | .fin V => V.i
  | .mid M _ => M.i

/-- The first level's word. -/
def word : LadS F WI n ℓ → List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  | .fin V => V.word
  | .mid M _ => M.word

/-- The weights the first level admits. -/
def WOK : LadS F WI n ℓ → WI.Wt (0 + ℓ) → Prop
  | .fin V => V.WOK
  | .mid M _ => M.WOK

end LadS

end Lv

/-! ## The hypotheses -/

section Hyp

variable {WI : WtIface F} (εmax : ℝ≥0∞)

/-- **A level's hypotheses**, from threshold `a`, the next level's index `i'`, domain `dom'`,
degree `d'`, word `word'` and admitted weights `WOK'`. -/
structure MidOKS {n ℓ n' ℓ' : ℕ} (M : MidLvS F WI n ℓ n' ℓ') (a i' : ℕ) (dom' : Fin n' ↪ F)
    (d' : ℕ) (WOK' : WI.Wt (0 + ℓ') → Prop) : Prop where
  hTf : M.Tf ≤ 2 ^ 64
  hTO : M.TO ≤ 2 ^ 64
  hTQ : M.TQ ≤ 2 ^ 64
  hTLam : M.TLam ≤ 2 ^ 64
  hpar : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → RoundOK (Fintype.card F) n M.L.d (M.par s)
  he : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRoundT F M.Tf (M.par s) < 1
  heT : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRoundT F M.Tf (M.par s) ≤ εmax
  hchain : ∀ s, M.t₀ ≤ s → s + 1 < M.t₀ + ℓ → (M.par s).A ≤ (M.par (s + 1)).A - 1
  ha : 0 < ℓ → a ≤ (M.par M.t₀).A - 1
  /-- The level's word survives the next commitment. -/
  hstab : ∀ cs c, cs.length = M.i + 1 → M.word (cs ++ [c]) = M.word cs
  /-- `vals` reads the folded word minus the high part at the queried columns. -/
  hread : ∀ rs h, (commits h).length = M.i + 2 → ∀ ps rows,
    answer h M.i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
      M.vals rs hi ps rows = fun k ↦ foldsQ M.L.dom ℓ rs (M.word (commits h)) lane0 (ps k) -
        (M.L.hp hi lane0).eval (M.L.dom (ps k))
  hgap : n' * M.L.d' < M.A' * M.A'
  heO : eOod2T M.L M.TO (jl n' M.A' M.L.d') < 1
  heOT : eOod2T M.L M.TO (jl n' M.A' M.L.d') ≤ εmax
  heP : ePosT M.L M.TQ (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) < 1
  hePT : ePosT M.L M.TQ (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) ≤ εmax
  heL : eLamT M.L M.TLam (jl n' M.A' M.L.d') < 1
  heLT : eLamT M.L M.TLam (jl n' M.A' M.L.d') ≤ εmax
  /-- The next level: index, domain, degree, word. -/
  hi' : i' = M.i + 1
  hdom' : dom' = M.L.dom'
  hd' : d' = M.L.d'
  /-- An admitted weight, folded, ignores the high part. -/
  hWH : ∀ w, M.WOK w → ∀ rs hi, WI.den (wFolds WI ℓ rs w) (M.L.hp hi) = 0
  /-- **The cross-level fact**: an admitted weight, folded and glued, is admitted by the next
  level (for the deployed code: it factors through the message, which kills the next high part). -/
  hglue : ∀ w, M.WOK w → ∀ rs (o : TailOut2 F M.L.ko M.L.t n), WOK' (M.wGlue (wFolds WI ℓ rs w) o)
  /-- The verifier's glue means `glued` on admitted weights. -/
  den_wGlue : ∀ w, M.WOK w → ∀ rs (o : TailOut2 F M.L.ko M.L.t n),
    WI.den (M.wGlue (wFolds WI ℓ rs w) o) = glued2 M.L (WI.den (wFolds WI ℓ rs w)) o.z o.z' o.lam o.ps

/-- **The final level's hypotheses**, from threshold `a`. -/
structure FinOKS {n ℓ : ℕ} (V : FinLvS F WI n ℓ) (a : ℕ) : Prop where
  hTf : V.Tf ≤ 2 ^ 64
  hTq : V.Tq ≤ 2 ^ 64
  hpar : ∀ s, V.t₀ ≤ s → s < V.t₀ + ℓ → RoundOK (Fintype.card F) n V.Fv.d (V.par s)
  he : ∀ s, V.t₀ ≤ s → s < V.t₀ + ℓ → eRoundT F V.Tf (V.par s) < 1
  heT : ∀ s, V.t₀ ≤ s → s < V.t₀ + ℓ → eRoundT F V.Tf (V.par s) ≤ εmax
  hchain : ∀ s, V.t₀ ≤ s → s + 1 < V.t₀ + ℓ → (V.par s).A ≤ (V.par (s + 1)).A - 1
  ha : 0 < ℓ → a ≤ (V.par V.t₀).A - 1
  /-- `fv` reads the level's word folded by the rounds. -/
  hread : ∀ h, (commits h).length = V.i + 1 → ∀ rs ps rows,
    answer h V.i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows →
      V.fv rs ps rows = fun k ↦ foldsQ V.Fv.dom ℓ rs (V.word (commits h)) lane0 (ps k)
  /-- The terminal check rejects a final polynomial that violates the folded claim. -/
  hchk : ∀ w σ, V.WOK w → ∀ rs s, Nonempty (Spec (V.chk (wFolds WI ℓ rs w)
    (foldsC ℓ rs σ) s) (fun _ ↦ WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) ≠ foldsC ℓ rs σ)
    (fun b _ ↦ b = false) εmax 0 0)
  heF : eFinT V.Fv V.Tq (aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ) < 1
  heFT : eFinT V.Fv V.Tq (aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ) ≤ εmax

/-- **The ladder's hypotheses** from threshold `a` at its first level. -/
def LadOKS : {n ℓ : ℕ} → LadS F WI n ℓ → ℕ → Prop
  | _, _, .fin V, a => FinOKS εmax V a
  | _, _, .mid M rest, a => MidOKS εmax M a rest.i rest.dom rest.d rest.WOK ∧ LadOKS rest M.A'

end Hyp

/-! ## The programs and their specifications -/

section Sem

variable (WI : WtIface F) (I : ChalIfaceT F)

/-- **The opening's facts for the extractor** on its local events `l`, the final commitments `cs`, from the
first level's weight `w`, claim `σ` and start agreement `a`: per level, `l` splits into the runs of the level's
pieces with their values, and the facts hold on them (rounds `GoodRs`; mid: `TailFacts`; final: the final
polynomial's agreement with the folded word and, for an admitted weight, its claim). -/
def OpenSemS : {n ℓ : ℕ} → LadS F WI n ℓ → WI.Wt (0 + ℓ) → F → ℕ → List (ℕ × ℕ × Word) → List Ev → Prop
  | _, ℓ, .fin V, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsPT I V.Tf ℓ).after l₁ = some (.ret rs) ∧
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (V.word (cs.take (V.i + 1))) (WI.den w) σ ∧
      ∃ s l₃ l₄, l₂ = l₃ ++ l₄ ∧ (readFs I.toChalIface V.Fv.nf).after l₃ = some (.ret s) ∧
        aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ ≤ (agree V.Fv.dom (V.Fv.fpoly s)
          (foldsQ V.Fv.dom ℓ rs (V.word (cs.take (V.i + 1))))).card ∧
        (V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ)
  | _, ℓ, .mid M rest, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsPT I M.Tf ℓ).after l₁ = some (.ret rs) ∧
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ ∧
      ∃ o l₃ l₄, l₂ = l₃ ++ l₄ ∧ (tailP2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)).after l₃ = some (.ret o) ∧
        TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
          (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o ∧
        OpenSemS rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) M.A' cs l₄

/-- Final level program with a Fiat–Shamir bind `I.sep` right after reading the `Fv.nf` final scalars. -/
def finPS {n : ℕ} (Fv : FinIface F n) (Tf Tq i ℓ : ℕ)
    (fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F)
    (chk : WI.Wt 0 → F → List F → VerifierProgram Bool) (w : WI.Wt (0 + ℓ)) (σ : F) :
    VerifierProgram Bool :=
  roundsPT I Tf ℓ >>= fun rs ↦ readFs I.toChalIface Fv.nf >>= fun s ↦ I.sep >>= fun _ ↦ I.grpT Tq Fv.kq >>= fun qv ↦
  queryOpenings i (List.ofFn fun k ↦ (fPos Fv qv k : ℕ)) >>= fun rows ↦
  if ∀ k, fv rs (fPos Fv qv) rows k = (Fv.fpoly s lane0).eval (Fv.dom (fPos Fv qv k)) then
    chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
  else VerifierProgram.fail

/-- Ladder program using `finPS` at the final level. -/
def ladPS : {n ℓ : ℕ} → LadS F WI n ℓ → WI.Wt (0 + ℓ) → F → VerifierProgram Bool
  | _, _, .fin V, w, σ => finPS WI I V.Fv V.Tf V.Tq V.i _ V.fv V.chk w σ
  | _, ℓ, .mid M rest, w, σ =>
    roundsPT I M.Tf ℓ >>= fun rs ↦ tailP2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs) >>= fun o ↦
      ladPS rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)

variable {WI I} {εmax : ℝ≥0∞}

/-- `finSpec` with `I.sep` after `readFs`. -/
noncomputable def finSpecS {n : ℕ} (Fv : FinIface F n) (Tf Tq i ℓ t₀ : ℕ) (hTf : Tf ≤ 2 ^ 64) (hTq : Tq ≤ 2 ^ 64)
    (par : ℕ → RoundPar)
    (hpar : ∀ s, t₀ ≤ s → s < t₀ + ℓ → RoundOK (Fintype.card F) n Fv.d (par s))
    (he : ∀ s, t₀ ≤ s → s < t₀ + ℓ → eRoundT F Tf (par s) < 1)
    (heT : ∀ s, t₀ ≤ s → s < t₀ + ℓ → eRoundT F Tf (par s) ≤ εmax)
    (hchain : ∀ s, t₀ ≤ s → s + 1 < t₀ + ℓ → (par s).A ≤ (par (s + 1)).A - 1)
    (fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F)
    (chk : WI.Wt 0 → F → List F → VerifierProgram Bool)
    (word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ))
    (hread : ∀ h, (commits h).length = i + 1 → ∀ rs ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows →
        fv rs ps rows = fun k ↦ foldsQ Fv.dom ℓ rs (word (commits h)) lane0 (ps k))
    (w : WI.Wt (0 + ℓ)) (σ : F) (a : ℕ) (ha : 0 < ℓ → a ≤ (par t₀).A - 1)
    (hchk : ∀ rs s, Nonempty (Spec (chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s)
      (fun _ ↦ WI.den (wFolds WI ℓ rs w) (Fv.fpoly s) ≠ foldsC ℓ rs σ) (fun b _ ↦ b = false)
      εmax 0 0))
    (heF : eFinT Fv Tq (aOut (fun s ↦ (par s).A) a t₀ ℓ) < 1)
    (heFT : eFinT Fv Tq (aOut (fun s ↦ (par s).A) a t₀ ℓ) ≤ εmax) :
    Spec (finPS WI I Fv Tf Tq i ℓ fv chk w σ)
      (fun h ↦ (commits h).length = i + 1 ∧
        TViol Fv.dom (word (commits h)) (WI.den w) σ a Fv.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
  set A := aOut (fun s ↦ (par s).A) a t₀ ℓ
  let Inv : List (Rnd F) → List (ℕ × ℕ × Word) → Prop := fun rs cs ↦
    cs.length = i + 1 ∧ TViol Fv.dom (foldsQ Fv.dom ℓ rs (word cs)) (WI.den (wFolds WI ℓ rs w))
      (foldsC ℓ rs σ) A Fv.d (fun _ ↦ True)
  unfold finPS
  refine ((roundsSpecJT I Fv.dom (fun cs ↦ cs.length = i + 1) Tf hTf par ℓ t₀ hpar he heT hchain word
    (WI.den w) σ a ha (fun _ _ ↦ True)).mono (fun _ h ↦ h) (fun rs h hp ↦ (⟨hp.1, by
      rw [den_wFolds]
      exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true Fv.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩ :
        Inv rs (commits h))) le_rfl le_rfl le_rfl).bind' fun rs ↦ ?_
  refine ((readFsSpec I.toChalIface (Inv := Inv rs) (T := 0) h0 h0 Fv.nf).mono (fun _ h ↦ h) (fun _ _ h ↦ h)
    le_rfl (by split_ifs <;> simp) le_rfl).bind' fun s ↦ ?_
  refine (I.sepSpec (Inv rs) εmax 0).bind' fun _ ↦ ?_
  let Qf : List (ℕ × ℕ × Word) → Wd F n 0 := fun cs ↦ foldsQ Fv.dom ℓ rs (word cs)
  refine ((I.grpSpecT Tq Fv.kq hTq (Inv rs) (fun u cs ↦ Inv rs cs ∧ PosOK Fv A (Fv.fpoly s) (Qf cs) u)
    (eFinT Fv Tq A) heF fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) heFT le_rfl
    le_rfl).bind' fun qv ↦ ?_
  · exact (grpTE_mono F fun u hu h ↦ hu ⟨hI, h⟩).trans (finT_escape_le Fv Tq A _ _)
  set ps := fPos Fv qv
  let Post : List (List K) → List Ev → Prop := fun rows h ↦
    (Inv rs (commits h) ∧ PosOK Fv A (Fv.fpoly s) (Qf (commits h)) (gv qv)) ∧
      fv rs ps rows = fun k ↦ Qf (commits h) lane0 (ps k)
  refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (ps k : ℕ)))
    (Pre := fun h ↦ Inv rs (commits h) ∧ PosOK Fv A (Fv.fpoly s) (Qf (commits h)) (gv qv))
    (Post := Post) (T := 0) (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hread h₀ hP.1.1 rs ps rows hans
      have hpost : Post rows (h₀ ++ [] ++ [Ev.query rows]) := by
        simp only [Post, List.append_nil, commits_append_query]
        exact ⟨hP, hv⟩
      rw [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  refine Spec.ite (fun hc ↦ (Classical.choice (hchk rs s)).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl) (fun _ ↦ Spec.fail)
  obtain ⟨⟨⟨-, hT⟩, hpos⟩, hv⟩ := hp
  have hall : ∀ k, ps k ∈ agree Fv.dom (Fv.fpoly s) (Qf (commits h)) := fun k ↦ by
    rw [mem_agree0, ← hc k, hv]
  have hA : A ≤ (agree Fv.dom (Fv.fpoly s) (Qf (commits h))).card := by
    by_contra hlt
    obtain ⟨k, hk⟩ := hpos (by omega)
    exact hk (hall k)
  exact hT (Fv.fpoly s) (Fv.fdeg s) hA trivial

/-- `ladSpecU` for `ladPS`: proves the exact same `OpenSem` because `I.sep` sits inside the opaque suffix `l₄`. -/
noncomputable def ladSpecUS : {n ℓ : ℕ} → (lad : LadS F WI n ℓ) → (a : ℕ) → LadOKS εmax lad a →
    (w : WI.Wt (0 + ℓ)) → (σ : F) → (N : ℕ) →
    Spec (ladPS WI I lad w σ) (fun h ↦ (commits h).length = lad.i + 1 ∧ h.length = N)
      (fun b h ↦ b = true → OpenSemS WI I lad w σ a (commits h) (h.drop N)) εmax 0 0
  | _, ℓ, .fin V, a, hok, w, σ, N => by
    have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
    have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
    let A := aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ V.word (cs.take (V.i + 1))
    let Gd := fun (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (Qf cs) (WI.den w) σ
    refine (((roundsSpecUT I V.Fv.dom (fun cs ↦ cs.length = V.i + 1) false V.Tf hok.hTf V.par ℓ V.t₀ hok.hpar
      hok.he hok.heT hok.hchain Qf (WI.den w) σ a hok.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ V.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsPT I V.Tf ℓ) N N₁ rs h
    have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    refine (((((readFsSpec I.toChalIface (Inv := fun cs ↦ cs.length = V.i + 1) (T := 0) h0 h0 V.Fv.nf).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).runRec N₁).frameAll J1
      hJ1).mono (fun h hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun s ↦
      Spec.atLen fun N₂ ↦ ?_
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ V.Fv.dom ℓ rs (Qf cs)
    let J2 : List Ev → Prop := fun h ↦ J1 h ∧ RunAt (readFs I.toChalIface V.Fv.nf) N₁ N₂ s h
    have hJ2 : ∀ h l, J2 h → J2 (h ++ l) := fun h l hj ↦ ⟨hJ1 h l hj.1, hj.2.append l⟩
    let Ag : List Ev → Prop := fun h ↦ V.i + 1 ≤ (commits h).length ∧
      A ≤ (agree V.Fv.dom (V.Fv.fpoly s) (cur (commits h))).card
    have hAg : ∀ h l, Ag h → Ag (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [cur, Qf, take_commits_append hj.1 l]; exact hj.2⟩
    have hQ : ∀ cs : List (ℕ × ℕ × Word), cs.length = V.i + 1 → Qf cs = V.word cs := fun cs hl ↦ by
      simp only [Qf, List.take_of_length_le (le_of_eq hl)]
    have Rem : Spec (I.sep >>= fun _ ↦ I.grpT V.Tq V.Fv.kq >>= fun qv ↦
        queryOpenings V.i (List.ofFn fun k ↦ (fPos V.Fv qv k : ℕ)) >>= fun rows ↦
        if ∀ k, V.fv rs (fPos V.Fv qv) rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (fPos V.Fv qv k)) then
          V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
        else VerifierProgram.fail) (fun h ↦ (commits h).length = V.i + 1)
        (fun b h ↦ (b = true → V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ) ∧ Ag h)
        εmax 0 0 := by
      classical
      refine (I.sepSpec (fun cs ↦ cs.length = V.i + 1) εmax 0).bind' fun _ ↦ ?_
      refine ((I.grpSpecT V.Tq V.Fv.kq hok.hTq (fun cs ↦ cs.length = V.i + 1)
        (fun u cs ↦ cs.length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur cs) u)
        (eFinT V.Fv V.Tq A) hok.heF fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heFT le_rfl
        le_rfl).bind' fun qv ↦ ?_
      · exact (grpTE_mono F fun u hu h ↦ hu ⟨hI, h⟩).trans (finT_escape_le V.Fv V.Tq A _ _)
      let ps := fPos V.Fv qv
      let Post : List (List K) → List Ev → Prop := fun rows h ↦
        ((commits h).length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur (commits h)) (gv qv)) ∧
          V.fv rs ps rows = fun k ↦ cur (commits h) lane0 (ps k)
      refine ((Spec.ofNoMove (p := queryOpenings V.i (List.ofFn fun k ↦ (ps k : ℕ)))
        (Pre := fun h ↦ (commits h).length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur (commits h)) (gv qv))
        (Post := Post) (T := 0) (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
      · unfold escRet
        rw [retExp_queryP]
        split
        · rename_i rows hans
          rw [List.append_nil] at hans
          have hv := hok.hread h₀ hP.1 rs ps rows hans
          have hpost : Post rows (h₀ ++ [] ++ [Ev.query rows]) := by
            simp only [Post, List.append_nil, commits_append_query]
            refine ⟨hP, ?_⟩
            rw [hv]
            simp only [cur, hQ _ hP.1]
          rw [List.append_nil] at hpost
          simp [hpost]
        · exact le_rfl
      · refine Spec.ite (c := ∀ k, V.fv rs ps rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (ps k)))
          (fun hc ↦ ((chkU (V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s) (V.WOK w)
            (WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ)
            (fun hw ↦ ⟨(Classical.choice (hok.hchk w σ hw rs s)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
              le_rfl le_rfl⟩)).frameAll Ag hAg).mono (fun h hp ↦ ⟨trivial, ?_⟩) (fun _ _ h ↦ h) le_rfl
              le_rfl le_rfl) (fun _ ↦ Spec.fail)
        obtain ⟨⟨hl, hpos⟩, hv⟩ := hp
        refine ⟨le_of_eq hl.symm, ?_⟩
        exact agree_of_posOK hpos fun k ↦ by rw [mem_agree0]; exact (hc k).symm.trans (congrFun hv k)
    refine (Rem.frameAll J2 hJ2).mono (fun h hp ↦ ⟨hp.1.1.1, hp.1.2, by rw [← hp.2]; exact hp.1.1.2⟩)
      (fun b h hp hb ↦ ?_) le_rfl le_rfl le_rfl
    obtain ⟨⟨hcl, -, hag⟩, ⟨-, hg1, hr1⟩, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, s, _, _, e2, a2, hag, hcl hb⟩
  | _, ℓ, .mid M rest, a, hok, w, σ, N => by
    obtain ⟨h, hrest⟩ := hok
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
    let Gd := fun (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI.den w) σ
    refine (((roundsSpecUT I M.L.dom (fun cs ↦ cs.length = M.i + 1) false M.Tf h.hTf M.par ℓ M.t₀ h.hpar
      h.he h.heT h.hchain Qf (WI.den w) σ a h.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ M.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsPT I M.Tf ℓ) N N₁ rs h
    have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ M.L.dom ℓ rs (Qf cs)
    let nxt := fun cs : List (ℕ × ℕ × Word) ↦ rest.word (cs.take (M.i + 2))
    let A := aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ
    have hword : ∀ cs : List (ℕ × ℕ × Word), cs.length = M.i + 2 → M.word cs = Qf cs := fun cs hl ↦ by
      have hd : (cs.drop (M.i + 1)).length = 1 := by simp [hl]
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hd
      have e : cs = cs.take (M.i + 1) ++ [x] := by rw [← hx, List.take_append_drop]
      have hl1 : (cs.take (M.i + 1)).length = M.i + 1 := by rw [List.length_take, hl]; omega
      rw [e, h.hstab _ x hl1]
      simp only [Qf, List.take_append_of_le_length (le_of_eq hl1.symm), List.take_take, min_self]
    refine ((((tailSpecU2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind h.hTO h.hTQ h.hTLam M.rowBind (M.vals rs) cur nxt
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A'
      (fun h' hl ps rows hans hi ↦ by
        rw [h.hread rs h' hl ps rows hans hi, hword _ hl]) h.hgap h.heO h.heOT h.heP h.hePT h.heL h.heLT).runRec N₁).frameAll
      J1 hJ1).mono (fun hh hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦
      Spec.atLen fun N₂ ↦ ?_
    let J2 : List Ev → Prop := fun hh ↦ J1 hh ∧ M.i + 2 ≤ (commits hh).length ∧
      TailFacts2 M.L (cur (commits hh)) (nxt (commits hh)) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' o ∧
      RunAt (tailP2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)) N₁ N₂ o hh
    have hJ2 : ∀ hh l, J2 hh → J2 (hh ++ l) := fun hh l hj ↦ ⟨hJ1 hh l hj.1, le_commits_append hj.2.1 l, by
      simp only [cur, nxt, Qf, take_commits_append hj.2.1 l,
        take_commits_append (le_trans (Nat.le_succ _) hj.2.1) l]; exact hj.2.2.1, hj.2.2.2.append l⟩
    refine ((ladSpecUS rest M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) N₂).frameAll J2 hJ2).mono
      (fun hh hp ↦ ⟨⟨by rw [hp.1.1.1.1, h.hi'], hp.2⟩, hp.1.2, le_of_eq hp.1.1.1.1.symm, hp.1.1.1.2, by
        rw [← hp.2]; exact hp.1.1.2⟩) (fun b hh hp hb ↦ ?_) le_rfl le_rfl le_rfl
    obtain ⟨hq, ⟨hl1, hg1, hr1⟩, -, htf, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, o, _, _, e2, a2, htf, hq hb⟩

end Sem

section MchgAdaptive

open Lvm.E2V Lvm6.Params17BS

end MchgAdaptive

end Lvm6.Whir

end ScopeLvm6WhirSL

section ScopeLvm6WhirBack
-- lvm6 X8b (W1 F-W2-4 (b), RG's "open for X"): the opening's facts read backwards. From `OpenSem` (the facts an
-- accepting opening leaves, `Lvm6WhirGW`) a level-0 tuple of the ball satisfies the opening's claim: the final
-- polynomial's claim is taken back through every round (`ClaimBack`) and every transition (`TailBackP`). New.

/-!
# The opening, backwards

* `card_le_agree_of_nearT`: a near tuple loses at most one column of the agreement set.
* **`roundsBack`**: `GoodRs` over `j` rounds takes a tuple `P` of degree `≤ d` agreeing with the folded word on
  `aOut` columns and satisfying the folded claim back to a tuple `T` of degree `≤ d` agreeing with the level's
  word on `a` columns with `W T = σ` (one `ClaimBack` per round, one column lost per round, W1's threshold chain).
* **`openBack`**: on a ladder with `LadOK` and an admitted first weight, `OpenSem … w σ a cs l` gives a first-level
  tuple of degree `≤ lad.d`, agreeing with the first level's word on `a` columns, with `den w U = σ` (final level:
  the final polynomial; mid level: `TailBackP` at the next level's tuple, `hWH` drops the high part).
* **`openBackD`**: at `P17` (`ladD`, `w₀ cl`, a multiaffine claim): a level-0 tuple `U` in the list of commitment
  0's word with `den (w₀ cl) U = cl.2`; **`back_holds`**: then `decD U ∈ ballD h` and `cl.Holds 24 (decD U)`.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal

section Rounds

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ} (dom : Fin n ↪ F)

omit [Fintype F] [DecidableEq F] in
open Classical in
/-- A near tuple loses at most one column of the agreement set. -/
theorem card_le_agree_of_nearT {Q : Wd F n (m + 1)} {d : ℕ} {S : Finset (Fin n)} {T : Tup F (m + 1)}
    (h : NearT dom Q d S T) : S.card ≤ (agree dom T Q).card + 1 := by
  obtain ⟨-, hb⟩ := h
  refine le_trans ?_ (Nat.add_le_add_left hb _)
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x hx
  by_cases hx' : ∃ v, (T v).eval (dom x) ≠ Q v x
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hx'⟩)
  · exact Finset.mem_union_left _ ((mem_agree _ _ _ _).mpr fun v ↦ by
      by_contra hne
      exact hx' ⟨v, hne⟩)

end Rounds

section Ladder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {WI : WtIface F} {I : ChalIface F} {εmax : ℝ≥0∞}

end Ladder

end Lvm6.Whir

end ScopeLvm6WhirBack

section ScopeLvm6QDWire
-- New for lvm6 (WP CD). The child's wiring sumcheck in the node circuit (`wire6`, CD-2): `γ`, the
-- 21 plain rounds (CB's `sc2`), the matrix and region values, and `virt(r_y)` from the child's
-- `PUB` cells (one region of `2^10` words, an `eq` table over 10 coordinates) and the `1` words.

/-!
# The wiring (generator and HAR)

* **`virt_eq`**: under `Ti.Ok` and `TyLayOk Ti`, `virtE Ti pw r_y = eq(r_y^{≥10}, pb / 2^10)·
  Σ_{j<2^10} eq(r_y^{<10}, j)·pw(pb + j) + Σ_{one regions R} eq(r_y^{≥log R}, base R / 2^{log R})`
  (no `QLT` region; a `1` region's inner sum is `1`).
* **`wire6 Ti pubC v a gate`**: `γ` at `a + 1`; the start `A + γB + γ²C`; `sc2` from `a + 10`;
  matrix values at `a + 304`, region values at `a + 312`; `virt` (`pubDot6`, `onesSum6`); the gated
  check `final = (v_A + γv_B + γ²(v_D + v_W))·(Σ rv + virt)`. **`wire6_har : WireHarStmt wire6`**.
-/

set_option autoImplicit false

namespace Lvm6.QD

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Finset
open Lvm6 (Item rep rnd)
open Lvm6.QK
open Lvm6.Ty (TInst6 wireProgE virtE wBatchE wGE regSumW regSumT gGamma gWire)
open Lvm6.Mb (kG)

/-! ## Region helpers and selector gadget -/

theorem regSumW_filter {α : Type} [AddCommMonoid α] (Ti : TInst6) (S : YSrc → Bool) (f : ℕ → α) :
    regSumW Ti S f = ((Ti.lay.yregs.filter fun r ↦ S r.src).map fun reg ↦
      ((List.range (2 ^ reg.log)).map fun i ↦ f (reg.base + i)).sum).sum := by
  unfold regSumW
  induction Ti.lay.yregs with
  | nil => rfl
  | cons r l ih =>
    by_cases h : S r.src = true
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

theorem yregsSorted_aligned : ∀ (l : List YReg), yregsSorted l = true → ∀ r ∈ l, r.base % 2 ^ r.log = 0
  | [], _, r, hr => by simp at hr
  | [x], h, r, hr => by
    simp only [yregsSorted, decide_eq_true_eq] at h
    simp only [List.mem_singleton] at hr
    exact hr ▸ h.1
  | x :: y :: l, h, r, hr => by
    simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1.1
    · exact yregsSorted_aligned (y :: l) h.2 r hr

theorem ok_aligned {Ti : TInst6} (hok : Ti.Ok) : ∀ r ∈ Ti.lay.yregs, r.base % 2 ^ r.log = 0 := by
  have h := hok.1
  simp only [Lay.Ok, Lay.okB, Bool.and_eq_true] at h
  exact yregsSorted_aligned _ (by tauto)

theorem find?_of_filter {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α) (t : List α),
    l.filter p = x :: t → l.find? p = some x
  | [], _, _, h => by simp at h
  | y :: l, x, t, h => by
    by_cases hy : p y = true
    · simp only [List.filter_cons, hy, if_true, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [List.find?_cons, hy]
    · simp only [List.filter_cons, hy] at h
      simp only [List.find?_cons, hy]
      exact find?_of_filter p l x t (by simpa using h)

/-- `eq(pt, w)` for a constant `w`: per coordinate `r` or `1 + r`. -/
def g2Sel (z o : C2) : List C2 → ℕ → BM C2
  | [], _ => pure o
  | r :: rs, w => g2Sel z o rs (w / 2) >>= fun acc ↦
      if w % 2 = 1 then g2Mul acc r z else g2One r >>= fun r1 ↦ g2Mul acc r1 z

theorem hs_g2Sel {c : Ctx} {M : Mem} {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) :
    ∀ (rs : List C2) (w : ℕ), Hs c M (g2Sel z o rs w) (fun s ↦ ev2 M s = E2V.eqAtF (rs.map (ev2 M)) w)
  | [], w => hs_pure (by simp [ev2, ho])
  | r :: rs, w => by
    refine hs_bind (hs_g2Sel hz ho rs (w / 2)) fun acc hacc ↦ ?_
    by_cases hw : w % 2 = 1
    · simp only [hw, if_true]
      exact hs_mono (hs_g2Mul _ _ _) fun s hs ↦ by
        rw [ev2_mul hs, hacc, ev2_of_zero hz, List.map_cons, E2V.eqAtF]; simp [hw, mul_comm]
    · simp only [hw, if_false]
      exact hs_bind (hs_g2One r) fun r1 hr1 ↦ hs_mono (hs_g2Mul _ _ _) fun s hs ↦ by
        rw [ev2_mul hs, hacc, ev2_of_zero hz, List.map_cons, E2V.eqAtF]
        simp only [hw, if_false, add_zero]
        rw [mul_comm]; congr 1; simp [ev2, hr1]

theorem hs_and {c : Ctx} {M : Mem} {α : Type} {m : BM α} {P Q : α → Prop} (h1 : Hs c M m P)
    (h2 : Hs c M m Q) : Hs c M m fun o ↦ P o ∧ Q o := fun p hp ↦ ⟨h1 p hp, h2 p hp⟩

/-! ## `toE2` as a ring map -/

/-- `toE2` as a ring homomorphism. -/
def toE2Hom : FE2 →+* E2 where
  toFun := FE2.toE2
  map_one' := FE2.toE2_one
  map_mul' := FE2.fe2_mul_eq
  map_zero' := FE2.toE2_zero
  map_add' := FE2.toE2_add

/-! ## Blocks of an aligned region -/

theorem eqAtF_block (ry : List E2) {b log i : ℕ} (hal : b % 2 ^ log = 0) (hi : i < 2 ^ log)
    (hlog : log ≤ ry.length) :
    E2V.eqAtF ry (b + i) = E2V.eqAtF (ry.take log) i * E2V.eqAtF (ry.drop log) (b / 2 ^ log) := by
  have htl : (ry.take log).length = log := by simp [hlog]
  conv_lhs => rw [← List.take_append_drop log ry]
  rw [eqAtF_append, htl, eqAtF_mod (ry.take log), htl]
  have h1 : (b + i) % 2 ^ log = i := by rw [Nat.add_mod, hal, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  have h2 : (b + i) / 2 ^ log = b / 2 ^ log := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hal
    rw [hk, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hi, add_zero,
      Nat.mul_div_cancel_left _ (by positivity)]
  rw [h1, h2]

theorem yregsSorted_fits : ∀ (l : List YReg), yregsSorted l = true → ∀ r ∈ l, r.base + 2 ^ r.log ≤ 2 ^ yVars
  | [], _, r, hr => by simp at hr
  | [x], h, r, hr => by
    simp only [yregsSorted, decide_eq_true_eq] at h
    simp only [List.mem_singleton] at hr
    exact hr ▸ h.2
  | x :: y :: l, h, r, hr => by
    simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, h1⟩, h2⟩ := h
    have hy := yregsSorted_fits (y :: l) h2 y (List.mem_cons_self ..)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_trans h1 (le_trans (Nat.le_add_right _ _) hy)
    · exact yregsSorted_fits (y :: l) h2 r hr

theorem ok_log {Ti : TInst6} (hok : Ti.Ok) : ∀ r ∈ Ti.lay.yregs, r.log ≤ yVars := by
  intro r hr
  have h := hok.1
  simp only [Lay.Ok, Lay.okB, Bool.and_eq_true] at h
  have := yregsSorted_fits _ (by tauto) r hr
  have h2 : 2 ^ r.log ≤ 2 ^ yVars := by omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

/-- A region's `eq` sum against `f`, split at the region's alignment. -/
theorem region_sum (ry : List E2) (hry : ry.length = yVars) (b log : ℕ) (hal : b % 2 ^ log = 0)
    (hlog : log ≤ yVars) (f : ℕ → E2) :
    ((List.range (2 ^ log)).map fun i ↦ E2V.eqAtF ry (b + i) * f (b + i)).sum =
      E2V.eqAtF (ry.drop log) (b / 2 ^ log) *
        ∑ j ∈ range (2 ^ log), E2V.eqAtF (ry.take log) j * f (b + j) := by
  rw [lsum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [eqAtF_block ry hal (Finset.mem_range.mp hj) (by omega)]; ring

/-- The `1` regions. -/
def onesOf (Ti : TInst6) : List YReg := Ti.lay.yregs.filter fun r ↦ r.src == .one

/-- **`virt` under CD's layout.** -/
theorem virt_eq {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (pw : ℕ → FK) (ry : List E2)
    (hry : ry.length = yVars) :
    virtE Ti pw ry = E2V.eqAtF (ry.drop 10) (pubBase Ti / 2 ^ 10) *
        ∑ j ∈ range (2 ^ 10), E2V.eqAtF (ry.take 10) j * kG (pw (pubBase Ti + j)) +
      ((onesOf Ti).map fun R ↦ E2V.eqAtF (ry.drop R.log) (R.base / 2 ^ R.log)).sum := by
  obtain ⟨-, hpub, hnq⟩ := hlay
  have hqlt : Ti.lay.yregs.filter (fun r ↦ r.src == .qlt) = [] := by
    rw [List.filter_eq_nil_iff]; intro r hr; simpa using hnq r hr
  have hmem : (⟨pubBase Ti, 10, .pub⟩ : YReg) ∈ Ti.lay.yregs := by
    have : (⟨pubBase Ti, 10, .pub⟩ : YReg) ∈ Ti.lay.yregs.filter (fun r ↦ r.src == .pub) := by
      rw [hpub]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp this).1
  unfold virtE regSumT
  rw [regSumW_filter, regSumW_filter, regSumW_filter, hpub, hqlt]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hp := region_sum ry hry (pubBase Ti) 10 (ok_aligned hok _ hmem) (ok_log hok _ hmem)
    (fun y ↦ kG (pw y))
  refine congrArg₂ (· + ·) hp ?_
  rw [onesOf]
  refine congrArg List.sum (List.map_congr_left fun R hR ↦ ?_)
  have hR' := (List.mem_filter.mp hR).1
  have hs := region_sum ry hry R.base R.log (ok_aligned hok _ hR') (ok_log hok _ hR') (fun _ ↦ 1)
  simp only [mul_one] at hs ⊢
  have hl : (ry.take R.log).length = R.log := by simp [hry, ok_log hok _ hR']
  have h1 : ∑ j ∈ range (2 ^ R.log), E2V.eqAtF (ry.take R.log) j = 1 := by
    have := sum_eqAtF (ry.take R.log); rwa [hl] at this
  rw [hs, h1, mul_one]

/-! ## Gadgets -/

/-- `Σ_{j<2^10} eq(lo, j)·pub_j` (the `eq` table, then the dot with the `PUB` cells as `K` values). -/
def pubDot6 (z o : C2) (lo : List C2) (pc : ℕ → Cell) : BM C2 :=
  g2EqTab z [o] lo >>= fun tab ↦
    g2Dot z ((List.range (2 ^ 10)).map fun j ↦ (tab.getD j z, kC2 (pc j) z.re))

/-- `Σ_R eq(r_y^{≥log R}, base R / 2^{log R})` over the `1` regions. -/
def onesSum6 (z o : C2) (ry : List C2) : List YReg → BM C2
  | [] => pure z
  | R :: Rs => g2Sel z o (ry.drop R.log) (R.base / 2 ^ R.log) >>= fun s ↦
      onesSum6 z o ry Rs >>= fun t ↦ g2Add s t

theorem hs_onesSum6 {c : Ctx} {M : Mem} {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) (ry : List C2) :
    ∀ Rs : List YReg, Hs c M (onesSum6 z o ry Rs) (fun s ↦ ev2 M s =
      (Rs.map fun R ↦ E2V.eqAtF ((ry.map (ev2 M)).drop R.log) (R.base / 2 ^ R.log)).sum)
  | [] => hs_pure (by simp [ev2_of_zero hz])
  | R :: Rs => hs_bind (hs_g2Sel hz ho _ _) fun s hs ↦ hs_bind (hs_onesSum6 hz ho ry Rs) fun t ht ↦
      hs_mono (hs_g2Add _ _) fun r hr ↦ by
        rw [ev2_add hr, hs, ht, List.map_cons, List.sum_cons, List.map_drop]

/-- **The wiring gadget.** -/
def wire6 (Ti : TInst6) (pubC : ℕ → Cell) (v : List C2) (a : ℕ) (gate : Cell) : BM WireOutC :=
  g2Zero (ld2 a) >>= fun z ↦ g2Const 1 (ld2 a) >>= fun o ↦
  g2Mul (ld2 (a + 1)) (ld2 (a + 1)) z >>= fun γ2 ↦
  g2Mul (ld2 (a + 1)) (v.getD 1 z) (v.getD 0 z) >>= fun t1 ↦ g2Mul γ2 (v.getD 2 z) t1 >>= fun st ↦
  sc2 yVars (a + 10) st >>= fun rf ↦
  let vs := (List.range 4).map fun i ↦ ld2 (a + 304 + 2 * i)
  let rv := (List.range 4).map fun i ↦ ld2 (a + 312 + 2 * i)
  g2Add (vs.getD 2 z) (vs.getD 3 z) >>= fun sDW ↦ g2Mul (ld2 (a + 1)) (vs.getD 1 z) (vs.getD 0 z) >>= fun t2 ↦
  g2Mul γ2 sDW t2 >>= fun wg ↦ g2Sum z rv >>= fun srv ↦
  g2Sel z o (rf.1.drop 10) (pubBase Ti / 2 ^ 10) >>= fun sel ↦
  pubDot6 z o (rf.1.take 10) (fun j ↦ pubC (pubBase Ti + j)) >>= fun pd ↦ g2Mul sel pd z >>= fun pv ↦
  onesSum6 z o rf.1 (onesOf Ti) >>= fun ones ↦ g2Add pv ones >>= fun virt ↦ g2Add srv virt >>= fun zt ↦
  g2Mul wg zt z >>= fun m ↦ g2Add rf.2 m >>= fun d ↦ g2Assert d gate >>= fun _ ↦ pure ⟨rf.1, vs, rv⟩

end Lvm6.QD

end ScopeLvm6QDWire

section ScopeLvm6QKLink
-- New for lvm6 (WP CB). CB-3: the node circuit re-executes the child's sponge link (season 1's
-- `ksLinkProgE2`) on the v6 stream. Season 1's gadget `ksLinkG2` with a third continuation interval
-- (the second WOTS key leaf, `σ_leaf`'s walk): versioned statement `LinkHarStmt2` over `rowsBK2`.

/-!
# The sponge link (CB-3, generator and HAR)

* **`rowsBK2 B K₁ K₂`**: the continuation rows `[1, B) ∪ [K₁+1, K₁+32) ∪ [K₂+1, K₂+32)` (the trace
  blocks, `σ′`'s key leaf, `σ_leaf`'s key leaf; CB's row map: `K₁ = split + 399`, `K₂ = split + 864`).
  **`LinkHarStmt2`** is `LinkHarStmt` over these rows (versioned: season 1's `rowsBK` has two intervals).
* **`ksLinkG6`**: `ksLinkG2` from the lanes of `layItems (linkItems hk) a` (first answer `a + 1`; season 1's
  spacing is FORMAT6's) with `Sc = pre(B−1) + pre(K₁+31) + pre(K₁) + pre(K₂+31) + pre(K₂)`.
* **`linkHar`**: `LinkHarStmt2 ksLinkG6`.
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)
open Finset

section Gen

variable {F : Type} [Field F] [CharP F 2]

end Gen

/-! ## `toE2` through the verifier's forms -/

theorem toE2_foldl_mul : ∀ (l : List FE2) (s : FE2),
    FE2.toE2 (l.foldl (· * ·) s) = (l.map FE2.toE2).foldl (· * ·) (FE2.toE2 s)
  | [], _ => rfl
  | x :: l, s => by simp only [List.foldl_cons, List.map_cons, toE2_foldl_mul l, FE2.fe2_mul_eq]

theorem toE2_eqAtF : ∀ (l : List FE2) (w : ℕ), FE2.toE2 (eqAtF l w) = eqAtF (l.map FE2.toE2) w
  | [], _ => FE2.toE2_one
  | r :: rs, w => by
    simp only [E2V.eqAtF, List.map_cons, FE2.fe2_mul_eq, toE2_eqAtF rs]
    by_cases h : w % 2 = 1 <;> simp [h, FE2.toE2_add, FE2.toE2_one]

theorem map_toE2_zipWith : ∀ (a b : List FE2),
    (List.zipWith (fun x z ↦ 1 + x + z) a b).map FE2.toE2 =
      List.zipWith (fun x z ↦ 1 + x + z) (a.map FE2.toE2) (b.map FE2.toE2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: a, z :: b => by simp [map_toE2_zipWith a b, FE2.toE2_add, FE2.toE2_one]

theorem toE2_eqEvalF (a b : List FE2) :
    FE2.toE2 (eqEvalF a b) = eqEvalF (a.map FE2.toE2) (b.map FE2.toE2) := by
  simp only [eqEvalF, toE2_foldl_mul, map_toE2_zipWith, FE2.toE2_one]

/-! ## The gadget -/

/-- **The sponge link gadget** (season 1's `ksLinkG2` from lane `a`, three intervals). -/
def ksLinkG6 (hk xl B K₁ K₂ a : ℕ) (gate : Cell) : BM LinkOutC :=
  let qa := a + 1
  let kchal := (List.range (hk + 5)).map fun i ↦ ld2 (qa + 10 * i)
  let rho := kchal.take hk
  let vals := (List.range 4).map fun k ↦ ld2 (ksLinkQV hk qa + 2 * k)
  g2Zero (ld2 qa) >>= fun z ↦ g2One z >>= fun one ↦
  sc2 hk (ksLinkQ1 hk qa) z >>= fun sh ↦
  g2PreRec z rho sh.1 (B - 1) (z, z, one) >>= fun p1 ↦
  g2PreRec z rho sh.1 (K₁ + 31) (z, z, one) >>= fun p2 ↦
  g2PreRec z rho sh.1 K₁ (z, z, one) >>= fun p3 ↦
  g2PreRec z rho sh.1 (K₂ + 31) (z, z, one) >>= fun p4 ↦
  g2PreRec z rho sh.1 K₂ (z, z, one) >>= fun p5 ↦
  g2Add p1.1 p2.1 >>= fun s12 ↦ g2Add s12 p3.1 >>= fun s3 ↦ g2Add s3 p4.1 >>= fun s4 ↦
  g2Add s4 p5.1 >>= fun cs ↦
  g2EqEval z one rho sh.1 >>= fun ee ↦
  g2Prod z one (sh.1.drop xl) >>= fun sel ↦
  g2Add (vals.getD 1 default) (vals.getD 2 default) >>= fun im ↦
  g2Mul sel (vals.getD 3 default) im >>= fun inner ↦
  g2Mul ee inner z >>= fun t1 ↦
  g2Mul cs (vals.getD 0 default) t1 >>= fun rhs ↦
  g2Add sh.2 rhs >>= fun e ↦
  g2Assert e gate >>= fun _ ↦
  pure ⟨kchal, sh.1, sh.2, vals⟩

variable {c : Ctx} {M : Mem}

theorem hs_and' {α : Type} {m : BM α} {P Q : α → Prop} (hP : Hs c M m P) (hQ : Hs c M m Q) :
    Hs c M m fun a ↦ P a ∧ Q a := fun p h ↦ ⟨hP p h, hQ p h⟩

end Lvm6.QK

end ScopeLvm6QKLink
