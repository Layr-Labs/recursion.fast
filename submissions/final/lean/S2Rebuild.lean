import S2Install
import S2Chain
import PackedBundle0339

/-! ## S2Rebuild: 2-layer `S2` additive-basis target transform (`stages2L = ![14, 9]`),
layer-1 -> layer-0 lower normalization (`bits1 = 9`, `dim1 = 512`, `64` K-words -> `32 * 512 = 16384`
E2 slots >= `lowCount2L 0 = 11168`), `build2L`, `rebuild2L`, `stagedSetup2L`, and `Tables2L`. -/
namespace Packed674.S2.Input2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.CombinedCert Lvm6.X Lvm6.Balanced
open Lvm6.Balanced.Basis Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Packed674.Machine Packed674.Machine.Transfer
open Packed674.BEEP
open Packed674.S2 Packed674.S2.RowFold2L Packed674.S2.Terminal2L
open Packed674.S2.Install2L Packed674.S2.JointInput2L
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-! ### 1. Reverse-copy of `terms2L l` E2 coefficients into `RowFold.coeffBase` -/

def reverseStart2L (l : Fin 2) (src : Nat) : XIR := .blk [
  .const 62 (toWord (src + 2 * terms2L l)),
  .const 198 (toWord RowFold.coeffBase),
  .const 199 (toWord (terms2L l))]

def reverseTarget2L (l : Fin 2) (src : Nat) : XIR :=
  .seq (reverseStart2L l src) (.loopK 200 199 (toWord (terms2L l)) reversePair)

theorem reverseTarget2L_static (l : Fin 2) (src : Nat) :
    WF (reverseTarget2L l src) ∧ NoLoopT (reverseTarget2L l src) ∧
    hasOut (reverseTarget2L l src) = false ∧ sizeIR (reverseTarget2L l src) = 42 ∧
    (∀ t, cost (reverseTarget2L l src) t = 14 + 26 * terms2L l) ∧
    ∀ z, 200 < z → ¬ Writes (reverseTarget2L l src) z := by
  have hb : terms2L l < 2^64 := by fin_cases l <;> decide
  simp [reverseTarget2L, reverseStart2L, reversePair, Decoder.retreat, reverseWord, Samples.inc,
    WF, Writes, Prim.dst, regs, cTmp, NoLoopT, hasOut, sizeIR, cost, blkSteps, toNat_toWord hb]
  constructor
  · omega
  · intro z hz; omega

structure Reversing2L (l : Fin 2) (src : Nat) (M : Mem) (j : Nat) (s : St) : Prop where
  inv : X.Inv s.M
  size : s.M.size = M.size
  input : rd s.M 62 = toWord (src + 2 * (terms2L l - j))
  output : rd s.M 198 = toWord (RowFold.coeffBase + 2 * j)
  copied : ∀ i < j, rdE2 s.M (RowFold.coeffBase + 2 * i) = rdE2 M (src + 2 * (terms2L l - 1 - i))
  keep : ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ RowFold.coeffBase + 2 * j ≤ z) → rd s.M z = rd M z

private theorem reverse2L_entry (l : Fin 2) (src : Nat) (M : Mem) (t : St)
    (ht : X.Inv t.M) (hz : t.M.size = M.size)
    (hp : rd t.M 62 = toWord (src + 2 * terms2L l)) (hq : rd t.M 198 = toWord RowFold.coeffBase)
    (hf : ∀ z, regs ≤ z → rd t.M z = rd M z) :
    Reversing2L l src M 0 ⟨entryK 200 199 (toWord (terms2L l)) t.M, t.o⟩ := by
  refine ⟨inv_entryK ht (by decide), ?_, ?_, ?_, fun _ hi => False.elim (by omega), ?_⟩
  · simp only [size_entryK, hz]
  · rw [entryK_frame _ (by decide) (by decide)]; exact hp
  · rw [entryK_frame _ (by decide) (by decide)]; exact hq
  · intro z hr _
    rw [entryK_frame _ (by unfold regs at hr; omega) (by unfold regs at hr; unfold cTmp; omega)]
    exact hf z hr

private theorem reverse2L_start (l : Fin 2) (src : Nat) (I : Array Word) (s : St) (hs : X.Inv s.M) :
    let t := semXIR I (reverseStart2L l src) s
    X.Inv t.M ∧ rd t.M 199 = toWord (terms2L l) ∧
    Reversing2L l src s.M 0 ⟨entryK 200 199 (toWord (terms2L l)) t.M, t.o⟩ := by
  let t := semXIR I (reverseStart2L l src) s
  have ht : X.Inv t.M := inv_sem I (by simp [reverseStart2L, WF, Prim.dst]) hs
  have he : rd t.M 62 = toWord (src + 2 * terms2L l) ∧ rd t.M 198 = toWord RowFold.coeffBase ∧
      rd t.M 199 = toWord (terms2L l) := by
    unfold t reverseStart2L
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval, kcStep, upd]
  exact ⟨ht, he.2.2, reverse2L_entry l src s.M t ht (size_sem I (reverseStart2L l src) s) he.1 he.2.1
    (hframe I (reverseStart2L l src) s (by simp [reverseStart2L, Lo, Prim.dst, regs]))⟩

private theorem reverse2L_step (l : Fin 2) (src : Nat) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (hl : RowFold.coeffBase + 2 * terms2L l ≤ src) (hb : src + 2 * terms2L l ≤ XB.mem6B)
    (j : Nat) (s : St) (hj : j < terms2L l) (h : Reversing2L l src M j s) :
    Reversing2L l src M (j + 1) (decS 200 (semXIR I reversePair s)) := by
  let p := src + 2 * (terms2L l - 1 - j)
  let q := RowFold.coeffBase + 2 * j
  have hr : regs ≤ RowFold.coeffBase := by decide
  have hq : regs ≤ q := Nat.le_add_right_of_le hr
  have hp : rd s.M 62 = toWord (p + 2) := by
    rw [h.input, show src + 2 * (terms2L l - j) = p + 2 by unfold p; omega]
  have hm : q + 2 ≤ p := by unfold p q; omega
  have hh : XB.mem6B < 2^64 := by decide
  have ha : p + 2 < 2^64 := by unfold p; omega
  have hs' : q + 1 < s.M.size := by rw [h.size]; unfold q; omega
  obtain ⟨ht, ep, eq, et, hf⟩ := reversePair_sem I s h.inv hp h.output hq hm ha hs'
  have old : rdE2 s.M p = rdE2 M p :=
    rdE2_of_frame (h.keep p (by omega) (.inr (by unfold q at hm; omega)))
      (h.keep (p + 1) (by omega) (.inr (by unfold q at hm; omega)))
  refine ⟨inv_decS ht (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [size_decS, size_sem, h.size]
  · rw [rd_decS (by decide), ep, show terms2L l - (j + 1) = terms2L l - 1 - j by omega]
  · rw [rd_decS (by decide), eq, show RowFold.coeffBase + 2 * (j + 1) = RowFold.coeffBase + 2 * j + 2 by omega]
  · intro i hi
    have hu : regs ≤ RowFold.coeffBase + 2 * i := Nat.le_add_right_of_le hr
    rw [rdE2_of_frame (rd_decS (by unfold regs at hu; omega : 200 ≠ RowFold.coeffBase + 2 * i) _)
      (rd_decS (by unfold regs at hu; omega : 200 ≠ RowFold.coeffBase + 2 * i + 1) _)]
    by_cases same : i = j
    · subst i; exact et.trans old
    · exact (rdE2_of_frame (hf _ hu (by omega) (by omega))
        (hf _ (by omega) (by omega) (by omega))).trans (h.copied i (by omega))
  · intro z hr' ho
    exact (rd_decS (by unfold regs at hr'; omega) _).trans ((hf z hr' (by omega) (by omega)).trans
      (h.keep z hr' (by omega)))

noncomputable section

theorem reverseTarget2L_sem (l : Fin 2) (src : Nat) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (hl : RowFold.coeffBase + 2 * terms2L l ≤ src)
    (hb : src + 2 * terms2L l ≤ XB.mem6B) (a : Nat → E2)
    (read : ∀ i < terms2L l, rdE2 s.M (src + 2 * i) = (message (terms2L l) a).coeff i) :
    let t := semXIR I (reverseTarget2L l src) s
    X.Inv t.M ∧ Table2L l (message (terms2L l) a) t.M ∧
    (∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ RowFold.coeffBase + 2 * terms2L l ≤ z) →
      rd t.M z = rd s.M z) := by
  obtain ⟨ht, hn, h0⟩ := reverse2L_start l src I s hs
  have hlt : terms2L l < 2^64 := by fin_cases l <;> decide
  have he := loopK_run I (c := 200) (n := 199) reversePair (Reversing2L l src s.M)
    _ ht (by decide) (by decide) (by decide) hn hlt h0
    (reverse2L_step l src I s.M hz hl hb)
  refine ⟨he.inv, ⟨?_, fun j hj => (he.copied j hj).trans (read _ (by omega))⟩, he.keep⟩
  exact Basis.message_lt (by fin_cases l <;> decide) (by fin_cases l <;> decide) a

/-! ### 2. 2-layer additive-basis target transform (`stages2L = ![14, 9]`) -/

def stages2L : Fin 2 → Nat | 0 => 14 | 1 => 9

theorem stages2L_bound (l : Fin 2) :
    stages2L l ≤ 17 ∧ terms2L l ≤ 2^stages2L l ∧
    RowFold.coeffBase + 2 * terms2L l ≤ bankAt (stages2L l) ∧
    bankAt (stages2L l) + 2 * terms2L l ≤ XB.mem6B := by
  fin_cases l <;> decide

def target2L (l : Fin 2) : XIR :=
  .seq (convertTarget (stages2L l)) (reverseTarget2L l (bankAt (stages2L l)))

theorem target2L_static (l : Fin 2) :
    WF (target2L l) ∧ NoLoopT (target2L l) ∧ hasOut (target2L l) = false ∧
    sizeIR (target2L l) ≤ 45 + stages2L l * 1038 ∧
    ∀ t, cost (target2L l) t ≤ 17 + stages2L l * (30 + 823 * 2^stages2L l) + 26 * terms2L l := by
  obtain ⟨d, e, f, g, j⟩ := convertTarget_static _ (stages2L_bound l).1
  obtain ⟨k, m, n, o, p, _⟩ := reverseTarget2L_static l (bankAt (stages2L l))
  refine ⟨⟨d, k⟩, ⟨e, m⟩, by simp [target2L, hasOut, f, n], ?_, ?_⟩
  · rw [target2L, sizeIR, o]; omega
  · intro t
    have hc := j t
    rw [show 29 + 823 * 2^stages2L l + 1 = 30 + 823 * 2^stages2L l by omega] at hc
    rw [target2L, cost, p]; omega

theorem target2L_sem (l : Fin 2) (a : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (read : ∀ i < 2^stages2L l, rdE2 s.M (lowBase + 2 * i) = pad (terms2L l) a i) :
    let t := semXIR I (target2L l) s
    X.Inv t.M ∧ Table2L l (message (terms2L l) a) t.M ∧
    ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33 + 2^23 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨hh, hb, hl, hr⟩ := stages2L_bound l
  let u := semXIR I (convertTarget (stages2L l)) s
  obtain ⟨hu, he, _, fr⟩ := layers_sem (forwardStage (stages2L l)) _ _ le_rfl (forwardStage_ok _ hh)
    I s hs hz _ read
  have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  obtain ⟨ht, table, keep⟩ := reverseTarget2L_sem l _ I u hu size hl hr a
    (fun i hi => (he.finish i (hi.trans_le hb)).trans (by
      rw [Basis.forward_coeff (by omega), Basis.message_pad hb]))
  rw [target2L, semXIR_seq]
  refine ⟨ht, table, ?_⟩
  intro z h hz'
  have e : RowFold.coeffBase + 2 * terms2L l ≤ lowBase := by fin_cases l <;> decide
  have b : lowBase + 2^19 + 2 * 2^17 ≤ 2^33 + 2^23 := by decide
  refine (keep z h (by omega)).trans (fr z h ?_)
  intro v hv
  obtain ⟨_, i, j, _⟩ := bank_limits _ (v + 1) hh
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  omega

/-! ### 3. High-coefficient copy, zero-padding, and `build2L` -/

def lowCount2L : Fin 2 → Nat | 0 => 11168 | 1 => 0
def supplied2L (l : Fin 2) : Nat := lowCount2L l + highCount2L l

theorem lengths2L : supplied2L 0 = 11173 ∧ supplied2L 1 = 354 := by decide

def highLayout2L (l : Fin 2) : Layout :=
  ⟨highBase2L l, lowBase + 2 * lowCount2L l, 1, 1, 2 * highCount2L l, false⟩

theorem highFits2L (l : Fin 2) : Fits (highLayout2L l) := by
  constructor <;> fin_cases l <;> decide

def padInput2L (l : Fin 2) : XIR :=
  Zero.clearTarget (lowBase + 2 * supplied2L l) (2 * (2^stages2L l - supplied2L l))

theorem padInput2L_static (l : Fin 2) :
    WF (padInput2L l) ∧ NoLoopT (padInput2L l) ∧ hasOut (padInput2L l) = false ∧
    sizeIR (padInput2L l) = 24 ∧ (∀ t, cost (padInput2L l) t = 14 + 18 * (2^stages2L l - supplied2L l)) ∧
    ∀ z, 35 < z → ¬ Writes (padInput2L l) z := by
  have hb : 2 * (2^stages2L l - supplied2L l) < 2^64 := by fin_cases l <;> decide
  simpa only [padInput2L, ← Nat.mul_assoc] using Zero.clearTarget_static (lowBase + 2 * supplied2L l) _ hb

theorem padInput2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (a : Nat → E2)
    (h : ∀ i < supplied2L l, rdE2 s.M (lowBase + 2 * i) = a i) :
    let t := semXIR I (padInput2L l) s
    X.Inv t.M ∧ (∀ i < 2^stages2L l, rdE2 t.M (lowBase + 2 * i) = pad (supplied2L l) a i) ∧
    (∀ z, regs ≤ z → (z < lowBase ∨ lowBase + 2 * 2^stages2L l ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  have hl : regs ≤ lowBase := by decide
  have hb : lowBase + 2 * 2^stages2L l ≤ XB.mem6B := by fin_cases l <;> decide
  have ht : supplied2L l ≤ 2^stages2L l := by fin_cases l <;> decide
  have he := Zero.clearTarget_words (lowBase + 2 * supplied2L l) (2 * (2^stages2L l - supplied2L l))
    (by omega) (by omega) I s hs hz
  have hr : 209 < regs := by decide
  refine ⟨he.inv, ?_, fun z hz' ho => he.keep z (by omega) (by omega),
    he.keep 209 (by decide) (.inl (by omega))⟩
  intro i hi
  unfold pad
  split
  · rename_i hlt
    exact (rdE2_of_frame (he.keep _ (by omega) (.inl (by omega)))
      (he.keep _ (by omega) (.inl (by omega)))).trans (h i hlt)
  · rename_i hge
    have zero (k : Nat) (hk : k < 2) :
        rd (semXIR I (padInput2L l) s).M (lowBase + 2 * i + k) = 0 := by
      rw [show lowBase + 2 * i + k = lowBase + 2 * supplied2L l + (2 * (i - supplied2L l) + k) by omega]
      exact he.written _ (by omega)
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [zero 1 (by decide), show rd (semXIR I (padInput2L l) s).M (lowBase + 2 * i) = 0
      from zero 0 (by decide)]
    rfl

def messageInput2L (l : Fin 2) (lo hi : Nat → E2) (i : Nat) : E2 :=
  if i < lowCount2L l then lo i else hi (i - lowCount2L l)

def fullInput2L (l : Fin 2) (lo hi : Nat → E2) := pad (supplied2L l) (messageInput2L l lo hi)

def build2L (l : Fin 2) : XIR :=
  .seq (copy (highLayout2L l)) (.seq (padInput2L l) (target2L l))

theorem build2L_static (l : Fin 2) (t : Nat) :
    WF (build2L l) ∧ NoLoopT (build2L l) ∧ hasOut (build2L l) = false ∧
    sizeIR (build2L l) ≤ 15000 ∧ cost (build2L l) t ≤ 300000000 := by
  obtain ⟨a, b, c, d, e, _⟩ := Transfer.static (highLayout2L l) t (by fin_cases l <;> decide)
  obtain ⟨f, g, h, i, j, _⟩ := padInput2L_static l
  obtain ⟨k, m, n, o, p⟩ := target2L_static l
  have x : 48 + 24 + (45 + stages2L l * 1038) + 2 ≤ 15000 := by fin_cases l <;> decide
  have y : 32 + 32 * (highLayout2L l).count + (14 + 18 * (2^stages2L l - supplied2L l)) +
      (17 + stages2L l * (30 + 823 * 2^stages2L l) + 26 * terms2L l) + 2 ≤ 300000000 :=
    by fin_cases l <;> decide
  refine ⟨⟨a, f, k⟩, ⟨b, g, m⟩, by simp [build2L, hasOut, c, h, n], ?_, ?_⟩
  · rw [build2L, sizeIR, sizeIR]; omega
  · have := p t; rw [build2L, cost, cost, j]; omega

theorem copyHigh2L_sem (l : Fin 2) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (low : ∀ i < lowCount2L l, rdE2 s.M (lowBase + 2 * i) = lo i)
    (high : ∀ i < highCount2L l, rdE2 s.M (highBase2L l + 2 * i) = hi i) :
    let t := semXIR I (copy (highLayout2L l)) s
    X.Inv t.M ∧ (∀ i < supplied2L l, rdE2 t.M (lowBase + 2 * i) = messageInput2L l lo hi i) ∧
      ∀ z, regs ≤ z → (z < lowBase ∨ 2^33 + 2^23 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨hu, out, fr⟩ := copy_sem _ (highFits2L l) I s hs hz
  simp only [highLayout2L, Transfer.address, value, origin, one_mul, Bool.false_eq_true, ite_false] at out fr
  have a : regs ≤ lowBase := by decide
  have b : lowBase + 2 * supplied2L l ≤ 2^33 + 2^23 := by fin_cases l <;> decide
  unfold supplied2L at b
  refine ⟨hu, ?_, fun z hz' ho => fr z hz' (by intros; omega)⟩
  intro i hi'
  unfold supplied2L at hi'
  unfold messageInput2L
  split
  next h => exact (rdE2_of_frame (fr _ (by omega) (by intros; omega))
    (fr _ (by omega) (by intros; omega))).trans (low i h)
  next h =>
    rw [← high _ (by omega : i - lowCount2L l < highCount2L l)]
    have read (j : Nat) (hj : j < 2) := out (2 * (i - lowCount2L l) + j) (by omega)
    have h0 := read 0 (by decide)
    have h1 := read 1 (by decide)
    rw [show lowBase + 2 * lowCount2L l + (2 * (i - lowCount2L l) + 0) = lowBase + 2 * i by omega] at h0
    rw [show lowBase + 2 * lowCount2L l + (2 * (i - lowCount2L l) + 1) = lowBase + 2 * i + 1 by omega,
      ← Nat.add_assoc] at h1
    unfold Lvm6.X.rdE2 Lvm.X.rdK highLayout2L
    rw [h0, h1, Nat.add_zero]

def polynomial2L (l : Fin 2) (lo hi : Nat → E2) :=
  message (terms2L l) (fullInput2L l lo hi)

theorem build2L_sem (l : Fin 2) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (low : ∀ i < lowCount2L l, rdE2 s.M (lowBase + 2 * i) = lo i)
    (high : ∀ i < highCount2L l, rdE2 s.M (highBase2L l + 2 * i) = hi i) :
    let t := semXIR I (build2L l) s
    X.Inv t.M ∧ Table2L l (polynomial2L l lo hi) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33 + 2^23 ≤ z) → rd t.M z = rd s.M z := by
  let u := semXIR I (copy (highLayout2L l)) s
  let v := semXIR I (padInput2L l) u
  obtain ⟨hu, read, fr⟩ := copyHigh2L_sem l lo hi I s hs hz low high
  have su : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have sv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact su
  obtain ⟨hv, filled, hf, _⟩ := padInput2L_sem l I u hu su _ read
  have count : supplied2L l ≤ terms2L l := by fin_cases l <;> decide
  have eq (i : Nat) : pad (terms2L l) (fullInput2L l lo hi) i =
      pad (supplied2L l) (messageInput2L l lo hi) i := by
    unfold fullInput2L pad
    split
    · rfl
    · rw [ite_eq_right (by omega)]
  obtain ⟨ht, out, keep⟩ := target2L_sem l (fullInput2L l lo hi) I v hv sv
    (fun i h => (filled i h).trans (eq i).symm)
  rw [build2L, semXIR_seq, semXIR_seq]
  refine ⟨ht, out, ?_⟩
  have h1 : RowFold.coeffBase ≤ lowBase := by decide
  have h2 : lowBase + 2 * 2^stages2L l ≤ 2^33 + 2^23 := by fin_cases l <;> decide
  intro z hr ho
  exact (keep z hr ho).trans ((hf z hr (by omega)).trans (fr z hr (by omega)))

/-! ### 4. Layer-1 -> Layer-0 lower normalization (`bits1 = 9`, `dim1 = 512`, `64` K-words -> `32 * 512 = 16384` E2 slots) -/

def bits1 : Nat := 9
def dim1 : Nat := 2^bits1          -- 512
def slot1_2L (k : Nat) : Nat := buffer2L + k * dim1

theorem slot1_2L_mono {i j : Nat} (h : i ≤ j) : slot1_2L i ≤ slot1_2L j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem slot1_2L_step (k : Nat) : slot1_2L (k + 1) = slot1_2L k + dim1 := by
  unfold slot1_2L; rw [Nat.succ_mul]; omega

theorem basis1_2L_limits :
    bits1 ≤ 16 ∧ degree2L 1 + 1 < 2^64 ∧ dim1 < 2^64 ∧
    regs ≤ destination2L 1 0 ∧ destination2L 1 64 ≤ Basis.tableBase ∧
    Basis.tableBase + 256 ≤ buffer2L ∧ slot1_2L 64 < XB.mem6B := by
  decide

def convert1_2L (k : Nat) : XIR :=
  .seq (Basis.grid (destination2L 1 k) (degree2L 1 + 1) (slot1_2L k) dim1)
    (Basis.butterfly bits1 Basis.tableBase (slot1_2L k))

def conversionCost1_2L : Nat :=
  31 + dim1 * (1902 + 24 * (degree2L 1 + 1)) + bits1 * (291 * 2^(bits1 - 1) + 23)

theorem convert1_2L_static (k : Nat) :
    WF (convert1_2L k) ∧ NoLoopT (convert1_2L k) ∧ hasOut (convert1_2L k) = false ∧
    sizeIR (convert1_2L k) = 2064 ∧ (∀ t, cost (convert1_2L k) t = conversionCost1_2L) ∧
    ∀ z, 202 < z → ¬ Writes (convert1_2L k) z := by
  obtain ⟨hl, hn, hm, _⟩ := basis1_2L_limits
  obtain ⟨aw, al, ao, az, ac, af⟩ := Basis.grid_static (destination2L 1 k) _ (slot1_2L k) _ hn hm
  obtain ⟨hw, hh, ho, hz, hc, hf⟩ := Basis.butterfly_static bits1 Basis.tableBase (slot1_2L k) hl
  refine ⟨⟨aw, hw⟩, ⟨al, hh⟩, ?_, ?_, ?_, ?_⟩
  · simp [convert1_2L, hasOut, ao, ho]
  · rw [convert1_2L, sizeIR, az, hz]
  · intro t; rw [convert1_2L, cost, ac, hc, conversionCost1_2L]; omega
  · intro z h; exact not_or.mpr ⟨af z (by omega), hf z h⟩

theorem convert1_2L_sem (k : Nat) (hk : k < 64)
    (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hw : Basis.HasTable s.M) (P : K[X]) (hd : P.natDegree ≤ degree2L 1)
    (hc : ∀ j ≤ degree2L 1, rdK s.M (destination2L 1 k + j) = P.coeff j) :
    let t := semXIR I (convert1_2L k) s
    X.Inv t.M ∧ (∀ i < dim1, rdK t.M (slot1_2L k + i) =
      coeffsAt Lvm6.Subfield32.point 16 bits1 0 (fun j => P.eval (Lvm6.Subfield32.point j)) i) ∧
    (∀ z, regs ≤ z → (z < slot1_2L k ∨ slot1_2L (k + 1) ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  obtain ⟨hl, _, _, hp, hq, ht, he⟩ := basis1_2L_limits
  have ha := hp.trans (dest2L_mono 1 (Nat.zero_le k))
  have hb := (dest2L_mono 1 (show k + 1 ≤ 64 by omega)).trans hq
  rw [dest2L_step] at hb
  have hbase : buffer2L ≤ slot1_2L k := Nat.le_add_right _ _
  have bound := (slot1_2L_mono (show k + 1 ≤ 64 by omega)).trans_lt he
  rw [slot1_2L_step] at bound
  have lim : XB.mem6B < 2^64 := by decide
  let a := semXIR I (Basis.grid (destination2L 1 k) (degree2L 1 + 1) (slot1_2L k) dim1) s
  obtain ⟨hi, hy, hf⟩ := Basis.grid_sem (destination2L 1 k) (degree2L 1 + 1) (slot1_2L k) dim1
    I s hs ha (by omega) (by omega) (by omega) P (by omega) (fun j hj => hc j (by omega))
  have wa : Basis.HasTable a.M := by
    intro v hv i hi'
    have low : 189 < Basis.tableBase := by decide
    exact (congrArg wK (hf (Basis.tableBase + 16 * v + i) (by omega) (.inl (by omega)))).trans (hw v hv i hi')
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hu, ho, hg, hr⟩ := Basis.butterfly_sem bits1 Basis.tableBase (slot1_2L k) I a hi
    (Y := fun j => P.eval (Lvm6.Subfield32.point j)) hl (by decide) (by omega) bound.le size wa hy
  refine ⟨hu, ho, ?_, hr.trans (hf 209 (by decide) (.inl (by have := (show 209 < Basis.tableBase by decide); omega)))⟩
  intro z hz' h
  rw [slot1_2L_step] at h
  exact (hg z hz' h).trans (hf z (by unfold regs at hz'; omega) h)

def transform1_2L : Nat → XIR
  | 0 => Basis.table
  | k + 1 => .seq (transform1_2L k) (convert1_2L k)

theorem transform1_2L_static (k : Nat) :
    WF (transform1_2L k) ∧ NoLoopT (transform1_2L k) ∧ hasOut (transform1_2L k) = false ∧
    sizeIR (transform1_2L k) ≤ 3040 + k * 2065 ∧
    ∀ t, cost (transform1_2L k) t ≤ 57176 + k * (conversionCost1_2L + 1) := by
  induction k with
  | zero =>
    obtain ⟨w, n, o, s, c, _⟩ := Basis.table_static
    exact ⟨w, n, o, by simp [transform1_2L, s], fun t => by simp [transform1_2L, c]⟩
  | succ k ih =>
    obtain ⟨w1, n1, o1, s1, c1⟩ := ih
    obtain ⟨w2, n2, o2, s2, c2, _⟩ := convert1_2L_static k
    refine ⟨⟨w1, w2⟩, ⟨n1, n2⟩, by simp [transform1_2L, hasOut, o1, o2], ?_, ?_⟩
    · simp only [transform1_2L, sizeIR, s2]; rw [Nat.succ_mul]; omega
    · intro t; have := c1 t; have := c2 t
      simp only [transform1_2L, cost]; rw [Nat.succ_mul]; omega

def normalization1_2L : XIR := transform1_2L 64

def gridValue1_2L (P : Nat → K[X]) (k j : Nat) : K :=
  coeffsAt Lvm6.Subfield32.point 16 bits1 0
    (fun z => (P k).eval (Lvm6.Subfield32.point z)) j

theorem grid_lane1_2L (T : Tup E2 5) (k j : Nat) :
    gridValue1_2L (decoded2L T) k j =
      projK2L k (laneCoefficient 5 bits1 (k / 2) j T) := by
  simp only [gridValue1_2L, decoded2L, lanesPoly2L,
    Solver.component_eval (algebraMap K E2) (projK2L k) (projK2L_linear k),
    laneCoefficient, LinearMap.coe_mk, AddHom.coe_mk, inverse_component2L]

theorem transform1_2L_sem (T : Tup E2 5) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hd : DegLE (degree2L 1) T) (atMem : DecodedAt2L 1 T s.M) (k : Nat) (hk : k ≤ 64) :
    let t := semXIR I (transform1_2L k) s
    X.Inv t.M ∧ Basis.HasTable t.M ∧
    (∀ i < k, ∀ j < dim1, rdK t.M (slot1_2L i + j) = gridValue1_2L (decoded2L T) i j) ∧
    (∀ z, regs ≤ z → (z < Basis.tableBase ∨ slot1_2L k ≤ z) → rd t.M z = rd s.M z) := by
  obtain ⟨_, _, _, hp, hq, ht, _⟩ := basis1_2L_limits
  induction k with
  | zero =>
    obtain ⟨hi, hw, hf, _⟩ := Basis.table_sem I s hs hz
    refine ⟨hi, hw, fun _ hj => False.elim (by omega), ?_⟩
    intro z hz' ho
    simp [slot1_2L] at ho
    exact hf z hz' (by omega)
  | succ k ih =>
    let a := semXIR I (transform1_2L k) s
    obtain ⟨hi, hw, he, hf⟩ := ih (by omega)
    have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
    have low := hp.trans (dest2L_mono 1 (Nat.zero_le k))
    have high := (dest2L_mono 1 (show k + 1 ≤ 64 by omega)).trans hq
    rw [dest2L_step] at high
    have coeff (j : Nat) (hj : j ≤ degree2L 1) :
        rdK a.M (destination2L 1 k + j) = (decoded2L T k).coeff j := by
      have h1 := congrArg wK (hf (destination2L 1 k + j) (by omega) (.inl (by omega)))
      dsimp only [a, rdK]
      rw [h1]
      exact (atMem k (by omega) j hj).trans (by rw [decoded2L, Solver.component_coeff])
    have deg : (decoded2L T k).natDegree ≤ degree2L 1 :=
      (Solver.component_deg _ _).trans (hd _)
    obtain ⟨hu, ho, hg, _⟩ := convert1_2L_sem k (by omega) I a hi size hw _ deg coeff
    have hb : buffer2L ≤ slot1_2L k := Nat.le_add_right _ _
    rw [transform1_2L, semXIR_seq]
    refine ⟨hu, ?_, ?_, ?_⟩
    · intro v hv i hi'
      have hl : regs ≤ Basis.tableBase := by decide
      exact (congrArg wK (hg (Basis.tableBase + 16 * v + i) (by omega) (.inl (by omega)))).trans (hw v hv i hi')
    · intro i hik j hj
      by_cases eq : i = k
      · subst i; exact ho j hj
      · have prior := slot1_2L_mono (show i + 1 ≤ k by omega)
        rw [slot1_2L_step] at prior
        have lo : regs ≤ buffer2L := by decide
        have hi0 := Nat.le_add_right buffer2L (i * dim1)
        exact (congrArg wK (hg (slot1_2L i + j) (by unfold slot1_2L; omega) (.inl (by omega)))).trans (he i (by omega) j hj)
    · intro z hz' ho
      have h1 : z < slot1_2L k ∨ slot1_2L (k + 1) ≤ z := by
        rcases ho with h | h
        · exact .inl (by omega)
        · exact .inr h
      have h2 : z < Basis.tableBase ∨ slot1_2L k ≤ z := by
        rcases ho with h | h
        · exact .inl h
        · exact .inr ((slot1_2L_mono (Nat.le_succ k)).trans h)
      exact (hg z hz' h1).trans (hf z hz' h2)

def lowCol1_2L (i : Nat) : Layout :=
  ⟨slot1_2L i, lowBase + i, 1, 64, dim1, false⟩

theorem lowCol1_2L_valid : Valid lowCol1_2L 64 dim1 := by
  have lo (i : Nat) : lowBase + 64 + 64 * dim1 ≤ slot1_2L i :=
    (show lowBase + 64 + 64 * dim1 ≤ slot1_2L 0 by decide).trans (slot1_2L_mono (Nat.zero_le _))
  constructor
  · intro i hi
    refine ⟨Nat.le_trans (by decide : regs ≤ lowBase) (Nat.le_add_right _ _),
      by change 0 < 64; decide, ?_, ?_⟩
    · simp only [Transfer.address, lowCol1_2L]; have := lo i; omega
    · simp only [origin, lowCol1_2L, one_mul, ← slot1_2L_step]
      exact lt_of_le_of_lt (slot1_2L_mono (show i + 1 ≤ 64 from hi)) basis1_2L_limits.2.2.2.2.2.2
  · intros; rfl
  · intro i hi j hj k hk m hm
    simp only [origin, Transfer.address, lowCol1_2L, one_mul]
    have := lo k; omega
  · intro i hi j hj k hk m hm
    simp only [Transfer.address, lowCol1_2L]; omega

def lower1_2L : XIR := .seq normalization1_2L (many lowCol1_2L 64)

theorem lower1_2L_static (t : Nat) :
    WF lower1_2L ∧ NoLoopT lower1_2L ∧ hasOut lower1_2L = false ∧
    sizeIR lower1_2L ≤ 140000 ∧ cost lower1_2L t ≤ 1000000000 := by
  obtain ⟨a, b, c, d, e⟩ := transform1_2L_static 64
  obtain ⟨u, v, w, x, y⟩ := many_static lowCol1_2L_valid (by decide) t 64 le_rfl
  have bd : 57176 + 64 * (conversionCost1_2L + 1) + (2 + (33 + 32 * dim1) * 64) + 1 ≤ 1000000000 := by
    decide
  refine ⟨⟨a, u⟩, ⟨b, v⟩, by simp [lower1_2L, normalization1_2L, hasOut, c, w], ?_, ?_⟩
  · simp only [lower1_2L, normalization1_2L, sizeIR]; omega
  · have := e t; simp only [lower1_2L, normalization1_2L, cost]; omega

theorem normalization1_2L_sem (T : Tup E2 5) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hd : DegLE (degree2L 1) T) (atMem : DecodedAt2L 1 T s.M) :
    let t := semXIR I normalization1_2L s
    X.Inv t.M ∧
    (∀ i < 64, ∀ j < dim1, rdK t.M (slot1_2L i + j) = gridValue1_2L (decoded2L T) i j) ∧
    (∀ z, regs ≤ z → (z < Basis.tableBase ∨ slot1_2L 64 ≤ z) → rd t.M z = rd s.M z) := by
  obtain ⟨hi, _, hgrid, hfr⟩ := transform1_2L_sem T I s hs hz hd atMem 64 le_rfl
  exact ⟨hi, hgrid, hfr⟩

attribute [local irreducible] normalization1_2L many

theorem lower1_2L_sem (T : Tup E2 5) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hd : DegLE (degree2L 1) T) (atMem : DecodedAt2L 1 T s.M) :
    let t := semXIR I lower1_2L s
    X.Inv t.M ∧ (∀ i < 32 * dim1, rdE2 t.M (lowBase + 2 * i) = interleaved2L bits1 T i) ∧
    ∀ z, regs ≤ z → (z < lowBase ∨ slot1_2L 64 ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I normalization1_2L s
  obtain ⟨ha, data, fr⟩ := normalization1_2L_sem T I s hs hz hd atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hb, out, keep⟩ := many_sem lowCol1_2L_valid I a ha size 64 le_rfl
  rw [lower1_2L, semXIR_seq]
  refine ⟨hb, ?_, ?_⟩
  · intro i hi
    have read (k : Nat) (hk : k < 2) :
        rdK (semXIR I (many lowCol1_2L 64) a).M (lowBase + 2 * i + k) =
          gridValue1_2L (decoded2L T) (2 * (i % 32) + k) (i / 32) := by
      have lui : 2 * (i % 32) + k < 64 := by omega
      have hu : i / 32 < dim1 := by omega
      have eq := out _ lui _ hu
      simp only [Transfer.address, lowCol1_2L, value, origin, one_mul, Bool.false_eq_true, ite_false] at eq
      rw [show lowBase + (2 * (i % 32) + k) + 64 * (i / 32) = lowBase + 2 * i + k by omega] at eq
      rw [← data _ lui _ hu]
      unfold rdK
      rw [eq]
    have hre := (read 0 (by decide)).trans (grid_lane1_2L T _ _)
    have him := (read 1 (by decide)).trans (grid_lane1_2L T _ _)
    simp only [projK2L, show (2 * (i % 32) + 0) % 2 = 0 by omega,
      show (2 * (i % 32) + 1) % 2 ≠ 0 by omega, ite_true, ite_false,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      show (2 * (i % 32) + 0) / 2 = i % 32 by omega,
      show (2 * (i % 32) + 1) / 2 = i % 32 by omega] at hre him
    exact QuadraticAlgebra.ext hre him
  · intro z hr ho
    have lim : lowBase + 64 + 64 * dim1 ≤ Basis.tableBase := by decide
    have le : Basis.tableBase ≤ slot1_2L 64 := by decide
    refine (keep z hr ?_).trans (fr z hr (by omega))
    intro i hi j hj
    simp only [Transfer.address, lowCol1_2L]
    omega

/-! ### 5. `rebuild2L`, `stagedSetup2L`, `Challenges2L`, `Tables2L` -/

def rebuild2L : Fin 2 → XIR
  | 0 => .seq lower1_2L (build2L 0)
  | 1 => build2L 1

theorem rebuild2L_static (l : Fin 2) (t : Nat) :
    SafeStage (rebuild2L l) ∧ hasOut (rebuild2L l) = false ∧
    sizeIR (rebuild2L l) ≤ 156000 ∧ cost (rebuild2L l) t ≤ 1310000000 := by
  have simple (p : XIR) (wf : WF p) (nl : NoLoopT p) : SafeStage p :=
    ⟨wf, fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nl s⟩
  fin_cases l
  · obtain ⟨a, b, c, d, e⟩ := lower1_2L_static t
    obtain ⟨f, g, h, i, o⟩ := build2L_static 0 t
    refine ⟨simple _ ⟨a, f⟩ ⟨b, g⟩, by simp [rebuild2L, hasOut, c, h], ?_, ?_⟩
    · simp only [rebuild2L, sizeIR]; omega
    · simp only [rebuild2L, cost]; omega
  · obtain ⟨a, b, c, d, e⟩ := build2L_static 1 t
    dsimp only [rebuild2L]
    exact ⟨simple _ a b, c, by omega, by omega⟩

def stagedSetup2L (prepare : Fin 2 → XIR) (k : Fin 2) : XIR :=
  .seq (prepare k) (rebuild2L k)

def Challenges2L (l : Fin 2) (cs : Array (FE2 × FE2)) (M : Mem) : Prop :=
  cs.size = 5 ∧ ∀ j < 5,
    rdE2 M (challenge2L l j) = (cs[j]!).1.toE2 ∧
    rdE2 M (challenge2L l j + 2) = (cs[j]!).2.toE2

theorem challenges2L_frame {l : Fin 2} {cs : Array (FE2 × FE2)} {M N : Mem}
    (h : Challenges2L l cs M)
    (hf : ∀ z, regs ≤ z → z < RowFold.coeffBase → rd N z = rd M z) :
    Challenges2L l cs N := by
  refine ⟨h.1, fun j hj => ?_⟩
  have hb := challenge2L_bounds l (k := j) (by exact hj)
  have hcb : challenge2L l j + 4 ≤ RowFold.coeffBase := by
    unfold challenge2L RowFold.coeffBase; have := l.isLt; omega
  have h1 := h.2 j hj
  refine ⟨(rdE2_of_frame (hf _ hb.1 (by omega)) (hf _ (by omega) (by omega))).trans h1.1,
    (rdE2_of_frame (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))).trans h1.2⟩

def Tables2L (l : Fin 2) (cs : Array (FE2 × FE2)) (P : E2[X]) (M : Mem) : Prop :=
  Challenges2L l cs M ∧ Table2L l P M

theorem polynomial2L_eq (l : Fin 2) (lo hi : Nat → E2) :
    polynomial2L l lo hi = Basis.message (supplied2L l) (messageInput2L l lo hi) :=
  Basis.message_pad (by fin_cases l <;> decide) _

theorem polynomial_early2L (lo : Nat → E2) (p : Array FE2) :
    polynomial2L 0 lo (highE p) = full2L lo p := by
  rw [polynomial2L_eq]
  have hl : lowCount2L 0 = 11168 := rfl
  have hh : supplied2L 0 = 11168 + 5 := rfl
  simp only [hh, full2L]
  apply congrArg (Basis.message _)
  funext i
  simp only [messageInput2L, splitInput2L, hl]

theorem polynomial_last2L (lo : Nat → E2) (p : Array FE2) :
    polynomial2L 1 lo (highE p) = Basis.message 354 (highE p) := by
  rw [polynomial2L_eq]
  have h : messageInput2L 1 lo (highE p) = highE p := by
    funext i
    simp [messageInput2L, lowCount2L]
  rw [h]
  rfl

theorem build_tables2L (k : Fin 2) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {cs : Array (FE2 × FE2)} (ch : Challenges2L k cs s.M)
    (low : ∀ i < lowCount2L k, rdE2 s.M (lowBase + 2 * i) = lo i)
    (high : ∀ i < highCount2L k, rdE2 s.M (highBase2L k + 2 * i) = hi i) :
    let t := semXIR I (build2L k) s
    X.Inv t.M ∧ Tables2L k cs (polynomial2L k lo hi) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33 + 2^23 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv, tab, fr⟩ := build2L_sem k lo hi I s hs hz low high
  exact ⟨inv, ⟨challenges2L_frame ch (fun i a b => fr i a (.inl b)), tab⟩, fr⟩

theorem rebuild_last2L (cs : Array (FE2 × FE2)) (p : Array FE2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (ch : Challenges2L 1 cs s.M)
    (high : ∀ i < highCount2L 1, rdE2 s.M (highBase2L 1 + 2 * i) = highE p i) :
    let t := semXIR I (rebuild2L 1) s
    X.Inv t.M ∧ Tables2L 1 cs (Basis.message 354 (highE p)) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33 + 2^23 ≤ z) → rd t.M z = rd s.M z := by
  have h := build_tables2L 1 (fun _ => 0) (highE p) I s hs hz ch
    (by intro i hi; exact False.elim (Nat.not_lt_zero i hi)) high
  rw [polynomial_last2L] at h
  exact h

theorem rebuild_after_lower2L (cs : Array (FE2 × FE2)) (p : Array FE2) (T : Tup E2 5)
    (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (deg : DegLE (degree2L 1) T) (atMem : DecodedAt2L 1 T s.M)
    (ch : Challenges2L 0 cs s.M)
    (high : ∀ i < highCount2L 0, rdE2 s.M (highBase2L 0 + 2 * i) = highE p i) :
    let t := semXIR I (rebuild2L 0) s
    X.Inv t.M ∧ Tables2L 0 cs (full2L (interleaved2L bits1 T) p) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33 + 2^30 ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I lower1_2L s
  obtain ⟨inv, data, fr⟩ := lower1_2L_sem T I s hs hz deg atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  have coeff : RowFold.coeffBase ≤ lowBase := by decide
  have stop : slot1_2L 64 ≤ 2^33 + 2^30 := by decide
  have start : 2^33 + 2^30 ≤ highBase2L 0 := by decide
  have ch' : Challenges2L 0 cs a.M :=
    challenges2L_frame ch fun i h e => fr i h (.inl (e.trans_le coeff))
  have dim : lowCount2L 0 ≤ 32 * dim1 := by decide
  have high' : ∀ i < highCount2L 0, rdE2 a.M (highBase2L 0 + 2 * i) = highE p i := by
    have reg : regs ≤ 2^33 + 2^30 := by decide
    intro i hi
    exact (rdE2_of_frame (fr _ (by omega) (.inr (by omega)))
      (fr _ (by omega) (.inr (by omega)))).trans (high i hi)
  obtain ⟨ok, tb, keep⟩ := build_tables2L 0 (interleaved2L bits1 T) (highE p) I a inv size ch'
    (fun i hi => data i (hi.trans_le dim)) high'
  rw [polynomial_early2L] at tb
  rw [rebuild2L, semXIR_seq]
  refine ⟨ok, tb, fun z hr span => ?_⟩
  exact (keep z hr (by omega)).trans (fr z hr (by omega))

end
end Packed674.S2.Input2L
