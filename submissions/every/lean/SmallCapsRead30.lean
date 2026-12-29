import Lvm6XExt
import LvmXDecCost
import LvmXKeccak
import ShortFrontRecoverSlot

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 900000

namespace Multiproof.SmallCaps
open RecursionFast RecursionFast.Keccak Lvm Lvm.X Lvm6 Lvm6.X
open ShortFrontAligned (recoverWord restoredValue)

/- The output reads the original input tape. The two compact fields must be
   reconstructed there too. The size test leaves the fallback completely untouched. -/
def useHeader30 (I : Array Word) : Prop :=
  I.getD 4 0 < 96929 ∧ restoredValue I 1 1 < 2

instance (I : Array Word) : Decidable (useHeader30 I) := by unfold useHeader30; infer_instance

def dst30 (b : Bool) : Nat := if b then rB6 else 216
def pos30 (b : Bool) : Nat := if b then 6 else 7
def value30 (I : Array Word) (b : Bool) : Word :=
  if useHeader30 I then (if b then restoredValue I 1 1 else toWord 131072)
  else I.getD (pos30 b) 0

def lt30 (n : Word) : XIR := .blk [.const 204 n, .op .ltu 204 rE 204]

def synth30 (b : Bool) : XIR :=
  if b then .blk [.op .and rB6 rE rE] else .blk [.const 216 (toWord 131072)]

def read30 (b : Bool) : XIR :=
  let orig := readAt (dst30 b) (pos30 b)
  .seq (readAt rE 4) (.seq (lt30 96929)
    (.ite 204 (.seq (recoverWord 1 1 rE) (.seq (lt30 2) (.ite 204 (synth30 b) orig))) orig))

theorem read30_wf (b : Bool) : WF (read30 b) := by
  cases b <;> simp +decide [read30, dst30, pos30, lt30, synth30, readAt, WF, rA, rB6, rE,
    ShortFrontAligned.recoverWord_wf 1 1 _ (by decide : 4 ≤ 202)]

theorem read30_lo (b : Bool) : Lo (read30 b) := by
  have hr : Lo (recoverWord 1 1 rE) := by
    simp +decide [recoverWord, ShortFrontAligned.joinedWord, ShortFrontAligned.maskWord,
      ShortFrontAligned.alignPair, ShortFrontAligned.rDenseTmp, ShortFrontAligned.rDenseAux, readAt,
      Lo, rA, rE]
  cases b <;> simp +decide [read30, dst30, pos30, lt30, synth30, readAt, Lo, rA, rB6, rE] <;> exact hr

theorem read30_noLoop (b : Bool) : NoLoopT (read30 b) := by
  cases b <;> simp [read30, lt30, synth30, readAt, NoLoopT, ShortFrontAligned.recoverWord_noLoop]

theorem read30_outs (b : Bool) (t : Nat) : outs (read30 b) t = 0 := by
  cases b <;> rfl

theorem read30_size (b : Bool) : sizeIR (read30 b) ≤ 96 := by cases b <;> decide

theorem lt30_sem (I : Array Word) (s : St) (hs : Inv s.M) (n : Word) :
    rd (semXIR I (lt30 n) s).M 204 = (if rd s.M rE < n then 1 else 0) ∧
    rd (semXIR I (lt30 n) s).M rE = rd s.M rE := by
  have h : 256 ≤ s.M.size := hs.1
  simp (disch := first | decide | (simp only [size_set, rE]; omega)) only
    [lt30, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run, rd_set_ne, rd_set_self, XOp.eval]
  <;> simp only [rd_set_self (show 204 < s.M.size by omega), and_true]

theorem synth30_sem (I : Array Word) (s : St) (hs : Inv s.M) (b : Bool) :
    rd (semXIR I (synth30 b) s).M (dst30 b) = (if b then rd s.M rE else toWord 131072) := by
  have h : 256 ≤ s.M.size := hs.1
  cases b <;> simp (disch := first | decide | omega)
    [synth30, dst30, rB6, semXIR, runPrims, Prim.run, rd_set_self, XOp.eval]

theorem read30_sem (I : Array Word) (s : St) (hs : Inv s.M) (b : Bool) :
    rd (semXIR I (read30 b) s).M (dst30 b) = value30 I b ∧
    (∀ y, regs ≤ y → rd (semXIR I (read30 b) s).M y = rd s.M y) ∧
    (semXIR I (read30 b) s).o = s.o := by
  refine ⟨?_, hframe I _ s (read30_lo b), sem_o I _ s (by cases b <;> rfl)⟩
  let u := semXIR I (readAt rE 4) s
  let v := semXIR I (lt30 96929) u
  let t := semXIR I (recoverWord 1 1 rE) v
  let w := semXIR I (lt30 2) t
  have hu : Inv u.M := inv_sem I (by simp +decide [WF, readAt, rA, rE] : WF (readAt rE 4)) hs
  have hv : Inv v.M := inv_sem I (by simp +decide [WF, lt30] : WF (lt30 96929)) hu
  have ht : Inv t.M := inv_sem I (ShortFrontAligned.recoverWord_wf _ _ _ (by decide : 4 ≤ rE)) hv
  have hw : Inv w.M := inv_sem I (by simp +decide [WF, lt30] : WF (lt30 2)) ht
  have len : rd u.M rE = I.getD 4 0 :=
    (readAt_sem I s hs rE 4 (by decide) (by decide) (by decide) (by decide)).1
  have tag : rd t.M rE = restoredValue I 1 1 :=
    ShortFrontAligned.recoverWord_reads I v 1 1 hv (by decide)
  have first : rd v.M 204 = if I.getD 4 0 < 96929 then 1 else 0 := by
    rw [show rd v.M 204 = _ from (lt30_sem I u hu 96929).1, len]
  have second : rd w.M 204 = if restoredValue I 1 1 < 2 then 1 else 0 := by
    rw [show rd w.M 204 = _ from (lt30_sem I t ht 2).1, tag]
  have saved : rd w.M rE = restoredValue I 1 1 := (lt30_sem I t ht 2).2.trans tag
  have orig (a : St) (ha : Inv a.M) :=
    (readAt_sem I a ha (dst30 b) (pos30 b) (by cases b <;> decide) (by cases b <;> decide)
      (by cases b <;> decide) (by cases b <;> decide)).1
  simp only [read30, semXIR_seq, semXIR_ite]
  by_cases ca : I.getD 4 0 < 96929
  · rw [if_pos ca] at first
    rw [if_neg (show rd v.M 204 ≠ 0 from first ▸ (by decide : (1 : Word) ≠ 0))]
    by_cases cb : restoredValue I 1 1 < 2
    · rw [if_pos cb] at second
      have ne : rd w.M 204 ≠ 0 := by rw [second]; decide
      rw [if_neg ne, synth30_sem I w hw, saved, value30, if_pos (show useHeader30 I from ⟨ca,cb⟩)]
    · rw [if_neg cb] at second
      rw [if_pos second, orig w hw, value30, if_neg (show ¬useHeader30 I from fun h => cb h.2)]
  · rw [if_neg ca] at first
    rw [if_pos first, orig v hv, value30, if_neg (show ¬useHeader30 I from fun h => ca h.1)]

end Multiproof.SmallCaps
