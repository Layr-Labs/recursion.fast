import Lvm6Inner4XFront

namespace Packed674.JointInner.Front
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary
open Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

/-- Both projections scan the same log. Only proof-relative addresses move.
    The leading five tape words contain the statement and proof length. -/
def logWord : Nat := 5 + 225256 / 8

def shift (right : Bool) : Nat := if right then 95808 / 8 else 1

def original (right : Bool) := if right then msgsLeaf4 else msgsPure4

def relocate (right : Bool) (m : Nat × Nat) := (8 * shift right + m.1, m.2)

def messages (right : Bool) := (original right).map (relocate right)

def message (right : Bool) (i : Nat) := (messages right).getD (i - 1) (0, 0)

def count (right : Bool) := if right then nChLeaf4 else nChPure4

def table (right : Bool) := tab4 (message right) (count right)

def cap (right : Bool) (level : Nat) :=
  shift right + if right then capW4Leaf level else capW4Pure level

def fill (right : Bool) :=
  if right then fillIR4 745 799 (shift right + 6641) (shift right + 12146)
  else fillIR4 405 459 (shift right + 2381) (shift right + 7940)

def front (right : Bool) : XIR :=
  .seq (idxIR4 bX4 logWord)
    (.seq (chainIR logWord (count right) (table right) sd6)
      (.seq (read4IR bX4 logWord (cap right 0) (wB4 0) 22 (if right then 768 else 784))
        (.seq (read4IR bX4 logWord (cap right 1) (wB4 1) 20 512) (fill right))))

theorem offsets : cap false 0 = 111 ∧ cap false 1 = 2396 ∧
    cap true 0 = 12084 ∧ cap true 1 = 18631 ∧
    5 + shift false + pzPure4 / 8 = 5 + shift true ∧
    5 + shift true + pzLeaf4 / 8 = logWord := by decide

theorem wf (right : Bool) : WF (front right) := by
  refine ⟨wf_idxIR4 .., wf_chainIR _ _ _ wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide)),
    wf_read4IR .., wf_read4IR .., ?_⟩
  cases right <;> exact ⟨wf_cpsIR _, wf_tcpMemIR .., wf_tcpMemIR ..⟩

-- The scanner uses the full packet length even when a component is short.
private theorem tape_pL_le_div5 {pL : ℕ} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size + 7) / 8 = pL) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ((extractorInput c π L).toArray.getD pL 0).toNat ≤ (extractorInput c π L).length / 5 := by
  have hlog : 5 * L.length ≤ (extractorInput c π L).length := by
    have := length_logEntries L
    rw [tape_eq]; simp only [List.length_append, logWords, List.length_cons]; omega
  have hlen : (extractorInput c π L).toArray.getD pL 0 = toWord L.length := by
    rw [← hs, getD_toArray, tape_eq, logWords]
    have hpre : 5 + (π.size + 7) / 8 = ((packBytes c.toList ++ [toWord π.size]) ++ packBytes π.data.toList).length := by
      simp [packBytes_length, Array.length_toList, ByteArray.size_data]; omega
    rw [hpre]
    exact getD_append_length _ _ _
  rw [hlen, toNat_toWord (by omega)]; omega

theorem safe (right : Bool) (c : Digest) (π : Proof) (L : Log) (hs : π.size = 225256)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length (front right) := by
  have pos : 5 + (π.size + 7) / 8 = logWord := by rw [hs]; decide
  refine .seq (safe_idxIR4 (bX := bX4) (pL := logWord) (by decide) (tape_pL_le_div5 c π L pos ht))
    (.seq (safe_chainIR c π L pos hq ht (count right) (table right)
        (by simp [sd6, NoLoopT]) wf_sd6 (nw_sd6 _ (by decide) (by decide) (by decide)))
      (.seq (safe_of_noLoopT (noLoopT_read4IR ..))
        (.seq (safe_of_noLoopT (noLoopT_read4IR ..)) ?_)))
  cases right <;> exact .seq (safe_of_noLoopT (noLoopT_cpsIR _))
    (.seq (safe_of_noLoopT (noLoopT_tcpMemIR ..)) (safe_of_noLoopT (noLoopT_tcpMemIR ..)))

end Packed674.JointInner.Front
