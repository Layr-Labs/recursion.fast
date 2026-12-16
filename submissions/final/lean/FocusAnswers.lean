import FocusRecovery
namespace Lvm6.FocusWire.Frozen
open Lvm Lvm.FS Lvm.FS.Scheme Lvm6.CompactB Lvm.Bip.FocusTail
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound VerifierProgram Lvm.E2V Lvm6 Lvm6.Params17BS
open RecursionFast (Log Digest logCap)
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def committedWord (S : Scheme) (C : Log) (t : ℕ) (ci : CapI) (root : RecursionFast.Digest) :
    LeanVM.Protocol.Compile.Word :=
  fun p => S.padRow ci ((readRow C t (p % 2^ci.ht) root).getD [])

theorem committed_shape (S : Scheme) (C : Log) (t : ℕ) (ci : CapI) (root : RecursionFast.Digest) :
    WellShaped ci.wd (committedWord S C t ci root) := fun _ => S.length_padRow _ _

/-- The supplied draw prefixes are indexed by blocks of positions. We
use the draw snapshot for the block and the root from the commit prefix. -/
theorem answers (S : Scheme) (C : Log) (t : ℕ) (ci : CapI) (roots pin : Pins)
    (L : Log) (hl : L.length ≤ logCap) (safe : ¬failed (pathLabel roots) pin L)
    (ht : t < 3) (height : ci.ht = 26-t)
    (h : List Ev) (com : (commits h)[t]? =
      some (ci.ht,ci.wd,committedWord S C t ci (pin C t)))
    (σs : List Whir.Snap) (ps : List ℕ) (rows : List (List K)) (len : rows.length = ps.length)
    (trace : ∀ r (hr : r < ps.length), ∃ (B D : Log) (a : Prefix),
      L = C ++ B ++ D ∧
      σs[r / mchgDrawC t]? = some (snapshot (C ++ B)) ∧
      a.position = ps[r] % 2^ci.ht ∧ a.current = pin C t ∧ a.current = roots (C ++ B ++ D.take 1) t ∧
      Sample (C ++ B) D t a.position ∧ PrefixOk L t (26-t) 256 (26-t) a ∧
      rows.getD r [] = S.padRow ci a.row.data.toList) :
    Whir.AnsOK h σs t ps rows := by
  refine ⟨_,_,_,com,len,?_⟩
  intro r hr
  obtain ⟨B,D,a,eq,snap,pos,commit,ann,sample,opening,row⟩ := trace r hr
  subst L
  rw [snap]
  intro clean
  have hp : a.position < 2^(26-t) := by rw [pos,← height];exact Nat.mod_lt _ (by positivity)
  have got := sampled_row ht hl safe hp sample (by rwa [pos]) commit ann opening
  rw [row]
  unfold committedWord
  rw [Nat.mod_mod,← pos,← commit,got]
  rfl
#print axioms answers
end Lvm6.FocusWire.Frozen
