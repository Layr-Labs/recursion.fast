import FocusMask
namespace Lvm6.FocusWire.Frozen
open Lvm Lvm.FS Lvm.FS.Scheme Lvm6.CompactB Lvm.Bip.FocusTail
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound VerifierProgram Lvm.E2V Lvm6 Lvm6.Params17BS
open RecursionFast (Log logCap OProg prob prob_mono)
open scoped NNReal
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def indexedWord (S : Scheme) (m : Index) (t : ℕ) (ci : CapI) (root : RecursionFast.Digest) :
    LeanVM.Protocol.Compile.Word :=
  fun p => S.padRow ci ((indexedRow m t (p % 2^ci.ht) root).getD [])

theorem indexed_word (S : Scheme) (C : Log) (t : ℕ) (ci : CapI) (root : RecursionFast.Digest) :
    indexedWord S (buildIndex C) t ci root = committedWord S C t ci root := by
  funext p
  simp only [indexedWord,committedWord,indexed_row]

/-- One event covers every snapshot and batch, including batches selected
after seeing the log. Both root-selection functions are fixed in advance. -/
structure OpeningGuarantee (roots pin : Pins) (L : Log) : Prop where
  snapshots : ∀ P D : Log, L = P ++ D → ∀ h, Whir.SnapOK h (snapshot P)
  batches : ∀ (S : Scheme) (C : Log) (t : ℕ) (ci : CapI),
    t < 3 → ci.ht = 26-t → ∀ h : List Ev, (commits h)[t]? =
      some (ci.ht,ci.wd,indexedWord S (buildIndex C) t ci (pin C t)) →
    ∀ (σs : List Whir.Snap) (ps : List ℕ) (out : List Prefix)
    (front : ByteArray) (co omitted : ℕ) (restore : ℕ → ℕ → ByteArray → ByteArray)
    (r r' : Reader),
    (openCompressed t (26-t) (26-t) 256 0 omitted restore ps r).runLog L =
      some (some (out,r')) →
    readField front co 32 = some (Lvm.digestBytes (pin C t)) →
    (∀ a ∈ out, a.position < 2^(26-t) ∧
      capHitFront front co (26-t) 0 a.position a.current = true) →
    (∀ i (hi : i < ps.length), ∃ B D : Log,
      L = C ++ B ++ D ∧ σs[i / mchgDrawC t]? = some (snapshot (C ++ B)) ∧
      pin C t = roots (C ++ B ++ D.take 1) t ∧ Sample (C ++ B) D t ps[i]) →
    Whir.AnsOK h σs t ps (decodedRows S ci out)

theorem all_openings {roots pin : Pins} {L : Log} (size : L.length ≤ logCap)
    (ok : ¬failed (pathLabel roots) pin L) : OpeningGuarantee roots pin L := by
  constructor
  · intro P D eq
    subst L
    exact snapshot_prefix size (lt_of_not_ge fun h => ok (.inr (.inr (.inr (.inr h)))))
  · intro S C t ci ht height h com
    rw [indexed_word] at com
    exact compressed_answers S C t ci roots pin L size ok ht height h com

theorem opening_security (roots pin : Pins) {α : Type} (G : OProg α) (n : ℕ)
    (hG : ∀ H, (G.queries H).length ≤ n) (hn : n ≤ logCap) :
    prob (fun _ L => L.length ≤ logCap ∧ ¬OpeningGuarantee roots pin L) G [] ≤
      (n : ℝ≥0) * (2047 / 2^139) := by
  refine le_trans (prob_mono ?_ G []) (oracle_bound (pathLabel roots) pin G n hG hn)
  intro _ L bad
  exact Classical.byContradiction fun ok => bad.2 (all_openings bad.1 ok)
#print axioms opening_security
end Lvm6.FocusWire.Frozen
