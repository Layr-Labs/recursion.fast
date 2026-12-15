-- New for lvm6 (Strike 2B): zero-midstate `TreeOkG` (`D = 24, S = 1`, slots `0..7`) implies WP S's `TreeOkAt`.
import Lvm6KStmt

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.KeccakGkr (roundsFrom roundsFrom_succ laneWord keccakF_eq)
open RecursionFast RecursionFast.Keccak

/-! ## Proof helpers -/

theorem roundsFrom_addT (s a b : ℕ) (h : s + a + b ≤ 24) (x : KeccakState) :
    roundsFrom (s + a) b (roundsFrom s a x) = roundsFrom s (a + b) x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [roundsFrom_succ (by omega), show a + (b + 1) = (a + b) + 1 by omega,
      roundsFrom_succ (by omega), ih (by omega), Nat.add_assoc]

theorem keccakF_eq_roundsFrom24T (a : KeccakState) : keccakF1600 a = roundsFrom 0 24 a := by
  rw [keccakF_eq, show (12 : ℕ) = 0 + 12 by rfl, roundsFrom_addT 0 12 12 (by norm_num)]

theorem inTree_eq_rowIn (k : ℕ) (q : Stack) (x : ℕ) : inTree (k + 1) q x = rowIn k q x := by
  have e0 : wordsAt (k + 1) q x 0 = fun m ↦ slot k q x m := by
    funext j; simp only [wordsAt, slot, Nat.zero_add]
  have e4 : wordsAt (k + 1) q x 4 = fun m ↦ slot k q x (4 + m) := funext fun j ↦ rfl
  rw [inTree, rowIn, Nat.add_sub_cancel, e0, e4]

/-- Row `x`'s output lane is a lane of `keccakF` of its input (zero-midstate `D = 24, S = 1`). -/
theorem outW_eq (k : ℕ) (q : Stack) (x m : ℕ) :
    K.lane (outW (k + 1) q x m) = rowOut k q x m := by
  rw [outW, ← keccakF_eq_roundsFrom24T, Lvm.KSponge.keccakF1600_eq, inTree_eq_rowIn]
  rfl

/-! ## The statements -/

/-- **`TreeOkG` implies WP S's `TreeOkAt`.** -/
theorem treeOkG_treeOkAt : TreeOkGStmt := by
  intro k q h ht
  have hk : 2 ^ (k + 1 - 1) = 2 ^ k := by rw [Nat.add_sub_cancel]
  refine ⟨fun r h1 hr m hm ↦ ?_, fun r hr m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [slot, ht.wl r h1 (hk ▸ hr) m hm, outW_eq]
  · rw [slot, ht.wr r (hk ▸ hr) m hm, outW_eq]
  · rw [slot, zero_add, ht.root m hm]
    rfl

/-- **Tree soundness for `TreeOkG`** (S's `TreeOkAt.sound` after `treeOkG_treeOkAt`). -/
theorem treeOkG_sound {k : ℕ} {q : Stack} {h : Digest} (ht : TreeOkG (k + 1) q h) :
    dataRoot (blocksOfAt k q) = h :=
  TreeOkAt.sound k (treeOkG_treeOkAt k q h ht)

end Lvm6.K
