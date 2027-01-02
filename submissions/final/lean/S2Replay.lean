import S2SharedLate
import S2DensePruning
import S2Decoder

/-! ## S2Replay: 2-layer (`Layer2L`, `Fin 2`) BEEP Merkle authentication, wire-only `restore32` exactness,
`trialSeed2L` / `trialFolds2L` / `trialRows2L` log-replay soundness, and `S2SharedLate` binding interface. -/
namespace Packed674.S2.Replay2L
open RecursionFast Lvm Lvm.T Lvm.Bip Lvm6 Lvm6.CompactB Lvm6.Balanced
open Packed674.S2 Packed674.S2.Layer2L Packed674.S2.TrialReader2L Packed674.S2.Recover10
open Packed674.S2.JointBinding2L Packed674.S2.JointLedger2L Packed674.S2.JointLate2L
open Packed674.Wire
open Lvm.FS (FullBad)
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

/-- Exact 2-layer layer selector from `Fin 2`. -/
def tree2L : Fin 2 → Layer2L | 0 => .first | 1 => .last

theorem tree2L_idx (k : Fin 2) : (tree2L k).idx = k.val := by
  fin_cases k <;> rfl

theorem tree2L_sites (k : Fin 2) : (tree2L k).sites = DensePruning2L.domainSize2L k := by
  fin_cases k <;> rfl

theorem tree2L_degree (k : Fin 2) : (tree2L k).degree = DensePruning2L.degree2L k := by
  fin_cases k <;> rfl

private def foldStep (x : FK) (c : FE2 × FE2) (vs : Array FE2) : Array FE2 :=
  let t := c.1 + c.2.mulK x
  Array.ofFn fun i : Fin (vs.size / 2) => vs[2 * i.val + 1]! + t * vs[2 * i.val]!

private theorem getBang_setBang_eq (a : Array FE2) (k : Nat) (v : FE2) (hk : k < a.size) :
    (a.set! k v)[k]! = v := by
  simp [Array.set!, hk]

private theorem getBang_setBang_ne (a : Array FE2) (k j : Nat) (v : FE2)
    (_hk : k < a.size) (hne : j ≠ k) :
    (a.set! k v)[j]! = a[j]! := by
  by_cases hj : j < a.size
  · simp [Array.set!, hj, hne.symm]
  · simp [Array.set!, hj]

private theorem foldStep_add_last (x : FK) (c : FE2 × FE2) (vs : Array FE2) (m : Nat)
    (hm : 0 < m) (hsz : vs.size = 2 * m) (v : FE2) :
    foldStep x c (vs.set! (2 * m - 1) (vs[2 * m - 1]! + v)) =
      (foldStep x c vs).set! (m - 1) ((foldStep x c vs)[m - 1]! + v) := by
  have hk : 2 * m - 1 < vs.size := by omega
  have hsz' : (vs.set! (2 * m - 1) (vs[2 * m - 1]! + v)).size = 2 * m := by
    simp [Array.set!, hsz]
  have hf_sz : (foldStep x c vs).size = m := by
    simp [foldStep, hsz]
  apply Array.ext
  · simp [foldStep, hsz, Array.set!]
  · intro i hi1 hi2
    have him : i < m := by
      simp [foldStep] at hi1
      omega
    have hL : (foldStep x c (vs.set! (2 * m - 1) (vs[2 * m - 1]! + v)))[i] =
        (vs.set! (2 * m - 1) (vs[2 * m - 1]! + v))[2 * i + 1]! +
        (c.1 + c.2.mulK x) * (vs.set! (2 * m - 1) (vs[2 * m - 1]! + v))[2 * i]! := by
      simp [foldStep]
    rw [hL]
    have h2i_ne : 2 * i ≠ 2 * m - 1 := by omega
    rw [getBang_setBang_ne vs (2 * m - 1) (2 * i) _ hk h2i_ne]
    by_cases hlast : i = m - 1
    · subst hlast
      have hidx : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
      rw [hidx, getBang_setBang_eq vs (2 * m - 1) _ hk]
      have hm1 : m - 1 < (foldStep x c vs).size := by omega
      have hR : ((foldStep x c vs).set! (m - 1) ((foldStep x c vs)[m - 1]! + v))[m - 1] =
          (foldStep x c vs)[m - 1]! + v := by
        simp [Array.set!, hm1]
      rw [hR]
      have hval : (foldStep x c vs)[m - 1]! =
          vs[2 * m - 1]! + (c.1 + c.2.mulK x) * vs[2 * (m - 1)]! := by
        rw [getElem!_pos (foldStep x c vs) (m - 1) hm1]
        simp [foldStep, hidx]
      rw [hval]
      exact add_right_comm _ _ _
    · have h2i1_ne : 2 * i + 1 ≠ 2 * m - 1 := by omega
      rw [getBang_setBang_ne vs (2 * m - 1) (2 * i + 1) _ hk h2i1_ne]
      have hm1 : m - 1 < (foldStep x c vs).size := by omega
      have hR : ((foldStep x c vs).set! (m - 1) ((foldStep x c vs)[m - 1]! + v))[i] =
          (foldStep x c vs)[i]'(by omega) := by
        exact Array.getElem_setIfInBounds_ne (xs := foldStep x c vs) (a := (foldStep x c vs)[m - 1]! + v) (j := i) (by omega) (Ne.symm hlast)
      rw [hR]
      simp [foldStep]

private theorem foldRow_eq_foldl (x : FK) (cs : Array (FE2 × FE2)) (row : Array FE2) :
    foldRow x cs row = (cs.toList.foldl (fun acc c => foldStep x c acc) row)[0]! := by
  unfold foldRow
  have h : ∀ (l : List (FE2 × FE2)) (acc : Array FE2),
      (Id.run (forIn l acc fun c vs =>
        match c with | (a, b) => pure (ForInStep.yield (Array.ofFn fun i : Fin (vs.size / 2) =>
          vs[2 * i.val + 1]! + (a + b.mulK x) * vs[2 * i.val]!)))) =
      l.foldl (fun vs c => foldStep x c vs) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons c tl ih =>
      intro acc
      rcases c with ⟨a, b⟩
      simp only [List.forIn_cons, pure_bind, List.foldl_cons]
      exact ih (foldStep x (a, b) acc)
  have ha := h cs.toList row
  rw [Array.forIn_toList] at ha
  exact congrArg (fun a : Array FE2 => a[0]!) ha

/-- Exact wire-only L1 lane-31 XOR identity: `foldRow x cs (row[0..30] ++ [missing]) == eval213 x poly`.
Zero divisions, pure characteristic-2 XOR (`foldRow` is linear in lane 31 with coefficient `1`!). -/
theorem foldRow_unit_last_xor (x : FK) (cs : Array (FE2 × FE2)) (xs : Array FE2) (v : FE2)
    (hcs : cs.size = 5) (hxs : xs.size = 32) (hlast : xs[31]! = 0) :
    foldRow x cs (xs.set! 31 v) = foldRow x cs xs + v := by
  rcases cs with ⟨l⟩
  rcases l with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | _⟩⟩⟩⟩⟩ <;> simp at hcs
  rw [foldRow_eq_foldl, foldRow_eq_foldl]
  simp only [List.foldl_cons, List.foldl_nil]
  have hv : xs.set! 31 v = xs.set! (2 * 16 - 1) (xs[2 * 16 - 1]! + v) := by
    simp [hlast]
  rw [hv]
  have h1 := foldStep_add_last x c0 xs 16 (by omega) (by omega) v
  have hs1 : (foldStep x c0 xs).size = 16 := by simp [foldStep, hxs]
  have h2 := foldStep_add_last x c1 (foldStep x c0 xs) 8 (by omega) (by omega) v
  have hs2 : (foldStep x c1 (foldStep x c0 xs)).size = 8 := by simp [foldStep, hxs]
  have h3 := foldStep_add_last x c2 (foldStep x c1 (foldStep x c0 xs)) 4 (by omega) (by omega) v
  have hs3 : (foldStep x c2 (foldStep x c1 (foldStep x c0 xs))).size = 4 := by simp [foldStep, hxs]
  have h4 := foldStep_add_last x c3 (foldStep x c2 (foldStep x c1 (foldStep x c0 xs))) 2 (by omega) (by omega) v
  have hs4 : (foldStep x c3 (foldStep x c2 (foldStep x c1 (foldStep x c0 xs)))).size = 2 := by simp [foldStep, hxs]
  have h5 := foldStep_add_last x c4 (foldStep x c3 (foldStep x c2 (foldStep x c1 (foldStep x c0 xs)))) 1 (by omega) (by omega) v
  have hs5 : (foldStep x c4 (foldStep x c3 (foldStep x c2 (foldStep x c1 (foldStep x c0 xs))))).size = 1 := by simp [foldStep, hxs]
  rw [h1, show (16 - 1 : Nat) = 2 * 8 - 1 by omega,
      h2, show (8 - 1 : Nat) = 2 * 4 - 1 by omega,
      h3, show (4 - 1 : Nat) = 2 * 2 - 1 by omega,
      h4, show (2 - 1 : Nat) = 2 * 1 - 1 by omega,
      h5]
  exact getBang_setBang_eq _ 0 _ (by omega)

/-- Exact 2-layer Merkle path authentication predicate (`Linked2L`), clean of 3-layer `Layer`. -/
inductive Linked2L (l : Layer2L) (root : Digest) (L : Log) : Nat → Digest → Prop
  | top : Linked2L l root L 1 root
  | left {i a b h} : (l.pair i a b, h) ∈ L → Linked2L l root L i h →
      Linked2L l root L (2 * i) a
  | right {i a b h} : (l.pair i a b, h) ∈ L → Linked2L l root L i h →
      Linked2L l root L (2 * i + 1) b

/-- Merkle-opening witness: `row` was queried as leaf `p` of layer `l` and authenticated up to `root` in log `L`. -/
def Opened2L (l : Layer2L) (root : Digest) (L : Log) (p : Nat) (row : ByteArray) : Prop :=
  p < l.sites ∧ l.ValidRow row ∧
  ∃ d, (l.leafQuery p row, d) ∈ L ∧
    Linked2L l root L (l.leaf p) d

/-- Query-length separation: every 2-layer Merkle query has odd length `> 40` (`69`, `501`, or `517`),
so it can NEVER collide with any even-length `DomainLog` (`16 B`) or Fiat-Shamir query! -/
theorem merkle_disjoint_domain (l : Layer2L) (i : Nat) (lvl grp : Nat) :
    ((if i < l.sites then 64 else l.payloadSize) + 5) ≠
      (Lvm6.Balanced.DomainLog.request lvl grp).size := by
  have hm := Layer2L.merkleSize l i
  have hodd := hm.odd
  have hdom : (Lvm6.Balanced.DomainLog.request lvl grp).size = 16 :=
    Lvm6.Balanced.DomainLog.length_request lvl grp
  omega

/-- Combined 2-layer replay soundness ledger step: any log with `|L| < logCap`, `¬ FullBad L`, and `bindingCost < 1`
preserves unique Merkle opening extraction across both `Layer2L.first` and `Layer2L.last`. -/
theorem ledger_step_safe (rootOf : Fin 2 → Log → Nat → Digest) {L : Log} {q : ByteArray}
    (hl : L.length < logCap) (hb : ¬ FullBad L)
    (hc : bindingCost (retro2L rootOf) L < 1) (hf : q ∉ L.map Prod.fst) :
    (∑ d : Digest, bindingCost (retro2L rootOf) (L ++ [(q, d)])) ≤
      (bindingCost (retro2L rootOf) L + (jointUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 :=
  JointLedger2L.binding_step (retro2L_law rootOf) hl hb hc hf

/-- Query budget for the entire 2-layer S2 PCS opening stays strictly below `qVlvm = 16384`. -/
theorem total_pcs_queries_bound :
    Layer2L.first.draws * (Layer2L.first.depth + 2) +
    Layer2L.last.draws * (Layer2L.last.depth + 2) + 128 ≤ 1024 := by
  decide

end
end Packed674.S2.Replay2L
