-- Modified by the submitting authors to recalculate hit bounds for two commitments.
-- MCHG cap form, controls of the off-potential hit-step cap (HM1 item 2). The definitions and lemmas (`mchgHitCap`,
-- `chernoffPhi2`, `prob_boundedCount_gt_le2`, `hitActive`, `BadHitK`, `prob_badHitK_le`, `mchgHits_le_hitCap`) live
-- in `BipartiteMerkle.lean` §5b, where `BadHitK` is the fourth disjunct of `BadOff`.
-- * controls `hitActive_ctl`, `badHitK_ctl` (with `mchgHits_le_length`, `mchgHits_toyHitLog`)
import BipartiteMerkle

set_option autoImplicit false

namespace Lvm.Bip

open RecursionFast Lvm6.Params17BS Lvm6.Whir
open Multiproof.TruncatedMerkle (satisfying mem_satisfying card_filter_mem_le)
open scoped NNReal

/-! ## Controls -/

/-- A toy log with one hit step at the truncated `(tree 0, depth 16)` (`231` bits): two node queries at `(0, 16, 0)`
(distinct children, so distinct queries) whose answers differ only in byte `24`, which `trimMchg 231` clears. -/
def toyHitLog : Log :=
  let z : Digest := Vector.replicate 32 0
  let z1 : Digest := Vector.ofFn fun k => if k.val = 0 then 1 else 0
  let a2 : Digest := Vector.ofFn fun k => if k.val = 24 then 1 else 0
  [(pathQueryMchg 0 16 0 z z 0, z), (pathQueryMchg 0 16 0 z1 z 0, a2)]

/-- `hitActive` control: a node query at `(0, 16)` is active at `(0, 16)` on a short log, not at `(0, 17)`. -/
theorem hitActive_ctl :
    hitActive 0 16 [] (pathQueryMchg 0 16 0 (Vector.replicate 32 0) (Vector.replicate 32 0) 0) ∧
    ¬ hitActive 0 17 [] (pathQueryMchg 0 16 0 (Vector.replicate 32 0) (Vector.replicate 32 0) 0) := by
  have hm := mchgMeta_pathQueryMchg (tree := 0) (d := 16) (j := 0) (by decide) (by decide) (by decide)
    (Vector.replicate 32 0) (Vector.replicate 32 0) 0
  refine ⟨⟨by simp [logCap], true, 0, hm⟩, ?_⟩
  rintro ⟨_, _, _, hm'⟩
  rw [hm] at hm'; simp at hm'

/-- Hit steps never exceed the log length. -/
theorem mchgHits_le_length (tree d : ℕ) (L : Log) : mchgHits tree d L ≤ L.length := by
  classical
  unfold mchgHits mchgHitIndices
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

theorem mchgHits_toyHitLog : mchgHits 0 16 toyHitLog = 1 := by
  set z : Digest := Vector.replicate 32 0
  set z1 : Digest := Vector.ofFn fun k => if k.val = 0 then 1 else 0
  set a2 : Digest := Vector.ofFn fun k => if k.val = 24 then 1 else 0
  have hm : ∀ c : Digest, mchgMeta (pathQueryMchg 0 16 0 c z 0) = some (true, 0, 16, 0, 231) := fun c =>
    mchgMeta_pathQueryMchg (tree := 0) (d := 16) (j := 0) (by decide) (by decide) (by decide) c z 0
  have hb : mchgBits 0 16 = 231 := by decide
  have htrim : trimMchg 231 a2 = trimMchg 231 z := by
    ext i hi
    by_cases h : i = 24
    · subst h; simp [z, a2, trimMchg, clearedMchg]
    · simp [z, a2, trimMchg, h]
  have hL : toyHitLog = [] ++ [(pathQueryMchg 0 16 0 z z 0, z)] ++ [(pathQueryMchg 0 16 0 z1 z 0, a2)] := rfl
  rw [hL, mchgHits_snoc, mchgHits_snoc, mchgHits_nil]
  have h1 : ¬ isMchgHitAt [] 0 16 (pathQueryMchg 0 16 0 z z 0) z := by
    rintro ⟨_, _, _, hmem⟩; simp [exposedMchg] at hmem
  have h2 : isMchgHitAt [(pathQueryMchg 0 16 0 z z 0, z)] 0 16 (pathQueryMchg 0 16 0 z1 z 0) a2 := by
    refine ⟨true, 0, by rw [hm, hb], ?_⟩
    rw [hb, htrim]
    unfold exposedMchg
    refine Finset.mem_union_left _ ?_
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(pathQueryMchg 0 16 0 z z 0, z), ?_, by rw [hb]⟩
    simp [hm]
  simp [h1, h2]

/-- `BadHitK` controls: `toyHitLog` has one hit step at `(0, 16)`, so `BadHitKAt` with cap `0` holds on it, while
`BadHitK` (cap `953` there, a `231`-bit depth) holds neither on it nor on the empty log. -/
theorem badHitK_ctl :
    (0, 16) ∈ mchgTruncDepths ∧ mchgHits 0 16 toyHitLog = 1 ∧
    BadHitKAt (fun _ => 0) toyHitLog ∧ ¬ BadHitK toyHitLog ∧ ¬ BadHitK [] := by
  have hmem : (0, 16) ∈ mchgTruncDepths := by decide +kernel
  have hlen : toyHitLog.length ≤ logCap := by simp [toyHitLog, logCap]
  have hcap : ∀ b, 185 ≤ mchgHitCap b := fun b => by unfold mchgHitCap; exact Nat.le_add_left _ _
  refine ⟨hmem, mchgHits_toyHitLog, ⟨(0, 16), hmem, ?_⟩, ?_, ?_⟩
  · show 0 < boundedCount _ _ logCap toyHitLog
    rw [boundedCount_hitActive_eq hlen, mchgHits_toyHitLog]; exact Nat.one_pos
  · rintro ⟨p, _, hlt⟩
    rw [boundedCount_hitActive_eq hlen] at hlt
    have h1 : mchgHits p.1 p.2 toyHitLog ≤ 2 := mchgHits_le_length p.1 p.2 toyHitLog
    have h2 := hcap (mchgBits p.1 p.2)
    omega
  · rintro ⟨p, _, hlt⟩
    rw [boundedCount_nil] at hlt; omega

/-- The active truncation set includes both terminal depths and excludes tree 2. -/
theorem stepHHitDomain :
    (0,23) ∈ mchgTruncDepths ∧ (1,22) ∈ mchgTruncDepths ∧
    (mchgTruncDepths.filter (fun p => p.1 == 0)).length = 17 ∧
    (mchgTruncDepths.filter (fun p => p.1 == 1)).length = 11 ∧
    (mchgTruncDepths.filter (fun p => p.1 == 2)).length = 0 := by decide +kernel

end Lvm.Bip
