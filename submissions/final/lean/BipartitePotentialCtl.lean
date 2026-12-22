-- `rootAmb` / `ratioMchg` controls of the mean-charging potential (moved out of `BipartitePotential`): the toy
-- `twoVersion_ctl` log over a height-1 cap of tree `0`. This tree's leaf queries carry a `24 B` zero prefix
-- (`mchgLeafPad 0 = 24`), so the toy's rows are read after it: the second child label differs in byte `25`
-- (kept at `31 B`; byte `24` is the cleared one) and `ctlScheme` decodes a word from its block's second byte.
import BipartitePotential

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Lvm.Bip

open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying projCount projCount_eq)
open Lvm6.Params17BS
open Lvm6.Whir (Snap AnsOK AReachθ SnapOKθ Amb ASpecAt ASpecFam mchgX mchgM mchgEps1 mchgEps2 drawDig)
open scoped NNReal

section Controls
section RootAmbCtl
open Lvm6.Whir (Snap Amb SnapOKθ)
/-- `rootAmb` nonzero control (proof-phase exit condition 1): a commitment of height `1` with root `r` over the
`twoVersion_ctl` log, frozen after the whole log. Position `0` has two reachable rows (the canonical node entry and
the later hit-step entry), position `1` has only its committed row; so if `S.padRow` keeps the two entries' rows
apart, exactly one position is ambiguous and there is exactly one excess row: `rootAmb = (1, 1)`. -/
theorem rootAmb_ctl_twoVersion (S : Scheme) (r : Digest) (wd : ℕ) :
    let z : Digest := Vector.replicate 32 0
    let z1 : Digest := Vector.ofFn fun k => if k.val = 25 then 1 else 0
    let a2 : Digest := Vector.ofFn fun k => if k.val = 24 then 1 else 0
    let L : Log := [(pathQueryMchg 0 1 0 z z 0, z), (toyRootQ, r), (pathQueryMchg 0 1 0 z1 z 0, a2)]
    let ci : CapI := ⟨1, wd, 0, [r]⟩
    S.padRow ci ((qb (pathQueryMchg 0 1 0 z z 0)).drop (mchgLeafPad 0)) ≠
      S.padRow ci ((qb (pathQueryMchg 0 1 0 z1 z 0)).drop (mchgLeafPad 0)) →
      rootAmb S L [ci] [3] 0 = (1, 1) := by
  intro z z1 a2 L ci hsep
  set q1 := pathQueryMchg 0 1 0 z z 0
  set q3 := pathQueryMchg 0 1 0 z1 z 0
  have hm1 : ∀ c : Digest, mchgMeta (pathQueryMchg 0 1 0 c z 0) = some (true, 0, 1, 0, 248) := fun c =>
    mchgMeta_pathQueryMchg (tree := 0) (d := 1) (j := 0) (by decide) (by decide) (by decide) c z 0
  have hm0 : mchgMeta toyRootQ = some (true, 0, 0, 0, 256) :=
    mchgMeta_pathQueryMchg (tree := 0) (d := 0) (j := 0) (by decide) (by decide) (by decide) z z 0
  have hb : mchgBits 0 1 = 248 := by decide
  have htz : trimMchg 248 z = z := by ext i hi; simp [z, trimMchg]
  have hta : trimMchg 248 a2 = z := by
    ext i hi
    by_cases h : i = 24
    · subst h; rw [trimMchg_getElem_cleared _ _ _ _ (by simp [clearedMchg])]; simp [z]
    · simp [z, a2, trimMchg_getElem, h]
  have hchild : childMchg 248 toyRootQ 0 = z := by
    have h := childMchg_pathQueryMchg 0 0 0 z z 0
    rw [show mchgBits 0 (0 + 1) = 248 by decide, htz] at h
    exact h
  have hq : q1 ≠ q3 := by
    intro h
    have h' := congrArg (fun q => childMchg (mchgBits 0 (1 + 1)) q 0) h
    simp only [q1, q3, childMchg_pathQueryMchg] at h'
    have h0 : (trimMchg (mchgBits 0 (1 + 1)) z)[25] = (trimMchg (mchgBits 0 (1 + 1)) z1)[25] := by rw [h']
    rw [trimMchg_getElem_kept _ _ 25 (by decide) (by decide),
      trimMchg_getElem_kept _ _ 25 (by decide) (by decide)] at h0
    simp [z, z1] at h0
  have hrz : (toyRootQ, r) ≠ (q1, z) := fun h => by
    have := congrArg (fun e : ByteArray × Digest => mchgMeta e.1) h
    simp only [hm0, q1, hm1] at this
    simp at this
  -- reach sets
  have hR0 : (0, (toyRootQ, r)) ∈ reachEntries L 0 r 0 := by
    simp only [reachEntries]
    rw [Finset.mem_image]
    exact ⟨(toyRootQ, r), by simp [L, hm0], rfl⟩
  have hreach : reachEntries L 0 r 1 = {(0, (q1, z)), (0, (q3, a2))} := by
    ext ⟨j, e⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine (mem_reachEntries_succ (d := 0)).trans ⟨?_, ?_⟩
    · rintro ⟨he, ⟨isInt, bw, hm⟩, _⟩
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · rw [hm1] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
        exact Or.inl ⟨hm.2.2.2.1.symm, rfl⟩
      · rw [hm0] at hm; simp at hm
      · rw [hm1] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
        exact Or.inr ⟨hm.2.2.2.1.symm, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨by simp [L, q1], ⟨true, 248, hm1 z⟩, (toyRootQ, r), hR0, ?_⟩
        show trimMchg (mchgBits 0 1) z = childMchg (mchgBits 0 1) toyRootQ 0
        rw [hb, htz, hchild]
      · refine ⟨by simp [L, q3], ⟨true, 248, hm1 z1⟩, (toyRootQ, r), hR0, ?_⟩
        show trimMchg (mchgBits 0 1) a2 = childMchg (mchgBits 0 1) toyRootQ 0
        rw [hb, hta, hchild]
  -- the canonical descent picks the first node entry
  have hcan0 : canonEntry L 0 r 0 0 = some (toyRootQ, r) := by
    simp [canonEntry, L, List.find?, hm1, hm0]
  have hcan1 : canonEntry L 0 r 1 0 = some (q1, z) := by
    have h1 : canonEntry L 0 r (0 + 1) 0 = (canonEntry L 0 r 0 0).bind fun ep => L.find? fun e =>
        (match mchgMeta e.1 with | some (_, t, d', j', _) => decide (t = 0 ∧ d' = 0 + 1 ∧ j' = 0) | none => false) &&
        decide (trimMchg (mchgBits 0 (0 + 1)) e.2 = childMchg (mchgBits 0 (0 + 1)) ep.1 (0 % 2)) := rfl
    rw [h1, hcan0]
    simp [L, List.find?, q1, hm1, hb, htz, hchild]
  have hci : [ci][0]? = some ci := rfl
  have hroot : ci.cap[0]? = some r := rfl
  have htake : L.take ([3].getD 0 L.length) = L := rfl
  have hW0 : wordOfMchg S L 0 ci 0 = S.padRow ci ((qb q1).drop (mchgLeafPad 0)) := by
    simp [wordOfMchg, leafBytesMchg, ci, hcan1, mchgLeafPad]
  have hσ : ∀ p, logSnap S L [ci] [3] 0 p =
      insert (wordOfMchg S L 0 ci p) (if p = 0 then {S.padRow ci ((qb q1).drop (mchgLeafPad 0)), S.padRow ci ((qb q3).drop (mchgLeafPad 0))} else ∅) := by
    intro p
    rw [logSnap_root S hci hroot, htake, show ci.ht = 1 from rfl, hreach]
    refine congrArg (insert (wordOfMchg S L 0 ci p)) ?_
    split_ifs with hp
    · subst hp
      simp only [Finset.filter_insert, Finset.image_insert, if_true]
      rw [Finset.filter_singleton, if_pos rfl, Finset.image_singleton]
    · simp only [Finset.filter_insert, if_neg (Ne.symm hp)]
      rw [Finset.filter_singleton, if_neg (Ne.symm hp)]
      rfl
  rw [rootAmb_some S hci, htake]
  have hr2 : (Finset.range (2 ^ ci.ht)) = {0, 1} := by rfl
  rw [hr2]
  simp only [hσ]
  simp [hW0, hsep, hsep.symm, Finset.filter_insert, Finset.card_insert_of_notMem, ci]

/-- **Control scheme** (a witness for `rootAmb_ctl_twoVersion`'s hypothesis, not a deployed scheme): the trivial
program on `Unit` statements with the deployed challenge map (`chalOf`, `eOfBytes`), default `occ` (every leaf carries
its whole row) and an explicit word decoder: an 8-byte block reads as `1` if its first byte is `1`, else `0`. -/
def ctlScheme : Scheme where
  Stmt := Unit
  P := fun _ => VerifierProgram.ret true
  enc := fun _ => []
  enc_inj := fun _ _ _ => Subsingleton.elim _ _
  hdr := fun _ => none
  ok := fun _ _ => true
  capOf := fun _ _ => 0
  q0 := []
  q0_short := by decide
  decE := eOfBytes
  decK := fun b => if (b.drop 1).head? = some 1 then 1 else 0
  chal := chalOf
  chal_sum := chalOf_sum

/-- Under `ctlScheme` at width `1` the two node entries of the `twoVersion_ctl` log read as different rows (`[0]` and
`[1]`): after tree `0`'s `24 B` leaf prefix, the first 8-byte block is bytes `24..31` of the left child label, and its
second byte (label byte `25`, kept at `31 B`) is `0` and `1`. -/
theorem ctlScheme_sep (r : Digest) :
    let z : Digest := Vector.replicate 32 0
    let z1 : Digest := Vector.ofFn fun k => if k.val = 25 then 1 else 0
    let ci : CapI := ⟨1, 1, 0, [r]⟩
    ctlScheme.padRow ci ((qb (pathQueryMchg 0 1 0 z z 0)).drop (mchgLeafPad 0)) ≠
      ctlScheme.padRow ci ((qb (pathQueryMchg 0 1 0 z1 z 0)).drop (mchgLeafPad 0)) := by
  intro z z1 ci
  simp only [Scheme.padRow, padRowOf, rowOf, ctlScheme, ci, pathQueryMchg, z, z1, Lvm.FS.qb_toQ]
  decide +kernel

/-- **`rootAmb` nonzero control, hypothesis-free**: `rootAmb_ctl_twoVersion` at `ctlScheme`, width `1`. -/
theorem rootAmb_ctl_twoVersion_ctlScheme (r : Digest) :
    let z : Digest := Vector.replicate 32 0
    let z1 : Digest := Vector.ofFn fun k => if k.val = 25 then 1 else 0
    let a2 : Digest := Vector.ofFn fun k => if k.val = 24 then 1 else 0
    let L : Log := [(pathQueryMchg 0 1 0 z z 0, z), (toyRootQ, r), (pathQueryMchg 0 1 0 z1 z 0, a2)]
    rootAmb ctlScheme L [⟨1, 1, 0, [r]⟩] [3] 0 = (1, 1) :=
  rootAmb_ctl_twoVersion ctlScheme r 1 (ctlScheme_sep r)

end RootAmbCtl
section BankCtl
variable {S : Scheme} {R : Digest → Wit → Prop} (modeX : S.Stmt → BipMode)
/-- Proof helper: before the second version arrives (the first two steps of the `twoVersion_ctl` log), the
`ctlScheme` cap of height `1` has ambiguity `(0, 0)` everywhere. -/
theorem rootAmb_ctl_oneVersion_ctlScheme (r : Digest) :
    let z : Digest := Vector.replicate 32 0
    let L : Log := [(pathQueryMchg 0 1 0 z z 0, z), (toyRootQ, r)]
    rootAmb ctlScheme L [⟨1, 1, 0, [r]⟩] [3] = fun _ => (0, 0) := by
  intro z L
  funext i
  cases i with
  | succ i => simp [rootAmb]
  | zero =>
  set ci : CapI := ⟨1, 1, 0, [r]⟩
  set q1 := pathQueryMchg 0 1 0 z z 0
  have hm1 : mchgMeta q1 = some (true, 0, 1, 0, 248) :=
    mchgMeta_pathQueryMchg (tree := 0) (d := 1) (j := 0) (by decide) (by decide) (by decide) z z 0
  have hm0 : mchgMeta toyRootQ = some (true, 0, 0, 0, 256) :=
    mchgMeta_pathQueryMchg (tree := 0) (d := 0) (j := 0) (by decide) (by decide) (by decide) z z 0
  have hb : mchgBits 0 1 = 248 := by decide
  have htz : trimMchg 248 z = z := by ext i hi; simp [z, trimMchg]
  have hchild : childMchg 248 toyRootQ 0 = z := by
    have h := childMchg_pathQueryMchg 0 0 0 z z 0
    rw [show mchgBits 0 (0 + 1) = 248 by decide, htz] at h
    exact h
  have hR0 : (0, (toyRootQ, r)) ∈ reachEntries L 0 r 0 := by
    simp only [reachEntries]
    rw [Finset.mem_image]
    exact ⟨(toyRootQ, r), by simp [L, hm0], rfl⟩
  have hreach : reachEntries L 0 r 1 = {(0, (q1, z))} := by
    ext ⟨j, e⟩
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    refine (mem_reachEntries_succ (d := 0)).trans ⟨?_, ?_⟩
    · rintro ⟨he, ⟨isInt, bw, hm⟩, _⟩
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [hm1] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
        exact ⟨hm.2.2.2.1.symm, rfl⟩
      · rw [hm0] at hm; simp at hm
    · rintro ⟨rfl, rfl⟩
      refine ⟨by simp [L, q1], ⟨true, 248, hm1⟩, (toyRootQ, r), hR0, ?_⟩
      show trimMchg (mchgBits 0 1) z = childMchg (mchgBits 0 1) toyRootQ 0
      rw [hb, htz, hchild]
  have hcan0 : canonEntry L 0 r 0 0 = some (toyRootQ, r) := by
    have hm1' : mchgMeta (pathQueryMchg 0 1 0 z z 0) = some (true, 0, 1, 0, 248) := hm1
    simp [canonEntry, L, List.find?, hm1', hm0]
  have hcan1 : canonEntry L 0 r 1 0 = some (q1, z) := by
    have h1 : canonEntry L 0 r (0 + 1) 0 = (canonEntry L 0 r 0 0).bind fun ep => L.find? fun e =>
        (match mchgMeta e.1 with | some (_, t, d', j', _) => decide (t = 0 ∧ d' = 0 + 1 ∧ j' = 0) | none => false) &&
        decide (trimMchg (mchgBits 0 (0 + 1)) e.2 = childMchg (mchgBits 0 (0 + 1)) ep.1 (0 % 2)) := rfl
    rw [h1, hcan0]
    simp [L, List.find?, q1, hm1, hb, htz, hchild]
  have hci : [ci][0]? = some ci := rfl
  have hroot : ci.cap[0]? = some r := rfl
  have htake : L.take ([3].getD 0 L.length) = L := rfl
  have hW0 : wordOfMchg ctlScheme L 0 ci 0 = ctlScheme.padRow ci ((qb q1).drop (mchgLeafPad 0)) := by
    simp [wordOfMchg, leafBytesMchg, ci, hcan1, mchgLeafPad]
  have hσ : ∀ p, logSnap ctlScheme L [ci] [3] 0 p =
      insert (wordOfMchg ctlScheme L 0 ci p) (if p = 0 then {ctlScheme.padRow ci ((qb q1).drop (mchgLeafPad 0))} else ∅) := by
    intro p
    rw [logSnap_root ctlScheme hci hroot, htake, show ci.ht = 1 from rfl, hreach]
    refine congrArg (insert (wordOfMchg ctlScheme L 0 ci p)) ?_
    split_ifs with hp
    · subst hp
      rw [Finset.filter_singleton, if_pos rfl, Finset.image_singleton]
    · rw [Finset.filter_singleton, if_neg (Ne.symm hp)]
      rfl
  rw [rootAmb_some ctlScheme hci, htake]
  have hr2 : (Finset.range (2 ^ ci.ht)) = {0, 1} := by rfl
  rw [hr2]
  simp only [hσ]
  simp [hW0, ci]

/-- `ratioMchg` positive control, on the quotient `ratioMchg` takes (an `IsNodeMchg` witness at `ctlScheme` is not
built): over the `twoVersion_ctl` log with the `ctlScheme` cap of height `1`, the third step raises the cap's
ambiguity from `(0, 0)` to `(1, 1)`, so `mchgM` of the later log over `mchgM` of the earlier one exceeds `1`. -/
theorem ratioMchg_ctl_twoVersion (r : Digest) :
    let z : Digest := Vector.replicate 32 0
    let z1 : Digest := Vector.ofFn fun k => if k.val = 25 then 1 else 0
    let a2 : Digest := Vector.ofFn fun k => if k.val = 24 then 1 else 0
    let L : Log := [(pathQueryMchg 0 1 0 z z 0, z), (toyRootQ, r)]
    let ci : CapI := ⟨1, 1, 0, [r]⟩
    1 < mchgM (rootAmb ctlScheme (L ++ [(pathQueryMchg 0 1 0 z1 z 0, a2)]) [ci] [3]) /
      mchgM (rootAmb ctlScheme L [ci] [3]) := by
  intro z z1 a2 L ci
  have h1 : rootAmb ctlScheme (L ++ [(pathQueryMchg 0 1 0 z1 z 0, a2)]) [ci] [3] =
      Function.update (fun _ => (0, 0)) 0 (1, 1) := by
    funext i
    cases i with
    | zero => exact rootAmb_ctl_twoVersion_ctlScheme r
    | succ i => simp [rootAmb, ci]
  have h0 : rootAmb ctlScheme L [ci] [3] = fun _ => (0, 0) := rootAmb_ctl_oneVersion_ctlScheme r
  rw [h1, h0, Lvm6.Whir.mchgM_ctl.1, div_one]
  refine lt_of_lt_of_le Lvm6.Whir.mchgM_ctl.2 (Lvm6.Whir.mchgM_mono fun j => ?_)
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]
end BankCtl

section NodeRowCtl

/-- Node-row controls at the old caps, isolated: at `(2, 18)` (`232` bits) and `(2, 22)` (`228` bits) the β rows and the
targeted-rise row hold at the base-`33/32` reach (`mchgRMaxOld`), so the failures `Params17BS.mchgNodeRowAt_ctl` states
there come from the retro load. -/
theorem mchgNodeRowAt_ctl_rise :
    mchgBetaAt 2 18 232 = true ∧ mchgRiseAt 2 18 232 (mchgRMaxOld 2 18) = true ∧
    mchgBetaAt 2 22 228 = true ∧ mchgRiseAt 2 22 228 (mchgRMaxOld 2 22) = true ∧
    mchgBits 2 18 = 232 ∧ mchgBits 2 22 = 228 := by
  decide +kernel

/-- Retro-row boundary at `(2, 18)` (`232` bits): the node row passes at reach `18843` and fails at `18844`; the
schedule's reach there is `mchgRMaxMC 2 18 = 2235`. -/
theorem mchgNodeRowAt_retro_ctl_t2 :
    mchgNodeRowAt 2 18 232 18843 = true ∧ mchgNodeRowAt 2 18 232 18844 = false ∧ mchgRMaxMC 2 18 = 2235 := by
  decide +kernel

end NodeRowCtl
end Controls
end Lvm.Bip
