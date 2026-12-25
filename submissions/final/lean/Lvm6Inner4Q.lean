-- Milestone B3-1 (part 2): Concrete 4-ary `lv = 6` verifier circuits `progLeaf4` (`b = 0`, `M = 21`,
-- `fold = [7, 6]`, `tail = 8`, `q = [27, 19]`, `finalLen = 262`) and `progPure4` (`b = 2` tree-free pure
-- binary node, `M = 20`, `κs = 13`, `fold = [7, 6]`, `tail = 7`, `q = [24, 18]`, `finalLen = 134`).
-- Uses word-aligned `128 B` `linkProgram4` (zero `.tag228` projection -> `2^120` ready!), `fpGenHorner9_6` /
-- `fpGenHorner8_6`, `valsGenW128`, `qsigLeaf4` / `qsigPure4`, and full `LSpec` / `auxOf` / `cstOf` for `mkLayI`.
import Lvm6Inner4Link
import PackedBundle0250
import PackedBundle0136Part1

set_option autoImplicit false

namespace Lvm6.Inner4Ary

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Lvm.QSig Lvm.Bits Lvm.BitsTab
open Lvm hiding dot gpow
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep

/-! ## 1. Terminal Horner Evaluators (`fpGenHorner10_5` for `Static-449` `tail = 9, ℓ = 5`, `finalLen = 517`) -/

def fpPre10 (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z 10 >>= fun k ↦
    pure (z, one, k)

theorem hs_fpPre10 {c : Ctx} {M : Mem} (gate : Cell) :
    Hs c M (fpPre10 gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧ ConstsOK M e.1 10 e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩

def fpAtHorner10_5 (z one : C2) (k : List C2 × List C2) (sc : List C2) (pc : Cell) : BM C2 := do
  let ws ← vChain z k.1 9 0 ⟨pc, z.re⟩
  let factors ← mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range 10)
  let lo ← novelFoldG z factors sc 9 0
  let novs ← mapB (novG z one factors) (List.range 5)
  let hi ← g2Dot z ((List.range 5).map fun j ↦ (sc.getD (512 + j) z, novs.getD j z))
  g2Mul (factors.getD 9 z) hi lo

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem hs_fpAtHorner10_5 {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (hk : ConstsOK M z 10 k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAtHorner10_5 z one k sc pc) fun o ↦ ev2 M o = fpV 9 5 (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]; rfl
  unfold fpAtHorner10_5
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ (by decide) hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun factors hfs ↦ ?_
  have hf : ∀ i < 10, ev2 M (factors.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hfs hz, getD_range_map _ _ hi]
  refine hs_bind (hs_novelFoldG hz (kv M pc) factors sc 9 0 (by decide) (fun i h ↦ hf i (by omega))) fun lo hlo ↦
    hs_bind (hs2_mapB _ (fun j ↦ algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc))) _
      fun j hj ↦ hs_novG_bounded hz hone _ factors hf j (by have := List.mem_range.mp hj; norm_num; omega))
      fun novs hn ↦ hs_bind (hs2_dot z _) fun hi hhi ↦ hs_mono (hs2_mul _ _ _) fun out ho ↦ ?_
  have hnv : ∀ j < 5, ev2 M (novs.getD j z) = algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc)) := by
    intro j hj; rw [ev2_getDz hn hz, getD_range_map _ _ hj]
  have hsc : ∀ j, ev2 M (sc.getD j z) = (sc.map (ev2 M)).getD j 0 := ev2_getDz (l := sc) rfl hz
  have parts : (((List.range 5).map fun j ↦ (sc.getD (512 + j) z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range 5).map fun j ↦
        (sc.map (ev2 M)).getD (512 + j) 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]; rw [hsc, hnv j (List.mem_range.mp hj)]
  rw [ho, hlo, hhi, hf 9 (by decide), parts, hz, zero_add, fpV, sum_range_list]
  simp only [zero_add, Nat.reducePow]; ac_rfl

def fpGenHorner10_5 (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPre10 gate >>= fun e ↦
    mapB (fun k ↦ fpAtHorner10_5 e.1 e.2.1 e.2.2 sc (ps.getD k gate)) (List.range ps.length)

def fpAtHorner9_6 (z one : C2) (k : List C2 × List C2) (sc : List C2) (pc : Cell) : BM C2 := do
  let ws ← vChain z k.1 8 0 ⟨pc, z.re⟩
  let factors ← mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range 9)
  let lo ← novelFoldG z factors sc 8 0
  let novs ← mapB (novG z one factors) (List.range 6)
  let hi ← g2Dot z ((List.range 6).map fun j ↦ (sc.getD (256 + j) z, novs.getD j z))
  g2Mul (factors.getD 8 z) hi lo

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem hs_fpAtHorner9_6 {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (hk : ConstsOK M z 9 k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAtHorner9_6 z one k sc pc) fun o ↦ ev2 M o = fpV 8 6 (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]; rfl
  unfold fpAtHorner9_6
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ (by decide) hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun factors hfs ↦ ?_
  have hf : ∀ i < 9, ev2 M (factors.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hfs hz, getD_range_map _ _ hi]
  refine hs_bind (hs_novelFoldG hz (kv M pc) factors sc 8 0 (by decide) (fun i h ↦ hf i (by omega))) fun lo hlo ↦
    hs_bind (hs2_mapB _ (fun j ↦ algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc))) _
      fun j hj ↦ hs_novG_bounded hz hone _ factors hf j (by have := List.mem_range.mp hj; norm_num; omega))
      fun novs hn ↦ hs_bind (hs2_dot z _) fun hi hhi ↦ hs_mono (hs2_mul _ _ _) fun out ho ↦ ?_
  have hnv : ∀ j < 6, ev2 M (novs.getD j z) = algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc)) := by
    intro j hj; rw [ev2_getDz hn hz, getD_range_map _ _ hj]
  have hsc : ∀ j, ev2 M (sc.getD j z) = (sc.map (ev2 M)).getD j 0 := ev2_getDz (l := sc) rfl hz
  have parts : (((List.range 6).map fun j ↦ (sc.getD (256 + j) z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range 6).map fun j ↦
        (sc.map (ev2 M)).getD (256 + j) 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]; rw [hsc, hnv j (List.mem_range.mp hj)]
  rw [ho, hlo, hhi, hf 8 (by decide), parts, hz, zero_add, fpV, sum_range_list]
  simp only [zero_add, Nat.reducePow]; ac_rfl

def fpGenHorner9_6 (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPre9 gate >>= fun e ↦
    mapB (fun k ↦ fpAtHorner9_6 e.1 e.2.1 e.2.2 sc (ps.getD k gate)) (List.range ps.length)

def fpPre8 (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z 8 >>= fun k ↦
    pure (z, one, k)

theorem hs_fpPre8 {c : Ctx} {M : Mem} (gate : Cell) :
    Hs c M (fpPre8 gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧ ConstsOK M e.1 8 e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩

def fpAtHorner8_6 (z one : C2) (k : List C2 × List C2) (sc : List C2) (pc : Cell) : BM C2 := do
  let ws ← vChain z k.1 7 0 ⟨pc, z.re⟩
  let factors ← mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range 8)
  let lo ← novelFoldG z factors sc 7 0
  let novs ← mapB (novG z one factors) (List.range 6)
  let hi ← g2Dot z ((List.range 6).map fun j ↦ (sc.getD (128 + j) z, novs.getD j z))
  g2Mul (factors.getD 7 z) hi lo

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem hs_fpAtHorner8_6 {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (hk : ConstsOK M z 8 k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAtHorner8_6 z one k sc pc) fun o ↦ ev2 M o = fpV 7 6 (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]; rfl
  unfold fpAtHorner8_6
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ (by decide) hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun factors hfs ↦ ?_
  have hf : ∀ i < 8, ev2 M (factors.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hfs hz, getD_range_map _ _ hi]
  refine hs_bind (hs_novelFoldG hz (kv M pc) factors sc 7 0 (by decide) (fun i h ↦ hf i (by omega))) fun lo hlo ↦
    hs_bind (hs2_mapB _ (fun j ↦ algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc))) _
      fun j hj ↦ hs_novG_bounded hz hone _ factors hf j (by have := List.mem_range.mp hj; norm_num; omega))
      fun novs hn ↦ hs_bind (hs2_dot z _) fun hi hhi ↦ hs_mono (hs2_mul _ _ _) fun out ho ↦ ?_
  have hnv : ∀ j < 6, ev2 M (novs.getD j z) = algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc)) := by
    intro j hj; rw [ev2_getDz hn hz, getD_range_map _ _ hj]
  have hsc : ∀ j, ev2 M (sc.getD j z) = (sc.map (ev2 M)).getD j 0 := ev2_getDz (l := sc) rfl hz
  have parts : (((List.range 6).map fun j ↦ (sc.getD (128 + j) z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range 6).map fun j ↦
        (sc.map (ev2 M)).getD (128 + j) 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]; rw [hsc, hnv j (List.mem_range.mp hj)]
  rw [ho, hlo, hhi, hf 7 (by decide), parts, hz, zero_add, fpV, sum_range_list]
  simp only [zero_add, Nat.reducePow]; ac_rfl

def fpGenHorner8_6 (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPre8 gate >>= fun e ↦
    mapB (fun k ↦ fpAtHorner8_6 e.1 e.2.1 e.2.2 sc (ps.getD k gate)) (List.range ps.length)

/-! ## 2. 128-Lane Level-0 Reader (`valsGenW128`) for `fold_0 = 7` -/

/-- 128-lane level-0 / `E2`-lane level-`>=1` cell reader (`127 - s` on level 0). -/
def laneC128 (zz : Bool) (zk : Cell) (r : List (Option ℕ)) (s : ℕ) : C2 :=
  if zz then ⟨entC zk (r.getD (127 - s) none), zk⟩
  else ⟨entC zk (r.getD (2 * s) none), entC zk (r.getD (2 * s + 1) none)⟩

def lanesC128 (zz : Bool) (zk : Cell) (ℓ : ℕ) (r : List (Option ℕ)) : List C2 :=
  (List.range (2 ^ ℓ)).map (laneC128 zz zk r)

def valAtW128 (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : BM (C2 × List C2) :=
  vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapB (novG z one nws) (List.range ℓ) >>= fun novs ↦
  g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldG z ⟨pc, z.re⟩ ℓ rc (lanesC128 zz z.re ℓ r) >>= fun fv ↦
  g2Add fv hv >>= fun o ↦ pure (o, nws)

def valsGenW128 (zz : Bool) (_h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2 × List (List C2)) :=
  valsPre κ ℓ gate >>= fun e ↦
    mapB (fun k ↦ valAtW128 e.1 e.2.1 e.2.2 zz ℓ κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)

/-- Half-zero 7-round fold (`ls[64..127] = 0`): folds the active 64 lanes in 6 rounds, then applies the 7th round
scalar `β_6·x + α_6` once — saves `63` `E2` multiplications per L0 opening (`-4,900 u64` in `Pure4`)! -/
def foldGHalf (z x : C2) (j : ℕ) (rc : List RndC) (ls : List C2) : BM C2 :=
  foldG z x j rc ls >>= fun v ↦
    g2Mul ((rc.drop j).headD (zR z)).β x ((rc.drop j).headD (zR z)).α >>= fun cc ↦
      g2Mul cc v z

theorem foldN_half_zero (x : E2) : ∀ (j : ℕ) (rs : List (Whir.Rnd E2)) (F : ℕ → E2),
    (∀ n, 2 ^ j ≤ n → F n = 0) →
    foldN x (j + 1) rs F 0 =
      (((rs.drop j).headD default).β * x + ((rs.drop j).headD default).α) * foldN x j rs F 0
  | 0, rs, F, hF => by
    simp only [foldN, List.drop_zero, mul_zero]
    rw [hF 1 (by omega)]; ring
  | j + 1, rs, F, hF => by
    have hF' : ∀ u, 2 ^ j ≤ u →
        F (2 * u + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * u) = 0 := by
      intro u hu
      have h1 : 2 ^ (j + 1) ≤ 2 * u := by rw [pow_succ']; omega
      have h2 : 2 ^ (j + 1) ≤ 2 * u + 1 := by omega
      rw [hF (2 * u) h1, hF (2 * u + 1) h2]; ring
    have ih := foldN_half_zero x j rs.tail
      (fun u ↦ F (2 * u + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * u)) hF'
    have hdrop : rs.tail.drop j = rs.drop (j + 1) := by cases rs <;> simp
    rw [hdrop] at ih
    exact ih

theorem rnds_drop {M : Mem} {rc : List RndC} {rs : List (Whir.Rnd E2)} (h : RndsRep M rc rs) :
    ∀ k, RndsRep M (rc.drop k) (rs.drop k)
  | 0 => h
  | k + 1 => by
    cases h with
    | nil => exact List.Forall₂.nil
    | cons _ ht => simpa using rnds_drop ht k

theorem hs_foldGHalf {c : Ctx} {M : Mem} {z : C2} (hz : ev2 M z = 0) (x : C2) (j : ℕ)
    (rc : List RndC) (rs : List (Whir.Rnd E2)) (hrep : RndsRep M rc rs)
    (ls : List C2) (F : ℕ → E2) (hF : ∀ n < 2 ^ j, ev2 M (ls.getD n z) = F n)
    (hZero : ∀ n, 2 ^ j ≤ n → F n = 0) :
    Hs c M (foldGHalf z x j rc ls) fun r ↦ ev2 M r = foldN (ev2 M x) (j + 1) rs F 0 := by
  unfold foldGHalf
  obtain ⟨ha, hb, _⟩ := rnds_head hz (rnds_drop hrep j)
  refine hs_bind (hs_foldG hz x j rc rs hrep ls F hF) fun v hv ↦
    hs_bind (hs2_mul _ x _) fun cc hcc ↦ hs_mono (hs2_mul cc v z) fun r hr ↦ ?_
  rw [hr, hz, add_zero, hcc, ha, hb, hv, foldN_half_zero (ev2 M x) j rs F hZero]

def valAtW128Half (z one : C2) (k : List C2 × List C2) (κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : BM (C2 × List C2) :=
  vChain z k.1 (max (κ + 1) 7 - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) 7)) >>= fun nws ↦
  mapB (novG z one nws) (List.range 7) >>= fun novs ↦
  g2Dot z ((List.range 7).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldGHalf z ⟨pc, z.re⟩ 6 rc ((List.range 64).map (laneC128 true z.re r)) >>= fun fv ↦
  g2Add fv hv >>= fun o ↦ pure (o, nws)

def valsGenW128Half (_h κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2 × List (List C2)) :=
  valsPre κ 7 gate >>= fun e ↦
    mapB (fun k ↦ valAtW128Half e.1 e.2.1 e.2.2 κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)

/-- Three-quarter 7-round fold (`ls[96..127] = 0`, `Mask96` `768 B` L0 leaf): folds `ls[0..63]` in 6 rounds,
folds `ls[64..95]` in 5 rounds and scales once by `β_5·x + α_5`, then combines with round 6 (`β_6·x + α_6`).
Saves `31` `E2` multiplications per L0 opening (`-3,300+ u64` = `-6,600+ u32` in `Leaf4` `com0`)! -/
def foldGThreeQuarter (z x : C2) (rc : List RndC) (ls : List C2) : BM C2 := do
  let v0 ← foldG z x 6 rc (ls.take 64)
  let v2 ← foldG z x 5 rc (ls.drop 64)
  let c5 ← g2Mul ((rc.drop 5).headD (zR z)).β x ((rc.drop 5).headD (zR z)).α
  let v1 ← g2Mul c5 v2 z
  let c6 ← g2Mul ((rc.drop 6).headD (zR z)).β x ((rc.drop 6).headD (zR z)).α
  g2Mul c6 v0 v1

private theorem foldN_step_shift (x : E2) : ∀ (j : ℕ) (rs : List (Whir.Rnd E2)) (F : ℕ → E2) (u : ℕ),
    foldN x (j + 1) rs F u =
      foldN x j rs.tail (fun v ↦ F (2 * v + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * v)) u :=
  fun _ _ _ _ => rfl

private theorem foldN_split_top (x : E2) : ∀ (j : ℕ) (rs : List (Whir.Rnd E2)) (F : ℕ → E2) (u : ℕ),
    foldN x (j + 1) rs F u =
      foldN x j rs F (2 * u + 1) +
        (((rs.drop j).headD default).α + ((rs.drop j).headD default).β * x) * foldN x j rs F (2 * u)
  | 0, rs, F, u => by simp [foldN]
  | j + 1, rs, F, u => by
    have ih := foldN_split_top x j rs.tail
      (fun v ↦ F (2 * v + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * v)) u
    have hdrop : rs.tail.drop j = rs.drop (j + 1) := by cases rs <;> simp
    rw [hdrop] at ih
    exact ih

private theorem foldN_zero_range (x : E2) : ∀ (j : ℕ) (rs : List (Whir.Rnd E2)) (F : ℕ → E2) (u : ℕ),
    (∀ n, u * 2 ^ j ≤ n → n < (u + 1) * 2 ^ j → F n = 0) →
    foldN x j rs F u = 0
  | 0, rs, F, u, hF => by simpa [foldN] using hF u (by omega) (by omega)
  | j + 1, rs, F, u, hF => by
    apply foldN_zero_range x j rs.tail _ u
    intro v hv1 hv2
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    have h1 : 2 * v < (u + 1) * 2 ^ (j + 1) := by rw [hp]; nlinarith
    have h2 : u * 2 ^ (j + 1) ≤ 2 * v := by rw [hp]; nlinarith
    have h3 : 2 * v + 1 < (u + 1) * 2 ^ (j + 1) := by rw [hp]; nlinarith
    rw [hF (2 * v) h2 h1, hF (2 * v + 1) (by omega) h3]
    ring

private theorem foldN_shift_base (x : E2) : ∀ (j : ℕ) (rs : List (Whir.Rnd E2)) (F : ℕ → E2) (k u : ℕ),
    foldN x j rs (fun n ↦ F (k * 2 ^ j + n)) u = foldN x j rs F (k + u)
  | 0, rs, F, k, u => by simp [foldN]
  | j + 1, rs, F, k, u => by
    let F' : ℕ → E2 := fun w ↦ F (2 * w + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * w)
    have hfn : (fun v ↦ F (k * 2 ^ (j + 1) + (2 * v + 1)) +
        ((rs.headD default).α + (rs.headD default).β * x) * F (k * 2 ^ (j + 1) + 2 * v)) =
        (fun v ↦ F' (k * 2 ^ j + v)) := by
      funext v
      have e1 : k * 2 ^ (j + 1) + 2 * v = 2 * (k * 2 ^ j + v) := by rw [pow_succ']; ring
      have e2 : k * 2 ^ (j + 1) + (2 * v + 1) = 2 * (k * 2 ^ j + v) + 1 := by rw [pow_succ']; ring
      simp only [F', e1, e2]
    change foldN x j rs.tail _ u = foldN x j rs.tail F' (k + u)
    rw [hfn]
    exact foldN_shift_base x j rs.tail F' k u

theorem foldN_three_quarter (x : E2) (rs : List (Whir.Rnd E2)) (F : ℕ → E2)
    (hZero : ∀ n, 96 ≤ n → F n = 0) :
    foldN x 7 rs F 0 =
      (((rs.drop 6).headD default).β * x + ((rs.drop 6).headD default).α) * foldN x 6 rs F 0 +
      (((rs.drop 5).headD default).β * x + ((rs.drop 5).headD default).α) * foldN x 5 rs (fun n ↦ F (64 + n)) 0 := by
  have h7 := foldN_split_top x 6 rs F 0
  have h6 := foldN_split_top x 5 rs F 1
  have hz3 : foldN x 5 rs F 3 = 0 := foldN_zero_range x 5 rs F 3 (fun n hn _ => hZero n (by omega))
  have hsh : foldN x 5 rs (fun n ↦ F (64 + n)) 0 = foldN x 5 rs F 2 := by
    simpa using foldN_shift_base x 5 rs F 2 0
  rw [h7, h6, hz3, hsh]; ring

theorem hs_foldGThreeQuarter {c : Ctx} {M : Mem} {z : C2} (hz : ev2 M z = 0) (x : C2)
    (rc : List RndC) (rs : List (Whir.Rnd E2)) (hrep : RndsRep M rc rs)
    (ls : List C2) (F : ℕ → E2) (hF : ∀ n < 96, ev2 M (ls.getD n z) = F n)
    (hZero : ∀ n, 96 ≤ n → F n = 0) :
    Hs c M (foldGThreeQuarter z x rc ls) fun r ↦ ev2 M r = foldN (ev2 M x) 7 rs F 0 := by
  unfold foldGThreeQuarter
  obtain ⟨ha5, hb5, _⟩ := rnds_head hz (rnds_drop hrep 5)
  obtain ⟨ha6, hb6, _⟩ := rnds_head hz (rnds_drop hrep 6)
  have hF0 : ∀ n < 2 ^ 6, ev2 M ((ls.take 64).getD n z) = F n := by
    intro n hn
    have hlt : n < 64 := by omega
    by_cases hlen : n < ls.length
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take,
        ← List.getD_eq_getElem _ _ hlen]
      exact hF n (by omega)
    · rw [List.getD_eq_default (ls.take 64) z (by simp; omega),
        ← hF n (by omega), List.getD_eq_default ls z (by omega)]
  have hF2 : ∀ n < 2 ^ 5, ev2 M ((ls.drop 64).getD n z) = F (64 + n) := by
    intro n hn
    have hlt : 64 + n < 96 := by omega
    by_cases hlen : 64 + n < ls.length
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_drop,
        ← List.getD_eq_getElem _ _ hlen]
      exact hF (64 + n) hlt
    · rw [List.getD_eq_default (ls.drop 64) z (by simp; omega),
        ← hF (64 + n) hlt, List.getD_eq_default ls z (by omega)]
  refine hs_bind (hs_foldG hz x 6 rc rs hrep (ls.take 64) F hF0) fun v0 hv0 ↦
    hs_bind (hs_foldG hz x 5 rc rs hrep (ls.drop 64) (fun n ↦ F (64 + n)) hF2) fun v2 hv2 ↦
    hs_bind (hs2_mul _ x _) fun c5 hc5 ↦
    hs_bind (hs2_mul c5 v2 z) fun v1 hv1 ↦
    hs_bind (hs2_mul _ x _) fun c6 hc6 ↦
    hs_mono (hs2_mul c6 v0 v1) fun r hr ↦ ?_
  rw [hr, hv1, hz, add_zero, hc5, hc6, ha5, hb5, ha6, hb6, hv0, hv2,
    foldN_three_quarter (ev2 M x) rs F hZero]

def valAtW128ThreeQuarter (z one : C2) (k : List C2 × List C2) (κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : BM (C2 × List C2) :=
  vChain z k.1 (max (κ + 1) 7 - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) 7)) >>= fun nws ↦
  mapB (novG z one nws) (List.range 7) >>= fun novs ↦
  g2Dot z ((List.range 7).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldGThreeQuarter z ⟨pc, z.re⟩ rc ((List.range 96).map (laneC128 true z.re r)) >>= fun fv ↦
  g2Add fv hv >>= fun o ↦ pure (o, nws)

def valsGenW128ThreeQuarter (_h κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2 × List (List C2)) :=
  valsPre κ 7 gate >>= fun e ↦
    mapB (fun k ↦ valAtW128ThreeQuarter e.1 e.2.1 e.2.2 κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)

/-- Compact `N`-word level-0 cell reader (`N - 1 - s`, matching `lane4KTree96` for `N = 96` and
`lane4KContig 98` for `N = 98` with zero dummy padding `none`s). -/
def laneCN (N : ℕ) (zk : Cell) (r : List (Option ℕ)) (s : ℕ) : C2 :=
  ⟨entC zk (r.getD (N - 1 - s) none), zk⟩

/-- Exact `TreeOkG 18` 96-lane 7-round fold (`!(s_6 = 1 ∧ s_3 = 1)`):
`ls[0..63]` are lanes `0..63` (slots `0..3`), `ls[64 + 8*q + r]` (`q < 4, r < 8`) are parent lanes
`64 + 16*q + r` (slots `4..7`, preserving ALL 4 root words `h[0..3]`), and the 32 unused leaf-row
slots `{72..79, 88..95, 104..111, 120..127}` are zero. Uses only `99` `E2` muls per opening! -/
def foldGTree96 (z x : C2) (rc : List RndC) (ls : List C2) : BM C2 := do
  let v0 ← foldG z x 6 rc (ls.take 64)
  let u0 ← foldG z x 3 rc ((ls.drop 64).take 8)
  let u1 ← foldG z x 3 rc ((ls.drop 72).take 8)
  let u2 ← foldG z x 3 rc ((ls.drop 80).take 8)
  let u3 ← foldG z x 3 rc ((ls.drop 88).take 8)
  let c3 ← g2Mul ((rc.drop 3).headD (zR z)).β x ((rc.drop 3).headD (zR z)).α
  let c4 ← g2Mul ((rc.drop 4).headD (zR z)).β x ((rc.drop 4).headD (zR z)).α
  let c5 ← g2Mul ((rc.drop 5).headD (zR z)).β x ((rc.drop 5).headD (zR z)).α
  let c6 ← g2Mul ((rc.drop 6).headD (zR z)).β x ((rc.drop 6).headD (zR z)).α
  let t0 ← g2Mul c4 u0 u1
  let t1 ← g2Mul c4 u2 u3
  let t2 ← g2Mul c5 t0 t1
  let v1 ← g2Mul c3 t2 z
  g2Mul c6 v0 v1

theorem foldN_tree96 (x : E2) (rs : List (Whir.Rnd E2)) (F : ℕ → E2)
    (hZero : ∀ q < 4, ∀ r < 8, F (64 + 16 * q + 8 + r) = 0) :
    let c (j : ℕ) : E2 := ((rs.drop j).headD default).β * x + ((rs.drop j).headD default).α
    let u (q : ℕ) : E2 := foldN x 3 rs (fun n ↦ F (64 + 16 * q + n)) 0
    foldN x 7 rs F 0 =
      c 6 * foldN x 6 rs F 0 + c 3 * (c 5 * (c 4 * u 0 + u 1) + (c 4 * u 2 + u 3)) := by
  dsimp only
  have h7 := foldN_split_top x 6 rs F 0
  have h6 := foldN_split_top x 5 rs F 1
  have h5_2 := foldN_split_top x 4 rs F 2
  have h5_3 := foldN_split_top x 4 rs F 3
  have hq : ∀ q < 4, foldN x 4 rs F (4 + q) =
      (((rs.drop 3).headD default).β * x + ((rs.drop 3).headD default).α) *
        foldN x 3 rs (fun n ↦ F (64 + 16 * q + n)) 0 := by
    intro q hq'
    have h4 := foldN_split_top x 3 rs F (4 + q)
    have hz : foldN x 3 rs F (2 * (4 + q) + 1) = 0 :=
      foldN_zero_range x 3 rs F (2 * (4 + q) + 1) fun n hn1 hn2 ↦ by
        have e : n = 64 + 16 * q + 8 + (n - (64 + 16 * q + 8)) := by omega
        rw [e]; exact hZero q hq' _ (by omega)
    have hsh : foldN x 3 rs (fun n ↦ F (64 + 16 * q + n)) 0 = foldN x 3 rs F (2 * (4 + q)) := by
      have := foldN_shift_base x 3 rs F (2 * (4 + q)) 0
      simpa [show 2 * (4 + q) * 8 = 64 + 16 * q by omega] using this
    rw [h4, hz, hsh]; ring
  rw [h7, h6, h5_2, h5_3, hq 0 (by decide), hq 1 (by decide), hq 2 (by decide), hq 3 (by decide)]
  ring

theorem hs_foldGTree96 {c : Ctx} {M : Mem} {z : C2} (hz : ev2 M z = 0) (x : C2)
    (rc : List RndC) (rs : List (Whir.Rnd E2)) (hrep : RndsRep M rc rs)
    (ls : List C2) (F : ℕ → E2)
    (hF0 : ∀ n < 64, ev2 M (ls.getD n z) = F n)
    (hF1 : ∀ q < 4, ∀ r < 8, ev2 M (ls.getD (64 + 8 * q + r) z) = F (64 + 16 * q + r))
    (hZero : ∀ q < 4, ∀ r < 8, F (64 + 16 * q + 8 + r) = 0) :
    Hs c M (foldGTree96 z x rc ls) fun r ↦ ev2 M r = foldN (ev2 M x) 7 rs F 0 := by
  unfold foldGTree96
  obtain ⟨ha3, hb3, _⟩ := rnds_head hz (rnds_drop hrep 3)
  obtain ⟨ha4, hb4, _⟩ := rnds_head hz (rnds_drop hrep 4)
  obtain ⟨ha5, hb5, _⟩ := rnds_head hz (rnds_drop hrep 5)
  obtain ⟨ha6, hb6, _⟩ := rnds_head hz (rnds_drop hrep 6)
  have hTake64 : ∀ n < 2 ^ 6, ev2 M ((ls.take 64).getD n z) = F n := by
    intro n hn
    by_cases hlen : n < ls.length
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, ← List.getD_eq_getElem _ _ hlen]
      exact hF0 n hn
    · rw [List.getD_eq_default (ls.take 64) z (by simp; omega), ← hF0 n hn,
        List.getD_eq_default ls z (by omega)]
  have hSlice : ∀ q < 4, ∀ r < 2 ^ 3,
      ev2 M (((ls.drop (64 + 8 * q)).take 8).getD r z) = F (64 + 16 * q + r) := by
    intro q hq r hr
    by_cases hlen : 64 + 8 * q + r < ls.length
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
        ← List.getD_eq_getElem _ _ hlen]
      exact hF1 q hq r hr
    · rw [List.getD_eq_default ((ls.drop (64 + 8 * q)).take 8) z (by simp; omega),
        ← hF1 q hq r hr, List.getD_eq_default ls z (by omega)]
  refine hs_bind (hs_foldG hz x 6 rc rs hrep (ls.take 64) F hTake64) fun v0 hv0 ↦
    hs_bind (hs_foldG hz x 3 rc rs hrep ((ls.drop 64).take 8) (fun n ↦ F (64 + 16 * 0 + n)) (hSlice 0 (by decide))) fun u0 hu0 ↦
    hs_bind (hs_foldG hz x 3 rc rs hrep ((ls.drop 72).take 8) (fun n ↦ F (64 + 16 * 1 + n)) (hSlice 1 (by decide))) fun u1 hu1 ↦
    hs_bind (hs_foldG hz x 3 rc rs hrep ((ls.drop 80).take 8) (fun n ↦ F (64 + 16 * 2 + n)) (hSlice 2 (by decide))) fun u2 hu2 ↦
    hs_bind (hs_foldG hz x 3 rc rs hrep ((ls.drop 88).take 8) (fun n ↦ F (64 + 16 * 3 + n)) (hSlice 3 (by decide))) fun u3 hu3 ↦
    hs_bind (hs2_mul _ x _) fun c3 hc3 ↦
    hs_bind (hs2_mul _ x _) fun c4 hc4 ↦
    hs_bind (hs2_mul _ x _) fun c5 hc5 ↦
    hs_bind (hs2_mul _ x _) fun c6 hc6 ↦
    hs_bind (hs2_mul c4 u0 u1) fun t0 ht0 ↦
    hs_bind (hs2_mul c4 u2 u3) fun t1 ht1 ↦
    hs_bind (hs2_mul c5 t0 t1) fun t2 ht2 ↦
    hs_bind (hs2_mul c3 t2 z) fun v1 hv1 ↦
    hs_mono (hs2_mul c6 v0 v1) fun r hr ↦ ?_
  rw [hr, hv1, hz, add_zero, ht2, ht0, ht1, hc3, hc4, hc5, hc6, ha3, hb3, ha4, hb4, ha5, hb5, ha6, hb6,
    hv0, hu0, hu1, hu2, hu3, foldN_tree96 (ev2 M x) rs F hZero]

def valAtW128Tree96 (z one : C2) (k : List C2 × List C2) (κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : BM (C2 × List C2) :=
  vChain z k.1 (max (κ + 1) 7 - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) 7)) >>= fun nws ↦
  mapB (novG z one nws) (List.range 7) >>= fun novs ↦
  g2Dot z ((List.range 7).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldGTree96 z ⟨pc, z.re⟩ rc ((List.range 96).map (laneCN 96 z.re r)) >>= fun fv ↦
  g2Add fv hv >>= fun o ↦ pure (o, nws)

def valsGenW128Tree96 (_h κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2 × List (List C2)) :=
  valsPre κ 7 gate >>= fun e ↦
    mapB (fun k ↦ valAtW128Tree96 e.1 e.2.1 e.2.2 κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)

/-- Contiguous `98`-lane (`ls[98..127] = 0`, `784 B` `Pure4` L0 leaf) 7-round fold:
folds `ls[0..63]` (6 rounds), `ls[64..95]` (5 rounds), and `{ls[96], ls[97]}` (`1` round + `4` scalar steps). -/
def foldG98 (z x : C2) (rc : List RndC) (ls : List C2) : BM C2 := do
  let v0 ← foldG z x 6 rc (ls.take 64)
  let v2 ← foldG z x 5 rc ((ls.drop 64).take 32)
  let c0 ← g2Mul (rc.headD (zR z)).β x (rc.headD (zR z)).α
  let c1 ← g2Mul ((rc.drop 1).headD (zR z)).β x ((rc.drop 1).headD (zR z)).α
  let c2 ← g2Mul ((rc.drop 2).headD (zR z)).β x ((rc.drop 2).headD (zR z)).α
  let c3 ← g2Mul ((rc.drop 3).headD (zR z)).β x ((rc.drop 3).headD (zR z)).α
  let c4 ← g2Mul ((rc.drop 4).headD (zR z)).β x ((rc.drop 4).headD (zR z)).α
  let c5 ← g2Mul ((rc.drop 5).headD (zR z)).β x ((rc.drop 5).headD (zR z)).α
  let c6 ← g2Mul ((rc.drop 6).headD (zR z)).β x ((rc.drop 6).headD (zR z)).α
  let v96 ← g2Mul c0 (ls.getD 96 z) (ls.getD 97 z)
  let v96_1 ← g2Mul c1 v96 z
  let v96_2 ← g2Mul c2 v96_1 z
  let v96_3 ← g2Mul c3 v96_2 z
  let v3 ← g2Mul c4 v96_3 z
  let v1 ← g2Mul c5 v2 v3
  g2Mul c6 v0 v1

theorem foldN_98 (x : E2) (rs : List (Whir.Rnd E2)) (F : ℕ → E2)
    (hZero : ∀ n, 98 ≤ n → F n = 0) :
    let c (j : ℕ) : E2 := ((rs.drop j).headD default).β * x + ((rs.drop j).headD default).α
    foldN x 7 rs F 0 =
      c 6 * foldN x 6 rs F 0 +
        (c 5 * foldN x 5 rs (fun n ↦ F (64 + n)) 0 +
          c 4 * (c 3 * (c 2 * (c 1 * (c 0 * F 96 + F 97))))) := by
  dsimp only
  have h7 := foldN_split_top x 6 rs F 0
  have h6 := foldN_split_top x 5 rs F 1
  have h5 := foldN_split_top x 4 rs F 3
  have h4 := foldN_split_top x 3 rs F 6
  have h3 := foldN_split_top x 2 rs F 12
  have h2 := foldN_split_top x 1 rs F 24
  have h1 := foldN_split_top x 0 rs F 48
  have hz7 : foldN x 4 rs F 7 = 0 := foldN_zero_range x 4 rs F 7 (fun n hn _ ↦ hZero n (by omega))
  have hz13 : foldN x 3 rs F 13 = 0 := foldN_zero_range x 3 rs F 13 (fun n hn _ ↦ hZero n (by omega))
  have hz25 : foldN x 2 rs F 25 = 0 := foldN_zero_range x 2 rs F 25 (fun n hn _ ↦ hZero n (by omega))
  have hz49 : foldN x 1 rs F 49 = 0 := foldN_zero_range x 1 rs F 49 (fun n hn _ ↦ hZero n (by omega))
  have hsh : foldN x 5 rs (fun n ↦ F (64 + n)) 0 = foldN x 5 rs F 2 := by
    simpa using foldN_shift_base x 5 rs F 2 0
  have hf96 : foldN x 0 rs F 96 = F 96 := rfl
  have hf97 : foldN x 0 rs F 97 = F 97 := rfl
  rw [h7, h6, h5, hz7, h4, hz13, h3, hz25, h2, hz49, h1, hsh, hf96, hf97]
  simp only [List.drop_zero]
  ring

theorem hs_foldG98 {c : Ctx} {M : Mem} {z : C2} (hz : ev2 M z = 0) (x : C2)
    (rc : List RndC) (rs : List (Whir.Rnd E2)) (hrep : RndsRep M rc rs)
    (ls : List C2) (F : ℕ → E2) (hF : ∀ n < 98, ev2 M (ls.getD n z) = F n)
    (hZero : ∀ n, 98 ≤ n → F n = 0) :
    Hs c M (foldG98 z x rc ls) fun r ↦ ev2 M r = foldN (ev2 M x) 7 rs F 0 := by
  unfold foldG98
  obtain ⟨ha0, hb0, _⟩ := rnds_head hz hrep
  obtain ⟨ha1, hb1, _⟩ := rnds_head hz (rnds_drop hrep 1)
  obtain ⟨ha2, hb2, _⟩ := rnds_head hz (rnds_drop hrep 2)
  obtain ⟨ha3, hb3, _⟩ := rnds_head hz (rnds_drop hrep 3)
  obtain ⟨ha4, hb4, _⟩ := rnds_head hz (rnds_drop hrep 4)
  obtain ⟨ha5, hb5, _⟩ := rnds_head hz (rnds_drop hrep 5)
  obtain ⟨ha6, hb6, _⟩ := rnds_head hz (rnds_drop hrep 6)
  have hF0 : ∀ n < 2 ^ 6, ev2 M ((ls.take 64).getD n z) = F n := by
    intro n hn
    by_cases hlen : n < ls.length
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, ← List.getD_eq_getElem _ _ hlen]
      exact hF n (by omega)
    · rw [List.getD_eq_default (ls.take 64) z (by simp; omega), ← hF n (by omega),
        List.getD_eq_default ls z (by omega)]
  have hF2 : ∀ n < 2 ^ 5, ev2 M (((ls.drop 64).take 32).getD n z) = F (64 + n) := by
    intro n hn
    by_cases hlen : 64 + n < ls.length
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
        ← List.getD_eq_getElem _ _ hlen]
      exact hF (64 + n) (by omega)
    · rw [List.getD_eq_default ((ls.drop 64).take 32) z (by simp; omega), ← hF (64 + n) (by omega),
        List.getD_eq_default ls z (by omega)]
  refine hs_bind (hs_foldG hz x 6 rc rs hrep (ls.take 64) F hF0) fun v0 hv0 ↦
    hs_bind (hs_foldG hz x 5 rc rs hrep ((ls.drop 64).take 32) (fun n ↦ F (64 + n)) hF2) fun v2 hv2 ↦
    hs_bind (hs2_mul _ x _) fun c0 hc0 ↦
    hs_bind (hs2_mul _ x _) fun c1 hc1 ↦
    hs_bind (hs2_mul _ x _) fun c2 hc2 ↦
    hs_bind (hs2_mul _ x _) fun c3 hc3 ↦
    hs_bind (hs2_mul _ x _) fun c4 hc4 ↦
    hs_bind (hs2_mul _ x _) fun c5 hc5 ↦
    hs_bind (hs2_mul _ x _) fun c6 hc6 ↦
    hs_bind (hs2_mul c0 (ls.getD 96 z) (ls.getD 97 z)) fun v96 hv96 ↦
    hs_bind (hs2_mul c1 v96 z) fun v96_1 hv96_1 ↦
    hs_bind (hs2_mul c2 v96_1 z) fun v96_2 hv96_2 ↦
    hs_bind (hs2_mul c3 v96_2 z) fun v96_3 hv96_3 ↦
    hs_bind (hs2_mul c4 v96_3 z) fun v3 hv3 ↦
    hs_bind (hs2_mul c5 v2 v3) fun v1 hv1 ↦
    hs_mono (hs2_mul c6 v0 v1) fun r hr ↦ ?_
  rw [hr, hv1, hv3, hv96_3, hv96_2, hv96_1, hv96, hz,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4, ha5, hb5, ha6, hb6,
    hv0, hv2, hF 96 (by decide), hF 97 (by decide), foldN_98 (ev2 M x) rs F hZero]
  simp only [add_zero, List.drop_zero]

def valAtW128N98 (z one : C2) (k : List C2 × List C2) (κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : BM (C2 × List C2) :=
  vChain z k.1 (max (κ + 1) 7 - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) 7)) >>= fun nws ↦
  mapB (novG z one nws) (List.range 7) >>= fun novs ↦
  g2Dot z ((List.range 7).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldG98 z ⟨pc, z.re⟩ rc ((List.range 98).map (laneCN 98 z.re r)) >>= fun fv ↦
  g2Add fv hv >>= fun o ↦ pure (o, nws)

def valsGenW128N98 (_h κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2 × List (List C2)) :=
  valsPre κ 7 gate >>= fun e ↦
    mapB (fun k ↦ valAtW128N98 e.1 e.2.1 e.2.2 κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)

/-! ## 3. 3-Mode `Q_sig` (`qsigLeaf4` for `b = 0` & `qsigPure4` for `b = 2`) -/

/-- `VInner4` wire magic (`"Slvm4\0\0\2"`, little-endian). -/
def magicInner4K : FK := w64 0x020000346D766C53

/-- Header copy for `Leaf4_t8` (`b = 0`, `n = 2^17`, `magic = magicInner4K`). -/
def hdrCopyLeaf4 (hd sb fg : ℕ) : BM Unit := do
  let _ ← seqAll ((Lvm6.Q.hdrPairs6 hd sb).map fun pr => assertEq (kc pr.1) (kc pr.2) (kc fg))
  assertEqK (kc (sb + Lvm6.Q.hdrW 0)) magicInner4K (kc fg)
  assertEqK (kc (sb + Lvm6.Q.hdrW 1)) 0 (kc fg)
  assertEqK (kc (hd + 13)) Lvm6.Q.nStarK (kc fg)

/-- Header copy for honest 2-child `Pure4` (`b ∈ {1, 2}`, `n = 0`, `magic = magicInner4K`):
checks `hdrPairs6`, `magic = magicInner4K`, `(b + 1) * (b + 2) = 0` (`b ∈ {1, 2}`), and `n = 0`. -/
def hdrCopyPure4 (hd sb fg : ℕ) : BM Unit := do
  let _ ← seqAll ((Lvm6.Q.hdrPairs6 hd sb).map fun pr => assertEq (kc pr.1) (kc pr.2) (kc fg))
  assertEqK (kc (sb + Lvm6.Q.hdrW 0)) magicInner4K (kc fg)
  let b1 ← addK (kc (sb + Lvm6.Q.hdrW 1)) (w64 1)
  let b2 ← addK (kc (sb + Lvm6.Q.hdrW 1)) (w64 2)
  let z ← const .K 0 (kc fg)
  let bp ← mad b1 b2 z
  assert0 bp (kc fg)
  assertEqK (kc (hd + 13)) 0 (kc fg)

/-- Single-walk signature circuit for `Leaf4_t8` (`b = 0`). -/
def qsigLeaf4 (I : SigIn) (sb : ℕ) : BM SigOut := do
  hdrCopyLeaf4 I.hd sb I.flag
  qsigNoSl I

/-- Honest 2-child `Pure4` (`b ∈ {1, 2}`, `n = 0`) single-walk signature & statement circuit (`448` KS rows:
`447` WOTS walk rows via `qsigW` + row `447` `nodeStmt(c', h)` via `twoLanes 0x4E`!).
Replaces `qsigNoSl`'s `b ∈ {0,1} ∧ 1 ≤ n` check with `hdrCopyPure4` (`b ∈ {1,2}, n = 0`), `vk' = vk`,
and `cL = y_447 = nodeStmt(c', h)` (fitting inside `ksPL`'s `449` aliased KS rows with zero layout change!). -/
def qsigPure4 (I : SigIn) (sb : ℕ) : BM SigOut := do
  hdrCopyPure4 I.hd sb I.flag
  let pre ← gPre I
  let o ← qsigW I pre
  let pns ← getPtr
  let _ ← loop [] (twoLanes pre.1.n 0x4E I.bcl I.bh 0)
  let _ ← seqAll ((List.range 17).map fun l => assertEq (kc (pns.k + l)) (kc (I.xs + 7599 + l)) (kc I.flag))
  let _ ← seqAll ((List.range 4).map fun l => assertEq (kc (I.hd + 1 + l)) (kc (I.vk + l)) (kc I.flag))
  let _ ← seqAll ((List.range 4).map fun l => assertEq (kc (I.cL + l)) (kc (I.ys + 4 * 447 + l)) (kc I.flag))
  pure o

theorem hdrCopyLeaf4_spec {c : Ctx} {M : Mem} {hd sb fg : ℕ} {p : Ptr}
    (h : Ok c M (hdrCopyLeaf4 hd sb fg) p) (hg : M.k fg = 1) :
    (∀ pr ∈ Lvm6.Q.hdrPairs6 hd sb, M.k pr.1 = M.k pr.2) ∧
      M.k (sb + Lvm6.Q.hdrW 0) = magicInner4K ∧ M.k (sb + Lvm6.Q.hdrW 1) = 0 ∧
      M.k (hd + 13) = Lvm6.Q.nStarK := by
  unfold hdrCopyLeaf4 at h
  obtain ⟨q1, h1, h2⟩ := ok_bind h
  obtain ⟨q2, h2, h3⟩ := ok_bind h2
  obtain ⟨q3, h3, h4⟩ := ok_bind h3
  refine ⟨fun pr hpr => ?_, Lvm6.Q.assertEqK_spec' h2 hg,
    Lvm6.Q.assertEqK_spec' h3 hg, Lvm6.Q.assertEqK_spec' h4 hg⟩
  obtain ⟨q, hq⟩ := ok_seqAll _ _ h1 _ (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
  exact assertEqKK_spec hq.1 hq.2 hg

theorem hdrCopyPure4_spec {c : Ctx} {M : Mem} {hd sb fg : ℕ} {p : Ptr}
    (h : Ok c M (hdrCopyPure4 hd sb fg) p) (hg : M.k fg = 1) :
    (∀ pr ∈ Lvm6.Q.hdrPairs6 hd sb, M.k pr.1 = M.k pr.2) ∧
      M.k (sb + Lvm6.Q.hdrW 0) = magicInner4K ∧
      (M.k (sb + Lvm6.Q.hdrW 1) = w64 1 ∨ M.k (sb + Lvm6.Q.hdrW 1) = w64 2) ∧
      M.k (hd + 13) = 0 := by
  unfold hdrCopyPure4 at h
  obtain ⟨q1, h1, h⟩ := ok_bind h
  obtain ⟨q2, h2, h⟩ := ok_bind h
  obtain ⟨q3, h3, h⟩ := ok_bind h
  obtain ⟨q4, h4, h⟩ := ok_bind h
  obtain ⟨q5, h5, h⟩ := ok_bind h
  obtain ⟨q6, h6, h⟩ := ok_bind h
  obtain ⟨q7, h7, h8⟩ := ok_bind h
  refine ⟨fun pr hpr => ?_, Lvm6.Q.assertEqK_spec' h2 hg, ?_, Lvm6.Q.assertEqK_spec' h8 hg⟩
  · obtain ⟨q, hq⟩ := ok_seqAll _ _ h1 _ (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
    exact assertEqKK_spec hq.1 hq.2 hg
  · have hb1 : M.k q2.k = M.k (sb + Lvm6.Q.hdrW 1) + w64 1 := by
      simpa [addK, zero_mul, add_zero] using linK_spec h3.1
    have hb2 : M.k q3.k = M.k (sb + Lvm6.Q.hdrW 1) + w64 2 := by
      simpa [addK, zero_mul, add_zero] using linK_spec h4.1
    have hz : M.k q4.k = 0 := by
      simpa [const, lin, rowRes, Ptr.at] using const_K_spec h5.1
    have hbp : M.k q5.k =
        (M.k (sb + Lvm6.Q.hdrW 1) + w64 1) * (M.k (sb + Lvm6.Q.hdrW 1) + w64 2) + 0 := by
      have hm := mulAddK_spec h6.1
      simpa [mad, mulAdd, rowRes, Ptr.at, addK, const, lin, hb1, hb2, hz] using hm
    have ha0 : M.k q5.k = 0 := by
      have h0 := assert0K_spec h7.2
      simp only [rowRes, Ptr.at, addK, const, lin] at h0
      rwa [hg, one_mul] at h0
    rw [hbp, add_zero] at ha0
    rcases mul_eq_zero.mp ha0 with h0 | h0
    · left
      have := congrArg (· + w64 1) h0
      simpa [add_assoc, FK.add_self] using this
    · right
      have := congrArg (· + w64 2) h0
      simpa [add_assoc, FK.add_self] using this

/-- `K9`-safe `SigOut` theorem for `qsigLeaf4`: takes an explicit `so : SigOut` bound by `hso` so the
statement never contains a bare `(qsigLeaf4 ...).1` tuple projection (`leanprover/lean4#16973`). -/
theorem qsigLeaf4_sound {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} {sb : ℕ} {so : SigOut}
    (hln : 1 ≤ I.ln ∧ I.ln ≤ 62) (h : Ok c M (qsigLeaf4 I sb) p) (hg : M.k I.flag = 1)
    (hks : SigKSin I M.k) (hso : (qsigLeaf4 I sb p).1 = so) (hbits : SigBits I so M.k)
    (hinj : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) :
    SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true ∧ ChildOkS I M.k ∧
      (∀ pr ∈ Lvm6.Q.hdrPairs6 I.hd sb, M.k pr.1 = M.k pr.2) ∧
      M.k (sb + Lvm6.Q.hdrW 0) = magicInner4K ∧ M.k (sb + Lvm6.Q.hdrW 1) = 0 ∧
      M.k (I.hd + 13) = Lvm6.Q.nStarK := by
  subst hso
  unfold qsigLeaf4 at h hbits
  obtain ⟨hc, hS, -⟩ := Lvm.QSig.ok_bind' h
  simp only [out_bind_eq] at hbits
  obtain ⟨hsig, hchild⟩ := qsigNoSl_sound hln hS hg hks hbits hinj
  exact ⟨hsig, hchild, hdrCopyLeaf4_spec hc hg⟩

/-- `K9`-safe header & binding soundness of honest 2-child `qsigPure4` (`b ∈ {1, 2}`, `n = 0`, `vk' = vk`,
`cL = y_447`, and `qsigW` walk holds): zero bare tuple projections in theorem type. -/
theorem qsigPure4_sound {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} {sb : ℕ} {so : SigOut}
    (h : Ok c M (qsigPure4 I sb) p) (hg : M.k I.flag = 1) (hso : (qsigPure4 I sb p).1 = so) :
    (∀ pr ∈ Lvm6.Q.hdrPairs6 I.hd sb, M.k pr.1 = M.k pr.2) ∧
      M.k (sb + Lvm6.Q.hdrW 0) = magicInner4K ∧
      (M.k (sb + Lvm6.Q.hdrW 1) = w64 1 ∨ M.k (sb + Lvm6.Q.hdrW 1) = w64 2) ∧
      M.k (I.hd + 13) = 0 ∧
      (∀ l < 4, M.k (I.hd + 1 + l) = M.k (I.vk + l)) ∧
      (∀ l < 4, M.k (I.cL + l) = M.k (I.ys + 4 * 447 + l)) ∧
      (∃ qW, Ok c M (qsigW I so.pre) qW ∧ (qsigW I so.pre qW).1 = so) := by
  subst hso
  unfold qsigPure4 at h
  obtain ⟨h1, h, e1⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨h2, h, e2⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨h3, h, e3⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨q4, h4, h⟩ := ok_bind h
  obtain ⟨q5, h5, h⟩ := ok_bind h
  obtain ⟨q6, h6, h⟩ := ok_bind h
  obtain ⟨q7, h7, h⟩ := ok_bind h
  obtain ⟨q8, h8, -⟩ := ok_bind h
  have hhdr := hdrCopyPure4_spec h1 hg
  have hvk : ∀ l < 4, M.k (I.hd + 1 + l) = M.k (I.vk + l) := fun l hl => by
    obtain ⟨q, hq⟩ := ok_seqAll _ _ h7 _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)
    exact assertEqKK_spec hq.1 hq.2 hg
  have hcL : ∀ l < 4, M.k (I.cL + l) = M.k (I.ys + 4 * 447 + l) := fun l hl => by
    obtain ⟨q, hq⟩ := ok_seqAll _ _ h8 _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)
    exact assertEqKK_spec hq.1 hq.2 hg
  have hE : (qsigPure4 I sb p).1 =
      (qsigW I (gPre I (p.adv (hdrCopyPure4 I.hd sb I.flag p).2)).1
        ((p.adv (hdrCopyPure4 I.hd sb I.flag p).2).adv
          (gPre I (p.adv (hdrCopyPure4 I.hd sb I.flag p).2)).2)).1 := by
    rw [qsigPure4]
    exact e1.trans (e2.trans (e3.trans (by simp only [out_bind_eq, pure_apply_eq])))
  have hpre : (qsigW I (gPre I (p.adv (hdrCopyPure4 I.hd sb I.flag p).2)).1
      ((p.adv (hdrCopyPure4 I.hd sb I.flag p).2).adv
        (gPre I (p.adv (hdrCopyPure4 I.hd sb I.flag p).2)).2)).1.pre =
      (gPre I (p.adv (hdrCopyPure4 I.hd sb I.flag p).2)).1 := by
    unfold qsigW
    simp only [out_bind_eq, pure_apply_eq]
  rw [hE, hpre]
  exact ⟨hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2, hvk, hcL, _, h3, rfl⟩

/-! ## 4. Exact 4-ary Stream Lane Walk (`Geo4`) & Opening Row Readers (`canonOpenRows4`) -/

/-- Exact stream lane step of one `Item4` (with `cap4` emitting 4 chunks of `73` words = `292` words). -/
def layStep4 (L : List Lev4) (it : Item4) (a : ℕ) : ℕ :=
  match it with
  | .E k => a + 2 * k
  | .K k => a + k
  | .cap4 _ => a + 4 * capChunkStride4
  | .G _ => a + 10
  | .D k => a + 9 * k
  | .B => a + 9
  | .pos i _ => a + 10 + 9 * ((L.getD i default).draws - 1)
  | .open4 _ => a

/-- Walk a 4-ary schedule tracking exact stream word lane `a` and byte offset `off`. -/
def walkA4 (L : List Lev4) : List Item4 → List ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | it :: its, lens, a, off =>
    a :: (match it with
      | .E _ | .K _ => walkA4 L its lens (layStep4 L it a) off
      | .open4 i =>
        let n := Shape4.queriesI4 L (.open4 i)
        let off' := off + Lvm.QLink.slenS (lens.take n)
        walkA4 L its (lens.drop n) (off' / 8 + 5) off'
      | _ =>
        let n := Shape4.queriesI4 L it
        let off' := off + Lvm.QLink.slenS (lens.take n)
        walkA4 L its (lens.drop n) (off' / 8 + 5) off')

structure Geo4 where
  ln : Array ℕ
  it : Array Item4
  L  : List Lev4

def Geo4.laneAt (G : Geo4) (i : ℕ) : ℕ := G.ln.getD i 0
def Geo4.itAt (G : Geo4) (i : ℕ) : Item4 := G.it.getD i (.B)

def Geo4.drawsAt (G : Geo4) (i : ℕ) : List C2 :=
  let a := G.laneAt i
  match G.itAt i with
  | .G _ => [ld2 (a + 1)]
  | .D k => (List.range k).map fun j ↦ ld2 (a + 9 * j)
  | .B => [ld2 a]
  | .pos l _ => ld2 (a + 1) :: (List.range ((G.L.getD l default).draws - 1)).map fun j ↦ ld2 (a + 10 + 9 * j)
  | _ => []

def Geo4.scalarsAt (G : Geo4) (i : ℕ) : List C2 :=
  match G.itAt i with
  | .E n => (List.range n).map fun j ↦ ld2 (G.laneAt i + 2 * j)
  | _ => []

def Geo4.drawsIn (G : Geo4) (lo hi : ℕ) : List C2 :=
  (List.range (hi - lo)).flatMap fun d ↦ G.drawsAt (lo + d)

def mkGeo4 (L : List Lev4) (P : List PE6) (s : List Item4) : Geo4 :=
  let lns := walkA4 L s ((lens6 P).drop 2) (bOff6 P 2 / 8 + 5) (bOff6 P 2)
  ⟨lns.toArray, s.toArray, L⟩

/-- Canonical 4-ary row-major opened leaf row `k` at opening `o : Open4Q` (`wd` total word slots). -/
def canonOpenRow4 (o : Open4Q) (wd b k : ℕ) : List (Option ℕ) :=
  List.replicate (wd - o.row / 8) none ++
    (List.range (o.row / 8)).map fun j ↦ some (b + k * posStride4 o + j)

def canonOpenRows4 (o : Open4Q) (wd b : ℕ) : List (List (Option ℕ)) :=
  (List.range o.t).map (canonOpenRow4 o wd b)

/-- 4-ary `lv = 6` mid-level WHIR check reading directly from exact `Geo4` item lanes & `Open4Q` rows. -/
def levelGenW4 {kq : ℕ} (ℓ ko _t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (valsGW : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell →
      BM (List C2 × List (List C2)))
    (aRnd aHi aOod aPos aLam : ℕ) (o : Open4Q) (eOpen wdI : ℕ) (gate : Cell) :
    BM (List RndC × TailOutC × List (List C2)) :=
  roundsGen 16 ℓ aRnd gate >>= fun rc ↦
  posG (fun j ↦ ansAt aPos j) gate >>= fun ps ↦
  valsGW rc ((List.range ℓ).map fun j ↦ ld2 (aHi + 2 * j)) ps
    (canonOpenRows4 o wdI (eOpen + 1)) gate >>= fun r ↦
  pure (rc, ⟨(List.range ℓ).map fun j ↦ ld2 (aHi + 2 * j),
    List.ofFn (fun j : Fin (ko + 1) ↦ ansAt aOod j),
    ld2 (aOod + 9 * ko), ps, ansAt aLam 0, r.1⟩, r.2)

/-- 4-ary `lv = 6` final-level WHIR check reading directly from exact `Geo4` item lanes & `Open4Q` rows. -/
def finGen4 {kq : ℕ} (nf κ ℓ : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (fvG : List RndC → List Cell → List (List (Option ℕ)) → Cell → BM (List C2))
    (fpG : List C2 → List Cell → Cell → BM (List C2)) (wG : List RndC → List C2 → Cell → BM C2)
    (aRnd aSc aPos aSum : ℕ) (o : Open4Q) (eOpen wdI : ℕ) (σc : C2) (gate : Cell) : BM FinOutC :=
  let rc := roundsCells ℓ aRnd
  let sc := (List.range nf).map fun j ↦ ld2 (aSc + 2 * j)
  posG (fun j ↦ ansAt aPos j) gate >>= fun ps ↦
  fvG rc ps (canonOpenRows4 o wdI (eOpen + 1)) gate >>= fun fs ↦
  fpG sc ps gate >>= fun es ↦
  chkEqsG fs es gate >>= fun _ ↦
  foldsCG σc rc >>= fun σf ↦
  sc2 κ aSum σf >>= fun sr ↦
  g2Zero σc >>= fun z ↦
  mleG z κ sc sr.1 >>= fun mv ↦
  wG rc sr.1 gate >>= fun wv ↦
  g2Mul wv mv sr.2 >>= fun e ↦
  g2Assert e gate >>= fun _ ↦
  pure ⟨rc, sc, ps, sr.1⟩

/-- 2-OOD level interface output cells (matching `tailP2_4ary` / `glued2` / `gluedC2` verbatim). -/
structure TailOut2C where
  hi  : List C2
  z   : List C2
  z'  : List C2
  y   : C2
  y'  : C2
  ps  : List Cell
  lam : C2
  c   : List C2

/-- Sound 2-OOD 4-ary `lv = 6` mid-level WHIR check reading ungrinded `.D (2 * (ko + 1))` OOD draws
at `aOod + 9 * j`, `.E 2` answers at `aY` / `aY + 2`, `.pos` at `aPos`, and `.G` `lam` at `aLam`. -/
def levelGenW4_2 {kq : ℕ} (ℓ ko _t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (valsGW : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell →
      BM (List C2 × List (List C2)))
    (aRnd aHi aOod aY aPos aLam : ℕ) (o : Open4Q) (eOpen wdI : ℕ) (gate : Cell) :
    BM (List RndC × TailOut2C × List (List C2)) :=
  roundsGen 16 ℓ aRnd gate >>= fun rc ↦
  posG (fun j ↦ ansAt aPos j) gate >>= fun ps ↦
  valsGW rc ((List.range ℓ).map fun j ↦ ld2 (aHi + 2 * j)) ps
    (canonOpenRows4 o wdI (eOpen + 1)) gate >>= fun r ↦
  pure (rc, ⟨(List.range ℓ).map fun j ↦ ld2 (aHi + 2 * j),
    (List.range (ko + 1)).map fun j ↦ ld2 (aOod + 9 * j),
    (List.range (ko + 1)).map fun j ↦ ld2 (aOod + 9 * (ko + 1 + j)),
    ld2 aY, ld2 (aY + 2), ps, ansAt aLam 0, r.1⟩, r.2)

/-- 2-OOD claim glue (`gluedC2`): `foldsC ℓ rs σ + lam * y + lam^2 * y' + ∑_k lam^(k+3) * c_k`. -/
def claimGlue2G (σc : C2) (rc : List RndC) (oc : TailOut2C) : BM C2 := do
  let σf ← foldsCG σc rc
  let z ← g2Zero σc
  let acc1 ← g2Mul oc.lam oc.y σf
  let lam2 ← g2Mul oc.lam oc.lam z
  let acc2 ← g2Mul lam2 oc.y' acc1
  psumG z oc.lam oc.c lam2 acc2

/-- 2-OOD weight glue (`glued2`): `W ∘ φ + lam * ood_z + lam^2 * ood_z' + ∑_k lam^(k+3) * col_k`. -/
def glueGW2 (wGp : List RndC → List C2 → Cell → BM C2) (rcP : List RndC) (oc : TailOut2C)
    (wss : List (List C2)) (rc : List RndC) (τ : List C2) (gate : Cell) : BM C2 := do
  let y := rc.map (·.α) ++ τ
  let pv ← wGp rcP y gate
  let z ← g2Zero oc.lam
  let one ← g2Const 1 z
  let ev ← prodFG z one (eqFac z one oc.z) oc.z.length y
  let acc1 ← g2Mul oc.lam ev pv
  let lam2 ← g2Mul oc.lam oc.lam z
  let ev' ← prodFG z one (eqFac z one oc.z') oc.z'.length y
  let acc2 ← g2Mul lam2 ev' acc1
  colsGW z one oc.lam y oc.z.length wss lam2 acc2

/-! ## 4b. Disjoint `M = 21` `Pure4` Stack Map (`ksRowOff4 = 60`, `sigI4`, `ksPInner4`, `regTgt4`) -/

/-- `2^9`-aligned KS row offset inside `xs`/`ys` (`1536 + 60 = 1596`, `60 + 449 = 509 ≤ 512`). -/
def ksRowOff4 : ℕ := 60

/-- `Q_sig` cell layout for `VInner4`: shifts `{ys, yc, yls, yns, xs}` by `+60` rows inside the
existing `4 * 2^9` and `17 * 2^9` `.ks` regions so both `xs` and `ys` have `2^9`-aligned stack targets. -/
def sigI4 : SigIn :=
  { sigI with
    ys  := ysC + 4 * ksRowOff4
    yc  := ysC + 4 * (ksRowOff4 + 430)
    yls := ysC + 4 * (ksRowOff4 + 447)
    yns := ysC + 4 * (ksRowOff4 + 448)
    xs  := xsC + 17 * ksRowOff4 }

/-- Exact `M = 21` `Pure4` KS stack targets (`Y` at `96 * 2^12`, `X` at `1536 * 2^10`,
`rowY = 1536 / 3584` aligned to `2^9`, `rowMd` switched by `(copy, isB2)`:
`1589 = nBlkLeaf4_t8 - 1`, `1162 = nBlkPure4_t7 - 1`, `3637 = 2048 + 1589`). -/
def ksTInner4 (copy : ℕ) (isB2 : Bool) : Lvm6.KSP.KSTgt :=
  ⟨96 * 2 ^ 12,
   1536 * 2 ^ 10 + (if copy = 0 then 0 else 512),
   2 ^ 12, 2 ^ 10,
   if copy = 0 then 1536 else 2048 + 1536,
   3072,
   if copy = 0 then (if isB2 then 1162 else 1589) else 2048 + 1589⟩

/-- `VInner4` KS alias cell windows: `17 × 509` (`2^9`), `4 × 509` (`2^9`), `ysl = 0`, `md = 4`. -/
def ksCDInner4 : Lvm6.KSP.KSCells :=
  ⟨xsC, ysC, ysC + 4 * 2 ^ 9, mdC, 17, ksRowOff4 + 449, 9, 4, ksRowOff4 + 449, 9, 0, 9⟩

def ksPInner4 (copy : ℕ) (isB2 : Bool) : Lvm6.KSP.KSParams :=
  (ksTInner4 copy isB2).params ksCDInner4

theorem ksPInner4_ok :
    (ksPInner4 0 false).Ok ∧ (ksPInner4 0 true).Ok ∧ (ksPInner4 1 false).Ok := by
  decide

def ksWOf4 (copy : ℕ) (isB2 : Bool) (lay : Lay) : ℕ → ℕ :=
  Lvm6.KSP.ksWOf (ksPInner4 copy isB2) lay

def ksTgt4 (copy : ℕ) (isB2 : Bool) (lay : Lay) (r : YReg) : ℕ :=
  Lvm6.KSP.ksTgt (ksPInner4 copy isB2) lay r

/-- Disjoint `M = 21` `Pure4` stack target for every virtual/committed region of Copy `0`/`1`:
* `.com` (`2^19` words): Copy 0 at `1 * 2^19 = [524288, 1048576)`, Copy 1 at `2 * 2^19 = [1048576, 1572864)`;
* `.sflat`: Copy 0 at `10 * 2^15 = 327680`, Copy 1 at `11 * 2^15 = 360448`;
* `.sigma`: Copy 0 at `174 * 2^11 = 356352`, Copy 1 at `190 * 2^11 = 389120`;
* `.ks`: `ksTgt4 copy isB2 lay r`. -/
def regTgt4 (copy : ℕ) (isB2 : Bool) (lay : Lay) (r : YReg) : ℕ :=
  match r.src with
  | .com   => (if copy = 0 then 1 else 2) * 2 ^ 19 + r.base
  | .sflat => (if copy = 0 then 10 else 11) * 2 ^ 15
  | .sigma => (if copy = 0 then 174 else 190) * 2 ^ 11
  | .ks    => ksTgt4 copy isB2 lay r
  | _      => 0

def regsOf4 (copy : ℕ) (isB2 : Bool) (lay : Lay) (s : Lvm.Typed.YSrc) : List (Lvm.Typed.YReg × ℕ) :=
  (lay.yregs.filter fun r ↦ r.src == s).map fun r ↦ (r, regTgt4 copy isB2 lay r)

/-! ## 5. Concrete `Leaf4_t8` (`b = 0`, `M = 21`) Circuit (`famLeaf4`, `progLeaf4`) & `LSpec` -/

def geoLeaf4 : Geo4 := mkGeo4 PLeaf4_t8.levels planLeaf4_t8 schedLeaf4_t8

def iT_L4 : ℕ := PLeaf4_t8.commitPart2.length
def iR_L4 : ℕ := iT_L4 + PLeaf4_t8.treePart.length
def iO_L4 : ℕ := iR_L4 + (PLeaf4_t8.ringPart false).length

def aTreeLeaf4 : ℕ := geoLeaf4.laneAt iT_L4

/-- Position-bit blocks for `Leaf4_t8` inside `ccbC`: L0 `kq = 5` (`768` cells at `0`), L1 `kq = 3` (`512` cells at `1024`). -/
def bOf4 (B j : ℕ) : ℕ := B + [0, 1024].getD j 0

/-- `Q_link` layout for `Leaf4_t8`: `m = 16`, `K = 6`, `aQ = 10` (`781 <= 1,024` chain entries!). -/
def lay6Leaf4 : Layout6 := ⟨sbC, pbC + 1, qtC, bbC, 16, 6, 10, pbC + 7⟩

/-- Scaled eq-tree: given `base` and `vs = [v_0, ..., v_{k-1}]`, returns the `2^k` values
`base * eqAt vs i` for `i < 2^k` using only `2^k - 1` `E2` multiplications (`a*v`, `a + a*v`)! -/
def eqTreeScaledG (z : C2) (base : C2) : List C2 → BM (List C2)
  | [] => pure [base]
  | v :: vs =>
    eqTreeScaledG z base vs >>= fun rest ↦
      mapB (fun a ↦ g2Mul a v z >>= fun av ↦ g2Add a av >>= fun a0 ↦ pure (a0, av)) rest >>= fun prs ↦
        pure (prs.flatMap fun p ↦ [p.1, p.2])

/-- Multi-group level-0 weight batching: evaluates a list of claim-batch generators `List C2 → Cell → BM (List C2)`
at the single shared point `x := τ ++ rc.map (·.α)`, flattens all claim weights in exact claim order,
and applies Horner at `lc`! -/
def wBatchGMulti (Gs : List (List C2 → Cell → BM (List C2))) (lc : C2) (rc : List RndC) (τ : List C2)
    (gate : Cell) : BM C2 :=
  mapB (fun G ↦ G (τ ++ rc.map (·.α)) gate) Gs >>= fun wss ↦
    g2Zero lc >>= fun z ↦ QC.hornerG z lc wss.flatten

/-- Single-claim wrapper for `wBatchGMulti`. -/
def wSingle (G : List C2 → Cell → BM C2) : List C2 → Cell → BM (List C2) :=
  fun x g ↦ G x g >>= fun v ↦ pure [v]

/-- Shared-prefix eqBits fan: computes `[eqBitsClaimG pre (base + m) (loLen + hiLen) x | m < count]`
where `base = hiVal * 2^loLen` (`count <= 2^loLen`), computing `eqPt pre` and `eqAt hiVal` ONLY ONCE! -/
def eqBitsFanG (pre : List C2) (loLen hiVal hiLen count : ℕ) (x : List C2) (gate : Cell) : BM (List C2) := do
  let z ← g2Zero ⟨gate, gate⟩
  let one ← g2Const 1 z
  let ePre ← eqPtG z one pre (x.take pre.length)
  let eHi ← eqAtG z one ((x.drop (pre.length + loLen)).take hiLen) hiVal
  let base ← g2Mul ePre eHi z
  let tree ← eqTreeScaledG z base ((x.drop pre.length).take loLen)
  pure (tree.take count)

/-- Shared-prefix even-strided eqBits fan: computes `[eqBitsClaimG pre (2 * m) (1 + loLen) x | m < 2^loLen]`
(`bit 0 = 0`, next `loLen` bits = `m`), computing `eqPt pre` and `1 + x[pre.length]` ONLY ONCE! -/
def eqBitsEvenFanG (pre : List C2) (loLen : ℕ) (x : List C2) (gate : Cell) : BM (List C2) := do
  let z ← g2Zero ⟨gate, gate⟩
  let one ← g2Const 1 z
  let ePre ← eqPtG z one pre (x.take pre.length)
  let e0 ← g2Add one (x.getD pre.length z)
  let base ← g2Mul ePre e0 z
  eqTreeScaledG z base ((x.drop (pre.length + 1)).take loLen)

/-- CC 2-level WHIR check for sound 2-OOD + L1-sc9 `Static-449` `Leaf4` (`M = 21`, `fold = [7, 5]`, `tail = 9`,
`ht = [22, 20]`, `q = [27, 20]`, `gQ = [21, 20]`, `L0 = 768 B` exact `TreeOkG 18` 96-lane mask via `valsGenW128Tree96`,
`L1 = 512 B`, `fpGenHorner10_5`). -/
def ccGoLeaf4 (t : TreeOutC) (B : ℕ) (gate : Cell) : BM Unit := do
  let pr ← ccPreL t
  let z := pr.1
  let tv := pr.2.2
  let kC : Cell → C2 := fun k ↦ ⟨k, z.re⟩
  let z0All := geoLeaf4.drawsIn 1 2
  let z0 := z0All.take 21
  let z0' := z0All.drop 21
  let y0 := geoLeaf4.scalarsAt 2
  let vs := y0 ++ tv ++ ((List.range 4).map fun m ↦ t.dd.getD (4 + m) z) ++
    ((List.range 4).map fun m ↦ kC (hdrLaneC (3 + m)))
  let rp ← ringPhaseLeafGen 16 t.s vs (geoLeaf4.laneAt iR_L4) gate
  let o0 := opensLeaf4_t8.getD 0 default
  let o1 := opensLeaf4_t8.getD 1 default
  let i0Rnd := iO_L4
  let i0Hi  := i0Rnd + 21
  let i0Ood := i0Hi + 3
  let i0Y   := i0Ood + 1
  let i0Pos := i0Ood + 2
  let i0Lam := i0Pos + 1
  let i1Rnd := i0Lam + 2
  let i1Sc  := i1Rnd + 15
  let i1Pos := i1Sc + 2
  let i1Sum := i1Pos + 2
  let (r0, c0, p0) ← levelGenW4_2 7 13 o0.t
    (posGen (bOf4 B 0) 22 5 5 o0.t) (valsGenW128Tree96 22 14)
    (geoLeaf4.laneAt i0Rnd) (geoLeaf4.laneAt i0Hi) (geoLeaf4.laneAt i0Ood)
    (geoLeaf4.laneAt i0Y) (geoLeaf4.laneAt i0Pos) (geoLeaf4.laneAt i0Lam)
    o0 (eLane6 planLeaf4_t8 o0.i0) 96 gate
  let s1 ← claimGlue2G rp.val r0 c0
  let cGs : List (List C2 → Cell → BM (List C2)) :=
    [wSingle (eqClaimG z0),
     wSingle (ringClaimG 21 (t.pt.take 21) rp.ft rp.gt),
     wSingle (eqClaimG z0'),
     eqBitsEvenFanG t.ρ 3,
     fun x g ↦ do
       let z' ← g2Zero ⟨g, g⟩
       let one' ← g2Const 1 z'
       let e0 ← eqAtG z' one' (x.take 18) 0
       let eTop ← g2Mul e0 (x.getD 20 z') z'
       eqTreeScaledG z' eTop ((x.drop 18).take 2)]
  let w0 := wBatchGMulti cGs rp.lam
  let w1 := glueGW2 w0 r0 c0 p0
  let _ ← finGen4 517 9 5 (posGen (bOf4 B 1) 20 6 3 o1.t)
    (fvGen 20 5 9) fpGenHorner10_5 w1
    (geoLeaf4.laneAt i1Rnd) (geoLeaf4.laneAt i1Sc) (geoLeaf4.laneAt i1Pos)
    (geoLeaf4.laneAt i1Sum) o1 (eLane6 planLeaf4_t8 o1.i0) 64 s1 gate
  pure ()

/-- **Complete deployed `Static-449` `Leaf4` (`b = 0`) circuit (`famLeaf4`)**:
`treeG6 18`, 4-ary `128 B` `linkProgram4` (zero `.tag228` projection!), single-walk `qsigLeaf4 sigI4`, `ccGoLeaf4`. -/
def famLeaf4 : BM Unit :=
  treeG6 18 aTreeLeaf4 gateC >>= fun t ↦
    linkProgram4 planLeaf4_t8 opensLeaf4_t8 lay6Leaf4 >>= fun _ ↦
      (qsigLeaf4 sigI4 sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
        ccGoLeaf4 t ccbC gateC

/-- Compiled `Program` of `Static-449` `Leaf4` (`b = 0`). -/
def progLeaf4 : Program := Lvm.VF.toProgramF nK 0 famLeaf4

/-! ## 6. Concrete Honest 2-Child `Static-449` `Pure4` (`b ∈ {1, 2}`, `M = 21`, `κs = 12`, `S = 3, D = 8`, explicit `Y`) -/

def geoPure4 : Geo4 := mkGeo4 levsPure4_t7 planPure4_t7 schedPure4_t7

def shPure4 : Shape4 := { PLeaf4_t8 with κs := 12, M := 21, levels := levsPure4_t7, finalLen := 517, gBatch := 17 }

def iSp_P4  : ℕ := shPure4.commitPart2.length
def iTy_P4  : ℕ := iSp_P4 + (spongePartD8 12).length
def iR_P4   : ℕ := iTy_P4 + typedPart2.length
def iO_P4   : ℕ := iR_P4 + (shPure4.ringPart false).length

def aSpPure4   : ℕ := geoPure4.laneAt iSp_P4
def aTyPure4   : ℕ := geoPure4.laneAt iTy_P4

/-- `Q_link` layout for 2-child `Pure4`: `m = 16`, `K = 6`, `aQ = 9` (`438 <= 512` chain entries -> HALF QLT size!). -/
def lay6Pure4 : Layout6 := ⟨sbC, pbC + 1, qtC, bbC, 16, 6, 9, pbC + 7⟩

/-! ### 6a. Honest `S = 3, D = 8` (`2` seg bits, `7` slot bits, explicit `Y`) Multi-Segment Sponge Caller -/

/-- Round constant for `D = 8, S = 3` multi-segment Keccak GKR (`step < 8`, `seg < 3`, `8 * 3 = 24` rounds). -/
def rcAtD8 (step seg : ℕ) : UInt64 := Lvm.keccakRC.getD (8 * (seg + 1) - step - 1) 0

def spHeadItemsD8 (h : ℕ) : List Lvm6.Item :=
  Lvm6.rep h [.G 1] ++ [.E 25, .G 4, .D 6, .E 1]

def layerItemsD8 (h : ℕ) : List Lvm6.Item :=
  Lvm6.rep (h + 2) (Lvm6.rnd 2 2) ++ Lvm6.rep 11 (Lvm6.rnd 3 2) ++ [.E 3, .G 2]

def midItemsD8 : List Lvm6.Item := Lvm6.rep 7 (Lvm6.rnd 2 2) ++ [.E 1]
def spEndItemsD8 : List Lvm6.Item := Lvm6.rep 7 (Lvm6.rnd 2 2) ++ [.E 64]

def spItemsD8 (h : ℕ) : List Lvm6.Item :=
  spHeadItemsD8 h ++ Lvm6.rep 8 (layerItemsD8 h) ++ midItemsD8 ++ spEndItemsD8

def aLinkPure4 : ℕ := layEnd (spItemsD8 12) aSpPure4

/-- `S = 3, D = 8` (`2` seg bits, `5` lane bits, `sl` length `7`) sponge head gadget: output segment is `seg = 2`. -/
def spHeadGMultiD8 (h a : ℕ) : BM SpHeadC :=
  let r := (List.range h).map fun i ↦ ld2 (a + 1 + 10 * i)
  let s1 := a + 10 * h
  let v := (List.range 25).map fun i ↦ ld2 (s1 + 2 * i)
  let s2 := s1 + 50
  let sl := ld2 (s2 + 1) :: (List.range 6).map fun i ↦ ld2 (s2 + 10 + 9 * i)
  let cst := ld2 (s2 + 64)
  g2Zero cst >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] (sl.drop 2) >>= fun lanes ↦
  g2EqTab z [one] (sl.take 2) >>= fun segs ↦
  g2Dot z ((lanes.take 25).zip v) >>= fun dot ↦
  g2Mul (segs.getD 2 z) dot cst >>= fun value ↦
  pure ⟨r, v, sl, cst, lanes, [], value⟩

def claim0MultiD8 (value : C2) (mu inst sl : List C2) : ClaimC :=
  ⟨value, mu, inst ++ sl.take 2, .first (sl.drop 2)⟩

def iotaSegD8 (z : C2) (step seg : ℕ) (fs : List C2) : BM C2 :=
  mapB (fun i ↦ g2Const (FE2.ringEquivE2.symm (Lvm.Q1.rcBitG (rcAtD8 step seg) i)) z) (List.range 7) >>= fun rcs ↦
  g2Dot z ((List.range 7).map fun i ↦ (rcs.getD i z, fs.getD i z))

def iotaMultiD8G (z one : C2) (P step : ℕ) (pt fs : List C2) : BM C2 :=
  g2EqTab z [one] (pt.drop P) >>= fun segs ↦
  mapB (fun m ↦ iotaSegD8 z step m fs) (List.range 3) >>= fun iotas ↦
  g2Dot z ((List.range 3).map fun m ↦ (segs.getD m z, iotas.getD m z))

abbrev lCD8 (κ q : ℕ) : ℕ := layEnd (Lvm6.rep (κ + 2) (Lvm6.rnd 2 2)) q
abbrev lDD8 (κ q : ℕ) : ℕ := layEnd (Lvm6.rep 11 (Lvm6.rnd 3 2)) (lCD8 κ q)
abbrev lED8 (κ q : ℕ) : ℕ := layEnd [.E 3] (lDD8 κ q)

def layBodyMultiD8 (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (dotG : List C2 → BM C2) : BM ClaimC :=
  let t0 := ld2 (lDD8 κ q)
  let t1 := ld2 (lDD8 κ q + 2)
  let t2 := ld2 (lDD8 κ q + 4)
  let β := ld2 (lED8 κ q + 1)
  iotaMultiD8G z one κ step claim.point fs >>= fun iota ↦
  g2Add claim.value iota >>= fun v0 ↦
  eqRounds6 q v0 claim.point >>= fun vp ↦
  sc4 11 (lCD8 κ q) vp.1 >>= fun lc ↦
  dotG lc.1 >>= fun dot ↦
  g2One t1 >>= fun t1' ↦ g2Mul t1' t2 t0 >>= fun m ↦
  g2Mul dot m lc.2 >>= fun e2 ↦ g2Assert e2 gate >>= fun _ ↦
  g2Mul β t2 t1 >>= fun tt ↦ g2Mul β tt t0 >>= fun v' ↦
  pure ⟨v', [], vp.2, .lt lc.1 β⟩

def layWMultiD8 (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) : WRep → BM ClaimC
  | .first rl =>
    g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B >>= fun fs ↦
      layBodyMultiD8 κ step q claim gate z one fs (firstDotG z one B)
  | .lt pos β =>
    if pos.length = 11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBodyMultiD8 κ step q claim gate z one fs (ltDotG z one B (pos.take 6))
    else failG claim one gate

def layer6MultiD8G (κ step q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layWMultiD8 κ step q claim gate z one claim.w

def laysMultiD8G (κ : ℕ) : List ℕ → ℕ → ClaimC → Cell → BM ClaimC
  | [], _, claim, _ => pure claim
  | step :: steps, q, claim, gate =>
    layer6MultiD8G κ step q claim gate >>= fun o ↦
      laysMultiD8G κ steps (layEnd (layerItemsD8 κ) q) o gate

/-- `S = 3, D = 8` (`2` committed mid-states `m ∈ {0, 1}` at slots `25*(m+1)+l < 75 < 128`, `7` slot bits). -/
def spMidGMultiD8 (q : ℕ) (cst : C2) (rseg lanes : List C2) (gate : Cell) : BM (List C2 × C2) :=
  sc2 7 q cst >>= fun om ↦
  let cout := ld2 (q + 98)
  g2Zero cout >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] om.1 >>= fun tab ↦
  g2EqTab z [one] rseg >>= fun segs ↦
  mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
    (tab.getD (25 * (m + 1) + l) default, lanes.getD l default))) (List.range 2) >>= fun ms ↦
  g2Dot z ((List.range 2).map fun m ↦ (segs.getD m default, ms.getD m default)) >>= fun w ↦
  g2Mul w cout om.2 >>= fun e ↦
  g2Assert e gate >>= fun _ ↦ pure (om.1, cout)

/-- `S = 3, D = 8` (`3` segment inputs `m ∈ {0, 1, 2}` at slots `25*m+l < 75 < 128`, `7` slot bits) end sum. -/
def spTotMultiD8G (z one : C2) (ta bc sl rseg ϱ : List C2) : BM C2 :=
  En.rotTabsG z sl ta >>= fun R ↦
  g2EqTab z [one] ϱ >>= fun te ↦
  g2EqTab z [one] rseg >>= fun segs ↦
  mapB (laneFormG z bc fun k ↦ R.2.2.getD (k % 64) z) (List.range 25) >>= fun LS ↦
  mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
    (te.getD (25 * m + l) z, LS.getD l z))) (List.range 3) >>= fun Sm ↦
  g2Dot z ((List.range 3).map fun m ↦ (segs.getD m z, Sm.getD m z))

def spEndMultiD8G (h q : ℕ) (claim : ClaimC) (gate : Cell) : BM (List C2 × List C2 × List C2) :=
  match claim.w with
  | .lt pos β =>
    g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
    En.wDataG z one pos β >>= fun wd ↦
    sc2 7 q claim.value >>= fun lv ↦
    spTotMultiD8G z one wd.1 wd.2 (En.slC 7 q) (claim.point.drop h) lv.1 >>= fun tot ↦
    g2Add tot lv.2 >>= fun e ↦ g2Assert e gate >>= fun _ ↦
    pure (lv.1, claim.point.take h ++ lv.1, En.slC 7 q)
  | .first _ => pure ([], [], [])

/-- **Honest `S = 3, D = 8` zero-RMFE multi-segment sponge caller (`SP = 75 * 2^h` + explicit `Y = 25 * 2^h`)**. -/
def spG6MultiD8 (h a : ℕ) (gate : Cell) : BM SpOutC :=
  let q1 := layEnd (spHeadItemsD8 h) a
  let q2 := layEnd (Lvm6.rep 8 (layerItemsD8 h)) q1
  spHeadGMultiD8 h a >>= fun hd ↦
  laysMultiD8G h (List.range 8) q1 (claim0MultiD8 hd.value hd.mu hd.r hd.sl) gate >>= fun cl ↦
  spMidGMultiD8 q2 hd.cst (hd.sl.take 2) hd.lanes gate >>= fun om ↦
  spEndMultiD8G h (layEnd midItemsD8 q2) cl gate >>= fun en ↦
  pure ⟨hd.r, hd.v, om.1, om.2, en.2.1, en.2.2⟩

/-! ### 6b. Honest 2-Half `ksLinkG6_2` (`κs = 12`, `split = 1596`, `b ∈ {1, 2}` switch) -/

/-- `(w64 1 + w64 2)⁻¹ = 0xFFFFFFFFFFFFFFF6` in `FK` (`GF(2^64)` mod `x^64 + x^4 + x^3 + x + 1`):
maps `b = 1 -> 0` and `b = 2 -> 1` via `inv3K * b + inv3K`. -/
def inv3K : FK := w64 0xFFFFFFFFFFFFFFF6

theorem inv3K_sel :
    inv3K * w64 1 + inv3K = 0 ∧ inv3K * w64 2 + inv3K = 1 := by
  decide

/-- Compute Boolean mode selector `isB2 : C2` (`0` when `b = 1` Step-2 `Leaf4+Leaf4`;
`1` when `b = 2` Steps-3..15 `Pure4+Leaf4`) from child header word `b = sbC + hdrW 1` in ONE `lin` row! -/
def mkIsB2 (z : C2) : BM C2 := do
  let c ← lin .K inv3K inv3K z.re (kc (sbC + Lvm6.Q.hdrW 1))
  pure ⟨c, z.re⟩

/-- **Honest 2-half sponge link (`κs = 12`, `split = 1596`, `E 6` values `[Y, in, M, Xfull, Xlo64, X60_63]`)**:
* Half 0 (`i < 2048`): `STREAM_0` rows `[1, B_0(b))` (`B_0(1) = B1 = 1590`, `B_0(2) = B2 = 1163`),
  `X_0` rows `[1596, 2045)` (`j' = i - 1536 ∈ [60, 509)`), WOTS key leaf `[1996, 2027)`;
* Half 1 (`2048 <= i < 4096`): `STREAM_1` rows `[2049, 3638)` (`1590` blocks of `Leaf4`),
  `X_1` rows `[3644, 4093)` (`j' = i - 3584 ∈ [60, 509)`), WOTS key leaf `[4044, 4075)`;
* Exact char-2 `X` exclusion for `j' < 60`:
  `X_full(ρ'_{0..8}, ρ'_11) + eq(ρ'_{6..8}, 0) * X_lo64(ρ'_{0..5}, 0^3, ρ'_11) + eq(ρ'_{2..8}, 15) * X_60_63(ρ'_{0..1}, 1^4, 0^3, ρ'_11)`. -/
def ksLinkG6_2 (B1 B2 a : ℕ) (isB2 : C2) (gate : Cell) : BM LinkOutC :=
  let qa := a + 1
  let kchal := (List.range 17).map fun i ↦ ld2 (qa + 10 * i)
  let rho := kchal.take 12
  let vals := (List.range 6).map fun k ↦ ld2 (ksLinkQV 12 qa + 2 * k)
  g2Zero (ld2 qa) >>= fun z ↦ g2One z >>= fun one ↦
  sc2 12 (ksLinkQ1 12 qa) z >>= fun sh ↦
  g2PreRec z rho sh.1 (B1 - 1) (z, z, one) >>= fun pB1 ↦
  g2PreRec z rho sh.1 (B2 - 1) (z, z, one) >>= fun pB2 ↦
  g2Add pB1.1 pB2.1 >>= fun dB ↦
  g2Mul isB2 dB pB1.1 >>= fun pB0 ↦
  g2PreRec z rho sh.1 2026 (z, z, one) >>= fun pK1e ↦
  g2PreRec z rho sh.1 1995 (z, z, one) >>= fun pK1s ↦
  g2PreRec z rho sh.1 3637 (z, z, one) >>= fun pH1e ↦
  g2PreRec z rho sh.1 2048 (z, z, one) >>= fun pH1s ↦
  g2PreRec z rho sh.1 4074 (z, z, one) >>= fun pK2e ↦
  g2PreRec z rho sh.1 4043 (z, z, one) >>= fun pK2s ↦
  g2Sum z [pB0, pK1e.1, pK1s.1, pH1e.1, pH1s.1, pK2e.1, pK2s.1] >>= fun cs ↦
  g2EqEval z one rho sh.1 >>= fun ee ↦
  g2Mul (sh.1.getD 9 z) (sh.1.getD 10 z) z >>= fun selX ↦
  eqAtG z one ((sh.1.drop 6).take 3) 0 >>= fun selLo64 ↦
  eqAtG z one ((sh.1.drop 2).take 7) 15 >>= fun sel60 ↦
  g2Mul selLo64 (vals.getD 4 z) (vals.getD 3 z) >>= fun xMid ↦
  g2Mul sel60 (vals.getD 5 z) xMid >>= fun xNet ↦
  g2Add (vals.getD 1 z) (vals.getD 2 z) >>= fun im ↦
  g2Mul selX xNet im >>= fun inner ↦
  g2Mul ee inner z >>= fun t1 ↦
  g2Mul cs (vals.getD 0 z) t1 >>= fun rhs ↦
  g2Add sh.2 rhs >>= fun e ↦
  g2Assert e gate >>= fun _ ↦
  pure ⟨kchal, sh.1, sh.2, vals⟩

/-! ### 6c. Honest 2-Child Typed Phase `ty6_2` (`ZeroQ2` 21 vars + `WireQ2` 22 vars + 44-var `Φ_both` Accumulator) -/

/-- `44`-variable accumulator cells (`s, κ_0, κ_1, r_x[0..19], r_y[0..20]`) in child `HDR` and own `PUB`. -/
def ainC44 : List C2 := (List.range 44).map fun i ↦ ld2 (sbC + Lvm6.Q.hdrW (15 + 2 * i))
def yInC44 : C2 := ld2 (sbC + Lvm6.Q.hdrW (15 + 88))
def ownC44 : List C2 := (List.range 44).map fun i ↦ ld2 (pbC + 15 + 2 * i)
def ownYC44 : C2 := ld2 (pbC + 15 + 88)

structure TyOut2C where
  rx    : List C2
  ry    : List C2
  vPure : List C2
  vLeaf : List C2
  rv    : List C2

def aW2 (a : ℕ) : ℕ := a + 510
def aA2 (a : ℕ) : ℕ := aW2 a + 342

/-- `ZeroQ2` (`21` coordinates `r_x[0..19] ‖ t_x`): 21 eq rounds + `A, B, C` + `fin = A*B + C`. -/
def zero6_2 (a : ℕ) (gate : Cell) : BM ZeroOutC :=
  let tau := (List.range 21).map fun i ↦ ld2 (a + 1 + 10 * i)
  let abc := a + 504
  g2Zero (ld2 a) >>= fun z ↦ eqRounds6 (a + 210) z tau >>= fun rf ↦
    g2Mul (ld2 abc) (ld2 (abc + 2)) (ld2 (abc + 4)) >>= fun ab ↦ g2Add rf.1 ab >>= fun d ↦
      g2Assert d gate >>= fun _ ↦ pure ⟨rf.2, [ld2 abc, ld2 (abc + 2), ld2 (abc + 4)]⟩

/-- `wGE(γ, v) = v_0 + γ v_1 + γ^2 (v_2 + v_3)`. -/
def wGEG (z γ γ2 : C2) (v : List C2) : BM C2 :=
  g2Add (v.getD 2 z) (v.getD 3 z) >>= fun sDW ↦
    g2Mul γ (v.getD 1 z) (v.getD 0 z) >>= fun t ↦
      g2Mul γ2 sDW t

/-- **Honest 2-child `WireQ2` (`22` coordinates `r_y[0..20] ‖ t_y`)**:
* Evaluates `w0 = (1 + isB2) w_Leaf + isB2 w_Pure`, `w1 = w_Leaf`, `wg = fac0(tx, ty) w0 + fac1(tx, ty) w1`;
* Shares ONE `128`-entry `eqTab` over `ry.take 7` (all nonzero `PUB` words have index `< 105 < 128`!)
  with `PUB[1] = 1` (constant gate `1` for BOTH copies, independent of `b ∈ {1, 2}`!),
  `Copy 0` reading `(c', vk)` + `isB2 * accIn[15..104]`, `Copy 1` reading `(h, vk)`;
* Switches `Copy 0` `(pubBase, onesOf)` between `tiL` (`b = 1`) and `tiP` (`b = 2`) via `isB2`! -/
def wire6_2 (tiL tiP : Lvm6.Ty.TInst6) (isB2 tx : C2) (v : List C2) (a : ℕ) (gate : Cell) : BM TyOut2C := do
  let z ← g2Zero (ld2 a)
  let o ← g2Const 1 (ld2 a)
  let γ := ld2 (a + 1)
  let γ2 ← g2Mul γ γ z
  let t1 ← g2Mul γ (v.getD 1 z) (v.getD 0 z)
  let st ← g2Mul γ2 (v.getD 2 z) t1
  let rf ← sc2 22 (a + 10) st
  let ry := rf.1.take 21
  let ty := rf.1.getD 21 z
  let vPure := (List.range 4).map fun i ↦ ld2 (a + 318 + 2 * i)
  let vLeaf := (List.range 4).map fun i ↦ ld2 (a + 326 + 2 * i)
  let rv := (List.range 4).map fun i ↦ ld2 (a + 334 + 2 * i)
  let wP ← wGEG z γ γ2 vPure
  let wL ← wGEG z γ γ2 vLeaf
  let dw ← g2Add wL wP
  let w0 ← g2Mul isB2 dw wL
  let ntx ← g2Add o tx
  let nty ← g2Add o ty
  let fac0 ← g2Mul ntx nty z
  let fac1 ← g2Mul tx ty z
  let wg0 ← g2Mul fac0 w0 z
  let wg ← g2Mul fac1 wL wg0
  let srv ← g2Sum z rv
  -- Shared 128-entry PUB eq table over ry[0..6], gated by eq(ry[7..9], 0)
  let tab7 ← g2EqTab z [o] (ry.take 7)
  let eMid ← g2Sel z o ((ry.drop 7).take 3) 0
  let kCell : ℕ → C2 := fun w ↦ kC2 (kc w) z.re
  -- Copy 0 common PUB: word 1 = constant 1 gate, words 7..10 = c', words 11..14 = vk
  let pd0Base ← g2Dot z (
    (tab7.getD 1 z, o) ::
    ((List.range 4).map fun l ↦ (tab7.getD (7 + l) z, kCell (sbC + Lvm6.Q.hdrW (7 + l)))) ++
    ((List.range 4).map fun l ↦ (tab7.getD (11 + l) z, kCell (sbC + Lvm6.Q.hdrW (11 + l)))))
  -- Copy 0 accIn PUB (words 15..104): active ONLY when b = 2 (`Pure4`), zero when b = 1 (`Leaf4`)!
  let pd0Acc ← g2Dot z ((List.range 90).map fun j ↦
    (tab7.getD (15 + j) z, kCell (sbC + Lvm6.Q.hdrW (15 + j))))
  let pd0Raw ← g2Mul isB2 pd0Acc pd0Base
  let pd0 ← g2Mul eMid pd0Raw z
  -- Copy 1 PUB (`Leaf4`): word 1 = constant 1 gate, words 7..10 = h (`hdrW 3..6`), words 11..14 = vk
  let pd1Raw ← g2Dot z (
    (tab7.getD 1 z, o) ::
    ((List.range 4).map fun l ↦ (tab7.getD (7 + l) z, kCell (sbC + Lvm6.Q.hdrW (3 + l)))) ++
    ((List.range 4).map fun l ↦ (tab7.getD (11 + l) z, kCell (sbC + Lvm6.Q.hdrW (11 + l)))))
  let pd1 ← g2Mul eMid pd1Raw z
  let selPubL ← g2Sel z o (ry.drop 10) (pubBase tiL / 2 ^ 10)
  let selPubP ← g2Sel z o (ry.drop 10) (pubBase tiP / 2 ^ 10)
  let onesL ← onesSum6 z o ry (onesOf tiL)
  let onesP ← onesSum6 z o ry (onesOf tiP)
  let virt0L ← g2Mul selPubL pd0 onesL
  let virt0P ← g2Mul selPubP pd0 onesP
  let dVirt0 ← g2Add virt0L virt0P
  let virt0 ← g2Mul isB2 dVirt0 virt0L
  let virt1 ← g2Mul selPubL pd1 onesL
  let v0w ← g2Mul nty virt0 z
  let virt ← g2Mul ty virt1 v0w
  let zt ← g2Add srv virt
  let m ← g2Mul wg zt z
  let d ← g2Add rf.2 m
  let _ ← g2Assert d gate
  pure ⟨[], rf.1, vPure, vLeaf, rv⟩

/-- **44-var `Φ_both` accumulator (`s*, κ_0, κ_1` + degree-44 line `h` + `t`)**:
ties `(ainC44, yInC44)` and `(s* ‖ κ ‖ r_x ‖ r_y, (1 + s*) y_Pure + s* y_Leaf)` to `(ownC44, ownYC44)`! -/
def qacc6_both (ain : List C2) (yIn : C2) (rxy vPure vLeaf own : List C2) (ownY : C2)
    (a : ℕ) (gate : Cell) : BM Unit := do
  let z ← g2Zero (ld2 a)
  let o ← g2Const 1 (ld2 a)
  let sStar := ld2 (a + 1)
  let kap := [ld2 (a + 11), ld2 (a + 21)]
  let h := (List.range 45).map fun j ↦ ld2 (a + 30 + 2 * j)
  let t := ld2 (a + 121)
  let _ ← assertEq2s gate [h.getD 0 z] [yIn]
  let sh ← g2Sum z h
  let yP ← yOwn6 z o kap vPure
  let yL ← yOwn6 z o kap vLeaf
  let dy ← g2Add yP yL
  let yBoth ← g2Mul sStar dy yP
  let _ ← assertEq2s gate [sh] [yBoth]
  let pts ← line6 z t ain (sStar :: kap ++ rxy)
  let _ ← assertEq2s gate pts own
  let hv ← horner6 z t h
  assertEq2s gate [hv] [ownY]

def ty6_2 (tiL tiP : Lvm6.Ty.TInst6) (isB2 : C2) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (a : ℕ) (gate : Cell) : BM TyOut2C := do
  let zo ← zero6_2 a gate
  let tx := zo.rx.getD 20 (ld2 a)
  let wo ← wire6_2 tiL tiP isB2 tx zo.abc (aW2 a) gate
  let _ ← qacc6_both ain yIn (zo.rx.take 20 ++ wo.ry.take 21) wo.vPure wo.vLeaf own ownY (aA2 a) gate
  pure { wo with rx := zo.rx }

/-! ### 6d. 2-Child `Pure4` Stream & WHIR Batching (`pure4E`, `ccGoPure4`, `famPure4`, `progPure4`) -/

structure PureOutE where
  isB2 : C2
  sp   : SpOutC
  link : LinkOutC
  ty   : TyOut2C

def pure4E (tiL tiP : Lvm6.Ty.TInst6) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) : BM PureOutE := do
  let z ← g2Zero ⟨gate, gate⟩
  let isB2 ← mkIsB2 z
  let s ← spG6MultiD8 12 aSpPure4 gate
  let l ← ksLinkG6_2 nBlkLeaf4_t8 nBlkPure4_t7 aLinkPure4 isB2 gate
  let y ← ty6_2 tiL tiP isB2 ain yIn own ownY aTyPure4 gate
  pure ⟨isB2, s, l, y⟩

/-- 2-half aligned `STREAM` claim (`STREAM_0` at `s * 2^16`, `STREAM_1` at `s * 2^16 + 2^15`, `X = 1564`):
shares ONE `cmTabG` across BOTH halves using `eqEval([rho'_11], [x_15])`! -/
def cM2G (M r s X : ℕ) (lc ρc : List C2) (x : List C2) (gate : Cell) : BM C2 := do
  let z ← g2Zero ⟨gate, gate⟩
  let one ← g2Const 1 z
  let eTop ← eqAtG z one ((x.take M).drop (r + 1)) s
  let eHalf ← eqPtG z one [ρc.getD 11 z] [x.getD r z]
  let sv ← g2Mul eTop eHalf z
  let t ← cmTabG z one (ρc.take 11) lc (x.take r) X 17
  g2Mul sv (t.getD 0 z) z

/-- 2-copy `S_flat` claim on `STREAM_0/1` (`2^15` words each at `10 * 2^15`, `11 * 2^15`):
shares `eqPt(ry[0..14], x[0..14]) * (1 + ry[15])` across BOTH copies and switches `Copy 0` `bs` on `isB2`! -/
def sflat2ClaimG (ry : List C2) (ty isB2 : C2) (bsL bsP : ℕ) (x : List C2) (gate : Cell) : BM C2 := do
  let z ← g2Zero ⟨gate, gate⟩
  let one ← g2Const 1 z
  let eLo ← eqPtG z one (ry.take 15) (x.take 15)
  let e15 ← g2Add one (ry.getD 15 z)
  let base ← g2Mul eLo e15 z
  let eBsL ← eqAtG z one (ry.drop 16) (bsL / 2 ^ 16)
  let eBsP ← eqAtG z one (ry.drop 16) (bsP / 2 ^ 16)
  let dBs ← g2Add eBsL eBsP
  let eBs0 ← g2Mul isB2 dBs eBsL
  let eX0 ← eqAtG z one (x.drop 15) 10
  let eX1 ← eqAtG z one (x.drop 15) 11
  let c0 ← g2Mul eBs0 eX0 z
  let c1 ← g2Mul eBsL eX1 z
  let nty ← g2Add one ty
  let w0 ← g2Mul nty c0 z
  let w01 ← g2Mul ty c1 w0
  g2Mul base w01 z

/-- 2-copy `σ` claim (`2^11` words inside `STREAM_0/1` at `174 * 2^11`, `190 * 2^11`):
shares `eqPt(ry[0..10], x[0..10])` across BOTH copies and switches `Copy 0` `bg` on `isB2`! -/
def sig2ClaimG (ry : List C2) (ty isB2 : C2) (bgL bgP : ℕ) (x : List C2) (gate : Cell) : BM C2 := do
  let z ← g2Zero ⟨gate, gate⟩
  let one ← g2Const 1 z
  let eLo ← eqPtG z one (ry.take 11) (x.take 11)
  let eBgL ← eqAtG z one (ry.drop 11) (bgL / 2 ^ 11)
  let eBgP ← eqAtG z one (ry.drop 11) (bgP / 2 ^ 11)
  let dBg ← g2Add eBgL eBgP
  let eBg0 ← g2Mul isB2 dBg eBgL
  let eX0 ← eqAtG z one (x.drop 11) 174
  let eX1 ← eqAtG z one (x.drop 11) 190
  let c0 ← g2Mul eBg0 eX0 z
  let c1 ← g2Mul eBgL eX1 z
  let nty ← g2Add one ty
  let w0 ← g2Mul nty c0 z
  let w01 ← g2Mul ty c1 w0
  g2Mul eLo w01 z

/-- Shift region targets by `δ` for Copy 1 placement on `Pure4`'s `M = 21` stack. -/
def shiftQs (δ : ℕ) (qs : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  qs.map fun q ↦ (q.1, q.2.1, q.2.2 + δ)

/-- 2-copy region claim (`.com` or `.ks`), switching `Copy 0` between `qsL` (`b = 1`) and `qsP` (`b = 2`)
via `isB2`, with `Copy 1` using `qs1` and weighted by `(1 + ty) * w0 + ty * w1`! -/
def reg2ClaimG (ry : List C2) (ty isB2 : C2) (qsL qsP qs1 : List (ℕ × ℕ × ℕ))
    (x : List C2) (gate : Cell) : BM C2 := do
  let z ← g2Zero ⟨gate, gate⟩
  let one ← g2Const 1 z
  let w0L ← regClaimG ry qsL x gate
  let w0P ← regClaimG ry qsP x gate
  let d0 ← g2Add w0L w0P
  let w0 ← g2Mul isB2 d0 w0L
  let w1 ← regClaimG ry qs1 x gate
  let nty ← g2Add one ty
  let t0 ← g2Mul nty w0 z
  g2Mul ty w1 t0

/-- CC 2-level WHIR check for sound 2-OOD + L1-sc9 honest 2-child `Static-449` `Pure4` (`M = 21`,
`fold = [7, 5]`, `tail = 9`, `ht = [22, 20]`, `q = [27, 20]`, `gQ = [21, 20]`, `L0 = 98 u64 = 784 B`
via `valsGenW128N98`, disjoint stack: `SP [0..307200)`, `STREAM_0/1 [327680..393216)`, `Y [393216..495616)`,
`com0 [524288..1048576)`, `com1 [1048576..1572864)`, `X [1572864..1590272)`!). -/
def ccGoPure4 (o : PureOutE) (layL layP : Lay) (B : ℕ) (gate : Cell) : BM Unit := do
  let z ← g2Zero o.sp.cout
  let one ← g2Const 1 z
  let z0All := geoPure4.drawsIn 1 2
  let z0 := z0All.take 21
  let z0' := z0All.drop 21
  let y0 := geoPure4.scalarsAt 2
  let vs := y0 ++ [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
    [o.ty.rv.getD 1 z, o.ty.rv.getD 2 z, o.ty.rv.getD 0 z, o.ty.rv.getD 3 z]
  let rp ← ringPhaseLeafGen 16 o.sp.s vs (geoPure4.laneAt iR_P4) gate
  let o0 := opensPure4_t7.getD 0 default
  let o1 := opensPure4_t7.getD 1 default
  let i0Rnd := iO_P4
  let i0Hi  := i0Rnd + 21
  let i0Ood := i0Hi + 3
  let i0Y   := i0Ood + 1
  let i0Pos := i0Ood + 2
  let i0Lam := i0Pos + 1
  let i1Rnd := i0Lam + 2
  let i1Sc  := i1Rnd + 15
  let i1Pos := i1Sc + 2
  let i1Sum := i1Pos + 2
  let (r0, c0, p0) ← levelGenW4_2 7 13 o0.t
    (posGen (bOf4 B 0) 22 5 5 o0.t) (valsGenW128N98 22 14)
    (geoPure4.laneAt i0Rnd) (geoPure4.laneAt i0Hi) (geoPure4.laneAt i0Ood)
    (geoPure4.laneAt i0Y) (geoPure4.laneAt i0Pos) (geoPure4.laneAt i0Lam)
    o0 (eLane6 planPure4_t7 o0.i0) 98 gate
  let s1 ← claimGlue2G rp.val r0 c0
  let rS := o.sp.r
  let rhoP := o.link.shift
  let lamL := o.link.kchal.drop 12
  let rY := o.ty.ry.take 21
  let tY := o.ty.ry.getD 21 z
  let rhoXFull := rhoP.take 9 ++ [rhoP.getD 11 z]
  let rhoXLo64 := rhoP.take 6 ++ [z, z, z, rhoP.getD 11 z]
  let rhoX60_63 := rhoP.take 2 ++ [one, one, one, one, z, z, z, rhoP.getD 11 z]
  let cGs : List (List C2 → Cell → BM (List C2)) :=
    [wSingle (eqClaimG z0),
     wSingle (ringClaimG 21 ((o.sp.pt ++ bitC z one 0 2).take 21) rp.ft rp.gt),
     wSingle (eqClaimG z0'),
     wSingle (eqBitsClaimG (rS ++ o.sp.ϱm) 0 2),
     eqBitsFanG rS 5 3 4 25,
     wSingle (laneSumG lamL rhoP 25 96 5 9),
     wSingle (laneSumG lamL rhoP 25 0 5 9),
     wSingle (cM2G 21 15 5 nBlkLeaf4_t8 lamL rhoP),
     wSingle (laneSumG lamL rhoXFull 17 1536 5 11),
     wSingle (laneSumG lamL rhoXLo64 17 1536 5 11),
     wSingle (laneSumG lamL rhoX60_63 17 1536 5 11),
     wSingle (sflat2ClaimG rY tY o.isB2 (sflatBgOf layL) (sflatBgOf layP)),
     wSingle (sig2ClaimG rY tY o.isB2 (sigBgOf layL) (sigBgOf layP)),
     wSingle (reg2ClaimG rY tY o.isB2
       (regQs (regsOf4 0 false layL .com)) (regQs (regsOf4 0 true layP .com))
       (regQs (regsOf4 1 false layL .com))),
     wSingle (reg2ClaimG rY tY o.isB2
       (regQs (regsOf4 0 false layL .ks)) (regQs (regsOf4 0 true layP .ks))
       (regQs (regsOf4 1 false layL .ks)))]
  let w0 := wBatchGMulti cGs rp.lam
  let w1 := glueGW2 w0 r0 c0 p0
  let _ ← finGen4 517 9 5 (posGen (bOf4 B 1) 20 6 3 o1.t)
    (fvGen 20 5 9) fpGenHorner10_5 w1
    (geoPure4.laneAt i1Rnd) (geoPure4.laneAt i1Sc) (geoPure4.laneAt i1Pos)
    (geoPure4.laneAt i1Sum) o1 (eLane6 planPure4_t7 o1.i0) 64 s1 gate
  pure ()

/-- **Kernel-verified stream lane alignment of 2-child `Pure4` & `Leaf4`** (`spItemsD8`, `ksLinkG6_2`,
`ty6_2`, `ring`, 2-OOD `D 28 -> E 2`, and terminal 9-round sumcheck `i1Sum`):
guarantees ZERO lane offset bugs between `Geo4` and `ccGoLeaf4` / `ccGoPure4`! -/
theorem pure4_lanes_aligned :
    aLinkPure4 + 350 = aTyPure4 ∧
    aA2 aTyPure4 + 130 = geoPure4.laneAt iR_P4 ∧
    geoLeaf4.itAt (iO_L4 + 24) = .D 28 ∧
    geoLeaf4.itAt (iO_L4 + 25) = .E 2 ∧
    geoLeaf4.itAt (iO_L4 + 48) = .E 2 ∧
    geoPure4.itAt (iO_P4 + 24) = .D 28 ∧
    geoPure4.itAt (iO_P4 + 25) = .E 2 ∧
    geoPure4.itAt (iO_P4 + 48) = .E 2 := by
  decide +kernel

/-- **Complete deployed honest 2-child `Pure4` (`b ∈ {1, 2}`) circuit (`famPure4`)**:
ZERO `treeG6 18`, `pure4E` (`spG6MultiD8 12` `S = 3, D = 8` explicit `Y` + 2-half `ksLinkG6_2` + 2-child
`ty6_2` with 44-var `Φ_both`), 4-ary `128 B` `linkProgram4` (`aQ = 9`), honest `448`-row `qsigPure4 sigI4`
(`b ∈ {1, 2}, n = 0`), and 2-child `ccGoPure4`. Parameterized by fixed `layL` (`Leaf4`) and self `layP` (`Pure4`). -/
def famPure4 (layL layP : Lay) : BM Unit :=
  pure4E (tiOf layL) (tiOf layP) ainC44 yInC44 ownC44 ownYC44 gateC >>= fun o ↦
    linkProgram4 planPure4_t7 opensPure4_t7 lay6Pure4 >>= fun _ ↦
      (qsigPure4 sigI4 sbC >>= fun _ ↦ pure ()) >>= fun _ ↦
        ccGoPure4 o layL layP ccbC gateC

/-- Compiled `Program` of honest 2-child `Pure4` (`b ∈ {1, 2}`). -/
def progPure4 (layL layP : Lay) : Program := Lvm.VF.toProgramF nK 0 (famPure4 layL layP)

/-! ## 7. PoW, `BITS` (ZERO `.tag228` projection!), `auxOf`, `cstOf`, and `LSpec` for `mkLayI` -/

def powAnsLeaf4 : List (ℕ × ℕ) := powAnsOf planLeaf4_t8
def powAnsPure4 : List (ℕ × ℕ) := powAnsOf planPure4_t7

def nDraws4 (os : List Open4Q) (k : ℕ) : ℕ :=
  let o := os.getD k default
  (o.t + o.per - 1) / o.per

def usedBits4 (os : List Open4Q) (k : ℕ) : ℕ :=
  let o := os.getD k default
  o.per * o.h

def posOut4 (os : List Open4Q) (lay : Layout6) (k q n : ℕ) : ℕ :=
  let o := os.getD k default
  if n < usedBits4 os k ∧ q * o.per + n / o.h < o.t then
    bitBase4 os lay k + o.h * (q * o.per + n / o.h) + n % o.h
  else if n < usedBits4 os k then
    lay.bb + 4096 + 256 * k + (q * o.per + n / o.h - o.t) * o.h + n % o.h
  else
    lay.bb + 5120 + 256 * k + q * (128 - usedBits4 os k) + (n - usedBits4 os k)

def posSpec4 (P : List PE6) (os : List Open4Q) (lay : Layout6) (k l : ℕ) : BSpec :=
  ⟨Nat.log2 (nDraws4 os k) + 1, nDraws4 os k, (List.range 64).map BOut.bit, true,
    fun q ↦ sbC + ansLane6 P ((os.getD k default).pd0 + q) + l,
    fun z q ↦ posOut4 os lay k q (64 * l + z), noPl, 0, by intros; omega⟩

def posSpecs4 (P : List PE6) (os : List Open4Q) (lay : Layout6) : List BSpec :=
  (List.range os.length).flatMap fun k ↦ [posSpec4 P os lay k 0, posSpec4 P os lay k 1]

/-- 8-word `shl 8 / shr 56` byte-shift `BSpec` for `Pure4`'s `twoLanes 0x4E` (`c'` at `hd+5..8`, `h` at `hd+14..17`). -/
def s8Pure4Hdr (I : SigIn) (pl : ℕ → Bool × ℕ) : BSpec :=
  ⟨3, 8, [.shl 8, .shr 56], true,
    fun x ↦ if x < 4 then I.hd + 5 + x else I.hd + 14 + (x - 4),
    fun j x ↦ if x < 4 then I.bcl + 2 * x + j else I.bh + 2 * (x - 4) + j, pl, 2,
    by intros; split_ifs <;> omega⟩

/-- Pointer at which `qsigLeaf4` starts inside `famLeaf4`. -/
def pSLeaf4 : Ptr :=
  let p0 : Ptr := ⟨nK, 0⟩
  let p1 := p0.adv (treeG6 18 aTreeLeaf4 gateC p0).2
  p1.adv (linkProgram4 planLeaf4_t8 opensLeaf4_t8 lay6Leaf4 p1).2

def soRLeaf4 : SigOut := (qsigLeaf4 sigI4 sbC pSLeaf4).1

/-- Pointer at which `qsigPure4` starts inside `famPure4 layL layP`. -/
def pSPure4 (layL layP : Lay) : Ptr :=
  let p0 : Ptr := ⟨nK, 0⟩
  let p1 := p0.adv (pure4E (tiOf layL) (tiOf layP) ainC44 yInC44 ownC44 ownYC44 gateC p0).2
  p1.adv (linkProgram4 planPure4_t7 opensPure4_t7 lay6Pure4 p1).2

def soRPure4 (layL layP : Lay) : SigOut := (qsigPure4 sigI4 sbC (pSPure4 layL layP)).1

/-- All `BITS` classes of `Leaf4_t8` (ZERO `.tag228` projection classes!): `sigI4` (6) + `posSpecs4` (4) = 10 classes. -/
def bitsSpecsLeaf4 (so : SigOut) : List BSpec :=
  SigBits.sigSpecs sigI4 so (fun _ ↦ noPl) ++ posSpecs4 planLeaf4_t8 opensLeaf4_t8 lay6Leaf4

/-- All `BITS` classes of honest 2-child `Pure4` (ZERO `.tag228` projection, ZERO dead `sN` bits!):
`sigSpecsW` (5) + `s8Pure4Hdr` (1) + `posSpecs4` (4) = 10 classes. -/
def bitsSpecsPure4 (so : SigOut) : List BSpec :=
  sigSpecsW sigI4 so (fun _ ↦ noPl) ++ [s8Pure4Hdr sigI4 noPl] ++ posSpecs4 planPure4_t7 opensPure4_t7 lay6Pure4

def bitsRowsOf (specs : List BSpec) : List (BSpec × ℕ) :=
  specs.flatMap fun S ↦ (List.range S.n).map fun x ↦ (S, x)

def auxOfInner4 (powA : List (ℕ × ℕ)) (specs : List BSpec) (base : ℕ → ℕ) : List ABlk :=
  ((List.range powA.length).map fun k ↦ powBlk (powA.getD k (0, 0)).2 (base k) (powA.getD k (0, 0)).1) ++
    ((bitsRowsOf specs).zipIdx).flatMap fun (r, i) ↦
      [boolBlk6 r.1 (base (powA.length + 2 * i)) r.2, outBlk6 r.1 (base (powA.length + 2 * i)) r.2]

def auxWordsOfInner4 (powA : List (ℕ × ℕ)) (specs : List BSpec) : List ℕ :=
  (powA.map fun p ↦ 64 - p.2) ++ (bitsRowsOf specs).flatMap fun _ ↦ [64, 0]

def cstOfLeaf4 : List (ℕ × List FK) := [(zC, [0]), (qtC, Lvm6.Q.qltData6F planLeaf4_t8 lay6Leaf4)]
def cstOfPure4 : List (ℕ × List FK) := [(zC, [0]), (qtC, Lvm6.Q.qltData6F planPure4_t7 lay6Pure4)]

/-- Input regions `inK` & `inLanes` shared by single-walk `Leaf4_t8` and 2-child `Pure4` (`mkLayI` `LSpec`).
Drops unused `ysl` (`ysC + 4*2^9 .. +8*2^9`) and unused `sgC + 2^11` (`-4,096 u64` dead `comInp` & `-4` `ks` regions)! -/
def inKInner4 : List (ℕ × ℕ × YSrc) :=
  [(sbC, sbC + 2 ^ 16, .sflat),
   (pbC, pbC + 2 ^ 10, .pub),
   (sgC, sgC + 2 ^ 11, .sigma),
   (xsC, xsC + 17 * 2 ^ 9, .ks),
   (ysC, ysC + 4 * 2 ^ 9, .ks),
   (mdC, mdC + 4, .ks),
   (bbC, bbC + 2 ^ 13, .com),
   (obC, obC + 2 ^ 13, .com),
   (hdC, hdC + 32, .com),
   (ccbC, ccbC + 2 ^ 13, .com)]

def inLanesInner4 : List ℕ := [1, 1, 1, 17, 4, 4, 1, 1, 1, 1]

/-- Static QLT alias finder for `qltLoop`: aliases the 9 `.readd sbC 16` rows (`t = 7..15`) to
their exact stream targets `e₁ + 0..4` and `e₂ + 0..3` from `qltEntries6F P lay` (padded to `2^lay.aQ`). -/
def qltAliasOf (Q : Program) (P : List PE6) (lay : Layout6) (b t : ℕ) : Option (List ℕ) :=
  match Q.blocks[b]? with
  | none => none
  | some B =>
    match B.tpl[t]? with
    | some ⟨.readd lo m, .K, _⟩ =>
      if lo == lay.sb && m == lay.m && B.dims == [lay.aQ] then
        let E := Lvm6.Q.qltEntries6F P lay
        let pad := E ++ List.replicate (2 ^ lay.aQ - E.length) (lay.sb, lay.sb + 1, 0)
        if 7 ≤ t && t ≤ 11 then
          some (pad.map fun e ↦ e.1 + (t - 7))
        else if 12 ≤ t && t ≤ 15 then
          some (pad.map fun e ↦ e.2.1 + (t - 12))
        else none
      else none
    | _ => none

/-- Full `LSpec` of `Leaf4_t8` (`b = 0`) for `Lvm6.LayI.mkLayI`. -/
def specLeaf4 : LSpec where
  inK      := inKInner4
  aliasOf  := qltAliasOf progLeaf4 planLeaf4_t8 lay6Leaf4
  auxWords := auxWordsOfInner4 powAnsLeaf4 (bitsSpecsLeaf4 soRLeaf4)
  auxOf    := auxOfInner4 powAnsLeaf4 (bitsSpecsLeaf4 soRLeaf4)
  cst      := cstOfLeaf4
  inLanes  := inLanesInner4

/-- Full `LSpec` of honest 2-child `Pure4` (`b ∈ {1, 2}`) for `Lvm6.LayI.mkLayI`
(parameterized by fixed `Leaf4` layout `layL` and seed `Pure4` layout `layP`). -/
def specPure4 (layL layP : Lay) : LSpec where
  inK      := inKInner4
  aliasOf  := qltAliasOf (progPure4 layL layP) planPure4_t7 lay6Pure4
  auxWords := auxWordsOfInner4 powAnsPure4 (bitsSpecsPure4 (soRPure4 layL layP))
  auxOf    := auxOfInner4 powAnsPure4 (bitsSpecsPure4 (soRPure4 layL layP))
  cst      := cstOfPure4
  inLanes  := inLanesInner4

end Lvm6.Inner4Ary
