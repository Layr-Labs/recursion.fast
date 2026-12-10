import TerminalHorner
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

def fpPre9 (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z 10 >>= fun k ↦
    pure (z, one, k)

theorem hs_fpPre9 (gate : Cell) :
    Hs c M (fpPre9 gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧
      ConstsOK M e.1 10 e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩

def fpAtHorner9 (z one : C2) (k : List C2 × List C2) (sc : List C2) (pc : Cell) : BM C2 := do
  let ws ← vChain z k.1 9 0 ⟨pc, z.re⟩
  let factors ← mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range 10)
  let lo ← novelFoldG z factors sc 9 0
  let novs ← mapB (novG z one factors) (List.range 5)
  let hi ← g2Dot z ((List.range 5).map fun j ↦ (sc.getD (512 + j) z, novs.getD j z))
  g2Mul (factors.getD 9 z) hi lo

theorem hs_fpAtHorner9 {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (k : List C2 × List C2)
    (hk : ConstsOK M z 10 k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAtHorner9 z one k sc pc) fun o ↦ ev2 M o = fpV 9 5 (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]
    rfl
  unfold fpAtHorner9
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ (by decide) hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun factors hfs ↦ ?_
  have hf : ∀ i < 10, ev2 M (factors.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hfs hz, getD_range_map _ _ hi]
  refine hs_bind (hs_novelFoldG hz (kv M pc) factors sc 9 0 (by decide) (fun i h ↦ hf i (by omega))) fun lo hlo ↦
    hs_bind (hs2_mapB _ (fun j ↦ algebraMap K E2 (novelAt j (kv M pc))) _
      fun j hj ↦ hs_novG_bounded hz hone _ factors hf j (by have := List.mem_range.mp hj; norm_num; omega))
      fun novs hn ↦ hs_bind (hs2_dot z _) fun hi hhi ↦ hs_mono (hs2_mul _ _ _) fun out ho ↦ ?_
  have hnv : ∀ j < 5, ev2 M (novs.getD j z) = algebraMap K E2 (novelAt j (kv M pc)) := by
    intro j hj
    rw [ev2_getDz hn hz, getD_range_map _ _ hj]
  have hsc : ∀ j, ev2 M (sc.getD j z) = (sc.map (ev2 M)).getD j 0 := ev2_getDz (l := sc) rfl hz
  have parts : (((List.range 5).map fun j ↦ (sc.getD (512 + j) z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range 5).map fun j ↦
        (sc.map (ev2 M)).getD (512 + j) 0 * algebraMap K E2 (novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]
    rw [hsc, hnv j (List.mem_range.mp hj)]
  rw [ho, hlo, hhi, hf 9 (by decide), parts, hz, zero_add, fpV, sum_range_list]
  simp only [zero_add, Nat.reducePow]
  ac_rfl

def fpGenHorner9 (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPre9 gate >>= fun e ↦
    mapB (fun k ↦ fpAtHorner9 e.1 e.2.1 e.2.2 sc (ps.getD k gate)) (List.range ps.length)

/-- **`FpAt` for the deployed final level.** -/
theorem fpGenHorner9_ok (h kq t cc : ℕ) (hh : h ≤ 64)
    (hc : 0 < cc) (hch : cc * h ≤ 128) (ht : t ≤ (kq + 1) * cc) :
    FpAt (Whir.finE2 9 5 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht) (fpGenHorner9) := by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPre9 gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_mono (hs2_mapB _ (fun k ↦ fpV 9 5 (sc.map (ev2 M)) (kv M (ps.getD k gate))) _
    fun k _ ↦ hs_fpAtHorner9 hz hone e.2.2 hk sc _) fun fs hfs p hp ↦ ?_
  have hlen : ps.length = (Whir.finE2 9 5 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by
    simpa [posOf] using congrArg List.length hp
  rw [hfs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < (Whir.finE2 9 5 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk, ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega : k < ps.length)]
  show fpV 9 5 _ (kv M ps[k]) =
    (Whir.fpolyE 9 5 (sc.map (ev2 M)) Whir.lane0).eval (Whir.domE h hh (p ⟨k, hk⟩))
  rw [domE_apply, ← hpk, ofBits_kToNat, eval_fpolyE]

end Lvm6.QC
