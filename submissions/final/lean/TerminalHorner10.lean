import TerminalHorner
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

def fpPre10 (gate : Cell) : BM (C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ wConsts z 10 >>= fun k ↦ pure (z, k)

theorem hs_fpPre10 (gate : Cell) :
    Hs c M (fpPre10 gate) fun e ↦ ev2 M e.1 = 0 ∧ ConstsOK M e.1 10 e.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, hk⟩

/-- Evaluate the 516-coefficient final polynomial (`2^9 + 4`) via novel-basis tree fold. -/
def fpAtHorner10 (z : C2) (k : List C2 × List C2) (sc : List C2) (pc : Cell) : BM C2 := do
  let ws ← vChain z k.1 9 0 ⟨pc, z.re⟩
  let factors ← mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range 10)
  let lo ← novelFoldG z factors sc 9 0
  let hi ← novelFoldG z factors sc 2 512
  g2Mul (factors.getD 9 z) hi lo

theorem hs_fpAtHorner10 {z : C2} (hz : ev2 M z = 0) (k : List C2 × List C2)
    (hk : ConstsOK M z 10 k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAtHorner10 z k sc pc) fun o ↦ ev2 M o = fpV 9 4 (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]
    rfl
  unfold fpAtHorner10
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ (by decide) hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun factors hfs ↦ ?_
  have hf : ∀ i < 10, ev2 M (factors.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hfs hz, getD_range_map _ _ hi]
  refine hs_bind (hs_novelFoldG hz (kv M pc) factors sc 9 0 (by decide) (fun i h ↦ hf i (by omega))) fun lo hlo ↦
    hs_bind (hs_novelFoldG hz (kv M pc) factors sc 2 512 (by decide) (fun i h ↦ hf i (by omega))) fun hi hhi ↦
    hs_mono (hs2_mul _ _ _) fun o ho ↦ ?_
  rw [ho, hlo, hhi, hf 9 (by decide), fpV, sum_range_list, sum_range_list]
  simp only [zero_add, Nat.reducePow]
  ac_rfl

def fpGenHorner10 (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPre10 gate >>= fun e ↦
    mapB (fun k ↦ fpAtHorner10 e.1 e.2 sc (ps.getD k gate)) (List.range ps.length)

/-- **`FpAt` for the deployed final level (`2^9 + 4 = 516` coefficients).** -/
theorem fpGenHorner10_ok (h kq t cc : ℕ) (hh : h ≤ 64)
    (hc : 0 < cc) (hch : cc * h ≤ 128) (ht : t ≤ (kq + 1) * cc) :
    FpAt (Whir.finE2 9 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht) (fpGenHorner10) := by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPre10 gate) fun e he ↦ ?_)
  obtain ⟨hz, hk⟩ := he
  refine hs_mono (hs2_mapB _ (fun k ↦ fpV 9 4 (sc.map (ev2 M)) (kv M (ps.getD k gate))) _
    fun k _ ↦ hs_fpAtHorner10 hz e.2 hk sc _) fun fs hfs p hp ↦ ?_
  have hlen : ps.length = (Whir.finE2 9 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by
    simpa [posOf] using congrArg List.length hp
  rw [hfs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < (Whir.finE2 9 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk, ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega : k < ps.length)]
  show fpV 9 4 _ (kv M ps[k]) =
    (Whir.fpolyE 9 4 (sc.map (ev2 M)) Whir.lane0).eval (Whir.domE h hh (p ⟨k, hk⟩))
  rw [domE_apply, ← hpk, ofBits_kToNat, eval_fpolyE]

end Lvm6.QC
