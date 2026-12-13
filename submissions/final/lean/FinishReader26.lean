import ActualFront26
import Link26
import Copy26
import DescentSound26
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 12000000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters Lvm6
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (occB zpB lvB reqsB)
open Lvm6.CompactB Wide.Priced
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem logicalAnswer)
open Lvm6.XB (witOfB HeapHoldsB)
theorem descendsBC (Φ : Phases) (vk : Digest) (P₂' : List UInt8 → VerifierProgram Bool)
    (ok₂' : Digest → List UInt8 → Bool) {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂' x) (opsOf (levsB P17Bwide) (sched6B P17Bwide))) (hQ : QLen tPBwide (P₂' x))
    (hE : ExT (Lvm6.Cert.B26.schemeBU Φ vk P₂' ok₂') (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h))
    (hπ : π.size ∈ sizesBCwide) (hexp : expandFront π = some front) (hM : Lvm6.CompactB.B26.FrontMatches front raw)
    (hDom : W.InDomW c π L) (hBad : ¬ BadT L) (hp : Lvm6.Subfield32.Deployed.B26.IDB.pinned h) {cl : StackClaim6}
    (hma : cl.Multiaffine 23) (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.B26.IDB.ball h, cl.Holds 23 q → q ∈ Lvm6.Subfield32.Deployed.B26.IDB.cands h)
    (hgw : Lvm6.Subfield32.Deployed.B26.GWB cl h) :
    Inv (preOutBC frontAllBCwide descent (extractorInput c π L)).M ∧
      (preOutBC frontAllBCwide descent (extractorInput c π L)).o = #[] ∧
      HeapHoldsB (preOutBC frontAllBCwide descent (extractorInput c π L)).M (pick6 Lvm6.Subfield32.Deployed.B26.IDB h) := by
  have hFull : ¬ Lvm.FS.Bad L := fun h => hBad (Or.inl h)
  have hNodup : (L.map logicalAnswer).Nodup := Classical.byContradiction fun h => hBad (Or.inr (Or.inl h))
  obtain ⟨hc, hcm, hfor⟩ := front_histBT Φ vk P₂' ok₂' hF hQ hE
  obtain ⟨m1, m2, m3, m4, m5⟩ := front_semBC (c := c) hNodup hπ hexp hM hDom.2.1 hDom.2.2 (notStateHit_of_notBad6 hFull)
  have hszF : 2 ^ 35 ≤ (frontStBC (extractorInput c π L)).M.size := by
    rw [frontStBC, size_sem, size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    simp only [memWide]; omega

  obtain ⟨f1, f2, f3, f4, -⟩ := cpsIR_sem (extractorInput c π L).toArray 33554432 67108864 fillTabBCwide _ m1
    (by omega) fillTabBC_facts.1 fillTabBC_facts.2.1
  have hnotin : ∀ {y : Nat}, (y < 33554432 ∨ 67108864 ≤ y) → y ∉ fillTabBCwide.map fun e => e.2.2 := fun hy hy' => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy'
    have hv := List.all_eq_true.mp fillTabBC_facts.1 e he
    simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at hv
    omega
  have hfr : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (fillStBC c π L).M y = rd (frontStBC (extractorInput c π L)).M y := fun y hy hy' =>
    f2 y hy (hnotin hy')
  have hRows : RowsWide (fillStBC c π L).M h := by
    refine ⟨by rw [hcm]; simp, fun i hi => ?_⟩
    have hg : (commits h).getD i default =
        (Wide.Priced.ht i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsBT i L (capB raw i) p) := by
      rw [hcm, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hg]
    refine ⟨rfl, rfl, fun p t htz => ?_, fun p hp t htt => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa using htz), List.getD_replicate]; simp [htz]
    · unfold rdK
      have hw : 134217728 ≤ wBBwide i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          decide +kernel
      rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
      change rdK (frontStBC (extractorInput c π L)).M (wBBwide i + occB i * p + t) = _
      rw [m3 i hi p hp t htt, List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
          Nat.add_sub_cancel_left]

  exact descentSound (extractorInput c π L).toArray (frontStBC (extractorInput c π L)) hfor.length_eq hp hma ht hgw f3
    (f4.trans m2) hszF hRows
    (fun n dst hr cc he => req_smpBC (c := c) hfor f1 m4 hr he)
    (fun n dst hr x he => req_rdBC rfl hM hfor f1 m5 hr he)

end Wide.Front
