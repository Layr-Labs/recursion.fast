import Limits
import Binding26
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 500000
namespace Wide.Front
open Lvm6 Lvm6.CompactB Lvm6.Subfield32.Static
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (projectedReadMIR noLoop_projectedReadMIR outs_projectedReadMIR)
open scoped NNReal ENNReal
theorem sizesBCwide_ok : ∀ n ∈ sizesBCwide, SizeBC n ∧ n ≠ pz6 ∧ n ≠ pzG ∧ n ≠ 0 := by
  unfold SizeBC
  decide +kernel
theorem noLoopT_readsIRBCwide (pL : Nat) : NoLoopT (readsIRBCwide pL) :=
  ⟨noLoop_projectedReadMIR .., noLoop_projectedReadMIR .., noLoop_projectedReadMIR ..⟩

theorem outs_bodyIRBCwide (pL t : Nat) : outs (bodyIRBCwide pL) t = 0 := by
  have hch : outs (chainBCwide pL) t = 0 := outs_denseChain ..
  simp only [bodyIRBCwide, readsIRBCwide, readPBCwide, outs, outs_resetDenseB, hch, outs_projectedReadMIR]

theorem outs_frontAllBCwide (t : Nat) : outs frontAllBCwide t = 0 := by
  have h1 := outs_selBC (idxIR4 bXBwide) t (fun pL => outs_idxIR4 bXBwide pL t) sizesBCwide
  have h2 := outs_selBC bodyIRBCwide t (fun pL => outs_bodyIRBCwide pL t) sizesBCwide
  simp only [frontAllBCwide, outs, h1, outs_recoverPrefixB, h2]

theorem descent_ok : XB.DescOkGB descent where
  wf := (wellFormed_iff _).mp static_checks.1
  noLoopT := (fixed_iff _).mp static_checks.2.1
  outs t := outs_zero _ t static_checks.2.2.1
  cost t := by
    rw [cost_fixed _ _ ((fixed_iff _).mp static_checks.2.1)]
    exact le_trans static_checks.2.2.2.1 (by decide)
theorem dec_ok : DecOkBC (decBOfC frontAllBCwide descent) where
  wf := ⟨wf_frontAllBCwide, descent_ok.wf, wf_nodeOutIRBC⟩
  bounds c π L s hπ hq ht hInv hMem := by
    have hπ64 : π.size < 2 ^ 64 := lt_of_le_of_lt hπ (by simp only [outCap]; norm_num)
    let I := (extractorInput c π L).toArray
    have hbIdx : BoundsOk I (extractorInput c π L).length (selBC (idxIR4 bXBwide) sizesBCwide) s :=
      bounds_selBC (idxIR4 bXBwide) c π L hπ64 sizesBCwide (fun n hn => (sizesBCwide_ok n hn).1)
        (fun pz hpz hsz s' hI' _ => by
          have hpzlt := sizeBC_lt hpz
          have hcnt : (I.getD (posL pz) 0).toNat ≤ (extractorInput c π L).length / 5 :=
            tape_count_le4 c π L (by rw [hsz]; rfl) ht
          exact boundsOk_of_safe (safe_idxIR4 _ _ (by unfold posL; omega) hcnt) (wf_idxIR4 ..) s' hI')
        s hInv hMem
    let s1 := semXIR I (selBC (idxIR4 bXBwide) sizesBCwide) s
    let s2 := semXIR I recoverPrefixB s1
    have v1 : Inv s1.M := inv_sem I (wf_selBC _ (fun pL => wf_idxIR4 _ pL) _) hInv
    have v2 : Inv s2.M := inv_sem I wf_recoverPrefixB v1
    have hMem2 : XB.mem6B ≤ s2.M.size := by simp only [s2, s1, size_sem]; exact hMem
    have hbBody : BoundsOk I (extractorInput c π L).length (selBC bodyIRBCwide sizesBCwide) s2 :=
      bounds_selBC bodyIRBCwide c π L hπ64 sizesBCwide (fun n hn => (sizesBCwide_ok n hn).1)
        (fun pz hpz hsz s' hI' hm' => by
          let s3 := semXIR I resetDenseB s'
          have v3 : Inv s3.M := inv_sem I wf_resetDenseB hI'
          have hsz3 : chEnd ≤ s3.M.size := by
            simp only [s3, size_sem]
            exact (show chEnd ≤ XB.mem6B by decide).trans hm'
          have henough : logicalFrontB ≤ π.size := by rw [hsz]; exact hpz.1
          have hmodel := virtualOf_model c π L s3 henough v3 (resetScratchB I s' hI')
          have hcb := bounds_denseChain c π L nChBwide tabBCwide henough hq ht s3 hmodel hsz3
          rw [hsz] at hcb
          rw [bodyIRBCwide]
          exact ⟨boundsOk_of_noLoopT' noLoop_resetDenseB _, hcb, boundsOk_of_noLoopT' (noLoopT_readsIRBCwide _) _⟩)
        s2 v2 hMem2
    rw [decBOfC, frontAllBCwide]
    exact ⟨⟨hbIdx, boundsOk_of_noLoopT' noLoop_recoverPrefixB _, hbBody⟩,
      boundsOk_of_noLoopT' descent_ok.noLoopT _, boundsOk_of_noLoopT' noLoopT_nodeOutIRBC _⟩
  cost t := by
    exact (wide_cost t).trans (Nat.add_le_add_right (by decide) _)
  outs t := by
    have h1 := outs_nodeOutIRBC t
    have h0 : outs frontAllBCwide t = 0 := outs_frontAllBCwide t
    simp only [decBOfC, outs, h0, descent_ok.outs, outCap]
    omega
end Wide.Front
