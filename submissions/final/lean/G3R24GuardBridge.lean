import G3R24NodeHar
import Lvm6NodeLayF

set_option autoImplicit false
set_option maxRecDepth 5000

namespace Lvm6.Node.T24

open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har
open Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Mb

def preSB24 (lay : Lay) : BM Unit :=
  node6EB24 (tiOf24 lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun _ ↦
    Lvm6.Q.qlink6 P6T24 opens24 lay6

theorem rep_preSF24 (lay : Lay) : Rep (preSF24 lay) (preSB24 lay) :=
  rep_bind (rep_node6EF24 _ _ _ _ _ _ _) fun _ ↦ rep_lift _

theorem pSF24_eq (lay : Lay) (p : Ptr) :
    pSF24 lay p = p.adv ((preSB24 lay) p).2 := by
  unfold pSF24
  rw [rep_preSF24, pushAll_p]

theorem auxOf6FT24_eq (so : Lvm.QSig.SigOut × Lvm.QSig.WalkC) (base : ℕ → ℕ) :
    auxOf6FT24 so base = auxOf6T24 so base := by
  simp only [auxOf6FT24, auxOf6T24, boolBlk6_eq, outBlk6_eq]

theorem bitsAuxInB24_eq (lay : Lay) :
    bitsAuxInB24 lay =
      pairsB (lay.aux.drop powAns24.length)
        (bitsRowsS24 (Lvm6.Q.qsig6 sigI sigIl sbC ((⟨nK, 0⟩ : Ptr).adv ((preSB24 lay) ⟨nK, 0⟩).2)).1) := by
  rw [bitsAuxInB24, soOf24, pSF24_eq, pairsBF_eq]

theorem ccRegsRB24_sound (lay : Lay) (pm : Lvm.Loop.Program × List Lvm.M3.Tab)
    (h : ccRegsRB24 (tiOfLM24 lay pm) = true) :
    QC.RegAff (tiOfLM24 lay pm) .com (tiOfLM24 lay pm).comW (regsOf24 lay .com) ∧
    QC.RegAff (tiOfLM24 lay pm) .ks (tiOfLM24 lay pm).ksW (regsOf24 lay .ks) := by
  simp only [ccRegsRB24, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨⟨?_, ?_⟩, regAffB_sound h.2⟩
  · simp [regsOf24, tiOfLM24, List.map_map, Function.comp_def]
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    have hm := List.mem_filter.mp hr
    have hs : r.src = .com := by simpa using hm.2
    have ha := h.1.2 (r, regTgt24 lay r) hp
    exact ⟨ha.1, ha.2, fun i hi ↦ regW6_affine (mbPar24 lay) h.1.1 hm.1 hs hi⟩

end Lvm6.Node.T24
