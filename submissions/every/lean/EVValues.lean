import EVClaims

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000

namespace Lvm6.Node2.EV.CCHar

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Dep
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.Node2.EV Lvm6.Node2.EV.OpenSlots Lvm6.Node2.EV.Row
open Lvm6.K.RideP.EV Lvm6.AsmFrob6 Lvm6.QC.Frob6 Lvm6.QC.L1PQ2 Lvm6.QC.PQ2
open Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ2Bridge
open Lvm6.PQ2Params17
open Multiproof.SmallCaps

/-- **Stacked claim values + Frobenius end values match `inpReal`'s `vs`, `o.vT`, and `o.d.enS[64]`.** -/
theorem vals_ev {M : Mem} {o : Lvm6.QR.EV.RideOutEV} {Ti : Ty.TInst6}
    {z one : C2} {tv : List C2} {x : Hdr} {c0 : StackClaim6}
    {r : StackClaim6 × List StackClaim6}
    (hsh : OutShapeEV o) (hz : ev2 M z = 0)
    (htv : tv.map (ev2 M) = (List.range 4).map fun m ↦
      E2V.eqAtF (o.tree.ρ.map (ev2 M)) 0 * ev2 M ⟨o.tree.δ.getD m z.re, z.re⟩ + ev2 M (o.tree.dd.getD m z))
    (h0 : Claim0AtEV M c0) (hroot : RootLanesEV M x.h)
    (hmid : MiddleRep M Ti x o r) :
    (c0 :: r.2).map (·.2) = (Dep.inpReal (outOfRideEV o) Ti.lay z one tv).vs.map (ev2 M) ∧
    ∃ (ot : TreeOutFrob) (d : Lvm6.K.RideP.RSt),
      ev2 M o.vT = (treeBitClaim ot).v ∧
      ev2 M (o.d.enS.getD 64 z) = (spBitClaim d).v ∧
      r.1 = (frobBundle (treeBitClaim ot).pt (treeBitClaim ot).om (treeBitClaim ot).v
        (spBitClaim d).pt (spBitClaim d).om (spBitClaim d).v
        (ev2 M (ld2 (laneAt geo2 i2R + 1)))
        ((List.range 6).map fun i => (ev2 M (ld2 (laneAt geo2 i2R + 10 + 12 * i)),
          ev2 M (ld2 (laneAt geo2 i2R + 13 + 12 * i))))).claim := by
  obtain ⟨⟨ot, d⟩, ⟨hT, hR, -⟩, hr1, hr2⟩ := hmid
  subst hR
  obtain ⟨hδ, hρ, hdd, -, -, -, hvT⟩ := hT
  have hzk : kv M z.re = 0 := QC.kv_re_zero hz
  have eK : ∀ u : Cell, ev2 M ⟨u, z.re⟩ = kF (kv M u) := fun u => by rw [QC.ev2_mk, hzk]; rfl
  have gE : ∀ (l : List C2) (k : ℕ), (l.map (ev2 M)).getD k 0 = ev2 M (l.getD k z) := fun l k => by
    rw [← hz, List.getD_map]
  have eT : (treeClaimsFrob 18 x.h ot).map (·.2) = (tv ++
      ((List.range 4).map fun m => o.tree.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m => (⟨Dep.hdrLaneC (3 + m), z.re⟩ : C2))).map (ev2 M) := by
    simp only [treeClaimsFrob, TreeOutFrob.toDummy, K.treeColsS, K.treeCols, List.map_map,
      List.map_append, htv, List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
    · refine List.map_congr_left fun m _ => ?_
      simp only [Function.comp_apply]
      rw [eK, ← hdd, ← hρ, ← hδ, ← hzk, List.getD_map, gE]; ring
    · refine List.map_congr_left fun m _ => ?_
      simp only [Function.comp_apply]; rw [← hdd, gE]
    · refine List.map_congr_left fun m hm => ?_
      simp only [Function.comp_apply]; rw [eK, hroot m (List.mem_range.mp hm)]
  have eS : (spClaimsEV (Lvm6.QR.RStV M o.d)).map (·.2) =
      ([o.d.cout] ++ o.d.v ++ o.d.vals).map (ev2 M) := by
    have hv25 : (List.range 25).map (fun l => (o.d.v.map (ev2 M)).getD l 0) = o.d.v.map (ev2 M) := by
      have hl : (o.d.v.map (ev2 M)).length = 25 := by rw [List.length_map, hsh.spV]
      have := QC.map_range_getD id (o.d.v.map (ev2 M)) 0
      rw [hl] at this; simpa using this
    have hv4 : [(o.d.vals.map (ev2 M)).getD 0 0, (o.d.vals.map (ev2 M)).getD 1 0,
        (o.d.vals.map (ev2 M)).getD 2 0, (o.d.vals.map (ev2 M)).getD 3 0] = o.d.vals.map (ev2 M) :=
      four_getD _ _ (by rw [List.length_map, hsh.vals])
    simp only [spClaimsEV, SP.spS, SP.cOut, SP.cTied, SP.cY, SP.cIn, SP.cM, SP.cX, Function.comp_def,
      List.map_cons, List.map_append, List.map_map, List.map_nil, List.cons_append, List.nil_append,
      List.append_assoc]
    show _ :: ((List.range 25).map (fun l => (o.d.v.map (ev2 M)).getD l 0) ++
      [(o.d.vals.map (ev2 M)).getD 0 0, (o.d.vals.map (ev2 M)).getD 1 0,
       (o.d.vals.map (ev2 M)).getD 2 0, (o.d.vals.map (ev2 M)).getD 3 0]) = _
    rw [hv25, hv4]; rfl
  have eY : (Ty.claimsOnStack (Ty.typedClaimsE Ti (Lvm6.QR.RStV M o.d).ry (Lvm6.QR.RStV M o.d).rv)).map (·.2) =
      [o.d.rv.getD 1 z, o.d.rv.getD 2 z, o.d.rv.getD 0 z, o.d.rv.getD 3 z].map (ev2 M) := by
    change (Ty.claimsOnStack (Ty.typedClaimsE Ti (o.d.ry.map (ev2 M)) (o.d.rv.map (ev2 M)))).map (·.2) = _
    simp only [Ty.claimsOnStack, Ty.typedClaimsE, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, gE]; rfl
  refine ⟨?_, ot, Lvm6.QR.RStV M o.d, hvT, (gE o.d.enS 64).symm, ?_⟩
  · rw [hr2, List.map_cons, List.map_append, List.map_append, eT, eS, eY]
    show c0.2 :: _ = (Dep.inpD.y0 ++ tv ++
      ((List.range 4).map fun m => o.tree.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m => (⟨Dep.hdrLaneC (3 + m), z.re⟩ : C2)) ++ [o.d.cout] ++ o.d.v ++
      o.d.vals ++ [o.d.rv.getD 1 z, o.d.rv.getD 2 z, o.d.rv.getD 0 z, o.d.rv.getD 3 z]).map (ev2 M)
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, ← h0.v]
  · rw [hr1, inpD_lanes_ev.2.2.2.2]


end Lvm6.Node2.EV.CCHar
