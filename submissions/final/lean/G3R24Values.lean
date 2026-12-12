import G3R24Claims
import G3R24NodeShape

set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

namespace Lvm6.Node.T24

open RecursionFast Lvm Lvm.Q2 Lvm.Loop Lvm.Loop.Build Lvm.E2V Lvm6.QK Lvm6.Node.Fin
open LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V.T24 (treeColsOut24 treeCols24)
open R9T24

variable {M : Mem}

theorem vals_real24 {o : NodeOut24} {Ti : Ty.TInst6} {L : Lvm.M3.Lay} {z one : C2} {tv : List C2}
    {mo : List (List (C2 × LeanVM.Protocol.Verifier.Placement × List C2)) × List C2} {h : Digest}
    {c0 : StackClaim6} {ot : TreeOut24} {os : K.SpOut} {lk : SP.LinkOut}
    (hsh : OutShape24 o) (hz : ev2 M z = 0)
    (htv : tv.map (ev2 M) = (List.range 4).map fun m ↦
      E2V.eqAtF (o.tree.hd.ρ.map (ev2 M)) 0 * ev2 M ⟨o.tree.hd.δ.getD m z.re, z.re⟩ + ev2 M (o.tree.hd.dd.getD m z))
    (hmv : mo.2.map (ev2 M) = (List.range 3).map (Mb.mbValueG (Ti.mbT)
      (Mb.busResG (Ti.mbT) (QD.busOf M o.ty.mb))))
    (h0 : [c0.2] = inpD24.y0.map (ev2 M)) (hroot : RootLanes M h)
    (hT : TreeRep24 M o.tree ot) (hS : SpRep M o.sp os) (hK : LinkRep M o.link lk) :
    [List.ofFn (treeColsOut24 18 h ot).slices.s, List.ofFn (SP.spSP placement24 os lk).slices.s] =
        [(inpReal24 o Ti.lay z one tv mo).svT.map (ev2 M), (inpReal24 o Ti.lay z one tv mo).svS.map (ev2 M)] ∧
      (stackedOf c0 (treeColsOut24 18 h ot) (SP.spSP placement24 os lk) (Ty.claimsOnStackAt 14 (tyClaims24 Ti L M o))).map (·.2) =
        (inpReal24 o Ti.lay z one tv mo).vs.map (ev2 M) := by
  obtain ⟨⟨hδ, hρ, hdd, -⟩, -, -, -, hsT⟩ := hT
  obtain ⟨-, hv, -, hcs, -, hsS⟩ := hS
  obtain ⟨-, -, -, hvals⟩ := hK
  have hzk : kv M z.re = 0 := QC.kv_re_zero hz
  have eK : ∀ x : Cell, ev2 M ⟨x, z.re⟩ = kF (kv M x) := fun x ↦ by rw [QC.ev2_mk, hzk]; rfl
  have eSV : (inpReal24 o Ti.lay z one tv mo).svT = o.tree.en.2.2 := by simp only [inpReal24]
  have eSS : (inpReal24 o Ti.lay z one tv mo).svS = o.sp.s := by simp only [inpReal24]
  have eVS : (inpReal24 o Ti.lay z one tv mo).vs = inpD24.y0 ++ tv ++
      ((List.range 4).map fun m ↦ o.tree.hd.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ (⟨Dep.hdrLaneC (3 + m), z.re⟩ : C2)) ++ [o.sp.cout] ++ o.sp.v ++
      o.link.vals ++ [o.ty.relay.vR, o.ty.wire.rv.getD 2 z, o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z] ++
      mo.2 := by simp only [inpReal24]
  have gE : ∀ (l : List C2) (k : ℕ), (l.map (ev2 M)).getD k 0 = ev2 M (l.getD k z) := fun l k ↦ by
    rw [← hz, List.getD_map]
  refine ⟨?_, ?_⟩
  · rw [eSV, eSS]
    show [List.ofFn fun i : Fin 64 ↦ ot.en.s.getD i 0, List.ofFn fun i : Fin 64 ↦ os.2.2.2.s.getD i 0] = _
    rw [ofFn_getD _ _ (by rw [← hsT, List.length_map, hsh.treeS]), ofFn_getD _ _ (by rw [← hsS, List.length_map,
      hsh.spS]), hsT, hsS]
  -- the tree's values
  have eT : (treeColsOut24 18 h ot).claims.map (·.2) = (tv ++
      ((List.range 4).map fun m ↦ o.tree.hd.dd.getD (4 + m) z) ++
      ((List.range 4).map fun m ↦ (⟨Dep.hdrLaneC (3 + m), z.re⟩ : C2))).map (ev2 M) := by
    simp only [treeColsOut24, treeCols24, List.map_map, List.map_cons, List.map_append, List.map_nil, htv,
      List.cons_append, List.nil_append, List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
    · refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply]
      rw [eK, ← hdd, ← hρ, ← hδ, ← hzk, List.getD_map, gE]
      ring
    · refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply]
      rw [← hdd, gE]
    · refine List.map_congr_left fun m hm ↦ ?_
      simp only [Function.comp_apply]
      rw [eK, hroot m (List.mem_range.mp hm)]
  -- the sponge's values
  have eS : (SP.spSP placement24 os lk).claims.map (·.2) = ([o.sp.cout] ++ o.sp.v ++ o.link.vals).map (ev2 M) := by
    have hv25 : (List.range 25).map (fun l ↦ os.2.1.getD l 0) = os.2.1 := by
      have hl : os.2.1.length = 25 := by rw [← hv, List.length_map, hsh.spV]
      have := QC.map_range_getD id os.2.1 0
      rw [hl] at this
      simpa using this
    have hv4 : [lk.2.2.getD 0 0, lk.2.2.getD 1 0, lk.2.2.getD 2 0, lk.2.2.getD 3 0] = lk.2.2 :=
      four_getD _ _ (by rw [← hvals, List.length_map, hsh.vals])
    simp only [SP.spSP, SP.cOutP, SP.cTiedP, SP.cYP, SP.cInP, SP.cMP, SP.cXP, Function.comp_def, List.map_cons,
      List.map_append, List.map_map, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]
    rw [hv25, hv4, ← hcs, ← hv, ← hvals]
  -- the typed values
  have eY : (Ty.claimsOnStackAt 14 (tyClaims24 Ti L M o)).map (·.2) = ([o.ty.relay.vR, o.ty.wire.rv.getD 2 z,
      o.ty.wire.rv.getD 0 z, o.ty.wire.rv.getD 3 z] ++ mo.2).map (ev2 M) := by
    simp only [tyClaims24, Ty.claimsOnStackAt, Ty.recClaimG, Ty.typedClaimsE, Mb.mbClaimsG, List.map_cons, List.map_nil,
      List.map_append, List.map_map, List.cons_append, List.nil_append, hmv, gE]
    rfl
  rw [eVS]
  simp only [stackedOf, List.map_cons, List.map_append, eT, eS, eY, List.append_assoc, List.singleton_append,
    List.cons_append, List.map_nil, List.nil_append, ← h0]

end Lvm6.Node.T24
