import SparsePack014

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open private Lvm6.Inner4Ary.Node.comRegAff4 from InnerNodeOpening
open private Lvm6.Inner4Ary.Node.reg2ClaimG_okN from InnerNodeOpening
open private Lvm6.Inner4Ary.Node.sig2ClaimG_okN from InnerNodeOpening
open private Lvm6.Inner4Ary.Node.sflat2ClaimG_okN from InnerNodeOpening
open private Lvm6.Inner4Ary.Node.cM2G_okN from InnerNodeOpening

attribute [local irreducible] layLeaf4 layPure4 guardInner4All ksRegAffInner4B

def nodeGenerators (pOut : PureOutE) (zC2 oneC2 : C2) : List (List C2 → Cell → BM (List C2)) :=
  let rS := pOut.sp.r
  let rhoP := pOut.link.shift
  let lamL := pOut.link.kchal.drop 12
  let rY := pOut.ty.ry.take 21
  let tY := pOut.ty.ry.getD 21 zC2
  let rhoXFull := rhoP.take 9 ++ [rhoP.getD 11 zC2]
  let rhoXLo64 := rhoP.take 6 ++ [zC2, zC2, zC2, rhoP.getD 11 zC2]
  let rhoX60_63 := rhoP.take 2 ++ [oneC2, oneC2, oneC2, oneC2, zC2, zC2, zC2, rhoP.getD 11 zC2]
  [wSingle (eqBitsClaimG (rS ++ pOut.sp.ϱm) 0 2),
   eqBitsFanG rS 5 3 4 25,
   wSingle (laneSumG lamL rhoP 25 96 5 9),
   wSingle (laneSumG lamL rhoP 25 0 5 9),
   wSingle (cM2G 21 15 5 nBlkLeaf4_t8 lamL rhoP),
   wSingle (laneSumG lamL rhoXFull 17 1536 5 11),
   wSingle (laneSumG lamL rhoXLo64 17 1536 5 11),
   wSingle (laneSumG lamL rhoX60_63 17 1536 5 11),
   wSingle (sflat2ClaimG rY tY pOut.isB2 (sflatBgOf layLeaf4) (sflatBgOf layPure4)),
   wSingle (sig2ClaimG rY tY pOut.isB2 (sigBgOf layLeaf4) (sigBgOf layPure4)),
   wSingle (reg2ClaimG rY tY pOut.isB2
     (Lvm6.QC.regQs (regsOf4 0 false layLeaf4 .com)) (Lvm6.QC.regQs (regsOf4 0 true layPure4 .com))
     (Lvm6.QC.regQs (regsOf4 1 false layLeaf4 .com))),
   wSingle (reg2ClaimG rY tY pOut.isB2
     (Lvm6.QC.regQs (regsOf4 0 false layLeaf4 .ks)) (Lvm6.QC.regQs (regsOf4 0 true layPure4 .ks))
     (Lvm6.QC.regQs (regsOf4 1 false layLeaf4 .ks)))]

def nodeParts (r : Results) : List (List Lvm6.Ring.Claim) :=
  let outSp := r.sponge
  let outLk := r.link
  let outTy := r.typed
  [[(fun pt => eqPt (outSp.1 ++ outSp.2.2.1.ϱm ++ [0, 0]) pt, outSp.2.2.1.cout)],
   (List.range 25).map fun l => (fun pt => eqPt (outSp.1 ++ bitsF (96 + l) 9) pt, outSp.2.1.getD l 0),
   [(fun pt => ∑ l ∈ Finset.range 25, eqAtF (outLk.kchal.drop 12) l * eqPt (outLk.shift ++ bitsF (96 + l) 9) pt, outLk.vals.getD 0 0)],
   [(fun pt => ∑ l ∈ Finset.range 25, eqAtF (outLk.kchal.drop 12) l * eqPt (outLk.shift ++ bitsF l 9) pt, outLk.vals.getD 1 0)],
   [(fun pt => ∑ p ∈ (Finset.range 17 ×ˢ Finset.range 2) ×ˢ Finset.range 1590,
      (eqAtF (outLk.kchal.drop 12) p.1.1 * eqAtF [outLk.shift.getD 11 0] p.1.2 * eqAtF (outLk.shift.take 11) p.2) *
        eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt, outLk.vals.getD 2 0)],
   [(fun pt => ∑ l ∈ Finset.range 17, eqAtF (outLk.kchal.drop 12) l * eqPt ((outLk.shift.take 9 ++ [outLk.shift.getD 11 0]) ++ bitsF (1536 + l) 11) pt, outLk.vals.getD 3 0)],
   [(fun pt => ∑ l ∈ Finset.range 17, eqAtF (outLk.kchal.drop 12) l * eqPt ((outLk.shift.take 6 ++ [0, 0, 0, outLk.shift.getD 11 0]) ++ bitsF (1536 + l) 11) pt, outLk.vals.getD 4 0)],
   [(fun pt => ∑ l ∈ Finset.range 17, eqAtF (outLk.kchal.drop 12) l * eqPt ((outLk.shift.take 2 ++ [1, 1, 1, 1, 0, 0, 0, outLk.shift.getD 11 0]) ++ bitsF (1536 + l) 11) pt, outLk.vals.getD 5 0)],
   [reg2Claim4 layLeaf4 layPure4 true .sflat outTy.ry (outTy.rv.getD 1 0)],
   [reg2Claim4 layLeaf4 layPure4 true .sigma outTy.ry (outTy.rv.getD 2 0)],
   [reg2Claim4 layLeaf4 layPure4 true .com   outTy.ry (outTy.rv.getD 0 0)],
   [reg2Claim4 layLeaf4 layPure4 true .ks    outTy.ry (outTy.rv.getD 3 0)]]

theorem nodeParts_eq (r : Results) : (nodeParts r).flatten =
    r.low.2 ++ ty2Claims4At layLeaf4 layPure4 true r.typed := by
  simp only [nodeParts,Results.low,spClaims4,ty2Claims4At,List.flatten_cons,List.flatten_nil,
    List.cons_append,List.nil_append,List.append_nil,List.append_assoc]

theorem nodeGenerators_ok {M : Mem} {t : TreeOutC} {pOut : PureOutE} {r : Results}
    {zC2 oneC2 : C2} (hZ2 : ev2 M zC2 = 0) (hOne2 : ev2 M oneC2 = 1)
    (guard : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (hisB2 : ev2 M pOut.isB2 = 1) (rep : Matches M t pOut r) :
    List.Forall₂ (fun G cs => ClaimsAtN 21 (fun M' => M' = M) cs G)
      (nodeGenerators pOut zC2 oneC2) (nodeParts r) := by
  obtain ⟨hSL,hSP,_,_⟩ := guardInner4All_ok guard
  obtain ⟨hKsL0,hKsL1,hKsP0⟩ := ksRegAffInner4B_sound ks
  obtain ⟨hSpR,_,hSpϱm,_,_,_⟩ := rep.sponge
  obtain ⟨hLkKc,hLkSh,_,_⟩ := rep.link
  have hSpShape := rep.spongeShape
  have hTyRy := rep.typed.2.1
  have hryTyLen := rep.typedShape.1
  let outSp := r.sponge
  let outLk := r.link
  let outTy := r.typed
  set rS := pOut.sp.r
  set rhoP := pOut.link.shift
  set lamL := pOut.link.kchal.drop 12
  set rY := pOut.ty.ry.take 21
  set tY := pOut.ty.ry.getD 21 zC2
  set rhoXFull := rhoP.take 9 ++ [rhoP.getD 11 zC2]
  set rhoXLo64 := rhoP.take 6 ++ [zC2, zC2, zC2, rhoP.getD 11 zC2]
  set rhoX60_63 := rhoP.take 2 ++ [oneC2, oneC2, oneC2, oneC2, zC2, zC2, zC2, rhoP.getD 11 zC2]
  have hlamEq : lamL.map (ev2 M) = outLk.kchal.drop 12 := by rw [List.map_drop, hLkKc]
  have hrYEq : rY.map (ev2 M) = outTy.ry.take 21 := by rw [List.map_take, hTyRy]
  have htYEq : ev2 M tY = outTy.ry.getD 21 0 := by rw [Lvm6.QC.ev2_getD hZ2, hTyRy]
  have hrhoXFullEq : rhoXFull.map (ev2 M) = outLk.shift.take 9 ++ [outLk.shift.getD 11 0] := by
    simp only [outLk,rhoXFull, List.map_append, List.map_take, List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hZ2, hLkSh]
  have hrhoXLo64Eq : rhoXLo64.map (ev2 M) = outLk.shift.take 6 ++ [0, 0, 0, outLk.shift.getD 11 0] := by
    simp only [outLk,rhoXLo64, List.map_append, List.map_take, List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hZ2, hLkSh, hZ2]
  have hrhoX60Eq : rhoX60_63.map (ev2 M) = outLk.shift.take 2 ++ [1, 1, 1, 1, 0, 0, 0, outLk.shift.getD 11 0] := by
    simp only [outLk,rhoX60_63, List.map_append, List.map_take, List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hZ2, hLkSh, hZ2, hOne2]
  have hComL0 : Lvm6.QC.RegAff (tiLeaf4At 0 layLeaf4) .com (tiLeaf4At 0 layLeaf4).comW (regsOf4 0 false layLeaf4 .com) :=
    Lvm6.Inner4Ary.Node.comRegAff4 rfl hSL.disj hSL.comReg
  have hComP0 : Lvm6.QC.RegAff (tiPure4Of layLeaf4 layPure4) .com (tiPure4Of layLeaf4 layPure4).comW (regsOf4 0 true layPure4 .com) :=
    Lvm6.Inner4Ary.Node.comRegAff4 rfl hSP.disj hSP.comReg
  have hComL1 : Lvm6.QC.RegAff (tiLeaf4At 1 layLeaf4) .com (tiLeaf4At 1 layLeaf4).comW (regsOf4 1 false layLeaf4 .com) :=
    Lvm6.Inner4Ary.Node.comRegAff4 rfl hSL.disj hSL.comReg
  unfold nodeGenerators nodeParts
  refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
  · have h02 : bitsF 0 2 = ([0, 0] : List E2) := by simp [bitsF]
    have heq := Lvm6.QC.eqBitsClaim_ok (fun M' => M' = M) (rS ++ pOut.sp.ϱm)
      (outSp.1 ++ outSp.2.2.1.ϱm) 0 2 outSp.2.2.1.cout fun M' hMM => by
        rw [hMM, List.map_append, hSpR, hSpϱm]
    simpa only [h02, List.append_assoc] using heq
  refine List.Forall₂.cons ?_ ?_
  · exact eqBitsFanG_okN 21 _ rS outSp.1 5 3 4 25 (by decide) (by rw [hSpShape.1]) _
      fun M' hMM => by rw [hMM]; exact hSpR
  refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
  · exact Lvm6.QC.laneClaim_ok _ lamL rhoP (outLk.kchal.drop 12) outLk.shift 9 (outLk.vals.getD 0 0)
      (by decide) (by decide) fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hLkSh⟩
  refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
  · have h0 := Lvm6.QC.laneClaim_ok (fun M' => M' = M) lamL rhoP (outLk.kchal.drop 12) outLk.shift
      (N := 25) (t := 0) (m := 5) 9 (outLk.vals.getD 1 0) (by decide) (by decide)
      fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hLkSh⟩
    simpa only [Nat.zero_add] using h0
  refine List.Forall₂.cons ?_ ?_
  · exact Lvm6.Inner4Ary.Node.cM2G_okN _ (outLk.kchal.drop 12) outLk.shift _ lamL rhoP fun M' hMM => by
      rw [hMM]; exact ⟨hlamEq, hLkSh⟩
  refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
  · exact Lvm6.QC.laneClaim_ok _ lamL rhoXFull (outLk.kchal.drop 12) (outLk.shift.take 9 ++ [outLk.shift.getD 11 0])
      11 (outLk.vals.getD 3 0) (by decide) (by decide) fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hrhoXFullEq⟩
  refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
  · exact Lvm6.QC.laneClaim_ok _ lamL rhoXLo64 (outLk.kchal.drop 12) (outLk.shift.take 6 ++ [0, 0, 0, outLk.shift.getD 11 0])
      11 (outLk.vals.getD 4 0) (by decide) (by decide) fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hrhoXLo64Eq⟩
  refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
  · exact Lvm6.QC.laneClaim_ok _ lamL rhoX60_63 (outLk.kchal.drop 12) (outLk.shift.take 2 ++ [1, 1, 1, 1, 0, 0, 0, outLk.shift.getD 11 0])
      11 (outLk.vals.getD 5 0) (by decide) (by decide) fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hrhoX60Eq⟩
  refine List.Forall₂.cons ?_ ?_
  · exact Lvm6.Inner4Ary.Node.sflat2ClaimG_okN _ layLeaf4 layPure4 hSL hSP true outTy.ry hryTyLen _ rY tY pOut.isB2
      fun M' hMM => by rw [hMM]; exact ⟨hrYEq, htYEq, hisB2⟩
  refine List.Forall₂.cons ?_ ?_
  · exact Lvm6.Inner4Ary.Node.sig2ClaimG_okN _ layLeaf4 layPure4 hSL hSP true outTy.ry hryTyLen _ rY tY pOut.isB2
      fun M' hMM => by rw [hMM]; exact ⟨hrYEq, htYEq, hisB2⟩
  refine List.Forall₂.cons ?_ ?_
  · exact Lvm6.Inner4Ary.Node.reg2ClaimG_okN _ layLeaf4 layPure4 hSL hSP .com (Or.inl rfl)
      (by simpa using hComL0) (by simpa using hComP0) (by simpa using hComL1)
      true outTy.ry hryTyLen _ rY tY pOut.isB2 fun M' hMM => by rw [hMM]; exact ⟨hrYEq, htYEq, hisB2⟩
  refine List.Forall₂.cons ?_ List.Forall₂.nil
  · exact Lvm6.Inner4Ary.Node.reg2ClaimG_okN _ layLeaf4 layPure4 hSL hSP .ks (Or.inr rfl)
      (by simpa using hKsL0) (by simpa using hKsP0) (by simpa using hKsL1)
      true outTy.ry hryTyLen _ rY tY pOut.isB2 fun M' hMM => by rw [hMM]; exact ⟨hrYEq, htYEq, hisB2⟩

end Packed674.Unified.Terminal
