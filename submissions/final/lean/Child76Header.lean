import DynamicMatrix76Symbolic
import SparsePack008
namespace Trial.Entry.Child76
open Packed674.Unified Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.Wots
open Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Q Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
def parameters76 : List UInt64 :=
  let c := Replay.cfg
  let params := [3,17,22,97,7,c.r,c.h0,c.h,6-c.h0%2,6-c.h%2,c.a,c.b,c.ga,c.gb,16,16,
      17,16,2,2,24,12,8,44,0,0,0,0,0,0,0,0]
  (List.range 4).map fun i =>
    (number ⟨(((params.drop (8*i)).take 8).map Nat.toUInt8).toArray⟩).toUInt64
def bytes76 : ByteArray := ⟨#[3,17,22,97,7,6,22,20,6,6,31,20,20,20,16,16,
  17,16,2,2,24,12,8,44,0,0,0,0,0,0,0,0]⟩
theorem parameters76_enc :
    parameters76.flatMap (fun n => RecursionFast.enc64 n.toNat) = bytes76.data.toList := by
  decide +kernel
structure HeaderFacts76 (M : Mem) (I : SigIn) : Prop where
  tag : M.k 11 = w64 tagWord
  parameters : ∀ i < 4, M.k (126+i) = w64 (parameters76.getD i 0)
  key : digAt M.k 20 = digAt M.k I.vk
  previous : digAt M.k 12 = digAt M.k I.cL
  root : digAt M.k 32 = digAt M.k (pbC+3)
  node : digAt M.k 12 = nodeStmt (digAt M.k 24) (digAt M.k 28)
  leaf : digAt M.k 16 = leafStmt (digAt M.k 32) (2^17)
  signed : SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true
private theorem eqs {c : Ctx} {M : Mem} {I : SigIn} {p : Ptr}
    (h : Ok c M (forN 4 fun l => do
      assertEqK (hdrLaneC (115+l)) (w64 (parameters76.getD l 0)) (kc I.flag)
      assertEq (hdrLaneC (9+l)) (kc (I.vk+l)) (kc I.flag)
      assertEq (hdrLaneC (1+l)) (kc (I.cL+l)) (kc I.flag)
      assertEq (hdrLaneC (21+l)) (kc (pbC+3+l)) (kc I.flag)) p)
    (hg : M.k I.flag = 1) (i : Nat) (hi : i < 4) :
    M.k (126+i) = w64 (parameters76.getD i 0) ∧ M.k (20+i) = M.k (I.vk+i) ∧
    M.k (12+i) = M.k (I.cL+i) ∧ M.k (32+i) = M.k (pbC+3+i) := by
  obtain ⟨_,h⟩ := ok_forN h i hi
  obtain ⟨_,a,h⟩ := ok_bind h
  obtain ⟨_,b,h⟩ := ok_bind h
  obtain ⟨_,d,e⟩ := ok_bind h
  simp only [hdrLaneC,← Nat.add_assoc] at a b d e
  exact ⟨assertEqK_spec' a hg,assertEqKK_spec b.1 b.2 hg,
    assertEqKK_spec d.1 d.2 hg,assertEqKK_spec e.1 e.2 hg⟩
private def finishHeader (I : SigIn) (zn : Nat) (so : SigOut) : BM SigOut := do
  let g := kc I.flag
  assertEqK (hdrLaneC 0) (w64 tagWord) g
  let _ ← forN 4 fun l => do
    assertEqK (hdrLaneC (115+l)) (w64 (parameters76.getD l 0)) g
    assertEq (hdrLaneC (9+l)) (kc (I.vk+l)) g
    assertEq (hdrLaneC (1+l)) (kc (I.cL+l)) g
    assertEq (hdrLaneC (21+l)) (kc (pbC+3+l)) g
  assertEqK (kc I.bn) (w64 (2^25)) g
  assertEqK (kc (I.bn+1)) 0 g
  let p ← getPtr
  let _ ← loop [] (twoLanes zn 0x4E I.bcl I.bls 0)
  let _ ← loop [] (leafStmtLanes I zn)
  let _ ← forN 34 fun l => assertEq (kc (p.k+l)) (kc (I.xs + 17*447+l)) g
  let _ ← forN 8 fun l => assertEq (hdrLaneC (1+l)) (kc (I.ys + 4*447+l)) g
  pure so
private theorem finish_value (I : SigIn) (zn : Nat) (so : SigOut) (p : Ptr) :
    (finishHeader I zn so p).1 = so := by
  simp only [finishHeader, out_bind_eq, pure_apply_eq]
private theorem finish_sound {c : Ctx} {M : Mem} {I : SigIn} {p : Ptr} {zn : Nat} {so : SigOut}
    (h : Ok c M (finishHeader I zn so) p) (hz : M.k zn = 0)
    (hg : M.k I.flag = 1) (hks : SigKSin I M.k)
    (hyl : I.yls = I.ys + 4*447) (hyn : I.yns = I.ys + 4*448)
    (bits : Reads M (digestParts I))
    (sig : SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true) :
    HeaderFacts76 M I := by
  unfold finishHeader at h
  obtain ⟨_,tag,h⟩ := ok_bind h
  obtain ⟨_,pub,h⟩ := ok_bind h
  obtain ⟨_,lo,h⟩ := ok_bind h
  obtain ⟨p0,hi,h⟩ := ok_bind h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  simp only [getPtr_apply_eq, Ptr.adv_nil] at h
  obtain ⟨hn,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,hl,h⟩ := ok_bind h
  obtain ⟨_,hx,h⟩ := ok_bind h
  obtain ⟨_,hy,_⟩ := ok_bind h
  obtain ⟨lb,rb,rt⟩ := shifted bits
  have ex (i : Nat) (hi : i < 34) : M.k (p0.k+i) = M.k (I.xs+17*447+i) := by
    obtain ⟨_,e⟩ := ok_forN hx i hi
    exact assertEqKK_spec e.1 e.2 hg
  have ey (i : Nat) (hi : i < 8) : M.k (12+i) = M.k (I.ys+4*447+i) := by
    obtain ⟨_,e⟩ := ok_forN hy i hi
    simp only [hdrLaneC,← Nat.add_assoc] at e
    exact assertEqKK_spec e.1 e.2 hg
  have data := eqs pub hg
  refine ⟨assertEqK_spec' tag hg,fun i hi => (data i hi).1,
    Lvm.QSig.digAt_congr (fun i hi => (data i hi).2.1),
    Lvm.QSig.digAt_congr (fun i hi => (data i hi).2.2.1),
    Lvm.QSig.digAt_congr (fun i hi => (data i hi).2.2.2),?_,?_,sig⟩
  · have eq : digAt M.k 12 = digAt M.k I.yls :=
      Lvm.QSig.digAt_congr fun i hi => by rw [hyl,ey i (by omega)]
    rw [eq]
    exact node_row hn.1 hz hks (fun l h => ex l (by omega)) lb rb
  · have eq : digAt M.k 16 = digAt M.k I.yns :=
      Lvm.QSig.digAt_congr fun i hi => by
        rw [hyn,show 16+i = 12+(4+i) by omega,ey (4+i) (by omega)]
        congr 1
        omega
    rw [eq]
    apply leaf_row hl.1 hz hks _ rt (assertEqK_spec' lo hg) (assertEqK_spec' hi hg)
    intro l hl
    rw [loop_advK _ (twoLanes_allK _ _ _ _ _),twoLanes_len]
    simp only [List.sum_nil,pow_zero,mul_one,Nat.add_assoc]
    have := ex (17+l) (by omega)
    rw [this]
    congr 1
    omega
private theorem signed_eq (I : SigIn) :
    Trial.header Replay.cfg I = (do
      let pre ← gPre I
      let so ← qsigW I pre
      finishHeader I pre.1.n so) := rfl
attribute [local irreducible] qsigW gPre sigSpecsW finishHeader
theorem header_sound {c : Ctx} {M : Mem} {I : SigIn} {p : Ptr}
    (h : Ok c M (Trial.header Replay.cfg I) p)
    (hg : M.k I.flag = 1) (hks : SigKSin I M.k)
    (hyl : I.yls = I.ys + 4*447) (hyn : I.yns = I.ys + 4*448)
    (bits : Reads M (digestParts I))
    (wots : ∀ S ∈ sigSpecsW I (Trial.header Replay.cfg I p).1 (fun _ => noPl), Reads M S) :
    HeaderFacts76 M I := by
  rw [signed_eq] at h wots
  obtain ⟨hp,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨hw,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,_,hz,_,_⟩ := gPre_spec hp.1
  simp only [out_bind_eq,finish_value] at wots
  exact finish_sound h hz hg hks hyl hyn bits (qsigW_sigOk hp hw hg hks wots pow_inj1024)
end Trial.Entry.Child76
