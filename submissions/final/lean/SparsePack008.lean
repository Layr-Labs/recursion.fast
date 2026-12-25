import SparsePack003

section ScopeTerminalStatements
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.Wots
open Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def Shifted (M : Mem) (target source : Nat) : Prop :=
  ∀ k < 4, Lvm.QSig.V M (target + 2*k) = (M.k (source+k)).val <<< (8 : Nat).toUInt64 ∧
    Lvm.QSig.V M (target + 2*k + 1) = (M.k (source+k)).val >>> (56 : Nat).toUInt64

theorem node_row {c : Ctx} {M : Mem} {I : SigIn} {zn left right : Nat} {p : Ptr}
    (hloop : SegsHold c M p (loop [] (twoLanes zn 0x4E I.bcl I.bls 0) p).2)
    (hZ : M.k zn = 0) (hks : SigKSin I M.k)
    (hx : ∀ l < 17, M.k (p.k+l) = M.k (I.xs + 17*447+l))
    (leftBits : Shifted M I.bcl left) (rightBits : Shifted M I.bls right) :
    digAt M.k I.yls = nodeStmt (digAt M.k left) (digAt M.k right) := by
  obtain ⟨st,hperm,hdig⟩ := hks.ls
  obtain ⟨L0, La, L4, Lb, L8, Lz, L16⟩ := Lvm.QSig.two_spec hloop (jf := 0) (by simp) hZ
  beta_reduce at L0 La L4 Lb L8 Lz L16
  have hA : ∀ n, Lvm.QSig.OV M (loop [] (twoLanes zn 0x4E I.bcl I.bls 0) p).1 0 (oS n 0) =
      Lvm.QSig.V M n :=
    fun n => congrArg FK.val (Lvm.QSig.ov_oS_nil M _ rfl n 0)
  simp only [hA] at L0 La L4 Lb L8
  have hcellK : ∀ l < 17, ((loop [] (twoLanes zn 0x4E I.bcl I.bls 0) p).1.cell l 0).n = p.k + l := by
    intro l hl
    have := Lvm.QSig.loop_cellK (dims := []) (tpl := twoLanes zn 0x4E I.bcl I.bls 0) p
      (Lvm.QSig.twoLanes_allK _ _ _ _ _) (by rw [Lvm.QSig.twoLanes_len]; exact hl) (jf := 0)
    simpa using this
  have heLane : ∀ l < 17, lanesW M.k (fun l => I.xs + 17 * 447 + l) l =
      Lvm.QSig.V M ((loop [] (twoLanes zn 0x4E I.bcl I.bls 0) p).1.cell l 0).n := by
    intro l hl
    simp only [lanesW, Lvm.QSig.V, hcellK l hl, hx l hl]
  have B := Lvm.Wots.two_lanes tagNode (fun l => (M.k (left + l)).val) (fun l => (M.k (right + l)).val)
    (lanesW M.k (fun l => I.xs + 17 * 447 + l)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hdig]
    exact Lvm.KSponge.nodeStmt_block _ _ _ st B.1 B.2.1 B.2.2.1 B.2.2.2 hperm
  · rw [heLane 0 (by decide), L0]
    have h0 := (leftBits 0 (by decide)).1; simp only [Nat.mul_zero, Nat.add_zero] at h0
    exact congrArg₂ (· ^^^ ·) h0 rfl
  · intro k hk1 hk2
    rw [heLane k (by omega), La k hk1 hk2, show I.bcl + (2 * k - 1) = I.bcl + 2 * (k - 1) + 1 by omega]
    exact congrArg₂ (· ^^^ ·) (leftBits (k - 1) (by omega)).2 (leftBits k hk2).1
  · rw [heLane 4 (by decide), L4]
    have h0 := (rightBits 0 (by decide)).1; simp only [Nat.mul_zero, Nat.add_zero] at h0
    exact congrArg₂ (· ^^^ ·) (leftBits 3 (by decide)).2 h0
  · intro k hk1 hk2
    rw [heLane (4 + k) (by omega), Lb k hk1 hk2, show I.bls + (2 * k - 1) = I.bls + 2 * (k - 1) + 1 by omega]
    exact congrArg₂ (· ^^^ ·) (rightBits (k - 1) (by omega)).2 (rightBits k hk2).1
  · rw [heLane 8 (by decide), L8]
    exact congrArg (· ^^^ _) (rightBits 3 (by decide)).2
  · intro l hl1 hl2; rw [heLane l (by omega), Lz l hl1 hl2]
  · rw [heLane 16 (by decide), L16]

theorem leaf_row {c : Ctx} {M : Mem} {I : SigIn} {zn root : Nat} {p : Ptr}
    (hloop : SegsHold c M p (loop [] (leafStmtLanes I zn) p).2)
    (hZ : M.k zn = 0) (hks : SigKSin I M.k)
    (hx : ∀ l < 17, M.k (p.k+l) = M.k (I.xs + 17*448+l))
    (rootBits : Shifted M I.bh root)
    (lo : M.k I.bn = w64 (2^25)) (hi : M.k (I.bn+1) = 0) :
    digAt M.k I.yns = leafStmt (digAt M.k root) (2^17) := by
  obtain ⟨st,hperm,hdig⟩ := hks.ns
  obtain ⟨L0,Lk,L4,L5,Lz,L16⟩ := leafStmt_spec hloop (jf := 0) (by simp) hZ
  beta_reduce at L0 Lk L4 L5 Lz L16
  have hw : ∀ l < 17, lanesW M.k (fun l => I.xs + 17*448+l) l =
      Lvm.QSig.V M ((loop [] (leafStmtLanes I zn) p).1.cell l 0).n := by
    intro l hl
    have hc := loop_cellK (dims := []) p (leafStmt_allK I zn) 0 (t := l)
      (by rw [leafStmt_len]; exact hl)
    simp only [lanesW,Lvm.QSig.V,hc,Nat.mul_zero,Nat.add_zero,hx l hl]
  have B := leafStmt_lanes (fun l => (M.k (root+l)).val) (2^17)
    (lanesW M.k (fun l => I.xs + 17*448+l)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hdig]
    exact leafStmt_block _ _ _ st B.1 B.2.1 B.2.2.1 B.2.2.2 hperm
  · rw [hw 0 (by decide), L0]
    exact congrArg (· ^^^ _) (rootBits 0 (by decide)).1
  · intro k hk hk'
    rw [hw k (by omega),Lk k hk hk',show I.bh+2*k-1 = I.bh + 2*(k-1)+1 by omega]
    exact congrArg₂ (· ^^^ ·) (rootBits (k-1) (by omega)).2 (rootBits k hk').1
  · rw [hw 4 (by decide),L4]
    exact congrArg₂ (· ^^^ ·) (rootBits 3 (by decide)).2 (by unfold Lvm.QSig.V; rw [lo]; rfl)
  · rw [hw 5 (by decide),L5]
    unfold Lvm.QSig.V
    rw [hi]
    rfl
  · intro l hl hu
    rw [hw l (by omega),Lz l hl hu]
  · rw [hw 16 (by decide),L16]

end Packed674.Unified.Terminal
end ScopeTerminalStatements

section ScopeTerminalSigned
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.Wots
open Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Q Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def Reads (M : Mem) (S : BSpec) : Prop :=
  ∀ x < S.n, ∃ wv : FK, (S.rd = true → M.k (S.wc x) = wv) ∧
    ∀ i < S.outs.length, (S.out i).Valid → M.k (S.oc i x) = ⟨(S.out i).word wv.val⟩

theorem shifted {I : SigIn} {M : Mem} (bits : Reads M (digestParts I)) :
    Shifted M I.bcl 24 ∧ Shifted M I.bls 28 ∧ Shifted M I.bh 32 := by
  have one (i : Nat) (hi : i < 12) :
      let base := if i < 4 then I.bcl else if i < 8 then I.bls else I.bh
      Lvm.QSig.V M (base + 2*(i%4)) = (M.k (24+i)).val <<< (8 : Nat).toUInt64 ∧
      Lvm.QSig.V M (base + 2*(i%4)+1) = (M.k (24+i)).val >>> (56 : Nat).toUInt64 := by
    obtain ⟨v,hv,ho⟩ := bits i hi
    have eq : M.k (24+i) = v := by
      simpa only [digestParts,sbC,Q.hdrW,Q.seedW,zero_add,← Nat.add_assoc] using hv rfl
    have a := ho 0 (by change 0 < 2; decide) (by change 8 < 64; decide)
    have b := ho 1 (by change 1 < 2; decide) (by change 56 < 64; decide)
    rw [← eq] at a b
    exact ⟨congrArg FK.val a,congrArg FK.val b⟩
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · simpa only [ite_eq_left hi,Nat.mod_eq_of_lt hi] using one i (by omega)
  · simpa only [ite_eq_right (by omega : ¬ 4+i < 4),ite_eq_left (by omega : 4+i < 8),
      show (4+i)%4=i by omega,show 24+(4+i)=28+i by omega] using one (4+i) (by omega)
  · simpa only [ite_eq_right (by omega : ¬ 8+i < 4),ite_eq_right (by omega : ¬ 8+i < 8),
      show (8+i)%4=i by omega,show 24+(8+i)=32+i by omega] using one (8+i) (by omega)

structure HeaderFacts (M : Mem) (I : SigIn) : Prop where
  tag : M.k 11 = w64 tagWord
  parameters : ∀ i < 4, M.k (126+i) = w64 (Terminal.parameters.getD i 0)
  key : digAt M.k 20 = digAt M.k I.vk
  previous : digAt M.k 12 = digAt M.k I.cL
  root : digAt M.k 32 = digAt M.k (pbC+3)
  node : digAt M.k 12 = nodeStmt (digAt M.k 24) (digAt M.k 28)
  leaf : digAt M.k 16 = leafStmt (digAt M.k 32) (2^17)
  signed : SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true

private theorem eqs {c : Ctx} {M : Mem} {I : SigIn} {p : Ptr}
    (h : Ok c M (forN 4 fun l => do
      assertEqK (hdrLaneC (115+l)) (w64 (parameters.getD l 0)) (kc I.flag)
      assertEq (hdrLaneC (9+l)) (kc (I.vk+l)) (kc I.flag)
      assertEq (hdrLaneC (1+l)) (kc (I.cL+l)) (kc I.flag)
      assertEq (hdrLaneC (21+l)) (kc (pbC+3+l)) (kc I.flag)) p)
    (hg : M.k I.flag = 1) (i : Nat) (hi : i < 4) :
    M.k (126+i) = w64 (parameters.getD i 0) ∧ M.k (20+i) = M.k (I.vk+i) ∧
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
    assertEqK (hdrLaneC (115+l)) (w64 (parameters.getD l 0)) g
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
    HeaderFacts M I := by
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
    signedHeader I = (do
      let pre ← gPre I
      let so ← qsigW I pre
      finishHeader I pre.1.n so) := rfl

attribute [local irreducible] qsigW gPre sigSpecsW finishHeader

theorem signedHeader_sound {c : Ctx} {M : Mem} {I : SigIn} {p : Ptr}
    (h : Ok c M (signedHeader I) p)
    (hg : M.k I.flag = 1) (hks : SigKSin I M.k)
    (hyl : I.yls = I.ys + 4*447) (hyn : I.yns = I.ys + 4*448)
    (bits : Reads M (digestParts I))
    (wots : ∀ S ∈ sigSpecsW I (signedHeader I p).1 (fun _ => noPl), Reads M S) :
    HeaderFacts M I := by
  rw [signed_eq] at h wots
  obtain ⟨hp,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨hw,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,_,hz,_,_⟩ := gPre_spec hp.1
  simp only [out_bind_eq,finish_value] at wots
  exact finish_sound h hz hg hks hyl hyn bits (qsigW_sigOk hp hw hg hks wots pow_inj1024)

end Packed674.Unified.Terminal
end ScopeTerminalSigned
