import DPackBMachine
import DPackBRecover
import DPackBSynOK

namespace Lvm6.Subfield32.XB.PackB
open Lvm6.XB
open Lvm6.Subfield32.XB
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm6.X
open Lvm6.Subfield32.Deployed.PackB (synMid synRnd synTab nextW nextC A d dom)

private theorem rounds_after {g n : ℕ} {r : Rnd E2} {rs : List (Rnd E2)} {h₀ h₁ : List Ev}
    (h0 : (roundP chalE2Q g).after h₀=some (.ret r)) (h1 : (roundsP chalE2Q g n).after h₁=some (.ret rs)) :
    (roundsP chalE2Q g (n+1)).after (h₀++h₁)=some (.ret (r::rs)) := by
  change ((roundP chalE2Q g).bind fun r ↦ (roundsP chalE2Q g n).bind
    (fun rs ↦ LeanVM.Protocol.Compile.VerifierProgram.ret (r::rs))).after (h₀++h₁)=_
  rw [LeanVM.Protocol.Compile.VerifierProgram.after_bind_append _ h0 h₁]
  conv_lhs => rw [←List.append_nil h₁]
  rw [LeanVM.Protocol.Compile.VerifierProgram.after_bind_append _ h1 []]
  rfl

private theorem fake_word (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (c : E2) (r : Rnd E2) (rs : List (Rnd E2)) :
    foldsQ dom 6 (synRnd c r::rs) (synMid.word (cs.take 1)) =
      foldsQ dom 5 rs (Lvm6.Subfield32.Deployed.PackB.mid.word (cs.take 1)) := by
  change foldsQ dom 5 rs (foldQ dom r.α r.β (Lvm6.Subfield32.Deployed.PackB.synQ _)) = _
  rw [Lvm6.Subfield32.Deployed.PackB.fold_syn]; rfl

private theorem fake_claim (c : E2) (r : Rnd E2) (rs : List (Rnd E2)) :
    foldsC 6 (synRnd c r::rs) c=foldsC 5 rs c := by
  change foldsC 5 rs (foldClaim c r.α r.β c 0 0 0) = _
  simp [foldClaim]

private noncomputable def inW (cl : StackClaim6) (r : Rnd E2) : Lvm6.Subfield32.Deployed.WtE.Wt (0+6) :=
  (17,synTab (nextW cl r).2)

private theorem fake_weight_aux (j κ : ℕ) (Φ : List E2 → E2) (c : E2) (r : Rnd E2) (rs : List (Rnd E2)) :
    wFolds Lvm6.Subfield32.Deployed.WtE (m:=0) (j+1) (synRnd c r::rs) (κ,synTab Φ) = wFolds Lvm6.Subfield32.Deployed.WtE j rs (κ,Φ) := by
  change wFolds Lvm6.Subfield32.Deployed.WtE j rs (κ,Lvm6.Subfield32.Deployed.foldTab (synTab Φ) r.α) = _
  rw [Lvm6.Subfield32.Deployed.PackB.fold_synTab]

private theorem fake_weight (cl : StackClaim6) (r : Rnd E2) (rs : List (Rnd E2)) :
    wFolds Lvm6.Subfield32.Deployed.WtE 6 (synRnd (nextC cl r) r::rs) (inW cl r) = wFolds Lvm6.Subfield32.Deployed.WtE 5 rs (nextW cl r) :=
  fake_weight_aux 5 17 (nextW cl r).2 (nextC cl r) r rs

private theorem fake_good (cl : StackClaim6) (r : Rnd E2) (rs : List (Rnd E2))
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (g : GoodRs dom (fun t ↦ (Lvm6.Subfield32.Deployed.PackB.mid.par t).A) d 5 2 rs (Lvm6.Subfield32.Deployed.PackB.mid.word (cs.take 1))
      (Lvm6.Subfield32.Deployed.WtE.den (nextW cl r)) (nextC cl r)) :
    GoodRs dom (fun t ↦ (synMid.par t).A) d 6 1 (synRnd (nextC cl r) r::rs) (synMid.word (cs.take 1))
      (Lvm6.Subfield32.Deployed.WtE.den (inW cl r)) (nextC cl r) := by
  rw [GoodRs]
  refine ⟨Lvm6.Subfield32.Deployed.PackB.good_syn _ _ 17 (nextW cl r).2 _ _ _ _,?_⟩
  change GoodRs dom _ d 5 2 rs (foldQ dom r.α r.β (Lvm6.Subfield32.Deployed.PackB.synQ _))
    (foldFn (Lvm6.Subfield32.Deployed.denE 17 (synTab (nextW cl r).2)) r.α) (foldClaim (nextC cl r) r.α r.β (nextC cl r) 0 0 0)
  simp only [Lvm6.Subfield32.Deployed.PackB.fold_syn,←Lvm6.Subfield32.Deployed.denE_fold,Lvm6.Subfield32.Deployed.PackB.fold_synTab,foldClaim,sub_self,mul_zero,add_zero]
  exact g

set_option maxRecDepth 4000 in
theorem chain (I : Array Word) (Lvs : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St) (cl : StackClaim6)
    (hma : cl.Multiaffine 23) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hs : Lvm6.Subfield32.Deployed.PackB.Sem cl cs l) (hM : Mach I Lvs n₀ b s₀ cs l) :
    ∃ z : Tup E2 6, DegLE d (extractTuple z) ∧
      A-1≤(agree dom (extractTuple z) (Lvm6.Subfield32.Deployed.PackB.raw cs)).card ∧ Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.w₀B cl) (extractTuple z)=cl.2 ∧
      Lvm6.Subfield32.X.RepAt (Lvm6.Subfield32.XGB.lvRun I Lvs s₀ 3).M (Lvs 0) d n₀ z ∧ Inv (Lvm6.Subfield32.XGB.lvRun I Lvs s₀ 3).M ∧
      (Lvm6.Subfield32.XGB.lvRun I Lvs s₀ 3).o=s₀.o := by
  have hok := Lvm6.Subfield32.Deployed.ladder_ok
  rw [Lvm6.Subfield32.XB.ladB_eq] at hok
  obtain ⟨_,k1,k2⟩ := hok
  obtain ⟨r,pr,ls,er,her,hgood,hsem⟩ := hs
  obtain ⟨rs,a0,b0,e0,hr0,g0,o0,c0,l1,f0,ho0,htf0,hs1⟩ := hsem
  obtain ⟨rs1,a1,b1,e1,hr1,hG1,o1,c1,l2,f1,ho1,htf1,hs2⟩ := hs1
  obtain ⟨rs2,a2,b2,e2,hr2,hG2,sc,c2,d2,f2,hsc,hA2,hC2⟩ := hs2
  rw [query_rounds_eq] at hr2
  rw [query_readFs_eq] at hsc
  obtain ⟨m2,m1,m0⟩ := hM (r::rs) o0 l1 rs1 o1 l2 rs2 sc
    ⟨pr++a0,c0,by rw [er,e0,f0,List.append_assoc],rounds_after her hr0,ho0⟩
    ⟨a1,c1,by rw [e1,f1],hr1,ho1⟩ ⟨a2,c2,d2,by rw [e2,f2],hr2,hsc⟩
  have hw : Lvm6.Subfield32.Deployed.PackB.mid.WOK (nextW cl r) := ⟨rfl,Lvm6.Subfield32.Deployed.PackB.ma_packed (Lvm6.Subfield32.Deployed.MA_w₀B cl hma) r.α⟩
  have hw1 := Lvm6.Subfield32.Deployed.PackB.shortOK.1.hglue _ hw rs o0
  have hw2 := k1.hglue _ hw1 rs1 o1
  have ag0 : Agree s₀ (Lvm6.Subfield32.XGB.lvRun I Lvs s₀ 0) b := fun _ _ _ ↦ rfl
  obtain ⟨u2,hd2,ha2,hw2',hr2',hi2,ho2,hf2⟩ := Lvm6.Subfield32.XGB.fin_step I 2 (Lvs 2) (Lvm6.Subfield32.XGB.lvRun I Lvs s₀ 0)
    Lvm6.Subfield32.Deployed.finB k2 (fun _ ↦ rfl) (by show 1≤2^8-1+5; decide) _ _ cs hw2 rs2 sc hG2 hA2 hC2 m2
  have ag1 := ag0.step hf2
  obtain ⟨u1,hd1,ha1,hw1',hr1',hi1,ho1',hf1⟩ := Lvm6.Subfield32.XGB.mid_step I 1 (Lvs 1) (Lvm6.Subfield32.XGB.lvRun I Lvs s₀ 1)
    Lvm6.Subfield32.Deployed.midB1 _ k1 (fun _ ↦ rfl) (by show 1≤2^(12+1)-1+4; decide) _ _ cs hw1 rs1 o1 hG1 htf1
    u2 hd2 ha2 hw2' (m1 u2 hr2' ag1 hi2)
  have ag2 := ag1.step hf1
  let fr := synRnd (nextC cl r) r
  have gg := fake_good cl r rs cs g0
  have ins : synMid.WOK (inW cl r) := ⟨rfl,Lvm6.Subfield32.Deployed.PackB.ma_syn hw.2⟩
  have wt := fake_weight cl r rs
  have cc := fake_claim (nextC cl r) r rs
  have q := fake_word cs (nextC cl r) r rs
  have tfs : TailFacts synMid.L (foldsQ dom 6 (fr::rs) (synMid.word (cs.take 1)))
      (Lvm6.Subfield32.Deployed.midB1.word (cs.take 2)) (Lvm6.Subfield32.Deployed.WtE.den (wFolds Lvm6.Subfield32.Deployed.WtE 6 (fr::rs) (inW cl r)))
      (foldsC 6 (fr::rs) (nextC cl r)) (aOut (fun t ↦ (synMid.par t).A) (A-1) 1 6) synMid.A' o0 := by
    rw [show fr=synRnd (nextC cl r) r from rfl,wt,cc,q]; exact htf0
  have hu1 : Lvm6.Subfield32.Deployed.WtE.den (synMid.wGlue (wFolds Lvm6.Subfield32.Deployed.WtE 6 (fr::rs) (inW cl r)) o0) u1 =
      gluedC (foldsC 6 (fr::rs) (nextC cl r)) o0.y o0.lam o0.c := by
    rw [show fr=synRnd (nextC cl r) r from rfl,wt,cc]; exact hw1'
  obtain ⟨tb,tS,nc,tc,hRep,H⟩ := m0 u1 hr1' ag2 hi1
  have H' : Lvm6.Subfield32.XGB.LvRun I 0 (Lvs 0) (Lvm6.Subfield32.XGB.lvRun I Lvs s₀ 2) 23 d tb tS 0 6 nc n₀ 0 dom (fr::rs)
      (synMid.word (cs.take 1)) tc := {H with hT := H.hT}
  obtain ⟨z,hd,ha,hwz,hz,hh,ho,_⟩ := Lvm6.Subfield32.XGB.mid_step I 0 (Lvs 0) (Lvm6.Subfield32.XGB.lvRun I Lvs s₀ 2)
    synMid _ Lvm6.Subfield32.Deployed.PackB.synOK (fun _ ↦ rfl) (by show 1≤2^17-1+6; decide) (inW cl r) (nextC cl r) cs
    ins (fr::rs) o0 gg tfs u1 hd1 ha1 hu1 ⟨tb,tS,nc,tc,hRep,H'⟩
  obtain ⟨hd',ha',hw'⟩ := back cl cs r z hgood hd ha hwz
  exact ⟨z,hd',ha',hw',hz,hh,ho.trans (ho1'.trans ho2)⟩

end Lvm6.Subfield32.XB.PackB
