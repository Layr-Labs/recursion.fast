import Lvm6XDescSbL
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueXDescBuild
import Lvm6XDescSb
import Lvm6XDescSbW
import Lvm6XDescLv
import Subfield32GlueXDescGroups
import Subfield32GlueXDescLoop

-- Subfield32GlueXDescSbL.lean
section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false
namespace Lvm6.Subfield32.X
open Lvm6.X
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
attribute [local irreducible] entryK storeM
def TabOk (N B ℓ:ℕ) (M:Mem):Prop :=
  ∀ v < N,∀ i < N,rdK M (tbA' B ℓ + N * v + i)=(wRow Lvm6.Subfield32.point N v).getD i 0
def FlagInv (M₀:Mem) (N ℓ B colB str d tS r q:ℕ) (M:Mem):Prop :=
  ∀ j < 2 ^ ℓ,(rd M (flA B ℓ + j)=0 ↔
    ∀ q' < q,Lvm6.Subfield32.X.encRow M₀ N ℓ colB str d q' j=rdK M₀ (tbBase M₀ tS r + q' + tbOcc M₀ tS r * j))
theorem laneB2_eq (N ℓ B colB str d:ℕ):Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d =
    .seq (sIR (lnPre ℓ B colB str)) (.seq (mcpLoop (d + 1)) (.seq (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1)))
      (.seq (SOp.cst rA0 (toWord (rwA B ℓ))).ir (.seq (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) (.seq (sIR (cmpPre ℓ B))
      (.seq (.loopK Lvm6.X.bC2 Lvm6.X.bN2 (toWord (2 ^ ℓ)) cmpBody) (sIR [.op .add bQ bQ cOne]))))))):=rfl
theorem laneB_sem (I:Array Word) (s:St) (hM:Inv s.M) {N ℓ B colB str d tS r q:ℕ} (M₀:Mem)
    (hN:N≤64) (hℓN:ℓ≤N) (hB:regs≤B) (hE:fdEnd B ℓ < 2 ^ 64) (hsz:fdEnd B ℓ≤s.M.size)
    (hNN:N * N≤8 * 2 ^ ℓ) (hd:d + 1≤2 ^ ℓ)
    (hW : ∀ j < 2 ^ ℓ,OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ x < d + 1,OutB B ℓ (colB + str * q + x)) (hC2:colB + str * q + (d + 1) < 2 ^ 64)
    (hQ:rd s.M bQ=toWord q) (hBa:rd s.M bBase=toWord (tbBase M₀ tS r))
    (hO:rd s.M bOcc=toWord (tbOcc M₀ tS r))
    (hS:SrcEq M₀ B ℓ s.M) (hT:Lvm6.Subfield32.X.TabOk N B ℓ s.M) (hF:Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r q s.M) :
    let s':=semXIR I (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d) s
    Inv s'.M∧rd s'.M bQ=toWord (q + 1)∧rd s'.M bBase=rd s.M bBase ∧
      rd s'.M bOcc=rd s.M bOcc∧SrcEq M₀ B ℓ s'.M∧Lvm6.Subfield32.X.TabOk N B ℓ s'.M ∧
      Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r (q + 1) s'.M:=by
  intro s'
  have hs:=hM.1
  have eS:sA B=B + 4096:=rfl
  have eF:flA B ℓ=B + 4096 + 2 ^ ℓ:=rfl
  have eR:rwA B ℓ=B + 4096 + 2 ^ ℓ + 2 ^ ℓ:=rfl
  have eT:tbA' B ℓ=B + 4096 + 2 ^ ℓ + 2 * 2 ^ ℓ:=rfl
  have eE:fdEnd B ℓ=B + 4096 + 11 * 2 ^ ℓ:=rfl
  have hL:2 ^ ℓ < 2 ^ 64:=by omega
  simp only [regs] at hB hs
  have ec:q * str + colB=colB + str * q:=by ring
  obtain ⟨p0,p1,p2,p3⟩:=lnPre_run (ℓ:=ℓ) (B:=B) (colB:=colB) (str:=str) (rd s.M) (rd s.M) hQ
  obtain ⟨a1,a2,a3,-⟩:=sIR_sem I (rd s.M) (lnPre ℓ B colB str) s (rd s.M) hM (ok_lnPre ℓ B colB str)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p0
  have r1 : ∀ x,190≤x→x < 256→x≠bU→x≠Lvm6.X.bT→ rd (semXIR I (sIR (lnPre ℓ B colB str)) s).M x =
      rd s.M x:=fun x h1 h2 h3 h4 ↦ by
    rw [a1 x (trkB (by omega) h2),sRun_frame _ _ _ _ (by
      simp only [lnPre,SOp.dst,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
        ySr,yStr,yDs]; omega)]
  have y1:rd (semXIR I (sIR (lnPre ℓ B colB str)) s).M ySr=toWord (colB + str * q):=by
    rw [a1 _ (trkB (by decide) (by decide))]; exact p1.trans (congrArg toWord ec)
  have y2:=(a1 _ (trkB (by decide) (by decide))).trans p2
  have y3:=(a1 _ (trkB (by decide) (by decide))).trans p3
  have z1:=size_sIR I (lnPre ℓ B colB str) s
  simp only [s',laneB2_eq,semXIR_seq]
  generalize semXIR I (sIR (lnPre ℓ B colB str)) s=s1 at a1 a2 a3 r1 y1 y2 y3 z1
  have hcR : ∀ i < d + 1,regs≤colB + str * q + 1 * i ∧
      (colB + str * q + 1 * i < rwA B ℓ∨rwA B ℓ + (d + 1)≤colB + str * q + 1 * i):=fun i hi ↦ by
    obtain ⟨h1,h2⟩:=hC i hi
    simp only [regs] at h1 ⊢
    omega
  obtain ⟨b1,b2,b3⟩:=mcpLoop_sem I s1 a3 (n:=d + 1) (src:=colB + str * q) (str:=1) (dst:=rwA B ℓ)
    (by omega) (by omega) (by simp only [regs]; omega) (by omega) (by omega) (fun i hi ↦ (hcR i hi).2)
    (fun i hi ↦ (hcR i hi).1) y1 y3 y2
  have z2:=size_sem I (mcpLoop (d + 1)) s1
  generalize semXIR I (mcpLoop (d + 1)) s1=s2 at b1 b2 b3 z2
  obtain ⟨c1,c2,c3⟩:=zeroIR_sem I s2 b3 (n:=2 ^ ℓ - (d + 1)) (dst:=rwA B ℓ + (d + 1)) (by omega)
    (by simp only [regs]; omega) (by omega) (by omega)
  have k3 : ∀ x,187≤x→x < 256→ rd (semXIR I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2).M x =
      rd s2.M x:=fun x h1 h2 ↦
    keepHi I (wf_zeroIR ..) (allBelow_mono (by decide) (allBelow_zeroIR ..)) s2 b3 h1 h2
  have z3:=size_sem I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2
  generalize semXIR I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2=s3 at c1 c2 c3 k3 z3
  obtain ⟨d1,d2,d3,-⟩:=sOp_sem I s3 c3 (.cst rA0 (toWord (rwA B ℓ))) (by simp +decide [SOp.Ok,rA0,regs])
    (rd s3.M) (rd s3.M) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) trivial
  have z4:=size_sem I (SOp.cst rA0 (toWord (rwA B ℓ))).ir s3
  generalize semXIR I (SOp.cst rA0 (toWord (rwA B ℓ))).ir s3=s4 at d1 d2 d3 z4
  have k4 : ∀ x,190≤x→x < 256→ rd s4.M x=rd s3.M x:=fun x h1 h2 ↦ by
    rw [d1 x (trkB (by omega) h2)]
    simp only [SOp.step]
    rw [Function.update_apply,if_neg (by simp only [rA0]; omega)]
  have hA0:rd s4.M rA0=toWord (rwA B ℓ):=by
    rw [d1 _ (trkB (by decide) (by decide))]
    simp only [SOp.step,Function.update_self]
  have h4 : ∀ x,regs≤x→(x < rwA B ℓ∨rwA B ℓ + 2 ^ ℓ≤x)→ rd s4.M x=rd s.M x:=fun x hx hx' ↦ by
    simp only [regs] at hx
    rw [d2 x (by simp only [regs]; omega),c2 x (by simp only [regs]; omega) (by omega),
      b2 x (keepC_of (by omega)) (by omega),a2 x (by simp only [regs]; omega)]
  have hY : ∀ i < 2 ^ ℓ,rdK s4.M (rwA B ℓ + i) =
      (fun x ↦ if x < d + 1 then rdK M₀ (colB + str * q + x) else 0) i:=fun i hi ↦ by
    dsimp only
    by_cases hid:i < d + 1
    · rw [if_pos hid]
      obtain ⟨o1,o2⟩:=hC i hid
      simp only [rdK]
      rw [d2 _ (by simp only [regs]; omega),c2 _ (by simp only [regs]; omega) (by omega),b1 i hid,
        a2 _ (by simp only [regs] at o1 ⊢; omega),one_mul,hS _ o1 o2]
    · rw [if_neg hid]
      have e:rwA B ℓ + i=rwA B ℓ + (d + 1) + (i - (d + 1)):=by omega
      simp only [rdK]
      rw [d2 _ (by simp only [regs]; omega),e,c1 _ (by omega)]
      rfl
  have hTab4 : ∀ v < N,∀ i < N,rdK s4.M (tbA' B ℓ + N * v + i)=(wRow Lvm6.Subfield32.point N v).getD i 0:=fun v hv i hi ↦ by
    have:=hT v hv i hi
    simp only [rdK] at this ⊢
    rw [h4 _ (by simp only [regs]; omega) (by omega),this]
  obtain ⟨f1,f2,f3⟩:=Lvm6.Subfield32.NTT.fwd2NIR_sem I s4 d3 hN (A:=rwA B ℓ) (tb:=tbA' B ℓ)
    (Y:=fun x ↦ if x < d + 1 then rdK M₀ (colB + str * q + x) else 0) hℓN (by simp only [regs]; omega)
    (by omega) (by omega) (by simp only [regs]; omega) (by have:=Nat.mul_le_mul hN hN; omega) (Or.inr (by omega))
    hA0 hTab4 hY
  have k5 : ∀ x,187≤x→x < 256→ rd (semXIR I (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) s4).M x=rd s4.M x:=fun x h1 h2 ↦
    keepHi I (Lvm6.Subfield32.NTT.wf_fwd2NIR ..) (Lvm6.Subfield32.Frame.allBelow_fwd2NIR ..) s4 d3 h1 h2
  have z5:=size_sem I (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) s4
  generalize semXIR I (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) s4=s5 at f1 f2 f3 k5 z5
  have g5 : ∀ x,190≤x→x < 256→x≠bU→x≠Lvm6.X.bT→ rd s5.M x=rd s.M x:=fun x h1 h2 h3 h4' ↦ by
    rw [k5 x (by omega) h2,k4 x h1 h2,k3 x (by omega) h2,b2 x (keepC_of (by omega)) (Or.inl (by omega)),
      r1 x h1 h2 h3 h4']
  have q5:rd s5.M bQ=toWord q:=(g5 _ (by decide) (by decide) (by decide) (by decide)).trans hQ
  have ba5:rd s5.M bBase=toWord (tbBase M₀ tS r) :=
    (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hBa
  have oc5:rd s5.M bOcc=toWord (tbOcc M₀ tS r) :=
    (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hO
  obtain ⟨e0,e1,e2,e3,e4⟩:=cmpPre_run (ℓ:=ℓ) (B:=B) (rd s5.M) (rd s5.M) q5 ba5
  obtain ⟨m1,m2,m3,-⟩:=sIR_sem I (rd s5.M) (cmpPre ℓ B) s5 (rd s5.M) f3 (ok_cmpPre ℓ B) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) e0
  have z6:=size_sIR I (cmpPre ℓ B) s5
  have r6 : ∀ x,x=bQ∨x=bBase∨x=bOcc→ rd (semXIR I (sIR (cmpPre ℓ B)) s5).M x=rd s5.M x :=
    fun x hx ↦ by
      rw [m1 x (by rcases hx with rfl | rfl | rfl <;> exact trkB (by decide) (by decide)),sRun_frame _ _ _ _ (by
        rcases hx with rfl | rfl | rfl <;> simp +decide [cmpPre,SOp.dst,bP,bF,bR,Lvm6.X.bN2,bQ,bBase,bOcc])]
  have hP6:=(m1 _ (trkB (by decide) (by decide))).trans e1
  have hF6:=(m1 _ (trkB (by decide) (by decide))).trans e2
  have hR6:=(m1 _ (trkB (by decide) (by decide))).trans e3
  have hN6:=(m1 _ (trkB (by decide) (by decide))).trans e4
  generalize semXIR I (sIR (cmpPre ℓ B)) s5=s6 at m1 m2 m3 z6 r6 hP6 hF6 hR6 hN6
  obtain ⟨g1,-,g3,g4,g5',g6,g7⟩:=cmpLoop_sem I s6 m3 (ℓ:=ℓ) (B:=B) (P0:=tbBase M₀ tS r + q)
    (occ:=tbOcc M₀ tS r) (by simp only [regs]; omega) hE (by omega) hP6 ((r6 _ (by simp)).trans oc5) hR6 hF6
    hN6 (fun j hj ↦ by
      obtain ⟨⟨o1,o2⟩,o3⟩:=hW j hj
      simp only [regs] at o1 ⊢
      exact ⟨o1,o3,by omega⟩)
  generalize semXIR I (.loopK Lvm6.X.bC2 Lvm6.X.bN2 (toWord (2 ^ ℓ)) cmpBody) s6=s7 at g1 g3 g4 g5' g6 g7
  have hQ7:rd s7.M bQ=toWord q:=by rw [g5',r6 _ (by simp),q5]
  obtain ⟨n1,n2,n3,-⟩:=sIR_sem I (rd s7.M) [.op .add bQ bQ cOne] s7 (rd s7.M) g1 ok_incQ (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (by simp [sLd,SOp.LdOk])
  have h6 : ∀ x,regs≤x→(x < rwA B ℓ∨rwA B ℓ + 2 ^ ℓ≤x)→ rd s6.M x=rd s.M x:=fun x hx hx' ↦ by
    rw [m2 x hx,f2 x hx (by omega),h4 x hx (by omega)]
  have h7 : ∀ x,regs≤x→(x < flA B ℓ∨rwA B ℓ + 2 ^ ℓ≤x) →
      rd (semXIR I (sIR [.op .add bQ bQ cOne]) s7).M x=rd s.M x:=fun x hx hx' ↦ by
    rw [n2 x hx,g4 x hx (by omega),h6 x hx (by omega)]
  refine ⟨n3,?_,?_,?_,fun x hx hx' ↦ ?_,fun v hv i hi ↦ ?_,fun j hj ↦ ?_⟩
  · rw [n1 _ (trkB (by decide) (by decide))]
    simp only [↓reduceIte,Nat.reduceEqDiff,sRun,SOp.step,Function.update_apply,bQ,cOne]
    rw [show (194:ℕ)=bQ from rfl,hQ7,show rd s7.M 0=1 from g1.2 0 (by decide)]
    exact add_one_toWord q
  · rw [n1 _ (trkB (by decide) (by decide)),sRun_frame _ _ _ _ (by simp +decide [SOp.dst,bQ,bBase]),
      g6,r6 _ (by simp),g5 _ (by decide) (by decide) (by decide) (by decide)]
  · rw [n1 _ (trkB (by decide) (by decide)),sRun_frame _ _ _ _ (by simp +decide [SOp.dst,bQ,bOcc]),
      g7,r6 _ (by simp),g5 _ (by decide) (by decide) (by decide) (by decide)]
  · rw [h7 x hx (by omega),hS x hx hx']
  · have:=hT v hv i hi
    simp only [rdK] at this ⊢
    rw [h7 _ (by simp only [regs]; omega) (by have:=Nat.mul_le_mul hN hN; omega),this]
  · obtain ⟨⟨o1,o2⟩,o3⟩:=hW j hj
    have e7:rd (semXIR I (sIR [.op .add bQ bQ cOne]) s7).M (flA B ℓ + j)=rd s7.M (flA B ℓ + j) :=
      n2 _ (by simp only [regs]; omega)
    rw [e7,g3 j hj,h6 _ (by simp only [regs]; omega) (by omega),h6 _ o1 (by omega),m2 _ (by
      simp only [regs]; omega)]
    refine (flag_step (hF j hj) (f1 j hj) ?_).trans forall_lt_succ'
    simp only [rdK]
    rw [hS _ o1 o2]
end Lvm6.Subfield32.X
end

-- Subfield32GlueXDescSb.lean
section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false
namespace Lvm6.Subfield32.X
open Lvm6.X
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
attribute [local irreducible] entryK storeM
theorem TabOk.of_heap {N B ℓ:ℕ} {M M':Mem} (h:Lvm6.Subfield32.X.TabOk N B ℓ M) (hB:regs≤B)
    (hh : ∀ x,regs≤x→ rd M' x=rd M x):Lvm6.Subfield32.X.TabOk N B ℓ M':=fun v hv i hi ↦ by
  have:=h v hv i hi
  simp only [rdK] at this ⊢
  rw [hh _ (le_trans hB (by simp only [tbA',yA]; omega)),this]
theorem FlagInv.of_heap {M₀ M M':Mem} {N ℓ B colB str d tS r q:ℕ} (h:Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r q M)
    (hB:regs≤B) (hh : ∀ x,regs≤x→ rd M' x=rd M x):Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r q M' :=
  fun j hj ↦ by rw [hh _ (le_trans hB (by simp only [flA,yA]; omega))]; exact h j hj
open Classical in
theorem sbSpec_eq (M₀:Mem) (N ℓ colB str d tS r:ℕ) :
    Lvm6.Subfield32.X.sbSpec M₀ N ℓ colB str d tS r =
      ((List.range (2 ^ ℓ)).filter fun j ↦ decide (Lvm6.Subfield32.X.GoodB M₀ N ℓ colB str d tS r j)).take (d + 3):=by
  unfold Lvm6.Subfield32.X.sbSpec
  exact congrArg (List.take (d + 3)) (List.filter_congr fun j _ ↦ decide_eq_decide.2 Iff.rfl)
end Lvm6.Subfield32.X
end

-- Subfield32GlueXDescSbW.lean
section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false
namespace Lvm6.Subfield32.X
open Lvm6.X
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
attribute [local irreducible] entryK storeM
def sbHead (N ℓ B tS:ℕ):XIR := .seq (sIR (sbPro tS)) (.seq (Lvm6.Subfield32.NTT.wtabNIR N (tbA' B ℓ)) (zeroIR (2 ^ ℓ) (flA B ℓ)))
theorem semXIR_sbIR (I:Array Word) (N ℓ B colB str d tS K:ℕ) (s:St) :
    semXIR I (Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K) s=semXIR I (scanIR ℓ B d)
      (semXIR I (.loopK Lvm6.X.bC1 bOcc (toWord K) (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d)) (semXIR I (Lvm6.Subfield32.X.sbHead N ℓ B tS) s)):=by
  simp only [Lvm6.Subfield32.Desc.sbIR,Lvm6.Subfield32.X.sbHead,semXIR_seq]
theorem hasOut_sbIR (N ℓ B colB str d tS K:ℕ):hasOut (Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K)=false:=by
  simp [Lvm6.Subfield32.Desc.sbIR,Lvm6.Subfield32.Desc.laneB2,scanIR,scanBody,cmpBody,sbPro,hasOut,hasOut_sIR,mcpLoop,mcpBody,zeroIR,zeroBody,
    Lvm6.Subfield32.Frame.hasOut_wtabNIR',Lvm6.Subfield32.Frame.hasOut_fwd2NIR']
theorem sbHead_sem (I:Array Word) (s:St) (hM:Inv s.M) {N ℓ B tS r:ℕ} (M₀:Mem) (hN:N≤64)
    (hN1:1≤N) (hB:regs≤B) (hE:fdEnd B ℓ < 2 ^ 64) (hsz:fdEnd B ℓ≤s.M.size)
    (hNN:N * N≤8 * 2 ^ ℓ) (hR:rd s.M xR=toWord r) (hS:SrcEq M₀ B ℓ s.M)
    (hT1:OutB B ℓ (tS + 2 * r)) (hT2:OutB B ℓ (tS + 2 * r + 1)) (hT3:tS + 2 * r + 1 < 2 ^ 64) :
    let t:=semXIR I (Lvm6.Subfield32.X.sbHead N ℓ B tS) s
    Inv t.M∧t.M.size=s.M.size∧rd t.M bQ=toWord 0∧rd t.M bBase=toWord (tbBase M₀ tS r) ∧
      rd t.M bOcc=toWord (tbOcc M₀ tS r)∧SrcEq M₀ B ℓ t.M∧Lvm6.Subfield32.X.TabOk N B ℓ t.M ∧
      ∀ j < 2 ^ ℓ,rd t.M (flA B ℓ + j)=0:=by
  intro t
  have hs:=hM.1
  have eS:sA B=B + 4096:=rfl
  have eF:flA B ℓ=B + 4096 + 2 ^ ℓ:=rfl
  have eT:tbA' B ℓ=B + 4096 + 2 ^ ℓ + 2 * 2 ^ ℓ:=rfl
  have eE:fdEnd B ℓ=B + 4096 + 11 * 2 ^ ℓ:=rfl
  have hL:2 ^ ℓ < 2 ^ 64:=by omega
  simp only [regs] at hB hs
  have hT1':=hT1
  simp only [OutB,regs] at hT1'
  obtain ⟨p0,p1,p2,p3⟩:=sbPro_run (tS:=tS) (rd s.M) (rd s.M) hR (hM.2 0 (by decide)) (by omega)
    (by simp only [regs]; omega)
  obtain ⟨a1,a2,a3,-⟩:=sIR_sem I (rd s.M) (sbPro tS) s (rd s.M) hM (ok_sbPro tS) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) p0
  have eB:rd s.M (r + r + tS)=toWord (tbBase M₀ tS r):=by
    rw [show r + r + tS=tS + 2 * r by ring,hS _ hT1.1 hT1.2,tbBase,Lvm6.X.toWord_toNat]
  have eO:rd s.M (r + r + tS + 1)=toWord (tbOcc M₀ tS r):=by
    rw [show r + r + tS + 1=tS + 2 * r + 1 by ring,hS _ hT2.1 hT2.2,tbOcc,Lvm6.X.toWord_toNat]
  have hBa1:=(a1 bBase (trkB (by decide) (by decide))).trans (p1.trans eB)
  have hO1:=(a1 bOcc (trkB (by decide) (by decide))).trans (p2.trans eO)
  have hQ1:=(a1 bQ (trkB (by decide) (by decide))).trans p3
  have z1:=size_sIR I (sbPro tS) s
  simp only [t,Lvm6.Subfield32.X.sbHead,semXIR_seq]
  generalize semXIR I (sIR (sbPro tS)) s=s1 at a1 a2 a3 hBa1 hO1 hQ1 z1
  obtain ⟨w1,w2,w3,w4⟩:=Lvm6.Subfield32.NTT.wtabNIR_sem I s1 a3 hN hN1 (tb:=tbA' B ℓ) (by simp only [regs]; omega)
    (by omega) (by omega)
  have k2 : ∀ x,187≤x→x < 256→ rd (semXIR I (Lvm6.Subfield32.NTT.wtabNIR N (tbA' B ℓ)) s1).M x=rd s1.M x:=fun x h1 h2 ↦
    keepHi I (Lvm6.Subfield32.Frame.wf_wtabNIR ..) (Lvm6.Subfield32.Frame.allBelow_wtabNIR ..) s1 a3 h1 h2
  generalize semXIR I (Lvm6.Subfield32.NTT.wtabNIR N (tbA' B ℓ)) s1=s2 at w1 w2 w3 w4 k2
  obtain ⟨c1,c2,c3⟩:=zeroIR_sem I s2 w3 (n:=2 ^ ℓ) (dst:=flA B ℓ) hL (by simp only [regs]; omega)
    (by omega) (by omega)
  have k3 : ∀ x,187≤x→x < 256→ rd (semXIR I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2).M x=rd s2.M x :=
    fun x h1 h2 ↦ keepHi I (wf_zeroIR ..) (allBelow_mono (by decide) (allBelow_zeroIR ..)) s2 w3 h1 h2
  have z3:=size_sem I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2
  generalize semXIR I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2=s3 at c1 c2 c3 k3 z3
  have g3 : ∀ x,190≤x→x < 256→ rd s3.M x=rd s1.M x:=fun x h1 h2 ↦ by
    rw [k3 x (by omega) h2,k2 x (by omega) h2]
  refine ⟨c3,by rw [z3,w4,z1],?_,?_,?_,fun x hx hx' ↦ ?_,fun v hv i hi ↦ ?_,fun j hj ↦ c1 j hj⟩
  · rw [g3 _ (by decide) (by decide),hQ1]
  · rw [g3 _ (by decide) (by decide),hBa1]
  · rw [g3 _ (by decide) (by decide),hO1]
  · simp only [regs] at hx
    rw [c2 x (by simp only [regs]; omega) (by omega),w2 x (by simp only [regs]; omega) (by omega),
      a2 x (by simp only [regs]; omega),hS x (by simp only [regs]; omega) hx']
  · have:=w1 v hv i hi
    simp only [rdK] at this ⊢
    rw [c2 _ (by simp only [regs]; omega) (by omega),this]
theorem sbLanes_sem (I:Array Word) (t:St) (hM:Inv t.M) {N ℓ B colB str d tS r K:ℕ} (M₀:Mem)
    (hN:N≤64) (hℓN:ℓ≤N) (hB:regs≤B) (hE:fdEnd B ℓ < 2 ^ 64) (hsz:fdEnd B ℓ≤t.M.size)
    (hNN:N * N≤8 * 2 ^ ℓ) (hd:d + 1≤2 ^ ℓ) (hK:K < 2 ^ 64) (hoK:tbOcc M₀ tS r≤K)
    (hW : ∀ q < tbOcc M₀ tS r,∀ j < 2 ^ ℓ,OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ q < tbOcc M₀ tS r,(∀ x < d + 1,OutB B ℓ (colB + str * q + x))∧colB + str * q + (d + 1) < 2 ^ 64)
    (hQ:rd t.M bQ=toWord 0) (hBa:rd t.M bBase=toWord (tbBase M₀ tS r))
    (hO:rd t.M bOcc=toWord (tbOcc M₀ tS r)) (hS:SrcEq M₀ B ℓ t.M) (hT:Lvm6.Subfield32.X.TabOk N B ℓ t.M)
    (hF : ∀ j < 2 ^ ℓ,rd t.M (flA B ℓ + j)=0) :
    let t':=semXIR I (.loopK Lvm6.X.bC1 bOcc (toWord K) (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d)) t
    Inv t'.M∧t'.M.size=t.M.size∧SrcEq M₀ B ℓ t'.M ∧
      Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r (tbOcc M₀ tS r) t'.M:=by
  intro t'
  have hs:=hM.1
  simp only [regs] at hB hs
  let Q:ℕ→St→Prop:=fun q u ↦ Inv u.M∧u.M.size=t.M.size∧rd u.M bQ=toWord q ∧
    rd u.M bBase=toWord (tbBase M₀ tS r)∧rd u.M bOcc=toWord (tbOcc M₀ tS r)∧SrcEq M₀ B ℓ u.M ∧
    Lvm6.Subfield32.X.TabOk N B ℓ u.M∧Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r q u.M
  have hE0 : ∀ i,i≠Lvm6.X.bC1→i≠cTmp→ rd (entryK Lvm6.X.bC1 bOcc (toWord K) t.M) i=rd t.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hH0 : ∀ x,regs≤x→ rd (entryK Lvm6.X.bC1 bOcc (toWord K) t.M) x=rd t.M x:=fun x hx ↦
    hE0 x (by simp only [regs,Lvm6.X.bC1] at hx ⊢; omega) (by simp only [regs,cTmp] at hx ⊢; omega)
  have h0:Q 0 ⟨entryK Lvm6.X.bC1 bOcc (toWord K) t.M,t.o⟩:=by
    refine ⟨inv_entryK hM (by decide),by simp only [size_entryK],?_,?_,?_,hS.of_heap hH0,
      hT.of_heap (by simp only [regs]; omega) hH0,fun j hj ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide),hQ]
    · rw [hE0 _ (by decide) (by decide),hBa]
    · rw [hE0 _ (by decide) (by decide),hO]
    · refine ⟨fun _ q' hq' ↦ absurd hq' (Nat.not_lt_zero _),fun _ ↦ ?_⟩
      rw [hH0 _ (by simp only [regs,flA,yA]; omega),hF j hj]
  have hstep : ∀ q u,q < tbOcc M₀ tS r→Q q u →
      Q (q + 1) (decS Lvm6.X.bC1 (semXIR I (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d) u)):=by
    rintro q u hq ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    obtain ⟨l1,l2,l3,l4,l5,l6,l7⟩:=Lvm6.Subfield32.X.laneB_sem I u i1 M₀ hN hℓN (by simp only [regs]; omega) hE
      (by omega) hNN hd (hW q hq) (hC q hq).1 (hC q hq).2 i3 i4 i5 i6 i7 i8
    have hh : ∀ x,regs≤x→ rd (decS Lvm6.X.bC1 (semXIR I (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d) u)).M x =
        rd (semXIR I (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d) u).M x:=fun x hx ↦
      rd_decS (by simp only [regs,Lvm6.X.bC1] at hx ⊢; omega) _
    refine ⟨inv_decS l1 (by decide),by rw [size_decS,size_sem,i2],?_,?_,?_,l5.of_heap hh,
      l6.of_heap (by simp only [regs]; omega) hh,l7.of_heap (by simp only [regs]; omega) hh⟩
    · rw [rd_decS (by decide),l2]
    · rw [rd_decS (by decide),l3,i4]
    · rw [rd_decS (by decide),l4,i5]
  obtain ⟨g1,g2,-,-,-,g6,-,g8⟩:=loopK_runLe I (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d) Q t hM (c:=Lvm6.X.bC1) (n:=bOcc)
    (m:=tbOcc M₀ tS r) (K:=K) (by decide) (by decide) (by decide) (by decide) hO hoK hK h0 hstep
  exact ⟨g1,g2,g6,g8⟩
open Classical in
theorem sbIR_okW (I:Array Word) {N ℓ B colB str d tS K r:ℕ} (M₀:Mem) (hN:N≤64) (hN1:1≤N)
    (hℓN:ℓ≤N) (hB:regs≤B) (hE:fdEnd B ℓ < 2 ^ 64) (hNN:N * N≤8 * 2 ^ ℓ) (hd:d + 3≤2 ^ ℓ)
    (hK:K < 2 ^ 64) (hoK:tbOcc M₀ tS r≤K)
    (hT1:OutB B ℓ (tS + 2 * r)) (hT2:OutB B ℓ (tS + 2 * r + 1)) (hT3:tS + 2 * r + 1 < 2 ^ 64)
    (hW : ∀ q < tbOcc M₀ tS r,∀ j < 2 ^ ℓ,OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ q < tbOcc M₀ tS r,(∀ x < d + 1,OutB B ℓ (colB + str * q + x))∧colB + str * q + (d + 1) < 2 ^ 64) :
    SbOkW I (Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K) B ℓ (Lvm6.Subfield32.X.sbSpec M₀ N ℓ colB str d tS r) (PreB M₀ B ℓ r):=by
  rintro s ⟨hR,hS⟩ hM hsz
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩:=Lvm6.Subfield32.X.sbHead_sem I s hM M₀ hN hN1 hB hE hsz hNN hR hS hT1 hT2 hT3
    (N:=N) (ℓ:=ℓ) (tS:=tS)
  have hsz1:fdEnd B ℓ≤(semXIR I (Lvm6.Subfield32.X.sbHead N ℓ B tS) s).M.size:=by rw [a2]; exact hsz
  obtain ⟨g1,g2,g6,g8⟩:=Lvm6.Subfield32.X.sbLanes_sem I _ a1 M₀ hN hℓN hB hE hsz1 hNN (by omega) hK hoK hW hC a3 a4 a5 a6 a7
    a8 (colB:=colB) (str:=str) (d:=d)
  have hsz2:fdEnd B ℓ≤(semXIR I (.loopK Lvm6.X.bC1 bOcc (toWord K) (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d))
      (semXIR I (Lvm6.Subfield32.X.sbHead N ℓ B tS) s)).M.size:=by rw [g2]; exact hsz1
  have hG : ∀ j < 2 ^ ℓ,rd (semXIR I (.loopK Lvm6.X.bC1 bOcc (toWord K) (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d))
      (semXIR I (Lvm6.Subfield32.X.sbHead N ℓ B tS) s)).M (flA B ℓ + j)=0 ↔
      (fun j ↦ @decide (Lvm6.Subfield32.X.GoodB M₀ N ℓ colB str d tS r j) (Classical.propDecidable _)) j=true:=fun j hj ↦
    (g8 j hj).trans (@decide_eq_true_iff (Lvm6.Subfield32.X.GoodB M₀ N ℓ colB str d tS r j) (Classical.propDecidable _)).symm
  obtain ⟨d1,d2,d3⟩:=scanIR_sem I _ g1 _ hB hE hsz2 hd hG
  rw [Lvm6.Subfield32.X.sbSpec_eq,Lvm6.Subfield32.X.semXIR_sbIR]
  refine ⟨d2,d1,?_,fun x hx hx' ↦ ?_⟩
  · rw [← Lvm6.Subfield32.X.semXIR_sbIR]; exact sem_o I _ s (Lvm6.Subfield32.X.hasOut_sbIR ..)
  · have hdE:sA B + (d + 3)≤fdEnd B ℓ:=by simp only [sA,fdEnd]; omega
    rw [d3 x hx (by omega),g6 x hx hx',hS x hx hx']
end Lvm6.Subfield32.X
end

-- Subfield32GlueXDescLv.lean
section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false
namespace Lvm6.Subfield32.X
open Lvm6.X
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Classical in
noncomputable def sbList (M₀:Mem) (N ℓ d tS r:ℕ) (C:ℕ→ℕ→BF64):List ℕ :=
  ((List.range (2 ^ ℓ)).filter fun j ↦ decide (∀ q < tbOcc M₀ tS r,
    fwdRun Lvm6.Subfield32.point N ℓ (fun x ↦ if x < d + 1 then C q x else 0) j =
      rdK M₀ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j))).take (d + 3)
noncomputable def colsL (M₀:Mem) (N ℓ d tb tS:ℕ) (C₀:ℕ→ℕ→BF64):ℕ→ℕ→ℕ→BF64
  | 0 => C₀
  | r + 1 => fun q x ↦ Lvm6.Subfield32.FD.fd1 N ℓ (Lvm6.Subfield32.X.sbList M₀ N ℓ d tS r (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ r)) (ysF M₀ tb r q) x
def QL (M₀:Mem) (N ℓ B colB str d tb tS:ℕ) (C₀:ℕ→ℕ→BF64) (nc:ℕ→ℕ) (r:ℕ) (s:St):Prop :=
  ColsAt s.M colB str d (nc r) (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ r) ∧ ∀ x,regs≤x→x < B→ rd s.M x=rd M₀ x
theorem heapPred_QL (M₀:Mem) {N ℓ B colB str d tb tS:ℕ} (C₀:ℕ→ℕ→BF64) (nc:ℕ→ℕ)
    (hc:regs≤colB) (r:ℕ):HeapPred (Lvm6.Subfield32.X.QL M₀ N ℓ B colB str d tb tS C₀ nc r):=by
  intro s s' _ _ he ⟨h1,h2⟩
  refine ⟨fun q hq x hx ↦ ?_,fun x hx hxB ↦ (he x hx).trans (h2 x hx hxB)⟩
  rw [← h1 q hq x hx]
  simp only [rdK]
  rw [he _ (le_trans hc (by omega))]
theorem sbSpec_eq_sbList {M M₀:Mem} {N ℓ colB str d tS r:ℕ} {C:ℕ→ℕ→BF64}
    (hb:tbBase M tS r=tbBase M₀ tS r) (ho:tbOcc M tS r=tbOcc M₀ tS r)
    (hw : ∀ q < tbOcc M₀ tS r,∀ j < 2 ^ ℓ,rdK M (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) =
      rdK M₀ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j))
    (hc:ColsAt M colB str d (tbOcc M₀ tS r) C) :
    Lvm6.Subfield32.X.sbSpec M N ℓ colB str d tS r=Lvm6.Subfield32.X.sbList M₀ N ℓ d tS r C:=by
  rw [Lvm6.Subfield32.X.sbSpec_eq,Lvm6.Subfield32.X.sbList]
  refine congrArg (List.take (d + 3)) (List.filter_congr fun j hj ↦ decide_eq_decide.2 ?_)
  have hj':j < 2 ^ ℓ:=List.mem_range.1 hj
  simp only [Lvm6.Subfield32.X.GoodB,Lvm6.Subfield32.X.encRow,hb,ho]
  refine forall₂_congr fun q hq ↦ ?_
  rw [hw q hq j hj']
  have e:(fun x ↦ if x < d + 1 then rdK M (colB + str * q + x) else 0) =
      (fun x ↦ if x < d + 1 then C q x else 0):=by
    funext x
    split_ifs with h
    · exact hc q hq x h
    · rfl
  rw [e]
def GrpOK (M₀:Mem) (N ℓ B colB str d tb tS:ℕ) (C₀:ℕ→ℕ→BF64) (nc:ℕ→ℕ) (sz:ℕ) (g:GroupX)
    (r:ℕ):Prop :=
  ∃ K,g.sb=Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K∧g.ld=ldF tb B ℓ∧g.m=d + 3∧K < 2 ^ 64 ∧
    colB + str * g.n < 2 ^ 64∧colB + str * g.n≤sz∧r + g.nr < 2 ^ 64 ∧
    ∀ j < g.nr,tS + 2 * (r + j) + 1 < B∧tb + 2 * (r + j) + 2≤B∧tbOcc M₀ tS (r + j)≤K ∧
      tbOcc M₀ tS (r + j)≤nc (r + j)∧nc (r + j)≤g.n∧nc (r + (j + 1))≤g.n ∧
      tbOcc M₀ tb (r + j)≤4096 ∧
      (∀ q < tbOcc M₀ tS (r + j),∀ p < 2 ^ ℓ,regs≤tbBase M₀ tS (r + j) + q + tbOcc M₀ tS (r + j) * p ∧
        tbBase M₀ tS (r + j) + q + tbOcc M₀ tS (r + j) * p < B) ∧
      (∀ q < g.n,regs≤tbBase M₀ tb (r + j) + q ∧
        ∀ p < 2 ^ ℓ,tbBase M₀ tb (r + j) + q + tbOcc M₀ tb (r + j) * p < B) ∧
      (Lvm6.Subfield32.X.sbList M₀ N ℓ d tS (r + j) (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ (r + j))).length=d + 3
theorem groupSem_L (I:Array Word) {N ℓ B colB str d tb tS:ℕ} (M₀:Mem) (C₀:ℕ→ℕ→BF64) (nc:ℕ→ℕ)
    {sz:ℕ} (g:GroupX) (r:ℕ) (hN:N≤64) (hN1:1≤N) (hℓN:ℓ≤N) (hB:regs≤B)
    (hE:fdEnd B ℓ < 2 ^ 64) (hNN:N * N≤8 * 2 ^ ℓ) (hd:d + 3≤2 ^ ℓ) (hcol:fdEnd B ℓ≤colB)
    (hstr:2 ^ ℓ≤str) (htb:regs≤tb) (htS:regs≤tS)
    (hg:Lvm6.Subfield32.X.GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r) :
    Lvm6.Subfield32.X.GroupSem I N ℓ B colB str M₀ (fun r ↦ Lvm6.Subfield32.X.sbList M₀ N ℓ d tS r (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ r))
      (fun r ↦ ysF M₀ tb r) (Lvm6.Subfield32.X.QL M₀ N ℓ B colB str d tb tS C₀ nc) sz g r:=by
  obtain ⟨K,hsb,hld,hgm,hK,h64,hsz,hr64,hR⟩:=hg
  have eE:fdEnd B ℓ=B + 4096 + 11 * 2 ^ ℓ:=rfl
  have eS:sA B=B + 4096:=rfl
  refine ⟨h64,hsz,hr64,fun j hj ↦ by rw [hgm]; exact (hR j hj).2.2.2.2.2.2.2.2.2,by omega,
    fun j _ x hx ↦ List.mem_range.1 (List.mem_filter.1 (List.mem_of_mem_take hx)).1,
    by rw [hsb]; exact Lvm6.Subfield32.X.wf_sbIR ..,by rw [hsb]; exact Lvm6.Subfield32.X.allBelow_sbIR ..,by rw [hld]; exact wf_ldF ..,
    by rw [hld]; exact allBelow_ldF ..,?_,?_,?_⟩
  ·
    rintro j hj s ⟨⟨hC,h0⟩,hRd⟩ hM hsz'
    obtain ⟨t1,-,hK',hnc,hncn,-,-,hWd,-,-⟩:=hR j hj
    rw [hsb]
    have hb:tbBase s.M tS (r + j)=tbBase M₀ tS (r + j):=by
      simp only [tbBase]; rw [h0 _ (le_trans htS (by omega)) (by omega)]
    have ho:tbOcc s.M tS (r + j)=tbOcc M₀ tS (r + j):=by
      simp only [tbOcc]; rw [h0 _ (le_trans htS (by omega)) (by omega)]
    have hok:=Lvm6.Subfield32.X.sbIR_okW I (N:=N) (ℓ:=ℓ) (B:=B) (colB:=colB) (str:=str) (d:=d) (tS:=tS) (K:=K)
      (r:=r + j) s.M hN hN1 hℓN hB hE hNN hd hK (by rw [ho]; exact hK')
      ⟨le_trans htS (by omega),Or.inl (by omega)⟩ ⟨le_trans htS (by omega),Or.inl (by omega)⟩ (by omega)
      (fun q hq p hp ↦ by
        rw [ho] at hq
        rw [hb,ho]
        obtain ⟨a1,a2⟩:=hWd q hq p hp
        exact ⟨⟨a1,Or.inl (by omega)⟩,by omega⟩)
      (fun q hq ↦ by
        rw [ho] at hq
        have hm:str * (q + 1)≤str * g.n:=Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at hm
        exact ⟨fun x hx ↦ ⟨le_trans hB (by omega),Or.inr (by omega)⟩,by omega⟩)
    have e:=Lvm6.Subfield32.X.sbSpec_eq_sbList (N:=N) (colB:=colB) (str:=str) (d:=d)
      (C:=Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ (r + j)) hb ho
      (fun q hq p hp ↦ by
        obtain ⟨a1,a2⟩:=hWd q hq p hp
        simp only [rdK]; rw [h0 _ a1 a2])
      (fun q hq x hx ↦ hC q (by omega) x hx)
    rw [e] at hok
    exact hok s ⟨hRd,fun _ _ _ ↦ rfl⟩ hM hsz'
  ·
    intro j hj q hq
    obtain ⟨-,t2,-,-,-,-,hocc,-,hL,-⟩:=hR j hj
    obtain ⟨a1,a2⟩:=hL q hq
    rw [hld]
    exact ldF_ok I M₀ htb t2 hocc a1 a2 hE
  ·
    rintro j hj s s' ⟨_,h0⟩ ⟨-,-,-,hcols,hfr⟩
    obtain ⟨-,-,-,-,-,hn1,-⟩:=hR j hj
    refine ⟨fun q hq x hx ↦ ?_,fun x hx hxB ↦ (hfr x hx (Or.inl hxB)).trans (h0 x hx hxB)⟩
    rw [hcols q (by omega) x (by omega)]
    rfl
def GrpsOK (M₀:Mem) (N ℓ B colB str d tb tS:ℕ) (C₀:ℕ→ℕ→BF64) (nc:ℕ→ℕ) (sz:ℕ) :
    List GroupX→ℕ→Prop
  | [],_ => True
  | g :: gs,r => Lvm6.Subfield32.X.GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r∧Lvm6.Subfield32.X.GrpsOK M₀ N ℓ B colB str d tb tS C₀ nc sz gs (r + g.nr)
theorem groupsSem_L (I:Array Word) {N ℓ B colB str d tb tS:ℕ} (M₀:Mem) (C₀:ℕ→ℕ→BF64) (nc:ℕ→ℕ)
    {sz:ℕ} (hN:N≤64) (hN1:1≤N) (hℓN:ℓ≤N) (hB:regs≤B)
    (hE:fdEnd B ℓ < 2 ^ 64) (hNN:N * N≤8 * 2 ^ ℓ) (hd:d + 3≤2 ^ ℓ) (hcol:fdEnd B ℓ≤colB)
    (hstr:2 ^ ℓ≤str) (htb:regs≤tb) (htS:regs≤tS) :
    ∀ (gs:List GroupX) (r:ℕ),Lvm6.Subfield32.X.GrpsOK M₀ N ℓ B colB str d tb tS C₀ nc sz gs r →
      Lvm6.Subfield32.X.GroupsSem I N ℓ B colB str M₀ (fun r ↦ Lvm6.Subfield32.X.sbList M₀ N ℓ d tS r (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ r))
        (fun r ↦ ysF M₀ tb r) (Lvm6.Subfield32.X.QL M₀ N ℓ B colB str d tb tS C₀ nc) sz gs r
  | [],_,_ => trivial
  | g :: gs,r,⟨h1,h2⟩ =>
    ⟨Lvm6.Subfield32.X.groupSem_L I M₀ C₀ nc g r hN hN1 hℓN hB hE hNN hd hcol hstr htb htS h1,
      Lvm6.Subfield32.X.groupsSem_L I M₀ C₀ nc hN hN1 hℓN hB hE hNN hd hcol hstr htb htS gs (r + g.nr) h2⟩
end Lvm6.Subfield32.X
end
