import Lvm6XBTr0
import Lvm6XNode
import Lvm6FXBInd
set_option autoImplicit false
namespace Lvm6.XB
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Lvm6.X
def rndB:ℕ→ℕ
  | 0 => 6
  | 1 => 4
  | _ => 4
def dB (i:ℕ):ℕ:=2 ^ XGB.kapD i - 1 + rndB i
theorem dB_eq (i:ℕ):dB i=XGB.dD i:=by
  unfold dB XGB.dD rndB XGB.rndD
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl
theorem dB_le:dB 0 + 3≤2 ^ XGB.ht6 0:=by decide +kernel
def grpB0 (nr n K:ℕ):GroupX :=
  ⟨sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K,
    ldF (XGB.tbD 0) (XGB.BD 0) (XGB.ht6 0),nr,n,dB 0 + 3⟩
def gsB0:List GroupX:=[grpB0 1 4 2,grpB0 1 8 4,grpB0 1 16 8,grpB0 1 32 16,grpB0 1 64 32,grpB0 1 86 64]
def LvB (F:FrontA):ℕ→LevelX
  | 0 => ⟨tr0MB (XGB.kapD 1) 4 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0) (XGB.ht6 0) (XGB.wB6 0)
      (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0),gsB0,XGB.BD 0,XGB.colBD 0,XGB.strD 0⟩
  | i + 1 => XGB.LvD F (i + 1)
def laneStrideB:ℕ:=65536
def finIRB (src:ℕ→ℕ):ℕ→XIR
  | 0 => .blk []
  | k + 1 => .seq (finIRB src k) (mcpIR laneStrideB (src k) 1 (colB6 + k * laneStrideB))
theorem finIRB_part (src:ℕ→ℕ) : ∀ k,k≤43→PartOk (finIRB src k) (k * (17 + 13 * laneStrideB) + 1)
  | 0,_ => ⟨by simp [finIRB,WF],by simp [finIRB,NoLoopT],fun _ ↦ by simp [finIRB,outs],
      fun _ ↦ by simp [finIRB,cost,blkSteps]⟩
  | k + 1,hk => by
    have ih:=finIRB_part src k (by omega)
    refine ⟨⟨ih.wf,wf_mcpIR ..⟩,⟨ih.noLoopT,noLoopT_mcpIR ..⟩,fun t ↦ ?_,fun t ↦ ?_⟩
    · simp only [finIRB,outs,ih.outs,outs_mcpIR,Nat.add_zero]
    · have h1:=ih.cost t
      simp only [finIRB,cost,cost_mcpIR _ _ _ _ t (show laneStrideB < 2 ^ 64 by simp only [laneStrideB]; norm_num)]
      nlinarith
theorem sizeIR_finIRB (src:ℕ→ℕ) : ∀ k,sizeIR (finIRB src k)=1 + 31 * k
  | 0 => rfl
  | k + 1 => by
    simp only [finIRB,sizeIR,sizeIR_finIRB src k]
    rw [show sizeIR (mcpIR laneStrideB (src k) 1 (colB6 + k * laneStrideB))=30 from rfl]
    ring
theorem finIRB_sem (I:Array Word) (src:ℕ→ℕ)
    (hsrc : ∀ m < 43,regs≤src m∧src m + laneStrideB < 2 ^ 64 ∧
      (src m + laneStrideB≤colB6∨colB6 + 43 * laneStrideB≤src m)) :
    ∀ k≤43,∀ s:St,Inv s.M→colB6 + 43 * laneStrideB≤s.M.size →
      (∀ m < k,∀ r < laneStrideB,rd (semXIR I (finIRB src k) s).M (colB6 + m * laneStrideB + r)=rd s.M (src m + r)) ∧
      (∀ x,regs≤x→(x < colB6∨colB6 + k * laneStrideB≤x)→ rd (semXIR I (finIRB src k) s).M x=rd s.M x) ∧
      Inv (semXIR I (finIRB src k) s).M∧(semXIR I (finIRB src k) s).o=s.o
  | 0,_,s,hM,_ => by
    have e:semXIR I (finIRB src 0) s=s:=by simp [finIRB,semXIR,runPrims]
    rw [e]
    exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),fun _ _ _ ↦ rfl,hM,rfl⟩
  | k + 1,hk,s,hM,hsz => by
    obtain ⟨a1,a2,a3,a4⟩:=finIRB_sem I src hsrc k (by omega) s hM hsz
    obtain ⟨r1,r2,r3⟩:=hsrc k (by omega)
    have z1:=size_sem I (finIRB src k) s
    have eS:laneStrideB=65536:=rfl
    have eC:colB6=67108864:=rfl
    have hreg:regs=256:=rfl
    have hk1:k * laneStrideB + laneStrideB≤43 * laneStrideB:=by
      have:=Nat.mul_le_mul_right laneStrideB hk; rwa [Nat.add_mul,Nat.one_mul] at this
    simp only [finIRB,semXIR_seq]
    generalize semXIR I (finIRB src k) s=s1 at a1 a2 a3 a4 z1
    obtain ⟨c1,c2,c3⟩:=mcpIR_sem I s1 a3 (n:=laneStrideB) (src:=src k) (str:=1)
      (dst:=colB6 + k * laneStrideB) (by rw [eS]; norm_num) (by omega) (by norm_num) (by omega)
      (by omega) (by omega) (fun i hi ↦ by omega) (fun i _ ↦ by omega)
    have c4:=sem_o I (mcpIR laneStrideB (src k) 1 (colB6 + k * laneStrideB)) s1 (hasOut_mcpIR _ _ _ _)
    refine ⟨fun m hm r hr ↦ ?_,fun x hx hxo ↦ ?_,c3,c4.trans a4⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · have hmk:(m + 1) * laneStrideB≤k * laneStrideB:=Nat.mul_le_mul_right _ hm
        rw [Nat.add_mul,Nat.one_mul] at hmk
        rw [c2 _ (by omega) (Or.inl (by omega)),a1 m hm r hr]
      · rw [c1 r hr,Nat.one_mul,a2 _ (by omega) (by omega)]
    · rw [c2 x hx (hxo.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (by nlinarith))),
        a2 x hx (hxo.elim Or.inl (fun h ↦ Or.inr (by nlinarith)))]
def finXB:XIR:=finIRB (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 43
def descB (F:FrontA):XIR:=XGB.descX6 (LvB F) finXB
theorem finXB_part:PartOk finXB XGB.finCap:=by
  obtain ⟨a,b,c,d⟩:=finIRB_part (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 43 (by norm_num)
  exact ⟨a,b,c,fun t ↦ (d t).trans (by simp only [laneStrideB,XGB.finCap]; norm_num)⟩
structure DescOkGB (descB:XIR):Prop where
  wf:WF descB
  noLoopT:NoLoopT descB
  outs : ∀ t,outs descB t=0
  cost : ∀ t,cost descB t≤200000000000000
theorem layoutB0 :
    XGB.wB6 0 + 43 * 2 ^ 23≤XGB.bfD 0 0 ∧
    XGB.tbD 0 + 2 * rndB 0≤XGB.tSD 0∧XGB.tSD 0 + 2 * rndB 0 + 1 < XGB.BD 0 ∧
    XGB.colBD 0 + XGB.strD 0 * 86≤2 ^ 34 ∧
    colB6 + 43 * laneStrideB≤XGB.wB6 0 ∧
    2 ^ (4 + XGB.kapD 1) + rndB 0≤XGB.strD 0:=by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩
end Lvm6.XB
