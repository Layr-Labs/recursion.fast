import Lvm6XBExp
import Subfield32Good
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Lvm6XBTr0
import Subfield32GlueXDescTr

-- Subfield32GlueXBExp.lean
section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false
namespace Lvm6.Subfield32.XB
open Lvm6.XB
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
open Lvm6.X
attribute [local irreducible] entryK storeM
theorem expIR_holdsB (I:Array Word) (s:St) (hM:Inv s.M) {h base buf:ℕ} (hb:regs≤base)
    (hb2:base + 43 * 2 ^ h < 2 ^ 64) (hbuf:regs≤buf) (hbuf2:buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz:buf + 128 * 2 ^ h≤s.M.size) (hdis:base + 43 * 2 ^ h≤buf∨buf + 128 * 2 ^ h≤base)
    (row:ℕ→List BF64) (hrow : ∀ p < 2 ^ h,∀ t < 43,rdK s.M (base + 43 * p + t)=(row p).getD t 0) :
    HoldsW (semXIR I (expIRB h base buf) s).M buf h 6
      (fun u p ↦ Lvm6.Subfield32.Deployed.laneVal true (List.replicate 21 0 ++ row p) (bitsToNat u)):=by
  obtain ⟨-,-,hv,-⟩:=expIRB_sem I s hM hb hb2 hbuf hbuf2 hsz hdis
  intro p u
  dsimp only
  have hu:bitsToNat u < 64:=bitsToNat_lt u
  obtain ⟨e0,e1⟩:=hv p p.2 (bitsToNat u) hu
  have ea:buf + 2 * ((p:ℕ) * 2 ^ 6 + bitsToNat u)=buf + 2 * (64 * p + bitsToNat u):=by ring
  rw [rdE2,ea,Lvm6.Subfield32.Deployed.laneVal,if_pos rfl,QuadraticAlgebra.algebraMap_eq]
  by_cases hk:bitsToNat u < 43
  · rw [getD_pad_shiftB _ _ hk,← hrow p p.2 (42 - bitsToNat u) (by omega)]
    rw [if_pos hk,show base + 43 * (p:ℕ) + 42 - bitsToNat u=base + 43 * p + (42 - bitsToNat u) by omega]
      at e0
    simp only [rdK,e0,e1]
    rfl
  · rw [getD_replicate_ltB _ _ (by omega)]
    rw [if_neg hk] at e0
    simp only [rdK,e0,e1]
    rfl
theorem expIR_holds_wordEB (I:Array Word) (s:St) (hM:Inv s.M) {h base buf:ℕ} (hb:regs≤base)
    (hb2:base + 43 * 2 ^ h < 2 ^ 64) (hbuf:regs≤buf) (hbuf2:buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz:buf + 128 * 2 ^ h≤s.M.size) (hdis:base + 43 * 2 ^ h≤buf∨buf + 128 * 2 ^ h≤base)
    (row:ℕ→List BF64) (hrow : ∀ p < 2 ^ h,∀ t < 43,rdK s.M (base + 43 * p + t)=(row p).getD t 0)
    {cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c:ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc:cs[0]? = some c) (hc1:c.1=h) (hcr : ∀ p < 2 ^ h,c.2.2 p=List.replicate 21 0 ++ row p) :
    HoldsW (semXIR I (expIRB h base buf) s).M buf h 6 (Lvm6.Subfield32.Deployed.wordE true 0 6 h cs):=by
  have H:=Lvm6.Subfield32.XB.expIR_holdsB I s hM hb hb2 hbuf hbuf2 hsz hdis row hrow
  intro p u
  rw [H p u,Lvm6.Subfield32.Deployed.wordE,hc]
  dsimp only
  rw [hc1,Nat.mod_eq_of_lt p.2,hcr p p.2]
  all_goals rfl
end Lvm6.Subfield32.XB
end

-- Subfield32GlueXBTr0.lean
section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false
namespace Lvm6.Subfield32.XB
open Lvm6.XB
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
open Lvm6.X
theorem tr0IRB_sem (I:Array Word) {h:ℕ} (hh:h≤64) {base:ℕ} {bf ch:ℕ→ℕ} {tb tS:ℕ}
    (l:List (E2 × E2)) (s:St) (hM:Inv s.M)
    (hb:regs≤base) (hb2:base + 43 * 2 ^ h < 2 ^ 64)
    (hdis0:base + 43 * 2 ^ h≤bf 0∨bf 0 + 128 * 2 ^ h≤base)
    (row:ℕ→List BF64) (hrow : ∀ p < 2 ^ h,∀ t < 43,rdK s.M (base + 43 * p + t)=(row p).getD t 0)
    {cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c:ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc:cs[0]? = some c) (hc1:c.1=h) (hcr : ∀ p < 2 ^ h,c.2.2 p=List.replicate 21 0 ++ row p)
    (hB : ∀ k≤6,regs≤bf k∧bf k + bsz h 0 6 k < 2 ^ 64∧bf k + bsz h 0 6 k≤s.M.size)
    (hC : ∀ k < 6,regs≤ch k∧ch k + 4 < 2 ^ 64)
    (hD : ∀ k≤6,∀ k'≤6,k≠k'→bf k + bsz h 0 6 k≤bf k'∨bf k' + bsz h 0 6 k'≤bf k)
    (hDC : ∀ k < 6,∀ k'≤6,ch k + 4≤bf k'∨bf k' + bsz h 0 6 k'≤ch k)
    (htb:regs≤tb) (htS:regs≤tS) (hd:tb + 2 * 6≤tS∨tS + 2 * 6≤tb) (h64:tb + 2 * 6 < 2 ^ 64)
    (h64':tS + 2 * 6 < 2 ^ 64) (hs1:tb + 2 * 6≤s.M.size) (hs2:tS + 2 * 6≤s.M.size)
    (hDT : ∀ k≤6,(tb + 2 * 6≤bf k∨bf k + bsz h 0 6 k≤tb)∧(tS + 2 * 6≤bf k∨bf k + bsz h 0 6 k≤tS))
    (hch : ∀ k < 6,rdE2 s.M (ch k)=(l.getD k (0,0)).1∧rdE2 s.M (ch k + 2)=(l.getD k (0,0)).2) :
    let s':=semXIR I (Lvm6.Subfield32.Desc.tr0IRB h base bf ch tb tS) s
    Lvm6.Subfield32.X.ChainW s'.M h hh 0 6 bf l (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) h cs)∧TabW s'.M 6 0 tb tS bf 6∧Inv s'.M ∧
      s'.o=s.o∧s'.M.size=s.M.size ∧
      ∀ x,regs≤x→(∀ k≤6,x < bf k∨bf k + bsz h 0 6 k≤x) →
        (x < tb∨tb + 2 * 6≤x)→(x < tS∨tS + 2 * 6≤x)→ rd s'.M x=rd s.M x:=by
  intro s'
  have e0:bsz h 0 6 0=128 * 2 ^ h:=by
    rw [bsz,show h + (0 + 6 - 0)=h + 6 by omega,pow_add]; ring
  obtain ⟨b0,b0',b0s⟩:=hB 0 (by omega)
  rw [e0] at b0' b0s
  obtain ⟨x1,x2,x3,x4⟩:=expIRB_sem I s hM hb hb2 b0 b0' b0s hdis0
  have hW:=Lvm6.Subfield32.XB.expIR_holds_wordEB I s hM hb hb2 b0 b0' b0s hdis0 row hrow hc hc1 hcr
  have z1:=size_sem I (expIRB h base (bf 0)) s
  simp only [s',Lvm6.Subfield32.Desc.tr0IRB,semXIR_seq]
  generalize semXIR I (expIRB h base (bf 0)) s=s1 at x1 x2 x3 x4 hW z1
  have hch1 : ∀ k < 6,rdE2 s1.M (ch k)=(l.getD k (0,0)).1 ∧
      rdE2 s1.M (ch k + 2)=(l.getD k (0,0)).2:=by
    intro k hk
    obtain ⟨c0,-⟩:=hC k hk
    have hd0:=hDC k hk 0 (by omega)
    rw [e0] at hd0
    simp only [regs] at c0
    have fr : ∀ i < 4,rd s1.M (ch k + i)=rd s.M (ch k + i):=fun i hi ↦
      x4 _ (by simp only [regs]; omega) (by omega)
    obtain ⟨e1,e2⟩:=hch k hk
    refine ⟨(rdE2_of_frame (by simpa using fr 0 (by omega)) (fr 1 (by omega))).trans e1,?_⟩
    exact (rdE2_of_frame (fr 2 (by omega)) (by rw [Nat.add_assoc]; exact fr 3 (by omega))).trans e2
  obtain ⟨a1,a2,a3,a4,a5,a6⟩:=Lvm6.Subfield32.X.trIR_sem I hh (m:=0) (j:=6) (bf:=bf) (ch:=ch) l
    (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) h cs) s1 x1 (by omega)
    (fun k hk ↦ by obtain ⟨y1,y2,y3⟩:=hB k hk; exact ⟨y1,y2,by rw [z1]; exact y3⟩) hC hD
    (fun k hk k' _ hk' ↦ hDC k hk k' hk') htb htS hd h64 h64' (by rw [z1]; exact hs1) (by rw [z1]; exact hs2)
    hDT hW hch1
  refine ⟨a1,a2,a3,a4.trans x2,a5.trans z1,fun x hx hk h1 h2 ↦ ?_⟩
  rw [a6 x hx (fun k hk1 hk2 ↦ hk k hk2) h1 h2]
  have:=hk 0 (by omega)
  rw [e0] at this
  exact x4 x hx this
end Lvm6.Subfield32.XB
end
