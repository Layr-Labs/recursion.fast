import Lvm6NodeGuardB
import Lvm6NodeSlots
import LvmQTypedBits
import Lvm6NodeBitsBlk
import LvmSigBits
import ProjectedLinkBits
set_option autoImplicit false
namespace Lvm6.Node.Dep
open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QSig
open Lvm6.Q (opensP17 bitBase6 ansLane6 qsig6)
def noPl:ℕ→Bool × ℕ:=fun _ ↦ (false,0)
def nDraws (k:ℕ):ℕ:=((opensP17.getD k default).t + (opensP17.getD k default).per - 1) /
  (opensP17.getD k default).per
def usedBits (k:ℕ):ℕ:=(opensP17.getD k default).per * (opensP17.getD k default).h
def posOut (k q n:ℕ):ℕ :=
  let o:=opensP17.getD k default
  if n < usedBits k∧q * o.per + n / o.h < o.t then
    bitBase6 opensP17 lay6 k + o.h * (q * o.per + n / o.h) + n % o.h
  else if n < usedBits k then
    lay6.bb + 4096 + 256 * k + (q * o.per + n / o.h - o.t) * o.h + n % o.h
  else
    lay6.bb + 5120 + 256 * k + q * (128 - usedBits k) + (n - usedBits k)
def posSpec6 (k l:ℕ):BSpec :=
  ⟨Nat.log2 (nDraws k) + 1,nDraws k,(List.range 64).map BOut.bit,true,
    fun q ↦ sbC + ansLane6 P6 ((opensP17.getD k default).pd0 + q) + l,
    fun z q ↦ posOut k q (64 * l + z),noPl,0,by intros; omega⟩
def posSpecs6:List BSpec:=(List.range opensP17.length).flatMap fun k ↦ [posSpec6 k 0,posSpec6 k 1]
def sigSpecs6 (lay:Lay):List BSpec :=
  let q:=qsig6 sigI sigIl sbC (pS lay ⟨nK,0⟩)
  SigBits.sigSpecs sigI q.1.1 (fun _ ↦ noPl) ++ sigSpecsC sigIl sigIl.ys q.1.2.pa (fun _ ↦ noPl)
def projectionSpecs6:List BSpec :=
  opensP17.map (Multiproof.Plan.projectionSpec Multiproof.SmallCaps.physicalPlan lay6)
def bitsSpecs6 (lay:Lay):List BSpec:=(sigSpecs6 lay ++ posSpecs6) ++ projectionSpecs6
def ablksEqB:List ABlk→List ABlk→Bool
  | [],[] => true
  | a :: as,b :: bs => decide (a.l=b.l) && decide (a.rows.map ARow.ops=b.rows.map ARow.ops) && ablksEqB as bs
  | _,_ => false
theorem ablksEqB_sound : ∀ {as bs:List ABlk},ablksEqB as bs=true→as=bs
  | [],[],_ => rfl
  | a :: as,b :: bs,h => by
    simp only [ablksEqB,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [ablk_eq h.1.1 h.1.2,ablksEqB_sound h.2]
  | [],_ :: _,h => by simp [ablksEqB] at h
  | _ :: _,[],h => by simp [ablksEqB] at h
def bitsRows6 (lay:Lay):List (BSpec × ℕ):=(bitsSpecs6 lay).flatMap fun S ↦ (List.range S.n).map fun x ↦ (S,x)
def pairsB:List ABlk→List (BSpec × ℕ)→Bool
  | _,[] => true
  | b :: c :: bs,(S,x) :: rs =>
    ablksEqB [b,c] [boolBlk6 S (blkBw b) x,outBlk6 S (blkBw b) x] && pairsB bs rs
  | _,_ :: _ => false
theorem pairsB_sound : ∀ {bs:List ABlk} {rs:List (BSpec × ℕ)},pairsB bs rs=true →
    ∀ S x,(S,x)∈rs → ∃ w,boolBlk6 S w x∈bs∧outBlk6 S w x∈bs
  | _,[],_,_,_,hm => absurd hm (List.not_mem_nil)
  | [],_ :: _,h,_,_,_ => by simp [pairsB] at h
  | [_],_ :: _,h,_,_,_ => by simp [pairsB] at h
  | b :: c :: bs,(S',x') :: rs,h,S,x,hm => by
    simp only [pairsB,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm'
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
      have e:=ablksEqB_sound h.1
      simp only [List.cons.injEq,and_true] at e
      exact ⟨blkBw b,e.1 ▸ List.mem_cons_self ..,e.2 ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    · obtain ⟨w,hb,ho⟩:=pairsB_sound h.2 S x hm'
      exact ⟨w,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb),List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)⟩
def bitsAuxInB (lay:Lay):Bool:=pairsB (lay.aux.drop powAns.length) (bitsRows6 lay)
theorem bitsAuxInB_sound {lay:Lay} (h:bitsAuxInB lay=true) :
    ∀ S∈bitsSpecs6 lay,∀ x < S.n,∃ w,boolBlk6 S w x∈lay.aux∧outBlk6 S w x∈lay.aux:=by
  intro S hS x hx
  have hm:(S,x)∈bitsRows6 lay :=
    List.mem_flatMap.mpr ⟨S,hS,List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩⟩
  obtain ⟨w,hb,ho⟩:=pairsB_sound h S x hm
  exact ⟨w,List.mem_of_mem_drop hb,List.mem_of_mem_drop ho⟩
def regAffB (Ti:Lvm6.Ty.TInst6) (s:YSrc) (w:ℕ→ℕ) (regs:List (YReg × ℕ)):Bool :=
  decide ((Ti.lay.yregs.filter fun r ↦ r.src == s)=regs.map Prod.fst) &&
    regs.all fun p ↦ decide (p.1.base % 2 ^ p.1.log=0) && decide (p.2 % 2 ^ p.1.log=0) &&
      (List.range (2 ^ p.1.log)).all fun i ↦ decide (w (p.1.base + i)=p.2 + i)
theorem regAffB_sound {Ti:Lvm6.Ty.TInst6} {s:YSrc} {w:ℕ→ℕ} {regs:List (YReg × ℕ)}
    (h:regAffB Ti s w regs=true):Lvm6.QC.RegAff Ti s w regs:=by
  simp only [regAffB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  exact ⟨h.1,fun p hp ↦ ⟨(h.2 p hp).1.1,(h.2 p hp).1.2,(h.2 p hp).2⟩⟩
def ccRegsB (Ti:Lvm6.Ty.TInst6):Bool :=
  regAffB Ti .com Ti.comW (regsOf Ti.lay .com) && regAffB Ti .ks Ti.ksW (regsOf Ti.lay .ks)
theorem sigBgOf_eq {lay:Lay} {bg l:ℕ} (h:(lay.yregs.filter fun r ↦ r.src == .sigma)=[⟨bg,l,.sigma⟩]) :
    sigBgOf lay=bg:=by
  simp [sigBgOf,h]
def nodeLayB2 (Ti:Lvm6.Ty.TInst6):Bool:=nodeLayB Ti && bitsAuxInB Ti.lay && ccRegsB Ti
end Lvm6.Node.Dep
namespace Lvm6.Node.Dep
theorem qsig6_sl (s:ℕ):Lvm6.Q.qsig6 { sigI with sl:=s } sigIl sbC=Lvm6.Q.qsig6 sigI sigIl sbC:=rfl
end Lvm6.Node.Dep
