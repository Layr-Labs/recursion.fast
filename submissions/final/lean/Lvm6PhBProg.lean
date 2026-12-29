import Lvm6NodeBView
import Lvm6VGuard
import Lvm6NodeTailHH
/-!
# Shape B's header data for the typed phase
P₂ is L3's `ProgB.progB` (integrator decision, 2026-11-26); this module supplies L1's inputs to it:
* `hdrBOf x pB y`: copy B's header (`c′ := leafStmtF h n`, `accIn := (p_B, y)`).
* `pwAOf Ti x`: copy A's public words (the header's bytes, version-1 magic); `pwBOf Ti x pB y`: copy B's.
* `rf8`: `accCell t l` (the stack cell of `PUB` lane `l` of copy `t`), `accPtOf t q` (the accumulator point a stack
  carries for copy `t`), `hdrAOf x a` (the header with the point `a`), `pwAq`, `pwBq` (the public words of a copy at
  a candidate stack), `accPerm` (the accumulator sumcheck's coordinate order), `unpermAcc`, `phiAcc`.
The typed stack claims are `claimsOnStackB` (`Lvm6PhBClaims`).
-/
set_option autoImplicit false
namespace Lvm6.PhB
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.E2V RecursionFast
open Lvm6.Ty (TInst6 PhiQE phiVarsE virtE regSumT regSumW kG_ofBF64 kG_zero listRange_sumW)
open Lvm6.Mb (kG)
open Lvm.Typed (YSrc)
open Lvm6.Node.Hdr (le8_eq le8_le64 le8_beyond drop_flat eBytes_length)
def hdrBOf (x:Hdr) (pB:List E2) (y:E2):Hdr :=
  { x with c':=leafStmtF x.h x.n.toNat,accIn:=(pB,y) }
def pwAOf (Ti:TInst6) (x:Hdr):ℕ→FK:=QD.pwOf Ti (hdrBytes x)
def pwBOf (Ti:TInst6) (x:Hdr) (pB:List E2) (y:E2):ℕ→FK:=QD.pwOf Ti (hdrBytes (hdrBOf x pB y))
def accCell (t l:ℕ):ℕ:=NodeB.stB t (51840 + l)
def accPtOf (t:ℕ) (q:Stack):List E2 :=
  (List.range phiVarsE).map fun j ↦ (⟨q (accCell t (15 + 2 * j)),q (accCell t (16 + 2 * j))⟩:E2)
@[simp] theorem accPtOf_length (t:ℕ) (q:Stack):(accPtOf t q).length=phiVarsE:=by
  simp [accPtOf]
theorem accPtOf_getD (t:ℕ) (q:Stack) {j:ℕ} (hj:j < phiVarsE) :
    (accPtOf t q).getD j 0=(⟨q (accCell t (15 + 2 * j)),q (accCell t (16 + 2 * j))⟩:E2):=by
  simp [accPtOf,List.getD_eq_getElem?_getD,hj]
def hdrAOf (x:Hdr) (a:List E2):Hdr:={ x with accIn:=(a,x.accIn.2) }
def pwAq (Ti:TInst6) (x:Hdr) (q:Stack):ℕ→FK:=QD.pwOf Ti (hdrBytes (hdrAOf x (accPtOf 0 q)))
def pwBq (Ti:TInst6) (x:Hdr) (yB:E2) (q:Stack):ℕ→FK :=
  QD.pwOf Ti (hdrBytes (hdrBOf x (accPtOf 1 q) yB))
def accZ:List E2:=List.replicate phiVarsE 0
@[simp] theorem accZ_length:accZ.length=phiVarsE:=by simp [accZ]
theorem accPtOf_zero (t:ℕ):accPtOf t (fun _ ↦ 0)=accZ:=by
  unfold accPtOf accZ
  rw [List.eq_replicate_iff]
  refine ⟨by simp,fun b hb ↦ ?_⟩
  obtain ⟨j,-,rfl⟩:=List.mem_map.mp hb
  rfl
theorem accPtOf_congr (t:ℕ) {q q':Stack} (h : ∀ l,15≤l→l < 101→q (accCell t l)=q' (accCell t l)) :
    accPtOf t q=accPtOf t q':=by
  unfold accPtOf
  refine List.map_congr_left fun j hj ↦ ?_
  have hj':j < phiVarsE:=List.mem_range.mp hj
  have hj43:j < 43:=hj'
  rw [h _ (by omega) (by omega),h _ (by omega) (by omega)]
def hdrPre (x:Hdr):List UInt8 :=
  V.magic6 ++ le64 x.b ++ le64 x.n ++ x.h.toList ++ x.c'.toList ++ x.vk.toList
theorem hdrPre_length (x:Hdr):(hdrPre x).length=120:=by simp [hdrPre,le64,V.magic6]
theorem hdrBytes_pre (x:Hdr):hdrBytes x=hdrPre x ++ (x.accIn.1 ++ [x.accIn.2]).flatMap eBytes:=by
  simp [hdrBytes,hdrPre,List.flatMap_append,List.append_assoc]
def limbOf (L:List E2) (m:ℕ):K:=if m % 2=0 then (L.getD (m / 2) 0).re else (L.getD (m / 2) 0).im
private theorem le8_drop (l:List UInt8) (o:ℕ):Q.le8 l o=Q.le8 (l.drop o) 0:=by
  rw [le8_eq,le8_eq,List.drop_zero]
private theorem lane_zero:(K.lane (0:K)).toNat=0:=rfl
private theorem le8_congr {H H':List UInt8} {o:ℕ} (h : ∀ t < 8,H.getD (o + t) 0=H'.getD (o + t) 0) :
    Q.le8 H o=Q.le8 H' o:=by
  unfold Q.le8
  exact congrArg List.sum (List.map_congr_left fun t ht ↦ by rw [h t (List.mem_range.mp ht)])
private theorem flat_length : ∀ L:List E2,(L.flatMap eBytes).length=16 * L.length
  | [] => rfl
  | a :: L => by rw [List.flatMap_cons,List.length_append,eBytes_length,flat_length L,List.length_cons]; ring
theorem le8_flat (pre:List UInt8) (L:List E2) (m:ℕ) :
    Q.le8 (pre ++ L.flatMap eBytes) (pre.length + 8 * m)=(K.lane (limbOf L m)).toNat:=by
  rw [le8_drop,← List.drop_drop,List.drop_left' rfl]
  by_cases hj:m / 2 < L.length
  · have hd:(L.flatMap eBytes).drop (16 * (m / 2)) =
        le64 (K.lane L[m / 2].re) ++ (le64 (K.lane L[m / 2].im) ++ (L.drop (m / 2 + 1)).flatMap eBytes):=by
      rw [drop_flat L _ hj.le,List.drop_eq_getElem_cons hj,List.flatMap_cons,eBytes,List.append_assoc]
    have hg:L.getD (m / 2) 0=L[m / 2]:=List.getD_eq_getElem _ _ hj
    unfold limbOf
    by_cases he:m % 2=0
    · rw [if_pos he,hg,show 8 * m=16 * (m / 2) by omega,hd,le8_le64]
    · rw [if_neg he,hg,show 8 * m=16 * (m / 2) + 8 by omega,← List.drop_drop,hd,
        List.drop_left' (by simp [le64]),le8_le64]
  · rw [← le8_drop,le8_beyond (by rw [flat_length]; omega)]
    have hg:L.getD (m / 2) 0=0:=List.getD_eq_default _ _ (by omega)
    unfold limbOf
    rw [hg]
    split_ifs <;> exact lane_zero.symm
theorem pwOf_acc_limb (Ti:TInst6) (x:Hdr) (m:ℕ) :
    QD.pwOf Ti (hdrBytes x) (QD.pubBase Ti + (15 + m))=FK.ofBF64 (limbOf (x.accIn.1 ++ [x.accIn.2]) m):=by
  unfold QD.pwOf
  rw [hdrBytes_pre,show 8 * (QD.pubBase Ti + (15 + m) - QD.pubBase Ti)=(hdrPre x).length + 8 * m by
    rw [hdrPre_length]; omega,le8_flat]
  show QSig.w64 (K.lane _).toNat.toUInt64=_
  rw [show ∀ w:UInt64,w.toNat.toUInt64=w from fun w ↦ by simp]
  rfl
theorem pwOf_acc_low (Ti:TInst6) (x:Hdr) (acc:List E2 × E2) {l:ℕ} (hl:l < 15) :
    QD.pwOf Ti (hdrBytes { x with accIn:=acc }) (QD.pubBase Ti + l)=QD.pwOf Ti (hdrBytes x) (QD.pubBase Ti + l):=by
  unfold QD.pwOf
  refine congrArg (fun n:ℕ ↦ QSig.w64 n.toUInt64) (le8_congr fun i hi8 ↦ ?_)
  rw [hdrBytes_pre,hdrBytes_pre]
  have hp:hdrPre { x with accIn:=acc }=hdrPre x:=rfl
  have hlt:8 * (QD.pubBase Ti + l - QD.pubBase Ti) + i < (hdrPre x).length:=by rw [hdrPre_length]; omega
  rw [hp,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_append_left hlt,List.getElem?_append_left hlt]
theorem pwOf_below (Ti:TInst6) (H:List UInt8) {y:ℕ} (hy:y≤QD.pubBase Ti) :
    QD.pwOf Ti H y=QD.pwOf Ti H (QD.pubBase Ti + 0):=by
  unfold QD.pwOf
  rw [show y - QD.pubBase Ti=0 by omega,show QD.pubBase Ti + 0 - QD.pubBase Ti=0 by omega]
def PubAcc (Ti:TInst6) (pw:List E2→ℕ→FK):Prop :=
  ∀ (t:ℕ) (s:Stack) (y:ℕ),pw (accPtOf t s) y =
    if QD.pubBase Ti + 15≤y∧y < QD.pubBase Ti + 101 then FK.ofBF64 (s (accCell t (y - QD.pubBase Ti)))
    else pw accZ y
theorem limbOf_accPt (t:ℕ) (s:Stack) (v:E2) {m:ℕ} (hm:m < 86) :
    limbOf (accPtOf t s ++ [v]) m=s (accCell t (15 + m)):=by
  have hj:m / 2 < phiVarsE:=by show m / 2 < 43; omega
  have hg:(accPtOf t s ++ [v]).getD (m / 2) 0 =
      (⟨s (accCell t (15 + 2 * (m / 2))),s (accCell t (16 + 2 * (m / 2)))⟩:E2):=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [accPtOf_length]; exact hj),
      ← List.getD_eq_getElem?_getD,accPtOf_getD t s hj]
  unfold limbOf
  rw [hg]
  by_cases he:m % 2=0
  · rw [if_pos he]; show s (accCell t (15 + 2 * (m / 2)))=_; congr 2; omega
  · rw [if_neg he]; show s (accCell t (16 + 2 * (m / 2)))=_; congr 2; omega
theorem limbOf_tail {a b:List E2} (ha:a.length=phiVarsE) (hb:b.length=phiVarsE) (v:E2) {m:ℕ}
    (hm:86≤m):limbOf (a ++ [v]) m=limbOf (b ++ [v]) m:=by
  have hj:phiVarsE≤m / 2:=by show 43≤m / 2; omega
  have hg : ∀ c:List E2,c.length=phiVarsE→(c ++ [v]).getD (m / 2) 0=[v].getD (m / 2 - phiVarsE) 0 :=
    fun c hc ↦ by
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [hc]; exact hj),hc,
        ← List.getD_eq_getElem?_getD]
  unfold limbOf
  rw [hg a ha,hg b hb]
theorem pubAcc_hdr (Ti:TInst6) (x:Hdr) (v:E2) :
    PubAcc Ti fun a ↦ QD.pwOf Ti (hdrBytes { x with accIn:=(a,v) }):=by
  intro t s y
  show QD.pwOf Ti (hdrBytes { x with accIn:=(accPtOf t s,v) }) y =
    if QD.pubBase Ti + 15≤y∧y < QD.pubBase Ti + 101 then FK.ofBF64 (s (accCell t (y - QD.pubBase Ti)))
    else QD.pwOf Ti (hdrBytes { x with accIn:=(accZ,v) }) y
  by_cases hlo:y < QD.pubBase Ti + 15
  · rw [if_neg (by omega)]
    by_cases hy:y≤QD.pubBase Ti
    · rw [pwOf_below Ti _ hy,pwOf_below Ti (hdrBytes { x with accIn:=(accZ,v) }) hy,
        pwOf_acc_low Ti x _ (by norm_num),pwOf_acc_low Ti x (accZ,v) (by norm_num)]
    · obtain ⟨l,rfl⟩ : ∃ l,y=QD.pubBase Ti + l:=⟨y - QD.pubBase Ti,by omega⟩
      rw [pwOf_acc_low Ti x _ (by omega),pwOf_acc_low Ti x (accZ,v) (by omega)]
  · obtain ⟨m,rfl⟩ : ∃ m,y=QD.pubBase Ti + (15 + m):=⟨y - QD.pubBase Ti - 15,by omega⟩
    rw [pwOf_acc_limb,pwOf_acc_limb]
    show FK.ofBF64 (limbOf (accPtOf t s ++ [v]) m)=if _ then _ else FK.ofBF64 (limbOf (accZ ++ [v]) m)
    by_cases hm:m < 86
    · rw [if_pos (by omega),limbOf_accPt t s v hm]
      congr 3
      omega
    · rw [if_neg (by omega)]
      exact congrArg FK.ofBF64 (limbOf_tail (accPtOf_length t s) accZ_length v (by omega))
theorem pubAcc_hdrA (Ti:TInst6) (x:Hdr):PubAcc Ti fun a ↦ pwAOf Ti (hdrAOf x a) :=
  pubAcc_hdr Ti x x.accIn.2
theorem pubAcc_hdrB (Ti:TInst6) (x:Hdr) (yB:E2):PubAcc Ti fun a ↦ pwBOf Ti x a yB :=
  pubAcc_hdr Ti { x with c':=leafStmtF x.h x.n.toNat } yB
theorem PubAcc.zero {Ti:TInst6} {pw:List E2→ℕ→FK} (hp:PubAcc Ti pw) {l:ℕ} (h15:15≤l)
    (h101:l < 101):pw accZ (QD.pubBase Ti + l)=0:=by
  have h:=hp 0 (fun _ ↦ 0) (QD.pubBase Ti + l)
  rw [accPtOf_zero,if_pos (by omega)] at h
  rw [h]
  rfl
noncomputable def accLanes (Ti:TInst6) (t:ℕ) (ry:List E2) (s:Stack):E2 :=
  ∑ l∈Finset.Ico 15 101,eqAtF ry (QD.pubBase Ti + l) * algebraMap K E2 (s (accCell t l))
private theorem regSumW_pub {α:Type} [AddCommMonoid α] {Ti:TInst6} (hlay:QD.TyLayOk Ti) (f:ℕ→α) :
    regSumW Ti (fun s ↦ s == .pub) f = ∑ i∈Finset.range (2 ^ 10),f (QD.pubBase Ti + i):=by
  have hg : ∀ S:YSrc→Bool,regSumW Ti S f=((Ti.lay.yregs.filter fun r ↦ S r.src).map fun reg ↦
      ((List.range (2 ^ reg.log)).map fun i ↦ f (reg.base + i)).sum).sum:=fun S ↦ by
    unfold regSumW
    induction Ti.lay.yregs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.filter_cons,List.map_cons,List.sum_cons]
      cases S r.src <;> simp [ih]
  rw [hg,hlay.2.1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,listRange_sumW]
private theorem sum_acc_split (N:ℕ) (hN:101≤N) (e a b c:ℕ→E2)
    (h1 : ∀ i,15≤ i→i < 101→a i=c i∧b i=0) (h2 : ∀ i,¬ (15≤ i∧i < 101)→a i=b i) :
    ∑ i∈Finset.range N,e i * a i =
      (∑ i∈Finset.range N,e i * b i) + ∑ l∈Finset.Ico 15 101,e l * c l:=by
  have hterm : ∀ i∈Finset.range N,e i * a i=e i * b i + (if 15≤ i∧i < 101 then e i * c i else 0) :=
    fun i _ ↦ by
      by_cases hi:15≤ i∧i < 101
      · rw [if_pos hi,(h1 i hi.1 hi.2).1,(h1 i hi.1 hi.2).2,mul_zero,zero_add]
      · rw [if_neg hi,add_zero,h2 i hi]
  rw [Finset.sum_congr rfl hterm,Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
  omega
set_option maxRecDepth 8192 in
theorem virtE_acc_split {Ti:TInst6} (hlay:QD.TyLayOk Ti) {pw:List E2→ℕ→FK} (hp:PubAcc Ti pw)
    (t:ℕ) (s:Stack) (ry:List E2) :
    virtE Ti (pw (accPtOf t s)) ry=virtE Ti (pw accZ) ry + accLanes Ti t ry s:=by
  unfold virtE
  have key:regSumT Ti (fun s ↦ s == .pub) (fun y ↦ kG (pw (accPtOf t s) y)) ry =
      regSumT Ti (fun s ↦ s == .pub) (fun y ↦ kG (pw accZ y)) ry + accLanes Ti t ry s:=by
    unfold regSumT accLanes
    rw [regSumW_pub hlay,regSumW_pub hlay]
    apply sum_acc_split (2 ^ 10) (by decide) (fun i ↦ eqAtF ry (QD.pubBase Ti + i))
      (fun i ↦ kG (pw (accPtOf t s) (QD.pubBase Ti + i))) (fun i ↦ kG (pw accZ (QD.pubBase Ti + i)))
      (fun i ↦ algebraMap K E2 (s (accCell t i)))
    · intro i h15 h101
      rw [hp t s (QD.pubBase Ti + i),if_pos (by omega),hp.zero h15 h101,kG_zero,kG_ofBF64,
        show QD.pubBase Ti + i - QD.pubBase Ti=i by omega]
      exact ⟨rfl,rfl⟩
    · intro i hi
      rw [hp t s (QD.pubBase Ti + i),if_neg (by omega)]
  rw [key]
  ring
def accPerm:List ℕ :=
  [2,3,4,5,6,7,8,22,23,24,25,26,27,28,9,10,11,12,13,29,30,31,32,33,34,0,1,
    14,15,16,17,18,19,20,21,35,36,37,38,39,40,41,42]
def accPermInv:List ℕ :=
  [25,26,0,1,2,3,4,5,6,14,15,16,17,18,27,28,29,30,31,32,33,34,7,8,9,10,11,12,13,
    19,20,21,22,23,24,35,36,37,38,39,40,41,42]
theorem accPerm_length:accPerm.length=phiVarsE:=by decide
theorem accPermInv_length:accPermInv.length=phiVarsE:=by decide
theorem accPermInv_eq:accPermInv=(List.range phiVarsE).map fun i ↦ accPerm.idxOf i:=by decide
theorem accPermInv_perm : ∀ k < phiVarsE,accPermInv.getD (accPerm.getD k 0) 0=k:=by decide
theorem accPerm_permInv : ∀ i < phiVarsE,accPerm.getD (accPermInv.getD i 0) 0=i:=by decide
theorem accPerm_lt:(∀ k∈accPerm,k < phiVarsE)∧(∀ i∈accPermInv,i < phiVarsE)∧accPerm.Nodup ∧
    accPermInv.Nodup:=by decide
def unpermAcc (r:List E2):List E2:=accPermInv.map fun i ↦ r.getD i 0
@[simp] theorem unpermAcc_length (r:List E2):(unpermAcc r).length=phiVarsE:=by
  simp [unpermAcc,accPermInv_length]
theorem unpermAcc_getD_inv (r:List E2) {i:ℕ} (hi:i < phiVarsE) :
    (unpermAcc r).getD i 0=r.getD (accPermInv.getD i 0) 0:=by
  have hl:i < accPermInv.length:=by rw [accPermInv_length]; exact hi
  simp [unpermAcc,List.getD_eq_getElem?_getD,hl]
theorem unpermAcc_getD (r:List E2) {k:ℕ} (hk:k < phiVarsE) :
    (unpermAcc r).getD (accPerm.getD k 0) 0=r.getD k 0:=by
  have hm:accPerm.getD k 0 < phiVarsE:=by
    have hl:k < accPerm.length:=by rw [accPerm_length]; exact hk
    rw [List.getD_eq_getElem _ _ hl]
    exact accPerm_lt.1 _ (List.getElem_mem hl)
  rw [unpermAcc_getD_inv r hm,accPermInv_perm k hk]
def phiAcc (Ti:TInst6):List E2→E2:=fun r ↦ PhiQE Ti.Q Ti.lay (unpermAcc r)
end Lvm6.PhB
