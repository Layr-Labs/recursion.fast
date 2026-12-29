import Subfield32Domain
import Lvm6VTwO2
import Lvm6VM2W
import Lvm6VTwBProg
import Subfield32Spec
import Subfield32Good
import Lvm6VTwO

-- Subfield32Badge.lean
section
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
@[inline] def kOfNat (n:ℕ):FK:=⟨(Lvm6.Subfield32.encode n).toUInt64⟩
@[inline] def eF (n:ℕ):FK:=kOfNat (2 ^ n)
def rootsUpTo:ℕ→List FK
  | 0 => []
  | n + 1 => rootsUpTo n ++ [(vanL (rootsUpTo n) (eF n)).getD n 0]
def rootsN:List FK:=rootsUpTo 20
def invRootsN:List FK:=rootsN.map (·⁻¹)
def nwFH (a:FK):List FK:=List.zipWith (· * ·) (vanL rootsN a) invRootsN
def valAtFB (κ ℓ:ℕ) (rs:List RndF) (hi:List FE2) (p:ℕ) (lane:ℕ→FE2):FE2 :=
  let a:=kOfNat p
  foldRowFB (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)
@[inline] def laneF64 (z:Bool) (π:ByteArray) (r:RowsF) (oo:Option ℕ) (s:ℕ):FE2 :=
  match oo with
  | none => 0
  | some o => if z then FE2.ofK (rowWordF π r o (63 - s))
      else ⟨rowWordF π r o (2 * s),rowWordF π r o (2 * s + 1)⟩
def valsMidFB (z:Bool) (κ ℓ h c t:ℕ) (rs:List RndF) (π:ByteArray) (hi qv:List FE2) (r:RowsF) :
    List FE2 :=
  List.ofFn fun k:Fin t => valAtFB κ ℓ rs hi (posNF h c qv k) (laneF64 z π r r.os[(k:ℕ)]?)
def glueFB (ko t:ℕ) (φ:List FE2→FE2) (zv:List FE2) (lam:FE2) (pk:ℕ→ℕ) (y:List FE2):FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colGoB (ko + 1) (nwFH (kOfNat (pk k))) y) t).1
end Lvm6.Subfield32.Fast
end

-- Subfield32TwinVTwO.lean
section
set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Whir (vanishingAt normVanishingAt basisVec novelAt bitsToNat)
theorem toBF64_kOfNat (n:ℕ):FK.toBF64 (kOfNat n)=Lvm6.Subfield32.point n:=rfl
theorem vanishingAt_zero' (a:K):vanishingAt 0 a=a:=by simp [vanishingAt]
theorem vanL_spec (a:K) : ∀ (rs:List FK) (i:ℕ) (w:FK),
    (∀ j,j < rs.length→FK.toBF64 (rs.getD j 0)=vanishingAt (i + j) (basisVec (i + j))) →
    FK.toBF64 w=vanishingAt i a →
    ∀ j,j≤rs.length→FK.toBF64 ((vanL rs w).getD j 0)=vanishingAt (i + j) a
  | [],i,w,_,hw,j,hj => by
    obtain rfl:j=0:=by simpa using hj
    exact hw
  | r :: rs,i,w,hr,hw,j,hj => by
    cases j with
    | zero => exact hw
    | succ j =>
      have h0:FK.toBF64 r=vanishingAt i (basisVec i):=by
        simpa using hr 0 (by simp)
      have hstep:FK.toBF64 (vStep r w)=vanishingAt (i + 1) a:=by
        rw [vStep,FK.toBF64_add,FK.toBF64_mul,FK.toBF64_mul,hw,h0,Lvm6.Subfield32.Whir.vanishingAt_succ]
        ring
      have hr' : ∀ j',j' < rs.length →
          FK.toBF64 (rs.getD j' 0)=vanishingAt (i + 1 + j') (basisVec (i + 1 + j')):=by
        intro j' hj'
        have:=hr (j' + 1) (by simp; omega)
        rw [List.getD_cons_succ,show i + (j' + 1)=i + 1 + j' by omega] at this
        exact this
      have:=vanL_spec a rs (i + 1) (vStep r w) hr' hstep j (by simp at hj; omega)
      rw [show i + (j + 1)=i + 1 + j by omega]
      exact this
theorem rootsUpTo_spec : ∀ n,(rootsUpTo n).length=n ∧
    ∀ j,j < n→FK.toBF64 ((rootsUpTo n).getD j 0)=vanishingAt j (basisVec j)
  | 0 => ⟨rfl,fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨hl,hr⟩:=rootsUpTo_spec n
    refine ⟨by simp [rootsUpTo,hl],fun j hj => ?_⟩
    simp only [rootsUpTo,List.getD_eq_getElem?_getD,List.getElem?_append,hl]
    by_cases hjn:j < n
    · rw [if_pos hjn]
      have:=hr j hjn
      rwa [List.getD_eq_getElem?_getD] at this
    · have hj':j=n:=by omega
      subst hj'
      rw [if_neg (lt_irrefl j),Nat.sub_self]
      have:=vanL_spec (basisVec j) (rootsUpTo j) 0 (eF j)
        (fun j' hj' => by rw [Nat.zero_add]; exact hr j' (by omega))
        (by rw [vanishingAt_zero']; rfl) j (by omega)
      rw [Nat.zero_add] at this
      simpa using this
-- Emit each normalized value before advancing to the next root.
private def nwStep : List FK → List FK → FK → List FK
  | r::rs,i::is,a => (a*i) :: nwStep rs is (a.sq + r*a)
  | _,_,_ => []
private theorem nwStep_eq (rs is:List FK) (a:FK) (h:is.length=rs.length) :
    nwStep rs is a=List.zipWith (· * ·) (vanL rs a) is := by
  induction rs generalizing is a with
  | nil => cases is <;> simp [nwStep] at *
  | cons r rs ih =>
    cases is with
    | nil => simp at h
    | cons i is =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at h
      rw [nwStep,vanL,List.zipWith_cons_cons,ih _ _ h,vStep,FK.sq_eq_mul]
def nwF (a:FK):List FK := nwStep rootsN invRootsN a
theorem nwF_eq (a:FK) : nwF a=nwFH a := by
  exact nwStep_eq _ _ _ (by simp [invRootsN])
theorem nwF_spec (a:FK) (i:ℕ) (hi:i < 20) :
    FK.toBF64 ((nwF a).getD i 0)=normVanishingAt i (FK.toBF64 a):=by
  obtain ⟨hl,hr⟩:=rootsUpTo_spec 20
  have hv:=vanL_spec (FK.toBF64 a) rootsN 0 a (fun j hj => by
      rw [Nat.zero_add]; exact hr j (by rw [rootsN,hl] at hj; exact hj))
    (vanishingAt_zero' _).symm i (by rw [rootsN,hl]; omega)
  rw [Nat.zero_add] at hv
  have hinv:invRootsN.getD i 0=(rootsN.getD i 0)⁻¹:=by
    have hi':i < rootsN.length:=by rw [rootsN,hl]; exact hi
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,invRootsN,List.getElem?_map,
      List.getElem?_eq_getElem hi']
    rfl
  have hn:(nwF a).getD i 0=(vanL rootsN a).getD i 0 * invRootsN.getD i 0:=by
    rw [nwF_eq,nwFH,List.getD_eq_getElem?_getD,List.getElem?_zipWith]
    have h1:i<(vanL rootsN a).length:=by rw [vanL_length,rootsN,hl]; omega
    have h2:i < invRootsN.length:=by simp [invRootsN,rootsN,hl,hi]
    rw [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2]
    rfl
  have hr':FK.toBF64 (rootsN.getD i 0)=vanishingAt i (basisVec i):=hr i hi
  rw [hn,hinv,FK.toBF64_mul,FK.toBF64_inv,hv,hr',normVanishingAt]
theorem novN_spec (a:FK) (j:ℕ) : ∀ k,k≤20 →
    FK.toBF64 (novN (nwF a) j k) =
      ∏ i∈Finset.range k,(if j.testBit i then normVanishingAt i (FK.toBF64 a) else 1)
  | 0,_ => by simp [novN]
  | k + 1,hk => by
    rw [novN,FK.toBF64_mul,novN_spec a j k (by omega),Finset.prod_range_succ]
    congr 1
    by_cases hb:j.testBit k
    · rw [if_pos hb,if_pos hb]; exact nwF_spec a k (by omega)
    · rw [if_neg hb,if_neg hb,FK.toBF64_one]
theorem novN_eq (a:FK) (j k:ℕ) (hk:k≤20) (hj:j < 2 ^ k) :
    FK.toBF64 (novN (nwF a) j k)=novelAt j (FK.toBF64 a):=by
  rw [novN_spec a j k hk,novelAt]
  refine Finset.prod_subset (fun x hx => Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hx) (by omega))) fun i _ hni => ?_
  have hik:k≤ i:=by simpa using hni
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) hik))]
  rfl
theorem highEval_eq (κ ℓ:ℕ) (hκ:κ < 20) (hℓ:ℓ≤8) (hi:List FE2) (a:FK) :
    (Lvm6.Subfield32.Deployed.highF κ ℓ (hi.map FE2.toE2)).eval (FE2.toE2 (FE2.ofK a)) =
      FE2.toE2 (highEvalF κ ℓ hi (nwF a)):=by
  rw [toE2_ofK',Lvm6.Subfield32.Deployed.highF,Polynomial.eval_mul,Polynomial.eval_finsetSum,highEvalF,toE2_mul',
    toE2_ofK',toE2_sumR,Lvm6.Subfield32.Deployed.vanNF,eval_mapK,Lvm6.Subfield32.Whir.eval_normVanishing,nwF_spec a κ hκ]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs8:s < 2 ^ 3:=lt_of_lt_of_le (Finset.mem_range.mp hs) (le_trans hℓ (by norm_num))
  rw [Polynomial.eval_mul,Polynomial.eval_C,toE2_mul',toE2_ofK',← toE2_getD,eval_mapK,
    Lvm6.Subfield32.Whir.eval_novel,novN_eq a s 3 (by norm_num) hs8]
theorem bitsToNat_cons {n:ℕ} (b:Bool) (u:Fin n→Bool) :
    bitsToNat (Fin.cons b u:Fin (n + 1)→Bool)=b.toNat + 2 * bitsToNat u:=by
  simp only [bitsToNat,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,mul_one,
    Fin.val_succ,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring
theorem bitsToNat_zero (u:Fin 0→Bool):bitsToNat u=0:=by simp [bitsToNat]
theorem foldRowE_eq (x:FE2) : ∀ (j:ℕ) {m:ℕ} (rs:List RndF) (L:(Fin (m + j)→Bool)→E2)
    (L':ℕ→FE2),(∀ v,L v=FE2.toE2 (L' (bitsToNat v))) → ∀ u,
      Lvm6.Subfield32.Deployed.foldRowE (FE2.toE2 x) j (rs.map RndF.dec) L u=FE2.toE2 (foldRowF x j rs L' (bitsToNat u))
  | 0,_,_,_,_,h,u => h u
  | j + 1,m,rs,L,L',h,u => by
    have key : ∀ r:RndF,∀ v:Fin (m + j)→Bool,
        L (Fin.cons true v) + ((RndF.dec r).α + (RndF.dec r).β * FE2.toE2 x) * L (Fin.cons false v) =
          FE2.toE2 (L' (2 * bitsToNat v + 1) + (r.α + r.β * x) * L' (2 * bitsToNat v)):=by
      intro r v
      rw [h,h,bitsToNat_cons,bitsToNat_cons,toE2_add',toE2_mul',toE2_add',toE2_mul']
      simp only [Bool.toNat_true,Bool.toNat_false,Nat.zero_add,Nat.add_comm 1]
      rfl
    cases rs with
    | nil =>
      exact foldRowE_eq x j []
        (fun v => L (Fin.cons true v) + ((RndF.dec default).α + (RndF.dec default).β * FE2.toE2 x) *
          L (Fin.cons false v))
        (fun n => L' (2 * n + 1) + ((default:RndF).α + (default:RndF).β * x) * L' (2 * n)) (key default) u
    | cons r rs =>
      exact foldRowE_eq x j rs
        (fun v => L (Fin.cons true v) + ((RndF.dec r).α + (RndF.dec r).β * FE2.toE2 x) * L (Fin.cons false v))
        (fun n => L' (2 * n + 1) + (r.α + r.β * x) * L' (2 * n)) (key r) u
def valAtF (κ ℓ:ℕ) (rs:List RndF) (hi:List FE2) (p:ℕ) (lane:ℕ→FE2):FE2 :=
  let a:=kOfNat p
  foldRowF (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwF a)
theorem domE_eq (h:ℕ) (hh:h≤64) (x:Fin (2 ^ h)) (p:ℕ) (hp:(x:ℕ)=p) :
    Lvm6.Subfield32.Deployed.domE h hh x=FE2.toE2 (FE2.ofK (kOfNat p)):=by
  rw [toE2_ofK',toBF64_kOfNat,← hp]
  rfl
theorem valsE_eq (z:Bool) (h ℓ κ:ℕ) (hh:h≤64) (hκ:κ < 20) (hℓ:ℓ≤8) {t:ℕ}
    (rs:List RndF) (hi:List FE2) (ps:Fin t→Fin (2 ^ h)) (rows:List (List K)) (k:Fin t)
    (p:ℕ) (hp:(ps k:ℕ)=p) (lane:ℕ→FE2)
    (hl : ∀ s,Lvm6.Subfield32.Deployed.laneVal z (Lvm6.Subfield32.Deployed.rowAt rows k) s=FE2.toE2 (lane s)) :
    Lvm6.Subfield32.Deployed.valsE z h ℓ κ hh (rs.map RndF.dec) (hi.map FE2.toE2) ps rows k =
      FE2.toE2 (valAtF κ ℓ rs hi p lane):=by
  unfold Lvm6.Subfield32.Deployed.valsE
  simp only [valAtF]
  rw [domE_eq h hh (ps k) p hp,highEval_eq κ ℓ hκ hℓ,foldRowE_eq _ ℓ rs _ lane (fun v => hl _),
    bitsToNat_zero,toE2_sub']
theorem fvE_eq (z:Bool) (h ℓ:ℕ) (hh:h≤64) {t:ℕ} (rs:List RndF) (ps:Fin t→Fin (2 ^ h))
    (rows:List (List K)) (k:Fin t) (p:ℕ) (hp:(ps k:ℕ)=p) (lane:ℕ→FE2)
    (hl : ∀ s,Lvm6.Subfield32.Deployed.laneVal z (Lvm6.Subfield32.Deployed.rowAt rows k) s=FE2.toE2 (lane s)) :
    Lvm6.Subfield32.Deployed.fvE z h ℓ hh (rs.map RndF.dec) ps rows k =
      FE2.toE2 (foldRowF (FE2.ofK (kOfNat p)) ℓ rs lane 0):=by
  unfold Lvm6.Subfield32.Deployed.fvE
  rw [domE_eq h hh (ps k) p hp,foldRowE_eq _ ℓ rs _ lane (fun v => hl _),bitsToNat_zero]
theorem laneVal64_eq (z:Bool) (π:ByteArray) (r:RowsF) (k s:ℕ) :
    Lvm6.Subfield32.Deployed.laneVal z ((r.dec π).getD k []) s=FE2.toE2 (laneF64 z π r r.os[k]? s):=by
  rcases h:r.os[k]? with _ | o
  · have hrow:(r.dec π).getD k []=[]:=by
      simp [RowsF.dec,List.getD_eq_getElem?_getD,List.getElem?_map,h]
    rw [hrow]
    cases z
    · exact QuadraticAlgebra.ext rfl rfl
    · show algebraMap K E2 (([]:List K).getD (63 - s) 0)=FE2.toE2 0
      rw [List.getD_nil,map_zero]
      rfl
  · have hrow:(r.dec π).getD k []=padRowOf kOfBytes r.wd r.oc (((bl π).drop o).take r.lb):=by
      simp [RowsF.dec,List.getD_eq_getElem?_getD,List.getElem?_map,h]
    rw [hrow]
    cases z
    · exact QuadraticAlgebra.ext (toBF64_rowWordF π r o (2 * s)).symm (toBF64_rowWordF π r o (2 * s + 1)).symm
    · show algebraMap K E2 _=FE2.toE2 (FE2.ofK _)
      rw [toE2_ofK',toBF64_rowWordF]
end Lvm6.Subfield32.Fast
end
