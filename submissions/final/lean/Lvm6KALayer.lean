import Lvm6KMultiShapeB
set_option autoImplicit false
namespace Lvm6.KBB
open LeanVM.Protocol.KeccakGkr (States Lb)
open Lvm.E2V
open Finset
local notation "kAlong" => LeanVM.Protocol.Verifier.keccakAlong
section Tables
variable {F:Type} [Field F]
def aW (w:List F) (x y z:ℕ):F:=w.getD (64 * (x + 5 * y) + z) 0
def aT (t:ℕ→F) (x y z:ℕ):F:=t (64 * (x + 5 * y) + z)
abbrev aSlot (h' y z:ℕ):ℕ:=320 * h' + 64 * y + z
def aRowB (w:List F) (t:ℕ→F) (h' y z:ℕ):F :=
  match h' with
  | 0 => aW w 4 y z * aT t 1 y z
  | 1 => aW w 0 y z * aT t 1 y z + aW w 1 y z * aT t 3 y z
  | _ => aW w 2 y z * aT t 3 y z + aW w 3 y z * aT t 0 y z
def aLin (w:List F) (t:ℕ→F):F :=
  ∑ y∈range 5,∑ z∈range 64,∑ x∈range 5,(aW w x y z + aW w ((x + 3) % 5) y z) * aT t x y z
def aTabA (t:ℕ→F) (s:ℕ):F :=
  if s < 960 then aT t (2 * (s / 320)) (s % 320 / 64) (s % 64) else if s=960 then 1 else 0
def aTabB (w:List F) (t:ℕ→F) (s:ℕ):F :=
  if s < 960 then aRowB w t (s / 320) (s % 320 / 64) (s % 64) else if s=960 then aLin w t else 0
def aMle (tab:ℕ→F) (hf:ℕ) (p:List F):F :=
  ∑ u∈range 512,eqAtF p u * tab (512 * hf + u)
def aC1 (p:List F):F:=eqAtF p 448
def aSumPair (A B:ℕ→F) (pt:List F):F :=
  ∑ hf∈range 2,aMle A hf pt * aMle B hf pt
def FXA (A B:ℕ→F) (acc:List F):F :=
  cubeSumF (aSumPair A B) 9 acc
end Tables
section Functional
variable {F:Type} [Field F]
def aE (p:List F) (h' y z:ℕ):F:=eqAtF p (aSlot h' y z % 512)
def aCm (m0 m1:F) (h' y:ℕ):F:=if 512≤320 * h' + 64 * y then m1 else m0
def aCb (beta:F) (h' y:ℕ):F:=if 512≤320 * h' + 64 * y then beta ^ 2 else beta
def aCol (w p:List F) (m0 m1 beta:F) (x y z:ℕ):F :=
  let lam:=m1 * aC1 p
  match x with
  | 0 => aCb beta 0 y * aE p 0 y z + aCm m0 m1 2 y * aE p 2 y z * aW w 3 y z +
      lam * (aW w 0 y z + aW w 3 y z)
  | 1 => aCm m0 m1 0 y * aE p 0 y z * aW w 4 y z + aCm m0 m1 1 y * aE p 1 y z * aW w 0 y z +
      lam * (aW w 1 y z + aW w 4 y z)
  | 2 => aCb beta 1 y * aE p 1 y z + lam * (aW w 2 y z + aW w 0 y z)
  | 3 => aCm m0 m1 1 y * aE p 1 y z * aW w 1 y z + aCm m0 m1 2 y * aE p 2 y z * aW w 2 y z +
      lam * (aW w 3 y z + aW w 1 y z)
  | _ => aCb beta 2 y * aE p 2 y z + lam * (aW w 4 y z + aW w 2 y z)
def aFunctional (w p:List F) (m0 m1 beta:F):List F :=
  (List.range 1600).map fun j ↦ aCol w p m0 m1 beta (j / 64 % 5) (j / 64 / 5) (j % 64)
end Functional
section Helpers
variable {F:Type} [Field F]
theorem sum_slots {M:Type*} [AddCommMonoid M] (G:ℕ→M) :
    ∑ s∈range 1024,G s =
      ∑ y∈range 5,∑ z∈range 64,(G (aSlot 0 y z) + G (aSlot 1 y z) + G (aSlot 2 y z)) +
        G 960 + ∑ k∈range 63,G (961 + k):=by
  have h1 : ∑ s∈range 1024,G s = ∑ s∈range 960,G s + (G 960 + ∑ k∈range 63,G (961 + k)):=by
    rw [show (1024:ℕ)=960 + (1 + 63) from rfl,Finset.sum_range_add,Finset.sum_range_add,
      Finset.sum_range_one]
    simp only [Nat.add_zero,show ∀ k,960 + (1 + k)=961 + k from fun k ↦ by omega]
  have h2 : ∑ s∈range 960,G s =
      ∑ y∈range 5,∑ z∈range 64,∑ i∈range 3,G (aSlot i y z):=by
    rw [show (960:ℕ)=3 * (5 * 64) from rfl,sum_range_mulK 3 (5 * 64)]
    simp only [sum_range_mulK 5 64]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aSlot,Nat.add_assoc]
  have h3 : ∀ y z,∑ i∈range 3,G (aSlot i y z)=G (aSlot 0 y z) + G (aSlot 1 y z) + G (aSlot 2 y z) :=
    fun y z ↦ by rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  rw [h1,h2,Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ h3 y z,add_assoc]
theorem aSlot_facts {h' y z:ℕ} (hh:h' < 3) (hy:y < 5) (hz:z < 64) :
    aSlot h' y z < 960∧aSlot h' y z / 320=h'∧aSlot h' y z % 320 / 64=y∧aSlot h' y z % 64=z:=by
  unfold aSlot; omega
theorem aTabA_slot (t:ℕ→F) {h' y z:ℕ} (hh:h' < 3) (hy:y < 5) (hz:z < 64) :
    aTabA t (aSlot h' y z)=aT t (2 * h') y z:=by
  obtain ⟨h1,h2,h3,h4⟩:=aSlot_facts hh hy hz
  rw [aTabA,ite_eq_left h1,h2,h3,h4]
theorem aTabB_slot (w:List F) (t:ℕ→F) {h' y z:ℕ} (hh:h' < 3) (hy:y < 5) (hz:z < 64) :
    aTabB w t (aSlot h' y z)=aRowB w t h' y z:=by
  obtain ⟨h1,h2,h3,h4⟩:=aSlot_facts hh hy hz
  rw [aTabB,ite_eq_left h1,h2,h3,h4]
theorem aTabA_960 (t:ℕ→F):aTabA t 960=1:=by simp [aTabA]
theorem aTabB_960 (w:List F) (t:ℕ→F):aTabB w t 960=aLin w t:=by simp [aTabB]
theorem aTabA_pad (t:ℕ→F) (k:ℕ):aTabA t (961 + k)=0:=by
  rw [aTabA,ite_eq_right (by omega),ite_eq_right (by omega)]
theorem aTabB_pad (w:List F) (t:ℕ→F) (k:ℕ):aTabB w t (961 + k)=0:=by
  rw [aTabB,ite_eq_right (by omega),ite_eq_right (by omega)]
theorem sum_halves {M:Type*} [AddCommMonoid M] (G:ℕ→M) :
    ∑ s∈range 1024,G s = ∑ u∈range 512,G u + ∑ u∈range 512,G (512 + u):=by
  rw [show (1024:ℕ)=512 + 512 from rfl,Finset.sum_range_add]
theorem aFunctional_getD (w p:List F) (m0 m1 beta:F) {x y z:ℕ} (hx:x < 5) (hy:y < 5)
    (hz:z < 64) :
    (aFunctional w p m0 m1 beta).getD (64 * (x + 5 * y) + z) 0=aCol w p m0 m1 beta x y z:=by
  have hj:64 * (x + 5 * y) + z < 1600:=by omega
  rw [aFunctional,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj]
  simp only [Option.map_some,Option.getD_some,show (64 * (x + 5 * y) + z) / 64 % 5=x by omega,
    show (64 * (x + 5 * y) + z) / 64 / 5=y by omega,show (64 * (x + 5 * y) + z) % 64=z by omega]
theorem aHalf_ite {α:Type*} (a b:α) {h' y z:ℕ} (hz:z < 64) :
    (if aSlot h' y z < 512 then a else b)=if 512≤320 * h' + 64 * y then b else a:=by
  by_cases hc:512≤320 * h' + 64 * y
  · rw [ite_eq_right (by unfold aSlot; omega),ite_eq_left hc]
  · rw [ite_eq_left (by unfold aSlot; omega),ite_eq_right hc]
end Helpers
section Identities
variable {F:Type} [Field F]
theorem aSlot_sum (w:List F) (t:ℕ→F) :
    ∑ s∈range 1024,aTabA t s * aTabB w t s =
      ∑ j∈range 1600,w.getD j 0 * (t j + (1 + t (kAlong j 1)) * t (kAlong j 2)):=by
  rw [sum_slots,sum1600_xyz,aTabA_960,aTabB_960,one_mul]
  simp only [aTabA_pad,aTabB_pad,zero_mul,Finset.sum_const_zero,add_zero]
  rw [aLin,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hy':=Finset.mem_range.1 hy
  have hz':=Finset.mem_range.1 hz
  have hx : ∀ x∈range 5,w.getD (64 * (x + 5 * y) + z) 0 *
      (t (64 * (x + 5 * y) + z) + (1 + t (kAlong (64 * (x + 5 * y) + z) 1)) *
        t (kAlong (64 * (x + 5 * y) + z) 2)) =
      aW w x y z * (aT t x y z + (1 + aT t ((x + 1) % 5) y z) * aT t ((x + 2) % 5) y z):=by
    intro x hx
    have hx':=Finset.mem_range.1 hx
    rw [kAlong_xyz hx' hz',kAlong_xyz hx' hz']
    rfl
  rw [Finset.sum_congr rfl hx,aTabA_slot t (by norm_num) hy' hz',aTabB_slot w t (by norm_num) hy' hz',
    aTabA_slot t (by norm_num) hy' hz',aTabB_slot w t (by norm_num) hy' hz',
    aTabA_slot t (by norm_num) hy' hz',aTabB_slot w t (by norm_num) hy' hz']
  simp only [aRowB,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd,Nat.reduceMod,
    Nat.reduceMul]
  ring
theorem aFun_pullback (w p:List F) (t:ℕ→F) (m0 m1 beta:F) :
    ∑ j∈range 1600,(aFunctional w p m0 m1 beta).getD j 0 * t j =
      m0 * aMle (aTabB w t) 0 p + m1 * aMle (aTabB w t) 1 p +
        beta * aMle (aTabA t) 0 p + beta ^ 2 * (aMle (aTabA t) 1 p - aC1 p):=by
  let G:ℕ→F:=fun s ↦ (if s < 512 then m0 else m1) * eqAtF p (s % 512) * aTabB w t s +
    (if s < 512 then beta else beta ^ 2) * eqAtF p (s % 512) * aTabA t s
  have hR:m0 * aMle (aTabB w t) 0 p + m1 * aMle (aTabB w t) 1 p +
      beta * aMle (aTabA t) 0 p + beta ^ 2 * aMle (aTabA t) 1 p = ∑ s∈range 1024,G s:=by
    rw [sum_halves]
    have h0 : ∀ u∈range 512,G u=m0 * (eqAtF p u * aTabB w t u) + beta * (eqAtF p u * aTabA t u):=by
      intro u hu
      have hu':=Finset.mem_range.1 hu
      simp only [G,ite_eq_left hu',Nat.mod_eq_of_lt hu']
      ring
    have h1 : ∀ u∈range 512,G (512 + u) =
        m1 * (eqAtF p u * aTabB w t (512 + u)) + beta ^ 2 * (eqAtF p u * aTabA t (512 + u)):=by
      intro u hu
      have hu':=Finset.mem_range.1 hu
      simp only [G,ite_eq_right (show ¬ 512 + u < 512 by omega),
        show (512 + u) % 512=u by omega]
      ring
    rw [Finset.sum_congr rfl h0,Finset.sum_congr rfl h1,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
    simp only [aMle,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    ring
  have hR':m0 * aMle (aTabB w t) 0 p + m1 * aMle (aTabB w t) 1 p +
      beta * aMle (aTabA t) 0 p + beta ^ 2 * (aMle (aTabA t) 1 p - aC1 p) =
      ∑ s∈range 1024,G s - beta ^ 2 * aC1 p:=by
    rw [← hR]; ring
  have g960:G 960=m1 * aC1 p * aLin w t + beta ^ 2 * aC1 p:=by
    simp only [G,ite_eq_right (show ¬ (960:ℕ) < 512 by norm_num),aTabA_960,aTabB_960,aC1,
      show (960:ℕ) % 512=448 from rfl]
    ring
  have gpad : ∀ k,G (961 + k)=0:=fun k ↦ by simp only [G,aTabA_pad,aTabB_pad]; ring
  have gslot : ∀ h' y z,h' < 3→y < 5→z < 64→G (aSlot h' y z) =
      aCm m0 m1 h' y * aE p h' y z * aRowB w t h' y z + aCb beta h' y * aE p h' y z * aT t (2 * h') y z:=by
    intro h' y z hh hy hz
    simp only [G,aTabA_slot t hh hy hz,aTabB_slot w t hh hy hz,aHalf_ite _ _ hz,aCm,aCb,aE]
  rw [hR',sum_slots]
  simp only [gpad,Finset.sum_const_zero,add_zero,g960]
  suffices key : ∑ j∈range 1600,(aFunctional w p m0 m1 beta).getD j 0 * t j =
      ∑ y∈range 5,∑ z∈range 64,(G (aSlot 0 y z) + G (aSlot 1 y z) + G (aSlot 2 y z)) +
        m1 * aC1 p * aLin w t by rw [key]; ring
  rw [aLin,Finset.mul_sum,← Finset.sum_add_distrib,sum1600_xyz]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hy':=Finset.mem_range.1 hy
  have hz':=Finset.mem_range.1 hz
  have hx : ∀ x∈range 5,(aFunctional w p m0 m1 beta).getD (64 * (x + 5 * y) + z) 0 *
      t (64 * (x + 5 * y) + z)=aCol w p m0 m1 beta x y z * aT t x y z:=fun x hx ↦ by
    rw [aFunctional_getD w p m0 m1 beta (Finset.mem_range.1 hx) hy' hz']; rfl
  rw [Finset.sum_congr rfl hx,gslot 0 y z (by norm_num) hy' hz',gslot 1 y z (by norm_num) hy' hz',
    gslot 2 y z (by norm_num) hy' hz',Finset.mul_sum]
  simp only [aCol,aRowB,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd,
    Nat.reduceMod,Nat.reduceMul]
  ring
theorem FXA_plain {β:Type} (A B:β→ℕ→F) :
    PlainFamilyF (fun q acc ↦ FXA (A q) (B q) acc) 2 9 :=
  cube_plainFamilyF (fun q pt ↦ aSumPair (A q) (B q) pt) 9 fun q pre post ↦ by
    unfold aSumPair aMle
    exact PolyLEF.sum _ fun hf _ ↦ polyLEF_mle_mul (fun u ↦ A q (512 * hf + u))
      (fun u ↦ B q (512 * hf + u)) 512 512 pre post
theorem FXA_full (A B:ℕ→F) {acc:List F} (h:acc.length=9) :
    FXA A B acc=aSumPair A B acc :=
  cubeSumF_full _ h
theorem FXA_nil [CharP F 2] (A B:ℕ→F):FXA A B [] = ∑ s∈range 1024,A s * B s:=by
  have hm : ∀ (tab:ℕ→F) (hf u:ℕ),u < 2 ^ 9→aMle tab hf (bitsF u 9)=tab (512 * hf + u) :=
    fun tab hf _ hu ↦ sum_eqAtF_bitsF (m:=9) hu (fun v ↦ tab (512 * hf + v))
  rw [FXA,cubeSumF_nil,sum_halves]
  rw [Finset.sum_congr rfl fun u hu ↦ by
    rw [aSumPair,Finset.sum_range_succ,Finset.sum_range_one,hm A 0 u (Finset.mem_range.1 hu),
      hm B 0 u (Finset.mem_range.1 hu),hm A 1 u (Finset.mem_range.1 hu),hm B 1 u (Finset.mem_range.1 hu)]]
  rw [Finset.sum_add_distrib]
  simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one]
  rfl
theorem FXA_nil_gtB [CharP F 2] (T:States) (h:ℕ) (w c:List F) :
    FXA (aTabA fun j ↦ ShatB T h j c) (aTabB w fun j ↦ ShatB T h j c) []=gtB T h w c:=by
  rw [FXA_nil,aSlot_sum]
  rfl
theorem aFun_claimSumB [CharP F 2] (T:States) (h:ℕ) (c w p:List F) (m0 m1 beta:F) :
    claimSumB T h c (linearTransposeF (aFunctional w p m0 m1 beta)) =
      m0 * aMle (aTabB w fun j ↦ ShatB T h j c) 0 p + m1 * aMle (aTabB w fun j ↦ ShatB T h j c) 1 p +
        beta * aMle (aTabA fun j ↦ ShatB T h j c) 0 p +
          beta ^ 2 * (aMle (aTabA fun j ↦ ShatB T h j c) 1 p - aC1 p):=by
  have step1 : ∑ j∈range 1600,(aFunctional w p m0 m1 beta).getD j 0 * ShatB T h j c =
      ∑ z∈range (2 ^ (h + 3)),eqAtF c z *
        ∑ j∈range 1600,(aFunctional w p m0 m1 beta).getD j 0 *
          bitF (Lb (T (z / 2 ^ h) (z % 2 ^ h)) j):=by
    simp only [ShatB,Shat0B,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hp:=aFun_pullback w p (fun j ↦ ShatB T h j c) m0 m1 beta
  rw [← hp,step1,claimSumB]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _) ?_
  exact (transpose_bitsF (aFunctional w p m0 m1 beta) (T (z / 2 ^ h) (z % 2 ^ h))).symm
theorem aPivot_ne {v m0 m1 a0 a1 b0 b1 c:F} (hv:v≠a0 * b0 + a1 * b1) :
    ¬ (v=m0 * b0 + m1 * b1∧m0=a0∧m1 - c=a1 - c):=by
  rintro ⟨h1,h2,h3⟩
  rw [sub_left_inj] at h3
  exact hv (by rw [h1,h2,h3])
end Identities
namespace ACtl
abbrev FC:Type:=ZMod 65537
local instance:Fact (Nat.Prime 65537):=⟨by norm_num⟩
def tC (j:ℕ):FC:=((j * j + 7 * j + 3) % 65537:ℕ)
def wC:List FC:=(List.range 1600).map fun j ↦ (((3 * j + 1) * (j + 5)) % 65537:ℕ)
def pC:List FC:=[3,5,7,11,13,17,19,23,29]
def chiSumC:FC := ∑ j∈range 1600,wC.getD j 0 * (tC j + (1 + tC (kAlong j 1)) * tC (kAlong j 2))
theorem getD_range_map {α:Type} (g:ℕ→α) (n j:ℕ) (d:α) :
    ((List.range n).map g).getD j d=if j < n then g j else d:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl
theorem kfix_aMle_fold {F:Type} [Field F] (tab:ℕ→F) (hf:ℕ) (p:List F) (hp:p.length=9) :
    aMle tab hf p=multilinearEvalF ((List.range 512).map fun u ↦ tab (512 * hf + u)) p:=by
  rw [multilinearEvalF_eq p _ (by simp [hp]),hp,aMle]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [getD_range_map,ite_eq_left (by simpa using hu)]
theorem kfix_noLin {F:Type} [Field F] (w:List F) (t:ℕ→F) (h:aLin w t≠0) :
    ∑ s∈range 1024,aTabA t s * (if s=960 then 0 else aTabB w t s) ≠
      ∑ j∈range 1600,w.getD j 0 * (t j + (1 + t (kAlong j 1)) * t (kAlong j 2)):=by
  have hsplit : ∀ s∈range 1024,aTabA t s * (if s=960 then 0 else aTabB w t s) =
      aTabA t s * aTabB w t s - if s=960 then aTabA t s * aTabB w t s else 0:=fun s _ ↦ by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hsplit,Finset.sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left (by simp),
    aSlot_sum,aTabA_960,aTabB_960,one_mul]
  intro h'
  exact h (by linear_combination -h')
theorem kfix_pull_no_c1 {F:Type} [Field F] (w p:List F) (t:ℕ→F) (m0 m1 beta:F)
    (h:beta ^ 2 * aC1 p≠0) :
    ∑ j∈range 1600,(aFunctional w p m0 m1 beta).getD j 0 * t j ≠
      m0 * aMle (aTabB w t) 0 p + m1 * aMle (aTabB w t) 1 p + beta * aMle (aTabA t) 0 p +
        beta ^ 2 * aMle (aTabA t) 1 p:=by
  rw [aFun_pullback]
  intro h'
  exact h (by linear_combination -h')
theorem kfix_pull_swap {F:Type} [Field F] (w p:List F) (t:ℕ→F) (m0 m1 beta:F) (hm:m0≠m1)
    (hb:aMle (aTabB w t) 0 p≠aMle (aTabB w t) 1 p) :
    ∑ j∈range 1600,(aFunctional w p m1 m0 beta).getD j 0 * t j ≠
      m0 * aMle (aTabB w t) 0 p + m1 * aMle (aTabB w t) 1 p + beta * aMle (aTabA t) 0 p +
        beta ^ 2 * (aMle (aTabA t) 1 p - aC1 p):=by
  rw [aFun_pullback]
  intro h'
  have h0:(m1 - m0) * (aMle (aTabB w t) 0 p - aMle (aTabB w t) 1 p)=0:=by linear_combination h'
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact hm (sub_eq_zero.1 h1).symm
  · exact hb (sub_eq_zero.1 h1)
theorem kfix_FXA_half {F:Type} [Field F] (A B:ℕ→F) (acc:List F) (h9:acc.length=9)
    (h:aMle A 1 acc * aMle B 1 acc≠0):FXA A B acc≠aMle A 0 acc * aMle B 0 acc:=by
  rw [FXA_full A B h9,aSumPair,Finset.sum_range_succ,Finset.sum_range_one]
  intro h'
  exact h (by linear_combination h')
theorem kfix_badCover {F:Type} [Field F] (w:List F) (t:ℕ→F)
    (h : ∑ s∈range 960,(aT t ((2 * (s / 320) + 1) % 5) (s % 320 / 64) (s % 64) - aTabA t s) * aTabB w t s≠0) :
    ∑ s∈range 1024,(if s < 960 then aT t ((2 * (s / 320) + 1) % 5) (s % 320 / 64) (s % 64)
      else aTabA t s) * aTabB w t s ≠
      ∑ j∈range 1600,w.getD j 0 * (t j + (1 + t (kAlong j 1)) * t (kAlong j 2)):=by
  rw [← aSlot_sum]
  intro heq
  apply h
  have h1 : ∑ s∈range 1024,((if s < 960 then aT t ((2 * (s / 320) + 1) % 5) (s % 320 / 64) (s % 64)
      else aTabA t s) - aTabA t s) * aTabB w t s=0:=by
    simp only [sub_mul,Finset.sum_sub_distrib,heq,sub_self]
  rw [show (1024:ℕ)=960 + 64 from rfl,Finset.sum_range_add] at h1
  rw [Finset.sum_eq_zero (s:=range 64) fun x _ ↦ by rw [ite_eq_right (by omega),sub_self,zero_mul],
    add_zero] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [ite_eq_left (Finset.mem_range.1 hs)]
set_option maxRecDepth 24000 in
theorem aSlot_sum_ctl :
    ∑ s∈range 1024,aTabA tC s * aTabB wC tC s=chiSumC∧chiSumC≠0:=by
  refine ⟨aSlot_sum wC tC,?_⟩
  simp only [chiSumC,wC,getD_range_map]
  decide +kernel
set_option maxRecDepth 24000 in
theorem aSlot_sum_no_lin_ctl :
    ∑ s∈range 1024,aTabA tC s * (if s=960 then 0 else aTabB wC tC s)≠chiSumC :=
  kfix_noLin wC tC (by simp only [aLin,aW,wC,getD_range_map]; decide +kernel)
set_option maxRecDepth 24000 in
theorem aSlot_sum_bad_cover_ctl :
    ∑ s∈range 1024,(if s < 960 then aT tC ((2 * (s / 320) + 1) % 5) (s % 320 / 64) (s % 64)
      else aTabA tC s) * aTabB wC tC s≠chiSumC :=
  kfix_badCover wC tC (by simp only [aTabA,aTabB,aRowB,aW,wC,getD_range_map]; decide +kernel)
def pivotC:FC :=
  2 * aMle (aTabB wC tC) 0 pC + 3 * aMle (aTabB wC tC) 1 pC + 5 * aMle (aTabA tC) 0 pC +
    5 ^ 2 * (aMle (aTabA tC) 1 pC - aC1 pC)
set_option maxRecDepth 24000 in
theorem aFun_pullback_ctl :
    ∑ j∈range 1600,(aFunctional wC pC 2 3 5).getD j 0 * tC j=pivotC∧pivotC≠0:=by
  refine ⟨aFun_pullback wC pC tC 2 3 5,?_⟩
  simp only [pivotC,kfix_aMle_fold (p:=pC) (hp:=rfl),aTabB,aRowB,aLin,aW,wC,getD_range_map]
  decide +kernel
set_option maxRecDepth 24000 in
theorem aFun_pullback_no_c1_ctl :
    ∑ j∈range 1600,(aFunctional wC pC 2 3 5).getD j 0 * tC j ≠
      2 * aMle (aTabB wC tC) 0 pC + 3 * aMle (aTabB wC tC) 1 pC + 5 * aMle (aTabA tC) 0 pC +
        5 ^ 2 * aMle (aTabA tC) 1 pC :=
  kfix_pull_no_c1 wC pC tC 2 3 5 (by decide +kernel)
set_option maxRecDepth 24000 in
theorem aFun_pullback_swap_ctl :
    ∑ j∈range 1600,(aFunctional wC pC 3 2 5).getD j 0 * tC j≠pivotC :=
  kfix_pull_swap wC pC tC 2 3 5 (by decide +kernel) (by
    simp only [kfix_aMle_fold (p:=pC) (hp:=rfl),aTabB,aRowB,aLin,aW,wC,getD_range_map]
    decide +kernel)
theorem aHalf_ctl :
    aCm (0:FC) 1 1 2=0∧aCm (0:FC) 1 1 3=1∧aCm (0:FC) 1 0 4=0∧aCm (0:FC) 1 2 0=1 ∧
      aCb (5:FC) 1 2=5∧aCb (5:FC) 1 3=25:=by
  decide +kernel
theorem aHalf_bad_ctl:aCm (0:FC) 1 1 2≠1:=by decide +kernel
theorem aC1_ctl:aC1 (bitsF 448 9:List FC)=1∧aC1 (bitsF 64 9:List FC)=0:=by decide +kernel
theorem aC1_bad_ctl:aC1 (bitsF 449 9:List FC)≠1:=by decide +kernel
def aC (s:ℕ):FC:=tC (s + 11)
def bC (s:ℕ):FC:=tC (3 * s + 1)
def accC:List FC:=[2,9,4,6,8,10,12,14]
set_option maxRecDepth 24000 in
theorem FXA_ctl :
    FXA aC bC accC=FXA aC bC (accC ++ [0]) + FXA aC bC (accC ++ [1]) ∧
      FXA aC bC (accC ++ [7])=aSumPair aC bC (accC ++ [7])∧aSumPair aC bC (accC ++ [7])≠0:=by
  refine ⟨(FXA_plain (fun _:Unit ↦ aC) (fun _ ↦ bC) () accC (by decide)).2,FXA_full aC bC rfl,?_⟩
  simp only [aSumPair,kfix_aMle_fold (p:=accC ++ [7]) (hp:=rfl)]
  decide +kernel
set_option maxRecDepth 24000 in
theorem FXA_half_ctl :
    FXA aC bC (accC ++ [7])≠aMle aC 0 (accC ++ [7]) * aMle bC 0 (accC ++ [7]) :=
  kfix_FXA_half aC bC _ rfl (by
    simp only [kfix_aMle_fold (p:=accC ++ [7]) (hp:=rfl)]
    decide +kernel)
end ACtl
end Lvm6.KBB
