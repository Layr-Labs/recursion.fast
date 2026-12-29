import SixCheckpointShape
import Lvm6KHead

-- SixCheckpointHead.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Six
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal
section StartB
variable {F:Type} [Field F] [Algebra K F] [CharP F 2] (h:ℕ)
def expected (I:ℕ→ℕ→KeccakState) (inst output:List F) (m l:ℕ):F :=
  if segIndexB m=5 then output.getD l 0
  else stepMleK h inst (fun w ↦ laneWord (I (segIndexB m + 1) w) l)
def OpenTrueB (I:ℕ→ℕ→KeccakState) (inst segment rx ry output:List F) (committed:F):Prop :=
  committed = ∑ m∈range 8,eqAtF segment m *
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) * expected h I inst output m l
def startDeltaB (I:ℕ→ℕ→KeccakState) (inst output:List F) (u:ℕ):F :=
  if (u / 8) % 8 < 5∧u / 64 < 5 then
    stepMleK h inst (fun w ↦ laneWord (segStateB I (u % 8) 4 w) ((u / 8) % 8 + 5 * (u / 64))) +
      expected h I inst output (u % 8) ((u / 8) % 8 + 5 * (u / 64))
  else 0
theorem claims_of_zeroOnB (I:ℕ→ℕ→KeccakState) (inst output:List F)
    (hz:ZeroOnF (startDeltaB h I inst output) [] 9) :
    (∀ m < 5,∀ l < 25,stepMleK h inst (fun w ↦ laneWord (segStateB I m 4 w) l) =
      stepMleK h inst (fun w ↦ laneWord (I (m + 1) w) l)) ∧
    (∀ l < 25,stepMleK h inst (fun w ↦ laneWord (segStateB I 5 4 w) l)=output.getD l 0):=by
  rw [zeroOnF_nil] at hz
  have lane (m l:ℕ) (hm:m < 6) (hl:l < 25) :
      stepMleK h inst (fun w ↦ laneWord (segStateB I m 4 w) l)=expected h I inst output m l:=by
    have hh:=hz (m + 8 * (l % 5 + 8 * (l / 5))) (by omega)
    rw [startDeltaB,
        show (m + 8 * (l % 5 + 8 * (l / 5))) % 8=m by omega,
        show ((m + 8 * (l % 5 + 8 * (l / 5))) / 8) % 8=l % 5 by omega,
        show (m + 8 * (l % 5 + 8 * (l / 5))) / 64=l / 5 by omega,
        show l % 5 + 5 * (l / 5)=l by omega,ite_eq_left (by omega)] at hh
    exact addF_eq_zero_iff.1 hh
  constructor
  · intro m hm l hl
    simpa [expected,segIndexB,show m < 6 by omega,show m≠5 by omega] using lane m l (by omega) hl
  · intro l hl
    simpa [expected,segIndexB] using lane 5 l (by omega) hl
theorem zeroOn_of_firstB (I:ℕ→ℕ→KeccakState) {inst segment rx ry output:List F}
    (hi:inst.length=h) (hs:segment.length=3) (hrx:rx.length=3) (hry:ry.length=3)
    (committed:F) (hopen:OpenTrueB h I inst segment rx ry output committed)
    (htrue:ClaimTrueB (statesOfB I 0) h (firstClaimB inst segment rx ry [] committed)) :
    ZeroOnF (startDeltaB h I inst output) (segment ++ rx ++ ry) 9:=by
  rw [zeroOnF_full _ (by simp [hs,hrx,hry])]
  rw [ClaimTrueB,firstClaimB_sum h I hi [] committed] at htrue
  change committed + ((eqKernelF segment).getD 5 0 + (eqKernelF segment).getD 7 0) * ([]:List F).getD 0 0=_ at htrue
  simp only [List.getD_nil,mul_zero,add_zero] at htrue
  rw [OpenTrueB] at hopen
  have hsplit : ∑ w∈range (2 ^ 9),eqAtF (segment ++ rx ++ ry) w *
        startDeltaB h I inst output w =
      ∑ m∈range 8,eqAtF segment m *
        ∑ y∈range 8,eqAtF ry y *
          ∑ x∈range 8,eqAtF rx x *
            startDeltaB h I inst output (m + 8 * (x + 8 * y)):=by
    rw [show 2 ^ 9=8 * 64 from rfl,sum_range_mulK 8 64]
    have h64 : ∀ y∈range 8,∑ v∈range 64,
        eqAtF (segment ++ rx ++ ry) (64 * y + v) * startDeltaB h I inst output (64 * y + v) =
        eqAtF ry y * ∑ x∈range 8,eqAtF rx x * ∑ m∈range 8,
          eqAtF segment m * startDeltaB h I inst output (m + 8 * (x + 8 * y)):=by
      intro y hy
      have hy':=Finset.mem_range.1 hy
      rw [show (64:ℕ)=8 * 8 from rfl,sum_range_mulK 8 8,Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx':=Finset.mem_range.1 hx
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm':=Finset.mem_range.1 hm
      have hw:64 * y + (8 * x + m)=m + 8 * (x + 8 * y):=by omega
      rw [hw,List.append_assoc,eqAtF_append,hs,eqAtF_mod segment,hs,
          show (2:ℕ) ^ 3=8 from rfl,
          show (m + 8 * (x + 8 * y)) % 8=m by omega,
          show (m + 8 * (x + 8 * y)) / 8=x + 8 * y by omega,
          eqAtF_append,hrx,eqAtF_mod rx,hrx,
          show (2:ℕ) ^ 3=8 from rfl,
          show (x + 8 * y) % 8=x by omega,show (x + 8 * y) / 8=y by omega]
      ring
    rw [Finset.sum_congr rfl h64]
    have hcomm1:(∑ y∈range 8,eqAtF ry y * ∑ x∈range 8,eqAtF rx x *
        ∑ m∈range 8,eqAtF segment m * startDeltaB h I inst output (m + 8 * (x + 8 * y))) =
        ∑ y∈range 8,∑ x∈range 8,∑ m∈range 8,
          eqAtF segment m * (eqAtF ry y * (eqAtF rx x * startDeltaB h I inst output (m + 8 * (x + 8 * y)))):=by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcomm1]
    trans (∑ y∈range 8,∑ m∈range 8,∑ x∈range 8,
        eqAtF segment m * (eqAtF ry y * (eqAtF rx x * startDeltaB h I inst output (m + 8 * (x + 8 * y)))))
    · refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum,Finset.mul_sum]
  have hxy : ∀ m < 8,
      ∑ y∈range 8,eqAtF ry y * ∑ x∈range 8,eqAtF rx x *
        startDeltaB h I inst output (m + 8 * (x + 8 * y)) =
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        startDeltaB h I inst output (m + 8 * (l % 5 + 8 * (l / 5))):=by
    intro m hm
    rw [show (8:ℕ)=5 + 3 from rfl,Finset.sum_range_add]
    have hy0 : ∑ y∈range 3,eqAtF ry (5 + y) * ∑ x∈range (5 + 3),eqAtF rx x *
        startDeltaB h I inst output (m + 8 * (x + 8 * (5 + y)))=0:=by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hx0 : ∑ x∈range (5 + 3),eqAtF rx x *
          startDeltaB h I inst output (m + 8 * (x + 8 * (5 + y)))=0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx':=Finset.mem_range.1 hx
          rw [startDeltaB,ite_eq_right (by omega),mul_zero]
      rw [hx0,mul_zero]
    rw [hy0,add_zero,show (25:ℕ)=5 * 5 from rfl,sum_range_mulK 5 5]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy':=Finset.mem_range.1 hy
    rw [Finset.sum_range_add]
    have hx0 : ∑ x∈range 3,eqAtF rx (5 + x) *
        startDeltaB h I inst output (m + 8 * (5 + x + 8 * y))=0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx':=Finset.mem_range.1 hx
        rw [startDeltaB,ite_eq_right (by omega),mul_zero]
    rw [hx0,add_zero,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx':=Finset.mem_range.1 hx
    rw [show (5 * y + x) % 5=x by omega,show (5 * y + x) / 5=y by omega]
    ring
  have splitLane (m:ℕ) (hm:m < 8) :
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        startDeltaB h I inst output (m + 8 * (l % 5 + 8 * (l / 5))) =
      (∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) *
        stepMleK h inst (fun w ↦ laneWord (segStateB I m 4 w) l)) +
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) * expected h I inst output m l:=by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl:=Finset.mem_range.1 hl'
    rw [startDeltaB,
        show (m + 8 * (l % 5 + 8 * (l / 5))) % 8=m by omega,
        show ((m + 8 * (l % 5 + 8 * (l / 5))) / 8) % 8=l % 5 by omega,
        show (m + 8 * (l % 5 + 8 * (l / 5))) / 64=l / 5 by omega,
        show l % 5 + 5 * (l / 5)=l by omega,ite_eq_left (by omega),mul_add]
  rw [hsplit]
  simp_rw [Finset.sum_congr rfl (fun m (hm:m∈range 8) ↦
    congrArg (eqAtF segment m * ·) ((hxy m (Finset.mem_range.1 hm)).trans (splitLane m (Finset.mem_range.1 hm))))]
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [← htrue,← hopen,CharTwo.add_self_eq_zero]
end StartB
end Lvm6.KBB.Six
end

-- SixCheckpointOpening.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Six
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Finset
theorem sum_padded {F:Type} [CommSemiring F] (w v:ℕ→F) :
    ∑ m∈range 8,w m * v (segIndexB m) =
      (∑ m∈range 4,w m * v m) + (w 4 + w 6) * v 4 + (w 5 + w 7) * v 5:=by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  norm_num [segIndexB]
  ring
def checkpoint {F:Type} [Field F] [Algebra K F] (h:ℕ)
    (col:ℕ→K) (Y:ℕ→ℕ→K) (inst:List F) (s l:ℕ):F :=
  if s=5 then stepMleK h inst (Y l)
  else stepMleK h inst (fun x ↦ col (x + 2 ^ h * (25 * (s + 1) + l)))
def laneMix {F:Type} [Field F] [Algebra K F] (rx ry:List F) (lane:ℕ→F):F :=
  ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) * lane l
def midSum {F:Type} [Field F] [Algebra K F] (h:ℕ)
    (col:ℕ→K) (Y:ℕ→ℕ→K) (inst segment rx ry:List F):F :=
  let v:=fun s ↦ laneMix rx ry (checkpoint h col Y inst s)
  let w:=eqAtF segment
  (∑ m∈range 4,w m * v m) + (w 4 + w 6) * v 4 + (w 5 + w 7) * v 5
theorem openTrue_iff_midSum {F:Type} [Field F] [Algebra K F] [CharP F 2] (h:ℕ)
    (I:ℕ→ℕ→KeccakState) (col:ℕ→K) (Y:ℕ→ℕ→K)
    (inst segment rx ry output:List F) (committed:F)
    (hI : ∀ s < 5,∀ x < 2 ^ h,∀ l < 25,
      laneWord (I (s + 1) x) l=col (x + 2 ^ h * (25 * (s + 1) + l)))
    (hY : ∀ l < 25,output.getD l 0=stepMleK h inst (Y l)) :
    OpenTrueB h I inst segment rx ry output committed ↔
      committed=midSum h col Y inst segment rx ry:=by
  have lane (m l:ℕ) (hl:l < 25) :
      expected h I inst output m l=checkpoint h col Y inst (segIndexB m) l:=by
    unfold expected checkpoint
    split
    · exact hY l hl
    · have hlt:segIndexB m < 5:=by have:=segIndexB_lt m; omega
      exact Finset.sum_congr rfl fun x hx ↦ by beta_reduce; rw [hI _ hlt x (Finset.mem_range.mp hx) l hl]
  have lanes (m:ℕ) :
      ∑ l∈range 25,(eqAtF rx (l % 5) * eqAtF ry (l / 5)) * expected h I inst output m l =
        laneMix rx ry (checkpoint h col Y inst (segIndexB m)) :=
    Finset.sum_congr rfl fun l hl ↦ congrArg (_ * ·) (lane m l (Finset.mem_range.mp hl))
  unfold OpenTrueB midSum
  simp_rw [lanes]
  rw [sum_padded (eqAtF segment) (fun s ↦ laneMix rx ry (checkpoint h col Y inst s))]
theorem openTrue_physical {F:Type} [Field F] [Algebra K F] [CharP F 2] (h:ℕ)
    (col:ℕ→K) (Y:ℕ→ℕ→K) (inst segment rx ry:List F) (committed:F) :
    OpenTrueB h (LeanVM.Protocol.KeccakGkr.inState h col) inst segment rx ry
      ((List.range 25).map (fun l ↦ stepMleK h inst (Y l))) committed ↔
      committed=midSum h col Y inst segment rx ry:=by
  apply openTrue_iff_midSum
  · intro s _ x _ l hl
    exact LeanVM.Protocol.KeccakGkr.laneWord_inState h col (s + 1) x hl
  · intro l hl
    rw [List.getD_eq_getElem _ _ (by simp [hl])]
    simp
end Lvm6.KBB.Six
end
