import PrivateWords
import EndpointBatch
section ScopePrivateBatch

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters RecursionFast Lvm Lvm.E2V Lvm.E2T Lvm.QSig Lvm.KSponge Lvm6 Lvm6.Inner4Ary.Ty2
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Packed674.Unified.Terminal Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra
open Lvm.Typed Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks leftBlocks rightBlocks phi digWordK

def groupValues (p : HiddenEnd) (z : Nat → K) :=
  values z leftBlocks (p.weights.take 15) (p.point.take 23) ++
  values z rightBlocks (p.weights.drop 15) p.ry

theorem group_count (p : HiddenEnd) (z : Nat → K) : (groupValues p z).length = 6 := by
  have n (ds : List Block) (b r : List E2) : (values z ds b r).length = ds.length := by
    induction ds generalizing b r with
    | nil => rfl
    | cons d ds ih => rw [values,List.length_cons,ih,List.length_cons]
  rw [groupValues,List.length_append,n,n,← List.length_append,leftBlocks,rightBlocks,List.take_append_drop]
  have h := congrArg List.length physical_layout.1
  rw [List.length_map] at h
  exact h

def correction (p : HiddenEnd) :=
  Packed674.Columns14.Internal.Algebra.factor (bitsF 0 23) (p.weights.take 15) (p.point.take 23) *
  Packed674.Columns14.Internal.Algebra.factor (bitsF 0 21) (p.weights.drop 15) p.ry

def residual (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (scalar : E2) (i : Nat) : E2 :=
  let z := Placement.view s (publicWords x)
  if i = 0 then scalar
  else if i = 1 then p.last - (p.groups.prod * phi x p.point + correction p * (acc z).2)
  else if i < 8 then p.groups.getD (i-2) 0 - (groupValues p z).getD (i-2) 0
  else algebraMap K E2 (Placement.Y s 2501 (i-8)) -
    algebraMap K E2 (digWordK stmt (i-8)).toBF64

theorem digest_eq (s : Stack) (stmt : Digest)
    (h : ∀ l < 4, Placement.Y s 2501 l = (digWordK stmt l).toBF64) :
    stmt = stDigest (Placement.st s 2501) := by
  let v := fun i => digWordK stmt i
  have a : digAt v 0 = stmt := by
    apply digAt_of_digWordK
    intro l _
    simp [v]
  rw [← a]
  apply Lvm6.QK.W.digAt_of_cells6 (Yt := Placement.Y s) (i := 2501)
  intro l hl
  simp [h l hl,v]

theorem residual_sound (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (scalar : E2)
    (n : p.groups.length = 6) (h : ∀ i < 12, residual p x stmt s scalar i = 0) :
    scalar = 0 ∧ opened p (Placement.view s (publicWords x)) (phi x)
      (acc (Placement.view s (publicWords x))).2 ∧ stmt = stDigest (Placement.st s 2501) := by
  refine ⟨h 0 (by decide),⟨?_,sub_eq_zero.mp (h 1 (by decide))⟩,digest_eq s stmt ?_⟩
  · let z := Placement.view s (publicWords x)
    change p.groups = groupValues p z
    apply List.ext_getElem (n.trans (group_count p z).symm)
    intro i hi hj
    have e := h (i+2) (by omega)
    simp only [residual,ite_eq_right (show i+2 ≠ 0 by omega),ite_eq_right (show i+2 ≠ 1 by omega),
      ite_eq_left (show i+2 < 8 by omega),Nat.add_sub_cancel,sub_eq_zero] at e
    change p.groups.getD i 0 = (groupValues p z).getD i 0 at e
    simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] using e
  · intro l hl
    have e := h (l+8) (by omega)
    simp only [residual,ite_eq_right (show l+8 ≠ 0 by omega),ite_eq_right (show l+8 ≠ 1 by omega),
      ite_eq_right (show ¬ l+8 < 8 by omega),Nat.add_sub_cancel,sub_eq_zero] at e
    exact (algebraMap K E2).injective e

open Lvm.ASM Lvm6.Ring
open scoped ENNReal Classical

def coeffs (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) :=
  residual p x stmt s (sdef 21 (Grid.scalar x p.wire) s)

def fixed (p : HiddenEnd) (s : Stack) :=
  KBB.SpongeClaimsB 12 25 (parentColumn s) (Placement.output s) p.sp ∧
  Placement.atPoint (2^21) p.ry (Placement.bits s) = p.bits

def mixSpec (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (n : p.groups.length = 6) :
    Spec (e2Sample 4)
      (fun _ => ¬ (p.wire.valid (publicWords x) s ∧
        KBB.SpongeClaimsB 12 25 (parentColumn s) (Placement.output s) p.sp ∧
        opened p (Placement.view s (publicWords x)) (phi x) (acc (Placement.view s (publicWords x))).2 ∧
        stmt = stDigest (Placement.st s 2501)))
      (fun ρ _ => ¬ (Packed674.Columns14.Internal.batch (coeffs p x stmt s) ρ = 0 ∧ fixed p s))
      Params17BS.εIB_enn 0 0 := by
  let v := coeffs p x stmt s
  let C := fun _ : List Ev => (Set.univ : Set Unit)
  have st : Stable C := fun _ _ _ => rfl
  have card : ∀ h, (C h).ncard ≤ 1 := fun _ => by simp [C]
  refine (doomE2SampleSpec (εmax := εS) (T := 0) st card (g := 4)
    (fun _ => (∀ i < 12, v i = 0) ∧ fixed p s)
    (fun ρ _ => Packed674.Columns14.Internal.batch v ρ = 0 ∧ fixed p s)
    (errG 4 11) ?_ batch_price).mono ?_ ?_ Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ h
    by_cases f : fixed p s
    · exact (avgE_mono fun _ => indE_mono fun a => ⟨a.1,a.2.1⟩).trans
        (batch_escape v fun b => h ⟨b,f⟩)
    · simp [indE,f,avgE]
  · intro _ hd _ _ h
    obtain ⟨a,b,c⟩ := residual_sound p x stmt s _ n h.1
    exact hd ⟨Grid.scalar_sound x p.wire s h.2.2 ((holds_iff_sdef _ _ _).mpr a),h.2.1,b,c⟩
  · intro _ _ hd h
    exact hd () (Set.mem_univ _) h

end
end Packed674.Shared.PrivateGrid
end ScopePrivateBatch

section ScopeParentValue

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (inState lane_inState sbit roundsFrom_zero)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32 Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
noncomputable section

theorem same_state (s : Stack) (m x : Nat) (hx : x < 4096) (ne : m ≠ 0 ∨ x ≠ 2501) :
    inState 12 (parentColumn s) m x = inState 12 (Placement.column s) m x := by
  apply Vector.ext
  intro l hl
  simp only [inState,Vector.getElem_ofFn,show (2:Nat)^12 = 4096 by decide,
    column_at s hx,parent_at s hx,input]
  rcases ne with h|h
  · rw [ite_eq_right (show ¬ 25*m+l < 25 by omega),ite_eq_right (show ¬ 25*m+l < 25 by omega)]
  · simp only [message,ite_eq_right h]

theorem top_same (s : Stack) (c : KClaim E2) :
    claimSumB (topStateOf 12 (parentColumn s) (output s)) 12 c.point c.weights =
      spongeValue true c s := by
  unfold spongeValue
  refine claimSumB_congr 12 (fun m x j _ hx _ => ?_) _ _
  simp only [↓reduceIte,topStateOf,same_state s (m+1) x (by omega) (Or.inl (by omega))]

def rowValue (col : Nat → K) (c : KClaim E2) (z : Nat) :=
  eqAtF c.point z * ∑ j ∈ range 1600, c.weights.getD j 0 *
    bitF (statesOfB (inState 12 col) 4 (z/4096) (z%4096) j)

def parentDelta (c : KClaim E2) (s : Stack) :=
  rowValue (parentColumn s) c 2501 - rowValue (Placement.column s) c 2501

theorem bottom_delta (s : Stack) (c : KClaim E2) :
    claimSumB (statesOfB (inState 12 (parentColumn s)) 4) 12 c.point c.weights =
      spongeValue false c s + parentDelta c s := by
  rw [← sub_eq_iff_eq_add']
  unfold spongeValue
  simp only [Bool.false_eq_true,ite_false,claimSumB,← sum_sub_distrib]
  rw [sum_eq_single_of_mem 2501 (mem_range.mpr (by decide))]
  · rw [ite_eq_left (show activeZB 12 2501 by decide),ite_eq_left (show activeZB 12 2501 by decide)]
    rfl
  · intro z _ h
    have e := same_state s (z/4096) (z%4096) (by omega) (by omega)
    simp only [statesOfB,segStateB,show 4-4 = (0:Nat) by decide,roundsFrom_zero,
      show (2:Nat)^12 = 4096 by decide,e,sub_self]

end
end Packed674.Shared.PrivateGrid
end ScopeParentValue

section ScopePrivateRounds

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Lvm Lvm.E2V Lvm.E2T Lvm.ASM Lvm6 Lvm6.V Lvm6.KBB Lvm6.Ring Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
open Packed674.Unified.Terminal.Batch Packed674.Columns14.Internal
open Packed674.Halving Packed674.Compact.Batch
open RecursionFast Finset Polynomial
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def padding (c : KClaim E2) :=
  eqAtF c.point 2501 * ([1,2,3,6,520,1087].foldl (fun v j => v + c.weights.getD j 0) 0)

def payload (c : KClaim E2) (s : Stack) := parentDelta c s - padding c

def incoming (p : HiddenEnd) (μ : E2) :=
  target false p.sp.1 + padding p.sp.1 + μ * target true p.sp.2 + (μ*μ)*p.bits

def observed (p : HiddenEnd) (s : Stack) (μ : E2) :=
  actual false p.sp.1 s + payload p.sp.1 s + μ * actual true p.sp.2 s +
  (μ*μ) * atPoint (2^21) p.ry (bits s)

theorem bottom_correct (c : KClaim E2) (s : Stack)
    (h : actual false c s + payload c s = target false c + padding c) :
    ClaimTrueB (statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (parentColumn s)) 4) 12 c := by
  unfold ClaimTrueB
  rw [bottom_delta]
  unfold actual payload target at h
  have t := congrArg (· + padding c) h
  simp only [add_assoc,sub_add_cancel,CharTwo.add_self_eq_zero,add_zero] at t
  rw [sub_add_eq_add_sub] at t
  exact (sub_left_inj.mp t).symm

theorem quadratic (a b c d e f : E2) (R : Prop)
    (h : ¬ ((a = d ∧ b = e ∧ c = f) ∧ R)) :
    avgE (fun u => indE (powOK 2 u ∧
        (a + e2OfE u * b + (e2OfE u * e2OfE u) * c =
          d + e2OfE u * e + (e2OfE u * e2OfE u) * f ∧ R))) ≤ errG 2 2 := by
  by_cases r : R
  · let P := fun (x y z : E2) => C x + C y * X + C z * X^2
    have ne : P a b c ≠ P d e f := by
      intro eq
      apply h
      have h0 := congrArg (fun p : E2[X] => p.coeff 0) eq
      have h1 := congrArg (fun p : E2[X] => p.coeff 1) eq
      have h2 := congrArg (fun p : E2[X] => p.coeff 2) eq
      norm_num [P,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] at h0 h1 h2
      exact ⟨⟨h0,h1,h2⟩,r⟩
    have deg (x y z : E2) : (P x y z).natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · rw [natDegree_C]; omega
      · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X]; omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow])
    refine (avgE_mono fun u => indE_mono fun hu => ⟨hu.1,?_⟩).trans
      (sampleG_escape (g := 2) (by decide) ne (deg _ _ _) (deg _ _ _))
    simpa only [P,eval_add,eval_mul,eval_C,eval_X,eval_pow,sq,mul_comm b,mul_comm c,
      mul_comm e,mul_comm f] using hu.2.1
  · simp [indE,r,avgE]

def defect (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ : E2) :=
  Packed674.Columns14.Internal.batch (coeffs p x stmt s) ρ

def muSpec (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ : E2) :
    Spec (e2Sample 2)
      (fun _ => ¬ (defect p x stmt s ρ = 0 ∧ fixed p s))
      (fun μ _ => ¬ (observed p s μ = incoming p μ ∧ defect p x stmt s ρ = 0))
      Params17BS.εIB_enn 0 0 := by
  let D := fun _ : List Ev => (Set.univ : Set Unit)
  have st : Stable D := fun _ _ _ => rfl
  have card : ∀ h, (D h).ncard ≤ 1 := fun _ => by simp [D]
  refine (doomE2SampleSpec (εmax := εS) (T := 0) st card (g := 2)
    (fun _ => (actual false p.sp.1 s + payload p.sp.1 s = target false p.sp.1 + padding p.sp.1 ∧
      actual true p.sp.2 s = target true p.sp.2 ∧ atPoint (2^21) p.ry (bits s) = p.bits) ∧
        defect p x stmt s ρ = 0)
    (fun μ _ => observed p s μ = incoming p μ ∧ defect p x stmt s ρ = 0)
    (errG 2 2) (fun _ h => quadratic _ _ _ _ _ _ _ h)
    (errG_le_εS (by unfold grpEps epsS; norm_num))).mono ?_ ?_
      Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ hd _ _ h
    obtain ⟨⟨a,b,c⟩,d⟩ := h
    refine hd ⟨d,⟨bottom_correct _ _ a,?_⟩,c⟩
    unfold ClaimTrueB
    rw [top_same]
    exact (sub_left_inj.mp b).symm
  · intro _ _ hd h
    exact hd () (Set.mem_univ _) h

end
end Packed674.Shared.PrivateGrid
end ScopePrivateRounds

section ScopeParentBits

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (inState lane_inState sbit roundsFrom_zero)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32 Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
open Packed674.Columns14.Internal RecursionFast RecursionFast.Keccak Lvm.Bits Lvm.KG Lvm.KSponge Lvm.Wots
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def rowBit (col : Nat → K) (j : Nat) :=
  statesOfB (inState 12 col) 4 0 2501 j

theorem bit_at (col : Nat → K) {j : Nat} (hj : j < 1600) :
    rowBit col j = (col (2501 + 4096*(j/64))).toBitVec.getLsbD (j%64) := by
  unfold rowBit statesOfB segStateB
  rw [show 4-4 = (0:Nat) by decide,roundsFrom_zero,sbit,lane_inState 12 _ 0 2501 (by omega)]
  rw [Nat.mul_zero,Nat.zero_add]
  rfl

theorem old_bit (s : Stack) {j : Nat} (hj : j < 1600) : rowBit (Placement.column s) j = false := by
  rw [bit_at _ hj,column_at s (by decide),ite_eq_left (by omega)]
  simp only [input,show cont 2501 = false by decide,Bool.false_eq_true,ite_false,
    msg,ite_eq_right (show ¬ 2501 < 2052 by decide),lt_self_iff_false,ite_self,add_zero]
  change (0 : BitVec 64).getLsbD _ = _
  simp

theorem new_bit (s : Stack) {j : Nat} (hj : j < 1088) :
    rowBit (parentColumn s) j =
      bbit (parentBytes (stDigest (st s 2499)) (stDigest (st s 2500)) (j/8)) (j%8) := by
  rw [bit_at _ (by omega),parent_at s (by decide),ite_eq_left (by omega),
    ite_eq_right (show ¬ cont 2501 = true by decide),zero_add,ite_eq_left (by omega),
    ← parent_input s _ (by unfold rate; omega)]
  unfold bbit
  rw [msgBytes_bit _ _ _ (by omega),show j/8/8 = j/64 by omega,show 8*(j/8%8)+j%8 = j%64 by omega]

theorem unused_bit (s : Stack) {j : Nat} (h : 1088 ≤ j) (hj : j < 1600) :
    rowBit (parentColumn s) j = false := by
  rw [bit_at _ hj,parent_at s (by decide),ite_eq_left (by omega),
    ite_eq_right (show ¬ cont 2501 = true by decide),zero_add,ite_eq_right (by omega)]
  change (0 : BitVec 64).getLsbD _ = _
  simp

theorem child_bit (s : Stack) (i j : Nat) (hi : i < 8) (hj : j < 64) :
    rowBit (parentColumn s) (8+(64*i+j)) =
      (Placement.Y s (2499+i/4) (i%4)).toBitVec.getLsbD j := by
  rw [new_bit s (by omega),← child_digest,← child_digest,parentBytes,
    ite_eq_right (by omega)]
  split
  · rw [digOfW_get _ (by omega),bbit_byteW _ (by omega) (by omega),
      show ((8+(64*i+j))/8-1)%32/8 = i%4 by omega,show 2499+i/4 = 2499 by omega,
      show 8*(((8+(64*i+j))/8-1)%32%8)+(8+(64*i+j))%8 = j by omega]
    rfl
  · rw [ite_eq_left (by omega),digOfW_get _ (by omega),bbit_byteW _ (by omega) (by omega),
      show ((8+(64*i+j))/8-33)%32/8 = i%4 by omega,show 2499+i/4 = 2500 by omega,
      show 8*(((8+(64*i+j))/8-33)%32%8)+(8+(64*i+j))%8 = j by omega]
    rfl

theorem tag_bit (s : Stack) {j : Nat} (h : j < 8) :
    rowBit (parentColumn s) j = decide (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6) := by
  rw [new_bit s (by omega),Nat.div_eq_of_lt h,parentBytes,ite_eq_left rfl,Nat.mod_eq_of_lt h]
  interval_cases j <;> decide

theorem pad_bit (s : Stack) {j : Nat} (h : 520 ≤ j) (hj : j < 1600) :
    rowBit (parentColumn s) j = decide (j = 520 ∨ j = 1087) := by
  by_cases k : j < 1088
  · rw [new_bit s k,parentBytes,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),padAt]
    change bbit (if j/8 = 65 then (1:UInt8) else if j/8%136 = 135 then 0x80 else 0) _ = _
    rw [Nat.mod_eq_of_lt (show j/8 < 136 by omega)]
    split
    · have l : j < 528 := by omega
      interval_cases j <;> decide
    · split
      · have l : 1080 ≤ j := by omega
        interval_cases j <;> decide
      · simp [bbit,show j ≠ 520 by omega,show j ≠ 1087 by omega]
  · rw [unused_bit s (by omega) hj,decide_eq_false (by omega)]

end
end Packed674.Shared.PrivateGrid
end ScopeParentBits

section ScopeParentPayload

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32 Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def contribution (s : Stack) (w : Nat → E2) (j : Nat) :=
  w j * bitF (rowBit (parentColumn s) j)

theorem tag_sum (s : Stack) (w : Nat → E2) :
    ∑ j ∈ range 8, contribution s w j = w 1 + w 2 + w 3 + w 6 := by
  have e : ∑ j ∈ range 8, contribution s w j =
      ∑ j ∈ ({1,2,3,6} : Finset Nat), contribution s w j := by
    symm
    refine sum_subset (by decide) fun j hj ne => ?_
    simp only [mem_insert,mem_singleton] at ne
    rw [contribution,tag_bit s (mem_range.mp hj),decide_eq_false ne]
    simp [bitF]
  rw [e]
  norm_num [contribution,tag_bit s (show 1 < 8 by decide),tag_bit s (show 2 < 8 by decide),
    tag_bit s (show 3 < 8 by decide),tag_bit s (show 6 < 8 by decide),bitF,add_assoc]

theorem pad_sum (s : Stack) (w : Nat → E2) :
    ∑ j ∈ range 1080, contribution s w (520+j) = w 520 + w 1087 := by
  have e : ∑ j ∈ range 1080, contribution s w (520+j) =
      ∑ j ∈ ({0,567} : Finset Nat), contribution s w (520+j) := by
    symm
    refine sum_subset (by intro i hi; simp at hi ⊢; omega) fun j hj ne => ?_
    have h := mem_range.mp hj
    simp only [mem_insert,mem_singleton] at ne
    rw [contribution,pad_bit s (by omega) (by omega),decide_eq_false (by omega)]
    simp [bitF]
  rw [e]
  norm_num [contribution,pad_bit s (show 520 ≤ 520 by decide) (by decide),
    pad_bit s (show 520 ≤ 1087 by decide) (by decide),bitF]

def source (i : Nat) := yAddr (2499+i/4) (i%4)
def laneWeight (c : KClaim E2) (i j : Nat) := c.weights.getD (8+(64*i+j)) 0

def laneSum (s : Stack) (c : KClaim E2) (i : Nat) :=
  ∑ j ∈ range 64, laneWeight c i j * bitF ((unpackStack32 s (source i)).toBitVec.getLsbD j)

theorem body_sum (s : Stack) (c : KClaim E2) :
    ∑ j ∈ range 512, contribution s (fun j => c.weights.getD j 0) (8+j) =
      ∑ i ∈ range 8, laneSum s c i := by
  rw [show 512 = (8:Nat)*64 by decide,sum_range_mulK]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have h : 2499+i/4 < 2560 := by have := mem_range.mp hi; omega
  rw [contribution,child_bit s i j (mem_range.mp hi) (mem_range.mp hj),Placement.Y,ite_eq_left h]
  rfl

theorem payload_sum (s : Stack) (c : KClaim E2) :
    payload c s = eqAtF c.point 2501 * ∑ i ∈ range 8, laneSum s c i := by
  let w := fun j => c.weights.getD j 0
  have zero : ∑ j ∈ range 1600, w j * bitF (rowBit (Placement.column s) j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [old_bit s (mem_range.mp hj)]
    simp [bitF]
  change eqAtF c.point 2501 * (∑ j ∈ range 1600, contribution s w j) -
    eqAtF c.point 2501 * (∑ j ∈ range 1600, w j * bitF (rowBit (Placement.column s) j)) -
    padding c = _
  rw [zero,mul_zero,sub_zero,show 1600 = (520:Nat)+1080 by decide,sum_range_add,pad_sum,
    show 520 = (8:Nat)+512 by decide,sum_range_add,tag_sum]
  have body : ∑ j ∈ range 512, contribution s w (8+j) = ∑ i ∈ range 8, laneSum s c i :=
    body_sum s c
  rw [body]
  simp only [padding,List.foldl_cons,List.foldl_nil,zero_add,w]
  ring

end
end Packed674.Shared.PrivateGrid
end ScopeParentPayload

section ScopeParentTower

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32 Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
open Packed674.Halving Packed674.Compact.Batch
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def limbCoeff (c : KClaim E2) (i a : Nat) (k : Fin 32) :=
  ∑ b : Fin 32, tau32E2 b * invFrobE2 k.val (encodeTW (laneWeight c i) a b.val)

def laneTerms (s : Stack) (c : KClaim E2) (i : Nat) (k : Fin 32) :=
  ∑ a ∈ range 2, limbCoeff c i a k * ofK2 (s (2*source i+a))

def parentTerms (s : Stack) (c : KClaim E2) (k : Fin 32) :=
  invFrobE2 k.val (eqAtF c.point 2501) * ∑ i ∈ range 8, laneTerms s c i k

theorem source_bound {i a : Nat} (hi : i < 8) (ha : a < 2) :
    2 * source i + a < 2^21 := by
  unfold source yAddr states rows
  omega

theorem lane_terms (s : Stack) (c : KClaim E2) (low : ∀ i < 2^21, s i ∈ Subfield32.low)
    (i : Nat) (hi : i < 8) :
    ∑ k : Fin 32, frobE2 k.val (laneTerms s c i k) = laneSum s c i := by
  have h (a : Nat) (ha : a < 2) := low _ (source_bound hi ha)
  unfold laneSum unpackStack32
  rw [sum_bitF_unpack_eq_encodeTW _ (show s (2*source i) ∈ Subfield32.low from h 0 (by decide)) (h 1 (by decide))]
  simp only [laneTerms,frobE2_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have e : (if a = 0 then s (2*source i) else s (2*source i+1)) = s (2*source i+a) := by
    have := mem_range.mp ha
    interval_cases a <;> rfl
  rw [e]
  simp only [limbCoeff,sum_mul,frobE2_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [bitOf32_eq_tr32 (h a (mem_range.mp ha)) b,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [frobE2_mul,frobE2_mul,frobE2_invFrobE2,frobE2_mul]
  ring

theorem parent_terms (s : Stack) (c : KClaim E2) (low : ∀ i < 2^21, s i ∈ Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.val (parentTerms s c k) = payload c s := by
  rw [payload_sum]
  simp only [parentTerms,frobE2_mul,frobE2_invFrobE2,frobE2_sum,← mul_sum]
  rw [sum_comm]
  exact congrArg (eqAtF c.point 2501 * ·)
    (sum_congr rfl fun i hi => lane_terms s c low i (mem_range.mp hi))

def slices (p : HiddenEnd) (s : Stack) (μ : E2) (k : Fin 32) :=
  Grid.Compact.terms p.sp p.wire μ s k + parentTerms s p.sp.1 k

attribute [local irreducible] Batch.actual atPoint payload Grid.Compact.terms parentTerms
theorem slices_value (p : HiddenEnd) (s : Stack) (μ : E2)
    (low : ∀ i < 2^21, s i ∈ Subfield32.low) (hs : SpongeShapeB 12 p.sp) :
    value σ (slices p s μ) (2^5) (initial (incoming p μ)) = observed p s μ := by
  have h := Grid.Compact.terms_eq p.sp p.wire μ s low hs
  rw [show (2:Nat)^5 = 32 by decide,Halving.start] at h ⊢
  unfold claim at h ⊢
  simp only [slices,map_add,sum_add_distrib]
  rw [h]
  change _ + (∑ k : Fin 32, frobE2 k.val (parentTerms s p.sp.1 k)) = _
  rw [parent_terms s _ low]
  unfold observed HiddenEnd.wire
  dsimp only
  rw [add_right_comm,add_right_comm _ _ (payload _ _)]

end
end Packed674.Shared.PrivateGrid
end ScopeParentTower

section ScopePrivateFront

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Lvm Lvm.E2V Lvm.E2T Lvm.ASM Lvm6 Lvm6.V Lvm6.KBB Lvm6.Ring
open Packed674.Unified.Terminal Packed674.Columns14.Internal
open Packed674.Halving Packed674.Compact.Batch
open RecursionFast
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] liveCache liveLay liveOk checkedData baseEntries blocks physical
  slices observed incoming

structure EndClaim where
  p : HiddenEnd
  ρ : E2
  μ : E2
  a : State E2

def Shape (p : HiddenEnd) :=
  SpongeShapeB 12 p.sp ∧ p.ry.length = 21 ∧ p.groups.length = 6 ∧
  p.point.length = 44 ∧ p.weights.length = 30 ∧ p.point.drop 23 = p.ry

def EndClaim.holds (x : Hdr) (stmt : Digest) (s : Stack) (e : EndClaim) :=
  (∑ k, e.a.weights k * slices e.p s e.μ k) + defect e.p x stmt s e.ρ = e.a.target

def front : VerifierProgram EndClaim :=
  hiddenJoined (augment baseEntries physical) >>= fun p =>
  e2Sample 4 >>= fun ρ =>
  e2Sample 2 >>= fun μ =>
  Packed674.Compact.Batch.program 5 (initial (incoming p μ)) >>= fun a =>
  pure ⟨p,ρ,μ,a⟩

def halfSpec (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ μ : E2)
    (low : ∀ i < 2^21, s i ∈ Subfield32.low) (hs : SpongeShapeB 12 p.sp) :
    Spec (Packed674.Compact.Batch.program 5 (initial (incoming p μ)))
      (fun _ => ¬ (observed p s μ = incoming p μ ∧ defect p x stmt s ρ = 0))
      (fun a _ => ¬ EndClaim.holds x stmt s ⟨p,ρ,μ,a⟩) Params17BS.εIB_enn 0 0 := by
  let D := fun _ : List Ev => (Set.univ : Set Unit)
  have st : Stable D := fun _ _ _ => rfl
  have card : ∀ h, (D h).ncard ≤ 1 := fun _ => by simp [D]
  refine (Packed674.Compact.Batch.spec st card Grid.Compact.coin (fun _ => slices p s μ)
    (fun _ => defect p x stmt s ρ) 5 (initial (incoming p μ))).mono
    ?_ ?_ Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ hd _ _ h
    exact hd ⟨(slices_value p s μ low hs).symm.trans h.1,h.2⟩
  · intro _ _ hd h
    exact hd () (Set.mem_univ _) h

def frontSpec (valid : liveOk = true) (check : checkedData.1 = true)
    (x : Hdr) (stmt : Digest) (s : Stack) (low : ∀ i < 2^21, s i ∈ Subfield32.low) :
    Spec front (fun _ => ¬ (good x s ∧ stmt = Lvm.KSponge.stDigest (Placement.st s 2501)))
      (fun e _ => Shape e.p ∧ ¬ e.holds x stmt s) Params17BS.εIB_enn 0 0 := by
  unfold front
  refine (start valid check x s stmt).bind' fun p => ?_
  by_cases hs : Shape p
  · refine ((mixSpec p x stmt s hs.2.2.1).mono (fun _ h => h.2.2.2.2.2.2)
      (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun ρ => ?_
    refine (muSpec p x stmt s ρ).bind' fun μ => ?_
    refine (halfSpec p x stmt s ρ μ low hs.1).bind' fun a => ?_
    exact (Spec.ret (Post := fun e _ => Shape e.p ∧ ¬ e.holds x stmt s)
      (⟨p,ρ,μ,a⟩ : EndClaim)).mono (fun _ h => ⟨hs,h⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ h => hs ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end Packed674.Shared.PrivateGrid
end ScopePrivateFront

section ScopePrivateCapture

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm.FS Lvm.Replay
open Lvm6 Lvm6.V Lvm6.KBB Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
attribute [local irreducible] liveCache liveLay liveOk checkedData baseEntries blocks Packed674.Columns14.Internal.physical
  checkedMatrix Packed674.Columns14.Internal.reduce

theorem padding_dec (c : KClaimF) :
    (parentPadding c).toE2 = padding c.dec := by
  simp only [parentPadding,padding,KClaimF.dec,List.foldl_cons,List.foldl_nil,eqAtFB_eq,
    toE2_mul',toE2_add',toE2_zero',toE2_arr_getD,toE2_eqAtF]

theorem adjusted_dec_opt (top : Bool) (c : KClaimF) :
    (adjustedOpt top c).toE2 = Batch.target top c.dec := by
  rw [adjustedOpt,Placement.paddingOpt_eq]
  exact adjusted_dec _ _

def pack (r : Output) (μ : FE2) (a : Halving.State FE2) : Packed674.Compact.Result :=
  ⟨r.sp,⟨r.ry,r.wEval,1,r.full⟩,μ,a⟩

def captured (stmt : Digest) (_ : ByteArray) (result : Packed674.Compact.Result × Extra)
    (e : EndClaim) : Prop :=
  ∃ (r : Output) (ρ μ : FE2) (a : Halving.State FE2),
    result = (pack r μ a,reduce (pack r μ a) stmt r.link ρ) ∧
    e = ⟨decodeEnd r,ρ.toE2,μ.toE2,Packed674.Compact.Batch.decode a⟩

theorem capture_twin (stmt : Digest) (valid : liveOk = true) :
    Twin (captured stmt) front (capture stmt) := by
  unfold front capture
  refine tw_bindG (checked_rounds valid) fun r => ?_
  refine tw_bindG (tw_e2Sample 4) fun ρ => ?_
  refine tw_bindG (tw_e2Sample 2) fun μ => ?_
  let c := adjustedOpt false r.sp.1 + parentPadding r.sp.1 +
    μ * adjustedOpt true r.sp.2 + (μ*μ)*r.wEval
  have eq : c.toE2 = incoming (decodeEnd r) μ.toE2 := by
    simp only [c,incoming,decodeEnd,toE2_add',toE2_mul',padding_dec,adjusted_dec_opt]
  rw [← eq]
  refine tw_bindG (Packed674.Compact.Batch.verify_twin c) fun a => ?_
  exact twin_ret _ (b := fun _ => (pack r μ a,reduce (pack r μ a) stmt r.link ρ))
    fun _ => ⟨r,ρ,μ,a,rfl,rfl⟩

end Packed674.Shared.PrivateGrid
end ScopePrivateCapture
