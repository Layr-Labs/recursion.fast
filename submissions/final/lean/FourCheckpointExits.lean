import FourCheckpointRounds
import SixCheckpointCaller
import FourCheckpointPullback
import Lvm6PhBSp
import SixCheckpointPrograms
import SixCheckpointJoin
import SixCheckpointFastCaller

section
-- FourCheckpointHosts
section
-- FourCheckpointCycle
section
-- FourCheckpointLastRider
section
-- FourCheckpointThirdRider
section
-- FourCheckpointSecondRider
section
-- FourCheckpointSuccessor
section
-- FourCheckpointTransport
section
-- FourCheckpointFirstRider
section
-- FourCheckpointFirstTables
section
-- FourCheckpointFirst
section
-- FourCheckpointStarter
section
-- FourCheckpointTail
section
-- FourCheckpointInstances
section
-- FourCheckpointHead
set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Finset
open Lvm.ASM (εS)
open scoped ENNReal

/-- State at the comparison point, from either end of a six-round segment. -/
noncomputable def middle (back : Bool) (h : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)
    (seg row : ℕ) : KeccakState :=
  let m := seg % 4
  if back then backTwo (6*m) (checkpoint h col Y (m+1) row)
  else roundsFrom (6*m) 4 (checkpoint h col Y m row)

/-- A state table on the 13 row bits and three segment bits. The top selector bit is repeated. -/
def tableState (h : ℕ) (s : ℕ → ℕ → KeccakState) (u : ℕ) :=
  s (u / 2^h) (u % 2^h)

/-- The packed lane coordinate lies above the row and segment coordinates. -/
def headWord (h : ℕ) (s : ℕ → ℕ → KeccakState) (i : ℕ) : E2 :=
  let l := i / 2^(h+3)
  if l < 25 then kF (laneWord (tableState h s (i % 2^(h+3))) l) else 0

def diffTable (h : ℕ) (f b : ℕ → ℕ → KeccakState) (i : ℕ) : E2 :=
  headWord h f i + headWord h b i

theorem word_at (h : ℕ) (s : ℕ → ℕ → KeccakState) {u : ℕ} (hu : u < 2^(h+3)) (l : ℕ) :
    headWord h s (u + 2^(h+3)*l) =
      if l < 25 then kF (laneWord (tableState h s u) l) else 0 := by
  simp only [headWord, Lvm.KG.idx_div _ hu, Lvm.KG.idx_mod _ hu]

theorem meet_of_zero (h : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)
    (hz : ZeroOnF (diffTable h (middle false h col Y) (middle true h col Y)) [] (h+3+5)) :
    MeetValid h col Y := by
  rw [zeroOnF_nil] at hz
  intro m hm x hx
  apply Vector.ext
  intro l hl
  let u := x + 2^h*m
  have hu : u < 2^(h+3) := by
    dsimp [u]; rw [pow_add]; have := Nat.two_pow_pos h; nlinarith
  have hi : u + 2^(h+3)*l < 2^(h+3+5) := by
    rw [Nat.pow_add 2 (h+3) 5]
    have bound := Nat.mul_le_mul_left (2^(h+3)) (show l+1 ≤ 32 by omega)
    rw [Nat.mul_succ] at bound
    omega
  have e := hz _ hi
  simp only [diffTable, word_at h _ hu, hl, ite_true] at e
  have he := (algebraMap K E2).injective (addF_eq_zero_iff.mp e)
  have he' := congrArg K.lane he
  simpa only [u, tableState, Lvm.KG.idx_div h hx, Lvm.KG.idx_mod h hx, middle,
    Nat.mod_eq_of_lt hm, Bool.false_eq_true, ite_false, ite_true, laneWord,
    Lvm.KG.lane_ofLane', lane_eq _ hl] using he'

theorem fold_append (d : ℕ → E2) (a b : List E2) (v : ℕ) :
    foldTF (foldTF d a) b v = foldTF d (a ++ b) v := by
  unfold foldTF
  simp only [List.length_append]
  rw [col_splitF rfl (fun n ↦ d (n + 2^(a.length+b.length)*v))]
  simp only [pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- Word folding with a five-bit lane selector equals the layer's weighted bit sum. -/
theorem word_fold (h : ℕ) (s : ℕ → ℕ → KeccakState) (a lane : List E2)
    (ha : a.length = h+3) (hl : lane.length = 5) :
    foldTF (headWord h s) (a ++ lane) 0 =
      Six.claimSumB (fun m x ↦ sbit (s m x)) h a (firstWeightsF lane) := by
  unfold foldTF
  simp only [List.length_append, Nat.mul_zero, Nat.add_zero]
  rw [ha, col_splitF ha, hl]
  simp only [mul_sum]
  rw [sum_comm]
  unfold Six.claimSumB
  apply sum_congr rfl
  intro u hu
  rw [sum_firstWeightsK hl, mul_sum]
  have uw := mem_range.mp hu
  simp only [word_at h s uw]
  rw [show (2:ℕ)^5 = 25+7 by decide, sum_range_add]
  have ztail (v : ℕ) : ¬25+v < 25 := by omega
  simp only [ztail, ite_false, mul_zero, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro l hl'
  simp only [mem_range.mp hl', ite_true, tableState]
  ring

/-- No scalar is sent for the initial sum of the forward and backward states. -/
theorem starter_eq (h : ℕ) (f b : ℕ → ℕ → KeccakState) (row seg lane : List E2)
    (hr : row.length = h) (hs : seg.length = 3) (hl : lane.length = 5) :
    foldTF (foldTF (diffTable h f b) row) (seg ++ lane) 0 =
      Six.claimSumB (fun m x ↦ sbit (f m x)) h (row ++ seg) (firstWeightsF lane) +
      Six.claimSumB (fun m x ↦ sbit (b m x)) h (row ++ seg) (firstWeightsF lane) := by
  rw [fold_append, ← List.append_assoc]
  have split (p : List E2) : foldTF (diffTable h f b) p 0 =
      foldTF (headWord h f) p 0 + foldTF (headWord h b) p 0 := by
    simp [foldTF, diffTable, mul_add, sum_add_distrib]
  rw [split, word_fold h f _ _ (by simp [hr,hs]) hl, word_fold h b _ _ (by simp [hr,hs]) hl]

/-- The two groups sample the same coordinates used by the layer reductions. -/
def head : VerifierProgram (List E2 × List E2) := do
  let r ← e2Samples gC1 13
  let sl ← gPoint Six.gSegB 7
  pure (r, sl)

open Classical in
noncomputable def headSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) :
    Spec head (Doomed C (fun q ↦ Lvm.KG.OutRel 13 25 (col q) (Y q) ∧ R q))
      (fun p hist ↦ p.1.length = 13 ∧ p.2.length = 8 ∧
        Doomed C (fun q ↦ foldTF (foldTF
          (diffTable 13 (middle false 13 (col q) (Y q)) (middle true 13 (col q) (Y q))) p.1) p.2 0 = 0 ∧ R q) hist)
      εS 0 0 := by
  let d := fun q ↦ diffTable 13 (middle false 13 (col q) (Y q)) (middle true 13 (col q) (Y q))
  unfold head
  refine ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by decide)
    d R (n := 13+3+5) (m := 12) (by decide) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hr⟩ ↦
      ⟨meet_out (meet_of_zero 13 (col q) (Y q) hz), hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun r ↦ ?_
  by_cases hr : r.length = 13
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let dr := fun q ↦ foldTF (d q) r
  refine ((gPointSpec (T := 0) hst hcard (g := Six.gSegB) (by decide) 7 (ZeroAliveF dr R 8) (errG 0 1)
    (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by decide) dr R 8 acc q hq)
    εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨_, hz, hR⟩ ↦ ⟨by
      intro v hv
      apply (zeroOnF_nil _ _).mp hz
      simpa [hr] using hv, hR⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun sl ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦
    ⟨hr, hd.1, Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨hd.1.le, by
      intro v hvb
      have : v = 0 := by simpa [hd.1] using hvb
      simpa only [this] using hv, hR⟩⟩) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Finset

section Algebra
variable {F : Type} [Field F]

/-- A position's multilinear extension over the instance and segment bits. -/
def column (n : ℕ) (s : ℕ → ℕ → F) (p : List F) (j : ℕ) : F :=
  ∑ v ∈ range (2^n), eqAtF p v * s v j

def weightedProduct (w u v : ℕ → F) : F :=
  ∑ j ∈ range 1600, w j * (u j + (1+u (keccakAlong j 1))*v (keccakAlong j 2))

def weightedDirect (w u : ℕ → F) : F := ∑ j ∈ range 1600, w j * u j

/-- On cross layers the auxiliary table holds chi(y) and direct weights vanish.
On the other layers both backward arguments are y. -/
def instanceValue (n : ℕ) (w v d : ℕ → F) (t y z : ℕ → ℕ → F) (p : List F) : F :=
  weightedProduct w (column n t p) (column n t p) +
    weightedProduct v (column n y p) (column n z p) + weightedDirect d (column n y p)

theorem instance_degree (n : ℕ) (w v d : ℕ → F) (t y z : ℕ → ℕ → F) (pre post : List F) :
    PolyLEF 2 fun x ↦ instanceValue n w v d t y z (pre ++ x :: post) := by
  have one (a : ℕ → ℕ → F) (j : ℕ) : PolyLEF 1 fun x ↦ column n a (pre ++ x :: post) j :=
    polyLEF_mle pre post _ _
  have product (wt : ℕ → F) (a b : ℕ → ℕ → F) : PolyLEF 2 fun x ↦
      weightedProduct wt (column n a (pre ++ x :: post)) (column n b (pre ++ x :: post)) := by
    refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
    exact PolyLEF.add ((one a j).mono (by decide)) (PolyLEF.mul
      (PolyLEF.add (PolyLEF.const 1 _) (one a _)) (one b _))
  apply PolyLEF.add (PolyLEF.add (product w t t) (product v y z))
  exact PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ((one y j).mono (by decide)) _

theorem instance_family {β : Type} (n : ℕ) (r : List F) (hr : r.length = n)
    (w v d : ℕ → F) (t y z : β → ℕ → ℕ → F) :
    EqFamilyF (fun q acc ↦ eqCubeSumF r n (instanceValue n w v d (t q) (y q) (z q)) acc) r 2 :=
  eqCubeSumF_eqFamily r n 2 hr _ fun _ ↦ instance_degree _ _ _ _ _ _ _

theorem instance_start [CharP F 2] (n : ℕ) (r : List F) (w v d : ℕ → F) (t y z : ℕ → ℕ → F) :
    eqCubeSumF r n (instanceValue n w v d t y z) [] =
      ∑ i ∈ range (2^n), eqAtF r i * (weightedProduct w (t i) (t i) +
        weightedProduct v (y i) (z i) + weightedDirect d (y i)) := by
  rw [eqCubeSumF_nil]
  apply sum_congr rfl
  intro i hi
  have ec (a : ℕ → ℕ → F) : column n a (bitsF i n) = a i :=
    funext fun _ ↦ sum_eqAtF_bitsF (mem_range.mp hi) _
  simp only [instanceValue, ec]

/-- Each layer keeps the same instance point for the two branches. The host at
that point is exactly the sum of the 512-slot table products entering the position rounds. -/
theorem cross_exit (w : List F) (v t y z : ℕ → F) :
    weightedProduct (fun j ↦ w.getD j 0) t t + weightedProduct v y z =
      (∑ s ∈ range 1024, aTabA t s * cycleB w (fun _ ↦ 0) t s) +
      (∑ s ∈ range 2048, crossA y s * crossB v y z s) := by
  rw [cycle_sum, cross_sum]
  simp [weightedProduct]

theorem cycle_exit (w v : List F) (d t y : ℕ → F) :
    weightedProduct (fun j ↦ w.getD j 0) t t + weightedProduct (fun j ↦ v.getD j 0) y y +
      weightedDirect d y =
      (∑ s ∈ range 1024, aTabA t s * cycleB w (fun _ ↦ 0) t s) +
      (∑ s ∈ range 1024, aTabA y s * cycleB v d y s) := by
  rw [cycle_sum, cycle_sum]
  simp only [zero_mul, zero_add, sum_add_distrib, weightedProduct, weightedDirect]
  ring

end Algebra

section Rounds

/-- The state before applying the backward round, even when the proposed endpoint is false. -/
noncomputable def backStart (s : ℕ) (endState : KeccakState) (last : Bool) : KeccakState :=
  if last then (roundPerm (keccakRC.getD (s+5) 0)).symm endState else backTwo s endState

noncomputable def backEnd (s : ℕ) (endState : KeccakState) (last : Bool) : KeccakState :=
  if last then endState else backStart s endState true

def backRC (s : ℕ) (last : Bool) : UInt64 :=
  keccakRC.getD (if last then s+5 else s+4) 0

theorem back_round (s : ℕ) (endState : KeccakState) (last : Bool) :
    Keccak.round (backStart s endState last) (backRC s last) = backEnd s endState last := by
  cases last with
  | false => exact (roundPerm (keccakRC.getD (s+4) 0)).apply_symm_apply _
  | true => exact (roundPerm (keccakRC.getD (s+5) 0)).apply_symm_apply _

variable {F : Type} [Field F] [CharP F 2]

/-- Removing the public iota bits yields chi of the linear state. -/
theorem back_pre_iota (s : ℕ) (e : KeccakState) (last : Bool) (j : ℕ) (hj : j < 1600) :
    (bitF (sbit (backEnd s e last) j) : F) + bitF (iotaB (backRC s last) j) =
      bitF (chiB (Lb (sbit (backStart s e last))) j) := by
  rw [← back_round, sbit_round _ _ hj, roundB, bitF_xor]
  simp [add_assoc,CharTwo.add_self_eq_zero]

/-- A backward cross layer, on one arbitrary state, recovers the original
linear weighted value after transposing through the inverse linear map. -/
theorem back_cross_value [Finite F] (w : ℕ → F) (state : KeccakState) :
    let b := sbit state
    let y := chiB (Lb b)
    weightedProduct (fun j ↦ (inverseRoundWeights w).getD j 0) (fun j ↦ bitF (y j))
      (fun j ↦ bitF (chiB y j)) = weightedDirect w (fun j ↦ bitF (b j)) := by
  dsimp only
  unfold weightedDirect weightedProduct
  rw [← weighted_bits w (sbit state)]
  refine sum_congr rfl fun j _ ↦ congrArg ((inverseRoundWeights w).getD j 0 * ·) ?_
  simpa only [crossBit, bitF_xor, bitF_not, bitF_and] using
    congrArg (bitF (F := F)) (cross_chi (Lb (sbit state)) j)

/-- The forward host adds iota at its input challenge. The backward endpoint
adds it at the *output* challenge, after computing its new linear weights. -/
theorem strip_iota (w : ℕ → F) (pre : KeccakState) (rc : UInt64) :
    weightedDirect w (fun j ↦ bitF (sbit (Keccak.round pre rc) j)) =
      weightedProduct w (fun j ↦ bitF (Lb (sbit pre) j)) (fun j ↦ bitF (Lb (sbit pre) j)) +
      weightedDirect w (fun j ↦ bitF (iotaB rc j)) := by
  simp only [weightedDirect, weightedProduct, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [sbit_round _ _ (mem_range.mp hj), roundB, bitF_xor, Six.bitF_chiB, mul_add]

end Rounds
end Lvm6.KBB.Four

end

section
-- FourCheckpointPlacement
set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters Lvm6.SPB Lvm6.KsH

/-- The first 256 rows in the signature band of each child start independent sponges. -/
def freshRow (child i : ℕ) : ℕ := 4096 * child + 3072 + i

/-- Physical message address in the inherited stack. -/
def messageAddr (child i lane : ℕ) : ℕ := 2048 * (928 + lane) + 1024 * child + i

/-- Address of the same word in the input checkpoint. -/
def inputAddr (child i lane : ℕ) : ℕ := 8192 * lane + freshRow child i

theorem fresh_not_cont {child i : ℕ} (hc : child < 2) (hi : i < 256) :
    freshRow child i ∉ contRowsB := by
  rw [mem_contRowsB]
  unfold freshRow
  omega

/-- In a linked logical stack the 8,704 omitted message words have a second source. -/
theorem linked_message {q : Stack} (link : LinkRelB q) {child i lane : ℕ}
    (hc : child < 2) (hi : i < 256) (hl : lane < 17) :
    q (messageAddr child i lane) = q (inputAddr child i lane) := by
  have bounds : freshRow child i < 2^13 := by unfold freshRow; omega
  have half : freshRow child i / 4096 = child := by unfold freshRow; omega
  have row : freshRow child i % 4096 = 3072+i := by unfold freshRow; omega
  have e := link (freshRow child i) bounds lane (by omega)
  rw [ite_eq_right (fresh_not_cont hc hi), ite_eq_left hl, zero_add] at e
  simp only [spOfB, msgH, Lvm.KG.ksSplitN, Nat.reducePow, Nat.reduceSub, row,
    half, show ¬3072+i < 3072 by omega, ite_false, xOfB] at e
  unfold messageAddr inputAddr
  rw [show 8192*lane + freshRow child i = freshRow child i + 8192*lane by omega, e]
  apply congrArg q
  omega

/-- Read the logically retained X words through the corresponding input checkpoint. -/
def messageSource (a : ℕ) : ℕ :=
  if 2048*928 ≤ a ∧ a < 2048*945 ∧ a % 1024 < 256 then
    inputAddr (a / 1024 % 2) (a % 1024) (a / 2048 - 928)
  else a

theorem source_message {child i lane : ℕ} (hc : child < 2) (hi : i < 256) (hl : lane < 17) :
    messageSource (messageAddr child i lane) = inputAddr child i lane := by
  unfold messageSource messageAddr
  split_ifs with h
  · unfold inputAddr freshRow
    omega
  · omega

theorem source_input {child i lane : ℕ} (hc : child < 2) (hi : i < 256) (hl : lane < 17) :
    messageSource (inputAddr child i lane) = inputAddr child i lane := by
  unfold messageSource inputAddr freshRow
  split_ifs <;> omega

/-- On an arbitrary physical witness, reads of both copies give the same restored word. -/
theorem restored_message (physical : Stack) {child i lane : ℕ}
    (hc : child < 2) (hi : i < 256) (hl : lane < 17) :
    (physical ∘ messageSource) (messageAddr child i lane) =
      (physical ∘ messageSource) (inputAddr child i lane) := by
  simp only [Function.comp_apply, source_message hc hi hl, source_input hc hi hl]

/-- Restoring this subcube represents the same logical stack on any linked witness. -/
theorem source_preserves {q : Stack} (link : LinkRelB q) (a : ℕ) :
    q (messageSource a) = q a := by
  unfold messageSource
  split_ifs with h
  · have hc : a/1024%2 < 2 := Nat.mod_lt _ (by decide)
    have hl : a/2048 - 928 < 17 := by omega
    rw [← linked_message link hc h.2.2 hl]
    congr 1
    unfold messageAddr
    omega
  · rfl

/-- Slot 37 holds the logical result pages whose physical cells are X prefixes in slot 29. -/
def childAddr (a : ℕ) : ℕ :=
  if 37*65536 ≤ a ∧ a < 37*65536+17*2048 ∧ a%1024 < 256 then a-8*65536
  else messageSource a

def childStack (q : Stack) : Stack := q ∘ childAddr

end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.SPB Finset
open Lvm.ASM (εS)
open scoped ENNReal

structure PivotOut where
  sent : List E2
  beta : E2
  value : E2
  carry : E2

def values {n : ℕ} (a : List E2) (i : Fin n) : E2 := a.getD i.val 0

def pivotValue (n : ℕ) (base : E2) (m : List E2) (beta : E2) : E2 :=
  base + ∑ i : Fin n, values m i * beta^(i.val+1)

def pivotWithBase (n : ℕ) (total base : E2) : VerifierProgram PivotOut := do
  let m ← e2Reads n
  let x ← e2Sample 3
  pure ⟨m, x, pivotValue n base m x, total-base⟩

def pivot (split : Bool) (n : ℕ) (total : E2) : VerifierProgram PivotOut :=
  if split then e2Read >>= fun base ↦ pivotWithBase n total base else pivotWithBase n total total

/-- Both the successor functional and the independently carried rider value must hold. -/
def PivotHolds {n : ℕ} (out : PivotOut) (a b : Fin n → E2) (rider : E2) : Prop :=
  out.carry = rider ∧ out.value = (∑ i, values out.sent i * b i) +
    ∑ i, a i * out.beta^(i.val+1)

section Sound
variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

theorem pivot_budget {n : ℕ} (hn : n ≤ 6) : ((1 : ℕ) : ℝ≥0∞) * errG 3 n + 0 ≤ εS := by
  apply errG_le_εS
  have hc : (n : ℚ) ≤ 6 := by exact_mod_cast hn
  unfold grpEps epsS
  norm_num
  linarith

open Classical in
noncomputable def pivotWithBaseSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (n : ℕ) (a b : β → Fin (n+1) → E2) (rider : β → E2) (total base : E2)
    (bound : ((1 : ℕ) : ℝ≥0∞)*errG 3 (n+1) + T ≤ εS) :
    Spec (pivotWithBase (n+1) total base)
      (Doomed C (fun q ↦ total = (∑ i, a q i*b q i) + rider q ∧ R q))
      (fun o hist ↦ o.sent.length = n+1 ∧ o.carry = total - base ∧
        Doomed C (fun q ↦ PivotHolds o (a q) (b q) (rider q) ∧ R q) hist)
      εS 0 T := by
  unfold pivotWithBase
  refine (e2ReadsSpec (T := 0) hst _ zero_le n).bind' fun m ↦ ?_
  by_cases hm : m.length = n+1
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hm hd.1) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  let out := fun x ↦ (⟨m,x,pivotValue (n+1) base m x,total-base⟩ : PivotOut)
  refine ((doomE2SampleSpec hst hcard
    (fun q ↦ total = (∑ i, a q i*b q i) + rider q ∧ R q)
    (fun x q ↦ PivotHolds (out x) (a q) (b q) (rider q) ∧ R q)
    (errG 3 (n+1)) (fun q bad ↦ ?_) bound).mono
    (fun _ hd ↦ hd.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun x ↦ ?_
  · by_cases hr : R q
    · have hbad : total ≠ (∑ i, a q i*b q i) + rider q := fun e ↦ bad ⟨e,hr⟩
      exact (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1,h.2.1⟩).trans
        (pivot_transfer (by decide : 3 ≤ 64) (a q) (b q) (values m) base total (rider q) hbad)
    · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hr h.2.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · exact (Spec.ret _).mono (fun _ hd ↦ ⟨hm,rfl,hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
noncomputable def pivotSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (split : Bool) (n : ℕ) (a b : β → Fin (n+1) → E2) (rider : β → E2) (total : E2)
    (bound : ((1 : ℕ) : ℝ≥0∞)*errG 3 (n+1) + T ≤ εS) :
    Spec (pivot split (n+1) total)
      (Doomed C (fun q ↦ total = (∑ i, a q i*b q i) + rider q ∧ R q))
      (fun o hist ↦ o.sent.length = n+1 ∧ Doomed C (fun q ↦ PivotHolds o (a q) (b q) (rider q) ∧ R q) hist)
      εS 0 T := by
  cases split with
  | false =>
    exact (pivotWithBaseSpec hst hcard R n a b rider total total bound).mono
      (fun _ h ↦ h) (fun _ _ h ↦ ⟨h.1,h.2.2⟩) le_rfl le_rfl le_rfl
  | true =>
    exact (e2ReadSpec (T := 0) hst _ zero_le).bind' fun base ↦
      (pivotWithBaseSpec hst hcard R n a b rider total base bound).mono
        (fun _ h ↦ h) (fun _ _ h ↦ ⟨h.1,h.2.2⟩) le_rfl le_rfl le_rfl

end Sound
end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.SPB Lvm6.KsH
open Lvm.ASM (εS)
open scoped ENNReal

structure Start where
  row : List E2
  seg : List E2
  lane : List E2

def Start.point (s : Start) := s.row ++ s.seg
def Start.mask (s : Start) : List E2 := Six.rhoPowF ++ s.lane.drop 2
def Start.weights (s : Start) := firstWeightsF s.lane

def Start.Shape (s : Start) : Prop :=
  s.row.length = 13 ∧ s.seg.length = 3 ∧ s.lane.length = 5 ∧
  s.point.length = 16 ∧ s.mask.length = 9 ∧ ne01 s.point ∧ ne01 s.mask

def starter : VerifierProgram Start := do
  let (r, sl) ← head
  let s : Start := ⟨r, sl.take 3, sl.drop 3⟩
  VerifierProgram.require (ne01 s.point ∧ ne01 s.mask)
  pure s

/-- All logical reads, including yOfB, use this same restored physical table. -/
def logicalStack (physical : Stack) : Stack := (Dup.dupS physical) ∘ childAddr

noncomputable def Start.holds (s : Start) (physical : Stack) : Prop :=
  let q := logicalStack physical
  let states := fun back m x ↦ sbit (middle back 13 q (yOfB q) m x)
  Six.claimSumB (states false) 13 s.point s.weights +
    Six.claimSumB (states true) 13 s.point s.weights = 0

open Classical in
noncomputable def starterSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (stk : β → Stack) :
    Spec starter (Doomed C (fun q ↦ Lvm.KG.OutRel 13 25 (logicalStack (stk q))
      (yOfB (logicalStack (stk q))) ∧ R q))
      (fun s hist ↦ s.Shape ∧ Doomed C (fun q ↦ s.holds (stk q) ∧ R q) hist) εS 0 0 := by
  let c := fun q ↦ logicalStack (stk q)
  unfold starter
  refine (headSpec hst hcard R c (fun q ↦ yOfB (c q))).bind' fun (r,sl) ↦ ?_
  let s : Start := ⟨r,sl.take 3,sl.drop 3⟩
  by_cases lens : r.length = 13 ∧ sl.length = 8
  swap
  · exact Spec.dead.mono (fun _ hd ↦ lens ⟨hd.1,hd.2.1⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
  have hs : s.seg.length = 3 := by simp [s,lens.2]
  have hl : s.lane.length = 5 := by simp [s,lens.2]
  refine (Spec.require (fun _ hd hg ↦ ⟨?_,Doomed.mono hd.2.2 fun q ⟨hv,hr⟩ ↦ ⟨?_,hr⟩⟩)).bind' fun _ ↦ Spec.ret s
  · exact ⟨lens.1,hs,hl,by simp [Start.point,s,lens.1,lens.2],
      by simp [Start.mask,Six.rhoPowF_length,hl],hg.1,hg.2⟩
  · have eq := starter_eq 13 (middle false 13 (c q) (yOfB (c q)))
        (middle true 13 (c q) (yOfB (c q))) r s.seg s.lane lens.1 hs hl
    have cat : s.seg ++ s.lane = sl := List.take_append_drop _ _
    rw [cat] at eq
    change s.holds (stk q) at hv
    change foldTF (foldTF _ r) sl 0 = 0
    rw [eq]
    dsimp only [Start.holds, Start.weights, Start.point, c, s] at hv ⊢
    exact hv

end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.K Lvm6.Ride Lvm6.SPB Lvm6.KsH Finset

/-- The selected round constant only depends on the segment's two low bits. -/
def segmentIota (point w : List E2) (offset : ℕ) : E2 :=
  sumF ((List.range 8).map fun m ↦
    eqAtF (point.drop 13) m * sumF ((List.range 64).filterMap fun j ↦
      if (Lvm.keccakRC.getD (6*(m%4)+offset) 0).toNat.testBit j then some (w.getD j 0) else none))

theorem segmentIota_eq (p w : List E2) (offset : ℕ) :
    segmentIota p w offset =
    ∑ m ∈ range 8, eqAtF (p.drop 13) m * iotaWF (keccakRC.getD (6*(m%4)+offset) 0) w := by
  unfold segmentIota
  rw [sumF_map_range]
  refine sum_congr rfl fun m _ ↦ congrArg (_ * ·) ?_
  rw [sumF_filterMap_range, iotaWF, keccakRC_eqV]

/-- At each row, expose the Keccak inputs immediately before the forward chi
and immediately after the chi of the first backward round. -/
noncomputable def forwardBits (col : Stack) (u j : ℕ) : E2 :=
  let m := (u/8192)%4
  let st := roundsFrom (6*m) 3 (checkpoint 13 col (yOfB col) m (u%8192))
  bitF (Lb (sbit st) j)

noncomputable def backwardRow (col : Stack) (u : ℕ) : ℕ → Bool :=
  chiB (Lb (sbit (tableState 13 (middle true 13 col (yOfB col)) u)))

noncomputable def firstCube (s : Start) (physical : Stack) (acc : List E2) : E2 :=
  let col := logicalStack physical
  let w := fun j ↦ s.weights.getD j 0
  let v := inverseRoundWeights w
  eqCubeSumF s.point 16 (instanceValue 16 w (fun j ↦ v.getD j 0) (fun _ ↦ 0)
    (forwardBits col) (fun u j ↦ bitF (backwardRow col u j))
    (fun u j ↦ bitF (chiB (backwardRow col u) j))) acc

theorem firstCube_family {β : Type} (s : Start) (hs : s.point.length = 16) (stk : β → Stack) :
    EqFamilyF (fun q acc ↦ firstCube s (stk q) acc) s.point 2 :=
  instance_family _ _ hs _ _ _ _ _ _

theorem firstCube_start (s : Start) (physical : Stack) (hp : s.point.length = 16) :
    firstCube s physical [] = segmentIota s.point s.weights 3 ↔ s.holds physical := by
  let col := logicalStack physical
  let w := fun j ↦ s.weights.getD j 0
  let f := middle false 13 col (yOfB col)
  let b := middle true 13 col (yOfB col)
  have frow (u : ℕ) :
      weightedProduct w (forwardBits col u) (forwardBits col u) +
        iotaWF (keccakRC.getD (6*((u/8192)%4)+3) 0) s.weights =
      weightedDirect w (fun j ↦ bitF (sbit (tableState 13 f u) j)) := by
    let m := (u/8192)%4
    let st := checkpoint 13 col (yOfB col) m (u%8192)
    have hm : m < 4 := Nat.mod_lt _ (by decide)
    have e := @roundsFrom_succ (6*m) 3 (by omega) st
    change _ = weightedDirect w (fun j ↦ bitF (sbit (roundsFrom (6*m) 4 st) j))
    rw [e, strip_iota]
    apply congrArg (_ + ·)
    exact (sum_iotaBF _ _).symm
  have brow (u : ℕ) := back_cross_value w (tableState 13 b u)
  have total : firstCube s physical [] + segmentIota s.point s.weights 3 =
      Six.claimSumB (fun m x ↦ sbit (f m x)) 13 s.point s.weights +
      Six.claimSumB (fun m x ↦ sbit (b m x)) 13 s.point s.weights := by
    rw [firstCube, instance_start, segmentIota_eq, ← Six.sum_segmentB (h := 13) hp]
    unfold Six.claimSumB
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← mul_add, ← mul_add]
    refine congrArg (eqAtF s.point u * ·) ?_
    have h := frow u
    have k := brow u
    have z : weightedDirect (fun _ ↦ (0:E2)) (fun j ↦ bitF (backwardRow col u j)) = 0 := by
      simp only [weightedDirect, zero_mul, sum_const_zero]
    rw [z, add_zero]
    have row := congrArg₂ (· + ·) h k
    rw [add_right_comm] at row
    simp only [backwardRow, w, col, f, b, tableState, weightedDirect, Nat.reducePow] at row ⊢
    with_reducible_and_instances exact row
  dsimp only [Start.holds]
  dsimp only [f, b, col] at total
  rw [← total, addF_eq_zero_iff]

end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.K Lvm6.SPB Finset

section Halves
variable {F : Type} [Field F]

def half {n : ℕ} (a : ℕ → F) (i : Fin n) (j : ℕ) := a (512*i.val+j)

theorem half_dot (n : ℕ) (a b : ℕ → F) :
    ∑ i : Fin n, ∑ j ∈ range 512, half a i j * half b i j =
      ∑ j ∈ range (n*512), a j * b j := by
  rw [sum_range_mulB]
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ ∑ j ∈ range 512, a (512*i+j) * b (512*i+j)) n

def crossAs (t y : ℕ → F) : Fin 6 → ℕ → F :=
  Fin.addCases (m := 2) (n := 4) (half (aTabA t)) (half (crossA y))

def crossBs (w : List F) (v t y z : ℕ → F) : Fin 6 → ℕ → F :=
  Fin.addCases (m := 2) (n := 4) (half (cycleB w (fun _ ↦ 0) t)) (half (crossB v y z))

theorem halves_cross_start (w : List F) (v t y z : ℕ → F) :
    (∑ i, ∑ j ∈ range 512, crossAs t y i j * crossBs w v t y z i j) =
    weightedProduct (fun j ↦ w.getD j 0) t t + weightedProduct v y z := by
  rw [Fin.sum_univ_add (a := 2) (b := 4)
    (fun i ↦ ∑ j ∈ range 512, crossAs t y i j * crossBs w v t y z i j)]
  simp only [crossAs, crossBs, Fin.addCases_left, Fin.addCases_right]
  exact (congrArg₂ (· + ·) (half_dot 2 _ _) (half_dot 4 _ _)).trans (cross_exit w v t y z).symm

end Halves

noncomputable def firstAs (q : Stack) (p : List E2) : Fin 6 → ℕ → E2 :=
  let c := logicalStack q
  crossAs (column 16 (forwardBits c) p) (column 16 (fun u j ↦ bitF (backwardRow c u j)) p)

noncomputable def firstBs (s : Start) (q : Stack) (p : List E2) : Fin 6 → ℕ → E2 :=
  let c := logicalStack q
  let v := inverseRoundWeights (fun j ↦ s.weights.getD j 0)
  crossBs s.weights (fun j ↦ v.getD j 0) (column 16 (forwardBits c) p)
    (column 16 (fun u j ↦ bitF (backwardRow c u j)) p)
    (column 16 (fun u j ↦ bitF (chiB (backwardRow c u) j)) p)

noncomputable def firstPositions (s : Start) (q : Stack) (p acc : List E2) : E2 :=
  eqCubeSumF s.mask 9 (positionTerms (maskedPositions (firstAs q p) s.mask) (firstBs s q p)) acc

theorem firstPositions_family {β : Type} (s : Start) (hs : s.mask.length = 9)
    (stk : β → Stack) (p : List E2) :
    EqFamilyF (fun q acc ↦ firstPositions s (stk q) p acc) s.mask 2 :=
  position_eq_family _ hs _ _

theorem firstPositions_input (s : Start) (hs : s.Shape) (q : Stack) (p : List E2) (hp : p.length = 16) :
    firstPositions s q p [] = firstCube s q p := by
  rw [firstPositions, position_eq_nil _ _ _ hs.2.2.2.2.2.2, firstCube,
    eqCubeSumF_full _ 16 _ hp hs.2.2.2.1]
  dsimp only [instanceValue, firstAs, firstBs]
  rw [halves_cross_start]
  simp only [weightedDirect, zero_mul, sum_const_zero, add_zero]

theorem firstPositions_output (s : Start) (hs : s.mask.length = 9) (q : Stack)
    (p z : List E2) (hz : z.length = 9) :
    firstPositions s q p z = ∑ i,
      aMle (maskedPositions (firstAs q p) s.mask i) 0 z * aMle (firstBs s q p i) 0 z :=
  eqCubeSumF_full _ 9 _ hz hs

end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride Lvm6.SPB Finset
open Lvm.ASM (εS)
open scoped ENNReal

structure FirstOut where
  point : List E2
  positions : List E2
  tail : PivotOut
  lam : E2
  scale : E2

def firstLayer (s : Start) (ya yb : E2) : VerifierProgram FirstOut := do
  let lam ← e2Sample gC1
  let scale ← e2Sample gC1
  let v ← packRoundsN gC3 s.point (segmentIota s.point s.weights 3 + scale * (ya + lam * yb))
  let p ← packRoundsN gC3 s.mask v.1
  let t ← pivot true 6 p.1
  pure ⟨v.2, p.2, t, lam, scale⟩

noncomputable def posA (s : Start) (q : Stack) (p z : List E2) (i : Fin 6) : E2 :=
  aMle (maskedPositions (firstAs q p) s.mask i) 0 z

noncomputable def posB (s : Start) (q : Stack) (p z : List E2) (i : Fin 6) : E2 :=
  aMle (firstBs s q p i) 0 z

noncomputable def FirstOut.holds {β : Type} (o : FirstOut) (s : Start) (stk : β → Stack)
    (ar : E2 → AccRider β) (q : β) : Prop :=
  PivotHolds o.tail (posA s (stk q) o.point o.positions) (posB s (stk q) o.point o.positions)
    (o.scale * (ar o.lam).P q (s.point.map some ++ s.mask.map some) (o.point ++ o.positions))

open Classical in
noncomputable def firstLayerSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (rd : Rider β) (ar : E2 → AccRider β) (SA SB : β → E2)
    (hstart : ∀ l q, (ar l).P q [] [] = SA q + l * SB q)
    (s : Start) (hs : s.Shape) (stk : β → Stack) (ya yb : E2) :
    Spec (firstLayer s ya yb)
      (Doomed C (fun q ↦ s.holds (stk q) ∧ ZeroOnF (rd.δ q) [] 21 ∧ ya = SA q ∧ yb = SB q ∧ R q))
      (fun o hist ↦ o.point.length = 16 ∧ o.positions.length = 9 ∧ o.tail.sent.length = 6 ∧
        Doomed C (fun q ↦ o.holds s stk ar q ∧ ZeroOnF (rd.δ q) o.point 21 ∧ R q) hist) εS 0 0 := by
  obtain ⟨_,_,_,hp,hm,hpne,hmne⟩ := (show s.Shape from hs)
  unfold firstLayer
  refine ((Six.joinSpecK (T := 0) hst hcard (g := gC1) (by decide) ya yb SA SB
    (fun q ↦ s.holds (stk q) ∧ ZeroOnF (rd.δ q) [] 21 ∧ R q) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨ha,hb,hc,hz,hr⟩ ↦ ⟨hc,hz,ha,hb,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lam ↦ ?_
  refine ((Six.joinSpecK (T := 0) hst hcard (g := gC1) (by decide)
    (segmentIota s.point s.weights 3) (ya + lam * yb)
    (fun q ↦ firstCube s (stk q) []) (fun q ↦ (ar lam).P q [] [])
    (fun q ↦ ZeroOnF (rd.δ q) [] 21 ∧ R q) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hr,hz,hR⟩ ↦
      ⟨Six.JoinsTo.of_eq (hr.trans (hstart lam q)), (firstCube_start s (stk q) hp).mp hv.symm, hz, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun scale ↦ ?_
  refine ((packGNSpecDyn (T := 0) hst hcard R (fun acc q ↦ ZeroOnF (rd.δ q) acc 21)
    ((EqFamilyF.mono (firstCube_family s hp stk) (by decide : 2 ≤ 3)).addMul
      ((ar lam).toMixRider.eqFamily [] [] s.point rfl (by rw [hp]; decide) hpne) (by decide) scale)
    (by decide) (g := gC3) (by decide)
    (fun acc q hacc hn ↦ zeroOn_dyn_escape (by decide) rd.δ 21 (by decide) acc q (by omega) hn)
    errG_c3 s.point [] _ rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hz,hr⟩ ↦
      ⟨Six.JoinsTo.of_eq (by rw [hv, MixRider.eq_nil]),hz,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun v ↦ ?_
  by_cases hvp : v.2.length = 16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hvp (hd.1.trans hp)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((packGNSpec (T := 0) hst hcard (fun q ↦ ZeroOnF (rd.δ q) v.2 21 ∧ R q)
    ((EqFamilyF.mono (firstPositions_family s hm stk v.2) (by decide : 2 ≤ 3)).addMul
      ((ar lam).toMixRider.eqFamily (s.point.map some) v.2 s.mask
        (by rw [List.length_map,hp,hvp]) (by rw [hvp,hm]; decide) hmne) (by decide) scale)
    (by decide) (g := gC3) (by decide) errG_c3 s.mask [] v.1 rfl).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hz,hr⟩ ↦ ⟨by
      simp only [MixRider.eq_nil,List.nil_append] at hv ⊢
      rw [List.take_of_length_le (by omega : s.point.length ≤ v.2.length)]
      rw [firstPositions_input s hs (stk q) v.2 hvp] at hv
      exact hv, hz, hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun p ↦ ?_
  by_cases hpp : p.2.length = 9
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hpp (hd.1.trans hm)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((pivotSpec hst hcard (fun q ↦ ZeroOnF (rd.δ q) v.2 21 ∧ R q) true 5
    (fun q ↦ posA s (stk q) v.2 p.2) (fun q ↦ posB s (stk q) v.2 p.2)
    (fun q ↦ scale * (ar lam).P q (s.point.map some ++ s.mask.map some) (v.2 ++ p.2))
    p.1 (pivot_budget (by decide : 6 ≤ 6))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      simp only [List.nil_append]
      rw [firstPositions_output s hm _ _ _ hpp,
        (ar lam).toMixRider.eq_full _ _ _ q (hpp.trans hm.symm)]
      exact hv,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hvp,hpp,hd.1,hd.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Finset

section
variable {F : Type} [Field F]

/-- At flat position s, use the beta power of its table half. The reciprocal
equality mask acts only on A of the first layer. -/
def pivotA (start : ℕ) (p : List F) (mask : ℕ → F) (beta : F) (s : ℕ) : F :=
  beta^(start + s/512 + 1) * eqAtF p (s%512) * mask (s%512)

/-- B at that position is weighted by the value sent for the same half. -/
def pivotB (start : ℕ) (p : List F) (m : ℕ → F) (s : ℕ) : F :=
  m (start + s/512) * eqAtF p (s%512)

theorem pivot_halves (n start : ℕ) (p : List F) (mask m a b : ℕ → F) (beta : F) :
    (∑ i : Fin n,
      (aMle (fun j ↦ half a i j * mask j) 0 p * beta^(start+i.val+1) +
        m (start+i.val) * aMle (half b i) 0 p)) =
    ∑ s ∈ range (n*512),
      (pivotA start p mask beta s * a s + pivotB start p m s * b s) := by
  rw [sum_range_mulB]
  rw [← Fin.sum_univ_eq_sum_range _ n]
  apply sum_congr rfl
  intro i _
  simp only [aMle, Nat.mul_zero, zero_add, half, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have t : j < 512 := mem_range.mp hj
  have d : (i.val * 512 + j)/512 = i.val := by omega
  have r : (i.val * 512 + j)%512 = j := by omega
  simp only [pivotA, pivotB, d, r, Nat.mul_comm 512 i.val]
  ring

/-- Two forward half-tables precede the backward half-tables in the
transcript. The offset also enters the beta power of each backward half. -/
theorem pivot_blocks (n : ℕ) (p : List F) (mask m fa fb ba bb : ℕ → F) (beta : F) :
    (∑ i : Fin (2+n),
      (aMle (fun j ↦ Fin.addCases (half fa) (half ba) i j * mask j) 0 p * beta^(i.val+1) +
        m i.val * aMle (Fin.addCases (half fb) (half bb) i) 0 p)) =
    (∑ j ∈ range 1024, (pivotA 0 p mask beta j * fa j + pivotB 0 p m j * fb j)) +
    ∑ j ∈ range (n*512), (pivotA 2 p mask beta j * ba j + pivotB 2 p m j * bb j) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
  exact congrArg₂ (· + ·) (by simpa using pivot_halves 2 0 p mask m fa fb beta)
    (pivot_halves n 2 p mask m ba bb beta)


end

/-- Expand the actual first-layer exit on the two physical instance tables.
The scale and the accumulator residual do not enter either position weight. -/
theorem first_transport (s : Start) (physical : Stack) (p z : List E2)
    (t : PivotOut) (rider : E2)
    (h : PivotHolds t (posA s physical p z) (posB s physical p z) rider) :
    let col := logicalStack physical
    let fw := column 16 (forwardBits col) p
    let bw := column 16 (fun u j ↦ bitF (backwardRow col u j)) p
    let bz := column 16 (fun u j ↦ bitF (chiB (backwardRow col u) j)) p
    let w := fun j ↦ (inverseRoundWeights (fun j ↦ s.weights.getD j 0)).getD j 0
    let mask := fun j ↦ (eqAtF s.mask j)⁻¹
    let m := fun j ↦ t.sent.getD j 0
    t.carry = rider ∧ t.value =
      (∑ j ∈ range 1024, (pivotA 0 z mask t.beta j * aTabA fw j +
        pivotB 0 z m j * cycleB s.weights (fun _ ↦ 0) fw j)) +
      ∑ j ∈ range 2048, (pivotA 2 z mask t.beta j * crossA bw j +
        pivotB 2 z m j * crossB w bw bz j) := by
  dsimp only
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← sum_add_distrib]
  conv_lhs => arg 2; ext i; rw [add_comm]
  let col := logicalStack physical
  let fw := column 16 (forwardBits col) p
  let bw := column 16 (fun u j ↦ bitF (backwardRow col u j)) p
  let bz := column 16 (fun u j ↦ bitF (chiB (backwardRow col u) j)) p
  let w := fun j ↦ (inverseRoundWeights (fun j ↦ s.weights.getD j 0)).getD j 0
  let mask := fun j ↦ (eqAtF s.mask j)⁻¹
  let m := fun j ↦ t.sent.getD j 0
  have eq := pivot_blocks 4 z mask m (aTabA fw) (cycleB s.weights (fun _ ↦ 0) fw)
    (crossA bw) (crossB w bw bz) t.beta
  have hm (i : Fin 6) : maskedPositions (firstAs physical p) s.mask i =
      fun j ↦ Fin.addCases (m := 2) (n := 4) (half (aTabA fw)) (half (crossA bw)) i j * mask j := by
    funext j
    simp only [maskedPositions, div_eq_mul_inv]
    rfl
  simp only [posA, posB, hm, firstBs, crossBs, values]
  with_reducible_and_instances exact eq

end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset

section
variable {F : Type} [Field F]

def cycleVector (a b : ℕ → F) (w : List F) (extra : ℕ → F) : List F :=
  (List.range 1600).map fun j ↦ cycleCoefficient a b w extra ((j/64)%5) (j/320) (j%64)

theorem cycle_flat (a b : ℕ → F) (w : List F) (extra t : ℕ → F) :
    ∑ j ∈ range 1024, (a j * aTabA t j + b j * cycleB w extra t j) =
      a 960 + weightedDirect (fun j ↦ (cycleVector a b w extra).getD j 0) t := by
  rw [cycle_pullback, weightedDirect, sum1600_xyz]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro x hx
  simp only [mem_range] at hx hy hz
  let j := 64*(x+5*y)+z
  have hj : j < 1600 := by dsimp [j]; omega
  have hidx : (j/64%5, j/320, j%64) = (x,y,z) := by
    dsimp [j]
    congr 1 <;> (try congr 1) <;> omega
  change _ = (cycleVector a b w extra).getD j 0 * t j
  simp only [cycleVector, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some]
  rw [Prod.mk.injEq, Prod.mk.injEq] at hidx
  rw [hidx.1, hidx.2.1, hidx.2.2]
  rfl

theorem weighted_column (n : ℕ) (w : ℕ → F) (v : ℕ → ℕ → F) (p : List F) :
    weightedDirect w (column n v p) =
      ∑ i ∈ range (2^n), eqAtF p i * weightedDirect w (v i) := by
  simp only [weightedDirect, column, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem cross_flat (a b w y z : ℕ → F) :
    ∑ j ∈ range 2048, (a j * crossA y j + b j * crossB w y z j) =
      a 1600 + (weightedDirect (crossY a b w) y + weightedDirect (crossZ b w) z) := by
  rw [cross_pullback, sum_add_distrib]
  rfl

variable [CharP F 2]

theorem column_transpose (n : ℕ) (w : List F) (v : ℕ → ℕ → Bool) (p : List F) :
    weightedDirect (fun j ↦ w.getD j 0) (column n (fun u j ↦ bitF (Lb (v u) j)) p) =
    weightedDirect (fun j ↦ (linearTransposeF w).getD j 0) (column n (fun u j ↦ bitF (v u j)) p) := by
  rw [weighted_column, weighted_column]
  exact sum_congr rfl fun u _ ↦ congrArg (_ * ·) (transpose_bitsF w (v u))

end

structure Weights where
  forward : List E2
  backward : List E2
  direct : List E2

/-- State claims at a layer boundary. The last component is present when
the reverse branch refers to both chi(y) and y. -/
def linearValue (w : Weights) (f y z : ℕ → E2) : E2 :=
  weightedDirect (fun j ↦ w.forward.getD j 0) f +
  weightedDirect (fun j ↦ w.backward.getD j 0) z +
  weightedDirect (fun j ↦ w.direct.getD j 0) y

def vector (f : ℕ → E2) : List E2 := (List.range 1600).map f

theorem weighted_vector (f v : ℕ → E2) :
    weightedDirect (fun j ↦ (vector f).getD j 0) v = weightedDirect f v := by
  apply sum_congr rfl
  intro j hj
  simp only [vector, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (mem_range.mp hj), Option.map_some, Option.getD_some]

/-- Pull a six-half pivot through one forward cycle and the reverse cross
table. These coefficients depend only on the transcript. -/
def crossWeights (f : List E2) (v a b c d : ℕ → E2) : Weights :=
  ⟨linearTransposeF (cycleVector a b f (fun _ ↦ 0)), vector (crossZ d v), vector (crossY c d v)⟩

theorem cross_step (f : List E2) (v a b c d : ℕ → E2)
    (state : ℕ → ℕ → Bool) (x y : ℕ → E2) (p : List E2) :
    let l := column 16 (fun u j ↦ bitF (Lb (state u) j)) p
    (∑ j ∈ range 1024, (a j * aTabA l j + b j * cycleB f (fun _ ↦ 0) l j)) +
      (∑ j ∈ range 2048, (c j * crossA x j + d j * crossB v x y j)) =
      (a 960 + c 1600) + linearValue (crossWeights f v a b c d)
        (column 16 (fun u j ↦ bitF (state u j)) p) x y := by
  dsimp only
  rw [cycle_flat, cross_flat, column_transpose, linearValue, crossWeights]
  dsimp only
  rw [weighted_vector, weighted_vector]
  ring

def firstForward (col : Stack) (u : ℕ) : ℕ → Bool :=
  let m := (u/8192)%4
  sbit (roundsFrom (6*m) 3 (checkpoint 13 col (yOfB col) m (u%8192)))

/-- The first pivot's corrected linear value and independent accumulator
residual are simultaneously true for the same proposed physical witness. -/
theorem first_successor (s : Start) (physical : Stack) (p z : List E2)
    (t : PivotOut) (rider : E2)
    (h : PivotHolds t (posA s physical p z) (posB s physical p z) rider) :
    let col := logicalStack physical
    let mask := fun j ↦ (eqAtF s.mask j)⁻¹
    let m := fun j ↦ t.sent.getD j 0
    let a := pivotA 0 z mask t.beta
    let b := pivotB 0 z m
    let c := pivotA 2 z mask t.beta
    let d := pivotB 2 z m
    let v := fun j ↦ (inverseRoundWeights (fun j ↦ s.weights.getD j 0)).getD j 0
    t.carry = rider ∧ t.value + (a 960 + c 1600) =
      linearValue (crossWeights s.weights v a b c d)
        (column 16 (fun u j ↦ bitF (firstForward col u j)) p)
        (column 16 (fun u j ↦ bitF (backwardRow col u j)) p)
        (column 16 (fun u j ↦ bitF (chiB (backwardRow col u) j)) p) := by
  have eq := first_transport s physical p z t rider h
  refine ⟨eq.1, ?_⟩
  rw [eq.2]
  change ((∑ j ∈ range 1024, _) + ∑ j ∈ range 2048, _) + _ = _
  rw [show forwardBits (logicalStack physical) =
      fun u j ↦ bitF (Lb (firstForward (logicalStack physical) u) j) from rfl, cross_step]
  rw [add_comm _ (linearValue ..), add_assoc, CharTwo.add_self_eq_zero, add_zero]

end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride Lvm6.KBB.Six Finset
open Lvm.ASM (εS)
open scoped ENNReal

structure PositionExit where
  point : List E2
  positions : List E2
  tail : PivotOut

def PositionExit.Holds {n : ℕ} (e : PositionExit) (a b : List E2 → Fin n → ℕ → E2) : Prop :=
  e.tail.value = (∑ i, values e.tail.sent i * aMle (b e.point i) 0 e.positions) +
    ∑ i, aMle (a e.point i) 0 e.positions * e.tail.beta^(i.val+1)

variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

def secondLayer (phi : List E2 → E2) (point : List E2) (initial : E2) (K0 m0 lam : E2) (pt25 : List E2) :
    VerifierProgram (PositionExit × (List E2 × E2 × List E2) × E2 × E2 × E2 × List E2 × List E2) :=
  VerifierProgram.require (ne01 point) >>= fun _ ↦
  e2Samples gC1 5 >>= fun τ' ↦ e2Sample gC1 >>= fun μ ↦ e2Sample gC1 >>= fun ρ1 ↦
  packRoundsN gC3 point (initial + ρ1 * K0) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 2 none) >>= fun l2 ↦
  accEnd phi lam (ρ1 * m0) (pt25 ++ vp.2 ++ l2.1) l2.2 >>= fun ae ↦
  sumcheckE2 gC3 ae.1 4 (List.replicate 3 none) >>= fun l3 ↦
  e2Reads 3 >>= fun abc ↦ e2Sample gC2 >>= fun γ ↦ e2Sample gC1 >>= fun ρw ↦
  treeEnd ae.2.2 ae.2.1 l3.1 (l3.2 +
      μ * (eqEvalF τ' (l2.1 ++ l3.1) * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) +
      ρw * (abc.getD 0 0 + γ * abc.getD 1 0 + γ ^ 2 * abc.getD 2 0)) >>= fun te ↦
  sumcheckE2 gC3 te.1 4 (List.replicate 4 none) >>= fun l4 ↦
  pivot true 4 l4.2 >>= fun t ↦
  treeEnd te.2.2 te.2.1 l4.1 t.carry >>= fun tb ↦
  pure (⟨vp.2,l2.1 ++ l3.1 ++ l4.1,t⟩, (vp.2 ++ (l2.1 ++ l3.1), γ, l4.1), tb.1, ρw, tb.2.2, tb.2.1, pt25 ++ vp.2 ++ l2.1)

open Classical in
noncomputable def secondLayerSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (rd : Rider β) (ar : AccRider β) (pt : List E2) (hp : pt.length = 16)
    (initial : E2) (hostA : β → List E2 → E2)
    (as bs : β → List E2 → Fin 4 → ℕ → E2)
    (eqFamily : EqFamilyF hostA pt 2)
    (bridge : ∀ q p, p.length = 16 → hostA q p = positionFamily (as q p) (bs q p) [])
    (oldHosts point25 : List E2) (hh25 : oldHosts.length = 25) (hp25 : point25.length = 25)
    (carry accMul : E2) (ht : ((1 : ℕ) : ℝ≥0∞) * errG gC1 1 + T ≤ εS) :
    Spec (secondLayer ar.phi pt initial carry accMul ar.lam point25)
      (Doomed C (fun q ↦ initial = hostA q [] ∧
        ZeroOnF (rd.δ q) pt 21 ∧ carry = accMul * ar.P q (oldHosts.map some) point25 ∧ R q))
      (fun out hist ↦ ne01 pt ∧ out.1.point.length = 16 ∧ out.1.positions.length = 9 ∧
        out.1.tail.sent.length = 4 ∧ out.2.1.1.length = 21 ∧
        out.2.1.2.2.length = 4 ∧ out.2.2.2.2.2.1.length = 5 ∧ out.2.2.2.2.2.2.length = 43 ∧
        Doomed C (fun q ↦ out.1.Holds (as q) (bs q) ∧ out.2.2.1 =
          out.2.2.2.1 * rd.wPl out.2.1.2.1 out.2.1.1 q out.2.1.2.2 + out.2.2.2.2.1 *
            Tree.mle (ar.leaf q ((oldHosts ++ pt).map some ++ [none, none])
              out.2.2.2.2.2.2) 5 out.2.2.2.2.2.1 ∧ R q) hist) εS 0 T := by
  let Old := fun q ↦ carry = accMul * ar.P q (oldHosts.map some) point25
  unfold secondLayer
  refine (Spec.require (T := 0) (Post := fun _ hist ↦ ne01 pt ∧
      Doomed C (fun q ↦ initial = hostA q [] ∧
        ZeroOnF (rd.δ q) pt 21 ∧ Old q ∧ R q) hist) fun _ hd hn ↦ ⟨hn, hd⟩).bind' fun _ ↦ ?_
  by_cases hn : ne01 pt
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hn hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  refine ((zeroMoreSpec (T := 0) hst hcard (g := gC1) (by norm_num) rd.δ
      (fun q ↦ initial = hostA q [] ∧ Old q ∧ R q) pt (n := 21) (m := 4)
      (by omega) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hz, hc, hk, hr⟩ ↦ ⟨hc, hz, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun tau ↦ ?_
  by_cases htau : tau.length = 5
  swap
  · exact Spec.dead.mono (fun _ hd ↦ htau hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have h21 : (pt ++ tau).length = 21 := by simp [hp, htau]
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) (initial) 0
      (fun q ↦ hostA q []) (fun q ↦ rd.zEq (pt ++ tau) q [])
      (fun q ↦ Old q ∧ R q) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hc, hz, hk, hr⟩ ↦
      ⟨(rd.zEq_nil_iff _ h21 q).1 hz.symm, hc, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun mu ↦ ?_
  let hostZ := fun q pre ↦ hostA q pre + mu * rd.zEq (pt ++ tau) q pre
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) (initial) carry
      (fun q ↦ hostZ q []) (fun q ↦ accMul * ar.P q (oldHosts.map some) point25) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hk, hr⟩ ↦ ⟨JoinsTo.of_zero hc, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun join ↦ ?_
  let m := join * accMul
  let ms41 := (oldHosts ++ pt).map some
  let ms43 := ms41 ++ [none, none]
  have hm41 : ms41.length = 41 := by simp [ms41, hp, hh25]
  have hm43 : ms43.length = 43 := by simp [ms43, hm41]
  have eqHost := ((EqFamilyF.mono eqFamily (by norm_num : 2 ≤ 3)).addMul
      (rd.zEq_eqFamily_take pt tau h21) (by norm_num) mu).addMul
      (ar.toMixRider.eqFamily (oldHosts.map some) point25 pt (by simp [hh25, hp25])
        (by rw [hp, hp25]; norm_num) hn) (by norm_num) m
  refine ((packGNSpec (T := 0) hst hcard R eqHost (by norm_num) (g := gC3) (by norm_num)
      errG_c3 pt [] (initial + join * carry) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hr⟩ ↦ ⟨JoinsTo.of_eq (by
      simpa only [m, ar.toMixRider.eq_nil, mul_assoc] using hv), hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hvp : vp.2.length = 16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hvp (hd.1.trans hp)) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let pt41 := point25 ++ vp.2
  have hpt41 : pt41.length = 41 := by simp [pt41, hp25, hvp]
  let host := fun q pre ↦ positionFamily (as q vp.2) (bs q vp.2) pre
  let hostZero := fun q pre ↦ host q pre + mu * rd.zPl tau vp.2 q pre
  have hostZeroF := (((position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)).mono (by decide : 2 ≤ 3)).le (by norm_num : 5 ≤ 9)).addMul
    (rd.zPl_plainFamily tau vp.2 htau) le_rfl le_rfl mu
  have pairF := (hostZeroF.le (by norm_num : 2 ≤ 5)).addMul
    (ar.toMixRider.plainFamily ms41 pt41 2 (hm41.trans hpt41.symm) (by rw [hpt41]))
    (by norm_num) le_rfl m
  refine ((sumcheckGSpec (T := 0) hst hcard R pairF (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 2 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      rw [hv, List.nil_append, bridge q vp.2 hvp,
        rd.zEq_bridge pt tau vp.2 hp htau hvp q, ar.toMixRider.pl_nil,
        ar.toMixRider.eq_full _ _ _ q (hvp.trans hp.symm)]
      simp [ms41, pt41], hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun two ↦ ?_
  by_cases h2 : two.1.length = 2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ h2 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let pt43 := pt41 ++ two.1
  have hpt43 : pt43.length = 43 := by simp [pt43, hpt41, h2]
  let leaf := fun q ↦ ar.leaf q ms43 pt43
  refine ((accEndSpecA (T := 0) hst hcard ar rfl rfl m ms43 pt43 hm43 hpt43 two.2
      (fun q ↦ hostZero q two.1) R εS_lt_one (grp_le (by unfold grpEps epsS; norm_num)) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simpa only [List.nil_append, h2, List.replicate_succ, List.replicate_zero] using hv, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun ae ↦ ?_
  by_cases hz3 : ae.2.1.length = 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz3 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have threeF := (hostZeroF.shift two.1).addMul (Tree.pl_plainFamily leaf 3 ae.2.1)
    le_rfl (by omega) ae.2.2
  refine ((sumcheckGSpec (T := 0) hst hcard R threeF (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 3 [] ae.1 (by simp [h2])).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simpa only [List.append_nil, Tree.pl_nil leaf (by norm_num) hz3] using hv, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun three ↦ ?_
  by_cases h3 : three.1.length = 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ h3 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let five := two.1 ++ three.1
  let xs := vp.2 ++ five
  have h5 : five.length = 5 := by simp [five, h2, h3]
  have hxs : xs.length = 21 := by simp [xs, hvp, h5]
  let tr := fun q ↦ ae.2.2 * Tree.pl leaf 3 ae.2.1 q three.1
  refine ((e2ReadsSpec (T := 0) hst (fun q ↦ three.2 = hostZero q five + tr q ∧ R q) zero_le 2).mono
    (fun _ hd ↦ by simpa only [List.nil_append] using hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun abc ↦ ?_
  by_cases habc : abc.length = 3
  swap
  · exact Spec.dead.mono (fun _ hd ↦ habc hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let removed := three.2 + mu * (eqEvalF tau five * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0))
  refine ((batch3Spec (T := 0) hst hcard (g := gC2) (by norm_num) abc habc
      (fun q ↦ rd.vals q xs) (fun q ↦ rd.vlen q _) (fun q ↦ removed = host q five + tr q ∧ R q)
      errG_c2).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, heq, hr⟩ ↦ ⟨by
      dsimp only [hostZero]
      rw [rd.zPl_full tau vp.2 five htau hvp h5 q, ← hv]
      unfold removed at heq
      rw [split_add heq.symm]
      unfold Ty.zfinE
      ring, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun gamma ↦ ?_
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) removed
      (abc.getD 0 0 + gamma * abc.getD 1 0 + gamma ^ 2 * abc.getD 2 0)
      (fun q ↦ host q five + tr q) (fun q ↦ rd.wPl gamma xs q []) R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hwire, hr⟩ ↦ ⟨by rw [← rd.wPl_nil gamma _ hxs q]; exact hwire, hc, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun wireMul ↦ ?_
  let combined := removed + wireMul * (abc.getD 0 0 + gamma * abc.getD 1 0 + gamma ^ 2 * abc.getD 2 0)
  let rest := fun q ↦ host q five + wireMul * rd.wPl gamma xs q []
  refine ((treeEndSpec (T := 0) hst hcard ae.2.2 ae.2.1 three.1 combined leaf 3 h3 rest R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hr⟩ ↦ ⟨JoinsTo.of_eq (by
      change combined = _; rw [hv]; ring), hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun te ↦ ?_
  by_cases hz4 : te.2.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz4 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have fourF := (((((position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)).mono (by decide : 2 ≤ 3)).shift five).le (N' := 4) (by omega)).addMul
    (rd.wPl_plainFamily gamma xs) (by norm_num) (by norm_num) wireMul).addMul
    (Tree.pl_plainFamily leaf 4 te.2.1) le_rfl le_rfl te.2.2
  refine ((sumcheckGSpec (T := 0) hst hcard R fourF (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 4 [] te.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simpa only [List.append_nil, Tree.pl_nil leaf (by norm_num) hz4] using hv, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun four ↦ ?_
  by_cases h4 : four.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ h4 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let all := five ++ four.1
  have h9 : all.length = 9 := by simp [all, h5, h4]
  let wire := fun q ↦ wireMul * rd.wPl gamma xs q four.1
  let carried := fun q ↦ wire q + te.2.2 * Tree.pl leaf 4 te.2.1 q four.1
  let aa := fun q (i : Fin 4) ↦ aMle (as q vp.2 i) 0 all
  let bb := fun q (i : Fin 4) ↦ aMle (bs q vp.2 i) 0 all
  refine ((pivotSpec (T := 0) hst hcard R true 3 aa bb carried four.2
    (pivot_budget (by decide : 4 ≤ 6))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      simp only [List.nil_append]
      rw [position_full _ _ h9, add_assoc]
      exact hv,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun tail ↦ ?_
  by_cases hsent : tail.sent.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hsent hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((treeEndSpec (T := T) hst hcard te.2.2 te.2.1 four.1 tail.carry leaf 4 h4 wire
    (fun q ↦ (PositionExit.mk vp.2 all tail).Holds (as q) (bs q) ∧ R q) ht).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hcarry,hhost,hr⟩ ↦ ⟨⟨hcarry,hhost⟩,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun tb ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hn, hvp, h9, hsent, hxs, h4, hd.1, hpt43,
    Doomed.mono hd.2 fun q ⟨hk, hc, hr⟩ ↦ ⟨hc, hk, hr⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm6.KBB.Six Finset
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

def thirdLayer (pt : List E2) (initial : E2) (K1 σC : E2) (z5 : List E2) :
    VerifierProgram (PositionExit × List E2 × E2 × E2 × E2 × List E2 × List E2) :=
  e2Sample gC1 >>= fun ρ2 ↦
  packRoundsN gC3 pt (initial + ρ2 * K1) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 5 none) >>= fun l5 ↦
  treeEnd (ρ2 * σC) z5 l5.1 l5.2 >>= fun te ↦
  sumcheckE2 gC3 te.1 4 (List.replicate 4 none) >>= fun l4 ↦
  pivot true 6 l4.2 >>= fun t ↦
  pure (⟨vp.2,l5.1 ++ l4.1,t⟩, l5.1 ++ l4.1, t.carry, ρ2, te.2.2, te.2.1, l4.1)

open Classical in
/-- The depth-five product-tree claim starts with the wire, and its successor crosses the layer boundary. -/
noncomputable def thirdLayerSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (pt : List E2) (hpt : pt.length = 16) (initial : E2) (hostA : β → List E2 → E2)
    (as bs : β → List E2 → Fin 6 → ℕ → E2)
    (eqFamily : EqFamilyF hostA pt 2)
    (bridge : ∀ q p, p.length = 16 → hostA q p = positionFamily (as q p) (bs q p) [])
    (rd : Rider β) (γ : E2) (xs wirePre : List E2) (hw : wirePre.length = 4)
    (leaf : β → ℕ → E2) (z : List E2) (hz : z.length = 5)
    (carry wireMul treeMul : E2) (hb : ((1 : ℕ) : ℝ≥0∞) * errG 3 6 + T ≤ εS) :
    Spec (thirdLayer pt initial carry treeMul z)
      (Doomed C (fun q ↦ initial = hostA q [] ∧
        carry = wireMul * rd.wPl γ xs q wirePre + treeMul * Tree.mle (leaf q) 5 z ∧ R q))
      (fun out hist ↦ out.1.point.length = 16 ∧ out.1.tail.sent.length = 6 ∧ out.1.positions = out.2.1 ∧ out.2.1.length = 9 ∧
        out.2.2.2.2.2.1.length = 6 ∧ out.2.2.2.2.2.2.length = 4 ∧
        Doomed C (fun q ↦ out.1.Holds (as q) (bs q) ∧
          out.2.2.1 = out.2.2.2.1 * wireMul * rd.wPl γ xs q (wirePre ++ out.2.1) +
            out.2.2.2.2.1 * Tree.pl leaf 6 out.2.2.2.2.2.1 q out.2.2.2.2.2.2 ∧ R q) hist) εS 0 T := by
  let pending := fun q ↦ wireMul * rd.wPl γ xs q wirePre + treeMul * Tree.mle (leaf q) 5 z
  unfold thirdLayer
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) (initial)
      carry (fun q ↦ hostA q []) pending R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hk, hr⟩ ↦
      ⟨hc, hk, hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun join ↦ ?_
  refine ((packGNSpec (T := 0) hst hcard R
      ((EqFamilyF.mono eqFamily (by norm_num : 2 ≤ 3)).add_const
        (fun q ↦ join * pending q))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 pt []
      (initial + join * carry) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hr⟩ ↦ ⟨hv, hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hp : vp.2.length = 16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hp (hd.1.trans hpt)) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have hostWire := ((position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)).mono (by decide : 2 ≤ 3)).addMul
    (rd.wPl_shift γ xs wirePre) (by norm_num) (by omega) (join * wireMul)
  have five := (hostWire.le (by norm_num : 5 ≤ 9)).addMul (Tree.pl_plainFamily leaf 5 z)
    (by norm_num) (by norm_num) (join * treeMul)
  refine ((sumcheckGSpec (T := 0) hst hcard R five (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 5 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      rw [hv, List.nil_append, bridge q vp.2 hp, Tree.pl_nil leaf (by norm_num) hz]
      simp only [pending, List.append_nil, mul_add, mul_assoc, add_assoc], hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun first ↦ ?_
  by_cases hf : first.1.length = 5
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hf hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let rest := fun q ↦ positionFamily (as q vp.2) (bs q vp.2) first.1 +
    join * wireMul * rd.wPl γ xs q (wirePre ++ first.1)
  refine ((treeEndSpec (T := 0) hst hcard (join * treeMul) z first.1 first.2
    leaf 5 hf rest R errG_c1).mono
    (fun _ hd ↦ by simpa only [List.nil_append] using hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun split ↦ ?_
  by_cases hz6 : split.2.1.length = 6
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hz6 hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have four := (hostWire.shift first.1).addMul (Tree.pl_plainFamily leaf 6 split.2.1)
    (by norm_num) (by omega) split.2.2
  refine ((sumcheckGSpec (T := 0) hst hcard R four (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 4 [] split.1 (by simp [hf])).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      simpa only [List.append_nil, Tree.pl_nil leaf (by norm_num) hz6] using hv, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun last ↦ ?_
  by_cases hl : last.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let all := first.1 ++ last.1
  have h9 : all.length = 9 := by simp [all, hf, hl]
  let carried := fun q ↦ join * wireMul * rd.wPl γ xs q (wirePre ++ all) +
    split.2.2 * Tree.pl leaf 6 split.2.1 q last.1
  let aa := fun q (i : Fin 6) ↦ aMle (as q vp.2 i) 0 all
  let bb := fun q (i : Fin 6) ↦ aMle (bs q vp.2 i) 0 all
  refine ((pivotSpec (T := T) hst hcard R true 5 aa bb carried last.2 hb).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      simp only [List.nil_append]
      rw [position_full _ _ h9, add_assoc]
      exact hv,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hp, hd.1, rfl, h9, hz6, hl,
    Doomed.mono hd.2 fun q ⟨hhost,hcarry,hr⟩ ↦ ⟨⟨hcarry,hhost⟩,hr⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm6.KBB.Six Finset
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

structure LastExit where
  claim : PositionExit
  wirePoint : List E2
  wireValue : E2
  leafPoint : List E2
  leafValue : E2

def lastLayer (pt : List E2) (initial : E2) (carry wireMul treeMul : E2)
    (rootPoint treePrefix : List E2) : VerifierProgram LastExit :=
  e2Sample gC1 >>= fun join ↦
  packRoundsN gC3 pt (initial + join * carry) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 2 none) >>= fun first ↦
  treeLast (join * treeMul) rootPoint (treePrefix ++ first.1) first.2 >>= fun leaf ↦
  sumcheckE2 gC2 leaf.1 3 (List.replicate 6 none) >>= fun middle ↦
  e2Read >>= fun wfin ↦
  sumcheckE2 gC2 (middle.2 + join * wireMul * wfin) 3 (List.replicate 1 none) >>= fun last ↦
  let point := first.1 ++ middle.1 ++ last.1
  pivot false 4 last.2 >>= fun tail ↦
  pure ⟨⟨vp.2,point,tail⟩, first.1 ++ middle.1, wfin, leaf.2.1, leaf.2.2⟩

open Classical in
/-- The fourth layer completes both pending riders on a single Keccak claim. -/
noncomputable def lastLayerSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (pt : List E2) (hpt : pt.length = 16) (initial : E2) (hostA : β → List E2 → E2)
    (as bs : β → List E2 → Fin 4 → ℕ → E2)
    (eqFamily : EqFamilyF hostA pt 2)
    (bridge : ∀ q p, p.length = 16 → hostA q p = positionFamily (as q p) (bs q p) [])
    (rd : Rider β) (γ : E2) (xs wirePre : List E2) (hw : wirePre.length = 13)
    (leaf : β → ℕ → E2) (z treePre : List E2) (ht : treePre.length = 4)
    (carry wireMul treeMul : E2) (hb : ((1 : ℕ) : ℝ≥0∞) * errG 3 4 + T ≤ εS) :
    Spec (lastLayer pt initial carry wireMul treeMul z treePre)
      (Doomed C (fun q ↦ initial = hostA q [] ∧
        carry = wireMul * rd.wPl γ xs q wirePre + treeMul * Tree.pl leaf 6 z q treePre ∧ R q))
      (fun out hist ↦ out.claim.point.length = 16 ∧ out.claim.positions.length = 9 ∧ out.claim.tail.sent.length = 4 ∧ out.wirePoint.length = 8 ∧ out.leafPoint.length = 7 ∧
        out.claim.tail.carry = 0 ∧ Doomed C (fun q ↦ (out.claim.tail.carry = 0 ∧ out.claim.Holds (as q) (bs q)) ∧
          out.wireValue = rd.W q γ xs (wirePre ++ out.wirePoint) ∧
          out.leafValue = Tree.mle (leaf q) 7 out.leafPoint ∧ R q) hist) εS 0 T := by
  let pending := fun q ↦ wireMul * rd.wPl γ xs q wirePre + treeMul * Tree.pl leaf 6 z q treePre
  unfold lastLayer
  refine ((joinSpecK (T := 0) hst hcard (g := gC1) (by norm_num) (initial)
      carry (fun q ↦ hostA q []) pending R errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hk, hr⟩ ↦
      ⟨hc, hk, hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun join ↦ ?_
  refine ((packGNSpec (T := 0) hst hcard R
      ((EqFamilyF.mono eqFamily (by norm_num : 2 ≤ 3)).add_const
        (fun q ↦ join * pending q))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 pt []
      (initial + join * carry) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hr⟩ ↦ ⟨hv, hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun vp ↦ ?_
  by_cases hp : vp.2.length = 16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hp (hd.1.trans hpt)) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have two := ((((position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)).mono (by decide : 2 ≤ 3)).le (by norm_num : 2 ≤ 9)).addMul
    (rd.wPl_shift γ xs wirePre) (by norm_num) (by omega) (join * wireMul)).addMul
    ((Tree.pl_plainFamily leaf 6 z).shift treePre) (by norm_num) (by omega) (join * treeMul)
  refine ((sumcheckGSpec (T := 0) hst hcard R two (count := 4) (by norm_num) (by norm_num)
      (g := gC3) (by norm_num) errG_c3 2 [] vp.1 (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      rw [hv, List.nil_append, bridge q vp.2 hp]
      simp only [pending, List.append_nil, mul_add, mul_assoc, add_assoc], hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun first ↦ ?_
  by_cases hf : first.1.length = 2
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hf hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have h6 : (treePre ++ first.1).length = 6 := by simp [ht, hf]
  let rest := fun q ↦ positionFamily (as q vp.2) (bs q vp.2) first.1 +
    join * wireMul * rd.wPl γ xs q (wirePre ++ first.1)
  refine ((treeLastSpec (T := 0) hst hcard (join * treeMul) z (treePre ++ first.1) first.2
    leaf 6 h6 rest R errG_c1).mono
    (fun _ hd ↦ by simpa only [List.nil_append] using hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun lf ↦ ?_
  by_cases hl : lf.2.1.length = 7
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  have shared := ((position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)).le (by norm_num : 8 ≤ 9)).addMul
    (rd.wPl_shift γ xs wirePre) (by norm_num) (by omega) (join * wireMul)
  let Side := fun q ↦ lf.2.2 = Tree.mle (leaf q) 7 lf.2.1 ∧ R q
  refine ((sumcheckGSpec (T := 0) hst hcard Side shared (count := 3) (by norm_num) (by norm_num)
      (g := gC2) (by norm_num) errG_c2 6 first.1 lf.1 (by omega)).mono
    (fun _ hd ↦ hd.2) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun mid ↦ ?_
  by_cases hm : mid.1.length = 6
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hm hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let wp := first.1 ++ mid.1
  have h8 : wp.length = 8 := by simp [wp, hf, hm]
  have h21 : (wirePre ++ wp).length = 21 := by simp [hw, h8]
  refine ((e2ReadSpec (T := 0) hst _ zero_le).mono (fun _ hd ↦ hd.2)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun wfin ↦ ?_
  let W := fun q ↦ rd.W q γ xs (wirePre ++ wp)
  let SideW := fun q ↦ wfin = W q ∧ Side q
  refine ((sumcheckGSpec (T := 0) hst hcard SideW
    (position_plain (fun q ↦ as q vp.2) (fun q ↦ bs q vp.2)) (count := 3) (by decide) (by decide)
    (g := gC2) (by decide) errG_c2 1 wp (mid.2 + join * wireMul * wfin) (by omega)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hwfin, hr⟩ ↦ ⟨by
      change wfin = rd.W q γ xs (wirePre ++ wp) at hwfin
      rw [rd.wPl_full γ xs _ h21, ← hwfin, ← hv, add_assoc, CharTwo.add_self_eq_zero, add_zero], hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun last ↦ ?_
  by_cases hn : last.1.length = 1
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hn hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let all := wp ++ last.1
  have h9 : all.length = 9 := by simp [all, h8, hn]
  let aa := fun q (i : Fin 4) ↦ aMle (as q vp.2 i) 0 all
  let bb := fun q (i : Fin 4) ↦ aMle (bs q vp.2 i) 0 all
  refine ((pivotWithBaseSpec (T := T) hst hcard SideW 3 aa bb (fun _ ↦ 0) last.2 last.2 hb).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hr⟩ ↦ ⟨by
      rw [position_full _ _ h9]
      simpa only [positionTerms, aa, bb, add_zero] using hv, hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hp, h9, hd.1, h8, hl,
    hd.2.1.trans (sub_self _), Doomed.mono hd.2.2 fun q ⟨hh, hw, hleaf, hr⟩ ↦ ⟨hh,hw,hleaf,hr⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.KBB.Four

namespace Lvm6.KBB.Four.Fast
open LeanVM.Parameters LeanVM.Protocol.Compile Lvm Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.V Lvm6.VBMulti
open Lvm6.KBB.Six.Fast Finset

structure PivotF where
  sent : List FE2
  beta : FE2
  value : FE2
  carry : FE2

def PivotF.dec (p : PivotF) : PivotOut :=
  ⟨p.sent.map FE2.toE2,p.beta.toE2,p.value.toE2,p.carry.toE2⟩

def pivotBaseF (n : ℕ) (total base : FE2) : VF PivotF :=
  VF.bind (fE2Reads n) fun sent => VF.bind (fE2Sample 3) fun beta =>
    VF.pure ⟨sent,beta,base + ∑ i : Fin n, sent.getD i.val 0 * beta^(i.val+1),total-base⟩

def pivotF (split : Bool) (n : ℕ) (total : FE2) : VF PivotF :=
  if split then VF.bind fReadF (pivotBaseF n total) else pivotBaseF n total total

theorem pivotTwin (split : Bool) (n : ℕ) (total : FE2) :
    TwinF PivotF.dec (pivot split n total.toE2) (pivotF split n total) := by
  have baseTwin (base : FE2) : TwinF PivotF.dec (pivotWithBase n total.toE2 base.toE2)
      (pivotBaseF n total base) := by
    unfold pivotWithBase pivotBaseF
    refine tw_bind (tw_e2Reads n) fun m => tw_bind (tw_e2Sample 3) fun x => tw_pure ?_
    simp only [PivotF.dec,pivotValue,values,← coe_tE,map_add,map_sum,map_mul,map_pow,map_getD,map_sub]
  cases split
  · exact baseTwin total
  · exact tw_bind tw_e2Read baseTwin

structure PositionF where
  point : List FE2
  positions : List FE2
  tail : PivotF

def PositionF.dec (p : PositionF) : PositionExit :=
  ⟨p.point.map FE2.toE2,p.positions.map FE2.toE2,p.tail.dec⟩

def secondD (r : PositionF × (List FE2 × FE2 × List FE2) × FE2 × FE2 × FE2 × List FE2 × List FE2) :
    PositionExit × (List E2 × E2 × List E2) × E2 × E2 × E2 × List E2 × List E2 :=
  (r.1.dec, (r.2.1.1.map FE2.toE2, FE2.toE2 r.2.1.2.1, r.2.1.2.2.map FE2.toE2), FE2.toE2 r.2.2.1,
    FE2.toE2 r.2.2.2.1, FE2.toE2 r.2.2.2.2.1, r.2.2.2.2.2.1.map FE2.toE2, r.2.2.2.2.2.2.map FE2.toE2)

def secondF (phiF : List FE2 → FE2) (pt : List FE2) (initial : FE2) (K0 m0 lam : FE2) (pt25 : List FE2) :
    VF (PositionF × (List FE2 × FE2 × List FE2) × FE2 × FE2 × FE2 × List FE2 × List FE2) :=
  VF.guard (ne01F pt) <|
  VF.bind (fE2Samples gC1 5) fun τ' => VF.bind (fE2Sample gC1) fun μ => VF.bind (fE2Sample gC1) fun ρ1 =>
  VF.bind (fPackRoundsN gC3 pt (initial + ρ1 * K0)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate 2 none)) fun l2 =>
  VF.bind (fAccEnd phiF lam (ρ1 * m0) (pt25 ++ vp.2 ++ l2.1) l2.2) fun ae =>
  VF.bind (fSumcheckB gC3 ae.1 4 (List.replicate 3 none)) fun l3 =>
  VF.bind (fE2Reads 3) fun abc =>
  VF.bind (fE2Sample gC2) fun γ => VF.bind (fE2Sample gC1) fun ρw =>
  VF.bind (fTreeEnd ae.2.2 ae.2.1 l3.1 (l3.2 +
      μ * (eqEvalF τ' (l2.1 ++ l3.1) * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)) +
      ρw * (abc.getD 0 0 + γ * abc.getD 1 0 + γ * γ * abc.getD 2 0))) fun te =>
  VF.bind (fSumcheckB gC3 te.1 4 (List.replicate 4 none)) fun l4 =>
  VF.bind (pivotF true 4 l4.2) fun t =>
  VF.bind (fTreeEnd te.2.2 te.2.1 l4.1 t.carry) fun tb =>
  VF.pure (⟨vp.2,l2.1 ++ l3.1 ++ l4.1,t⟩, (vp.2 ++ (l2.1 ++ l3.1), γ, l4.1), tb.1, ρw, tb.2.2, tb.2.1, pt25 ++ vp.2 ++ l2.1)

theorem secondTwin (phi : List E2 → E2) (phiF : List FE2 → FE2)
    (hphi : ∀ p, FE2.toE2 (phiF p) = phi (p.map FE2.toE2)) (pt : List FE2) (initial : FE2) (K0 m0 lam : FE2)
    (pt25 : List FE2) :
    TwinP (fun r => r.2.1.2.2.length = 4) secondD
      (secondLayer phi (pt.map FE2.toE2) initial.toE2 (FE2.toE2 K0) (FE2.toE2 m0) (FE2.toE2 lam) (pt25.map FE2.toE2))
      (secondF phiF pt initial K0 m0 lam pt25) := by
  unfold secondLayer secondF
  simp only [fSumcheckB_eq]
  refine tw_guardT _ _ (ne01F_iff pt) ?_
  refine tw_bindG (tw_e2Samples gC1 5) fun τ' => tw_bindG (tw_e2Sample gC1) fun μ =>
    tw_bindG (tw_e2Sample gC1) fun ρ1 =>
    tw_bindG (tw_packRoundsNE gC3 pt _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 4 2 vp.1) fun l2 hl2 => ?_
  · rw [toE2_add', toE2_mul']
  refine twP_bind (tw_accEnd phi phiF hphi lam (ρ1 * m0) (pt25 ++ vp.2 ++ l2.1) l2.2 _ _ _ _ rfl ?_ ?_ rfl)
    fun ae _ => ?_
  · rw [toE2_mul']
  · simp only [pkD, scD, List.map_append]
  refine twP_bind (tw_sumcheckPlainL gC3 4 3 ae.1) fun l3 hl3 =>
    tw_bindG (tw_e2Reads 3) fun abc =>
    tw_bindG (tw_e2Sample gC2) fun γ => tw_bindG (tw_e2Sample gC1) fun ρw => ?_
  dsimp only
  refine tw_bindG (tw_treeEnd ae.2.2 ae.2.1 l3.1 _ _ _ _ _ rfl rfl rfl ?_) fun te => ?_
  · simp only [scD, toE2_add', toE2_mul', toE2_getD, toE2_eqEvalF, pow_two, List.map_append]
  refine twP_bind (tw_sumcheckPlainL gC3 4 4 te.1) fun l4 hl4 => ?_
  refine tw_bindG (pivotTwin true 4 l4.2) fun t => ?_
  refine tw_bindG (tw_treeEnd te.2.2 te.2.1 l4.1 t.carry _ _ _ _ rfl rfl rfl rfl) fun tb => twP_pure ?_ hl4
  simp only [secondD,PositionF.dec,PivotF.dec,pkD,scD,aeD,List.map_append]

def thirdD (r : PositionF × List FE2 × FE2 × FE2 × FE2 × List FE2 × List FE2) :
    PositionExit × List E2 × E2 × E2 × E2 × List E2 × List E2 :=
  (r.1.dec, r.2.1.map FE2.toE2, FE2.toE2 r.2.2.1, FE2.toE2 r.2.2.2.1, FE2.toE2 r.2.2.2.2.1,
    r.2.2.2.2.2.1.map FE2.toE2, r.2.2.2.2.2.2.map FE2.toE2)

def thirdF (pt : List FE2) (initial : FE2) (K1 σC : FE2) (z5 : List FE2) :
    VF (PositionF × List FE2 × FE2 × FE2 × FE2 × List FE2 × List FE2) :=
  VF.bind (fE2Sample gC1) fun ρ2 =>
  VF.bind (fPackRoundsN gC3 pt (initial + ρ2 * K1)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate 5 none)) fun l5 =>
  VF.bind (fTreeEnd (ρ2 * σC) z5 l5.1 l5.2) fun te =>
  VF.bind (fSumcheckB gC3 te.1 4 (List.replicate 4 none)) fun l4 =>
  VF.bind (pivotF true 6 l4.2) fun t =>
  VF.pure (⟨vp.2,l5.1 ++ l4.1,t⟩, l5.1 ++ l4.1, t.carry, ρ2, te.2.2, te.2.1, l4.1)

theorem thirdTwin (pt : List FE2) (initial : FE2) (K1 σC : FE2) (z5 : List FE2) :
    TwinP (fun r => r.2.1.length = 9) thirdD
      (thirdLayer (pt.map FE2.toE2) initial.toE2 (FE2.toE2 K1) (FE2.toE2 σC) (z5.map FE2.toE2)) (thirdF pt initial K1 σC z5) := by
  unfold thirdLayer thirdF
  simp only [fSumcheckB_eq]
  refine tw_bindG (tw_e2Sample gC1) fun ρ2 =>
    tw_bindG (tw_packRoundsNE gC3 pt _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 4 5 vp.1) fun l5 hl5 =>
    tw_bindG (tw_treeEnd (ρ2 * σC) z5 l5.1 l5.2 _ _ _ _ ?_ rfl rfl rfl) fun te =>
    twP_bind (tw_sumcheckPlainL gC3 4 4 te.1) fun l4 hl4 => ?_
  · rw [toE2_add', toE2_mul']
  · rw [toE2_mul']
  refine tw_bindG (pivotTwin true 6 l4.2) fun t => twP_pure ?_ (by simp [hl5,hl4])
  simp only [thirdD,PositionF.dec,PivotF.dec,pkD,scD,aeD,List.map_append]

structure LastF where
  claim : PositionF
  wirePoint : List FE2
  wireValue : FE2
  leafPoint : List FE2
  leafValue : FE2

def LastF.dec (s : LastF) : LastExit :=
  ⟨s.claim.dec, s.wirePoint.map FE2.toE2, s.wireValue.toE2, s.leafPoint.map FE2.toE2, s.leafValue.toE2⟩

def lastF (pt : List FE2) (initial : FE2) (carry wireMul treeMul : FE2) (root pre : List FE2) : VF LastF :=
  VF.bind (fE2Sample gC1) fun j =>
  VF.bind (fPackRoundsN gC3 pt (initial + j * carry)) fun vp =>
  VF.bind (fSumcheckB gC3 vp.1 4 (List.replicate 2 none)) fun fst =>
  VF.bind (fTreeLast (j * treeMul) root (pre ++ fst.1) fst.2) fun leaf =>
  VF.bind (fSumcheckB gC2 leaf.1 3 (List.replicate 6 none)) fun mid =>
  VF.bind fReadF fun w =>
  VF.bind (fSumcheckB gC2 (mid.2 + j * wireMul * w) 3 (List.replicate 1 none)) fun last =>
  let p := fst.1 ++ mid.1 ++ last.1
  VF.bind (pivotF false 4 last.2) fun tail =>
    VF.pure ⟨⟨vp.2,p,tail⟩, fst.1 ++ mid.1, w, leaf.2.1, leaf.2.2⟩

theorem lastTwin (pt : List FE2) (initial : FE2) (carry wireMul treeMul : FE2) (root pre : List FE2) :
    TwinP (fun out => out.wirePoint.length = 8) LastF.dec
      (lastLayer (pt.map FE2.toE2) initial.toE2 carry.toE2 wireMul.toE2 treeMul.toE2 (root.map FE2.toE2) (pre.map FE2.toE2))
      (lastF pt initial carry wireMul treeMul root pre) := by
  unfold lastLayer lastF
  simp only [fSumcheckB_eq]
  refine tw_bindG (tw_e2Sample gC1) fun j => tw_bindG (tw_packRoundsNE gC3 pt _ _ ?_) fun vp =>
    twP_bind (tw_sumcheckPlainL gC3 4 2 vp.1) fun fst hf => ?_
  · rw [toE2_add', toE2_mul']
  refine tw_bindG (tw_treeLast (j * treeMul) root (pre ++ fst.1) fst.2 _ _ _ _ ?_ rfl ?_ rfl) fun leaf =>
    twP_bind (tw_sumcheckPlainL gC2 3 6 leaf.1) fun mid hm =>
    tw_bindG tw_e2Read fun w =>
    twP_bind (tw_sumcheckPlainLE gC2 3 1 (mid.2 + j * wireMul * w) _ ?_) fun last hl => ?_
  · rw [toE2_mul']
  · simp only [scD, List.map_append]
  · simp only [scD, toE2_add', toE2_mul']
  refine tw_bindG (pivotTwin false 4 last.2) fun t => twP_pure ?_ ?_
  · simp only [LastF.dec,PositionF.dec,pkD,scD,aeD,List.map_append]
  · show (fst.1 ++ mid.1).length = 8
    rw [List.length_append,hf,hm]

end Lvm6.KBB.Four.Fast

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset

def cycleAs (t y : ℕ → E2) : Fin 4 → ℕ → E2 :=
  Fin.addCases (m := 2) (n := 2) (half (aTabA t)) (half (aTabA y))

def cycleBs (w : Weights) (t y : ℕ → E2) : Fin 4 → ℕ → E2 :=
  Fin.addCases (m := 2) (n := 2) (half (cycleB w.forward (fun _ ↦ 0) t))
    (half (cycleB w.backward (fun j ↦ w.direct.getD j 0) y))

theorem halves_cycle_start (w : Weights) (t y : ℕ → E2) :
    positionFamily (cycleAs t y) (cycleBs w t y) [] =
      weightedProduct (fun j ↦ w.forward.getD j 0) t t +
      weightedProduct (fun j ↦ w.backward.getD j 0) y y +
      weightedDirect (fun j ↦ w.direct.getD j 0) y := by
  rw [position_nil, Fin.sum_univ_add (a := 2) (b := 2)
    (fun i ↦ ∑ j ∈ range 512, cycleAs t y i j * cycleBs w t y i j)]
  simp only [cycleAs, cycleBs, Fin.addCases_left, Fin.addCases_right]
  rw [half_dot, half_dot]
  with_reducible_and_instances exact (cycle_exit w.forward w.backward
    (fun j ↦ w.direct.getD j 0) t y).symm

/-- On cycle layers both halves of each pair refer to the same state, so the
backward pivot leaves just one functional before the public round constant. -/
def cycleWeights (w : Weights) (a b c d : ℕ → E2) : Weights :=
  ⟨linearTransposeF (cycleVector a b w.forward (fun _ ↦ 0)),
    cycleVector c d w.backward (fun j ↦ w.direct.getD j 0), []⟩

theorem cycle_transport (w : Weights) (point : List E2)
    (f : ℕ → ℕ → Bool) (y : ℕ → ℕ → E2) (out : PositionExit)
    (holds : out.Holds (fun p ↦ cycleAs (column 16 (fun u j ↦ bitF (Lb (f u) j)) p)
      (column 16 y p)) (fun p ↦ cycleBs w (column 16 (fun u j ↦ bitF (Lb (f u) j)) p)
      (column 16 y p))) (hp : out.point = point) :
    let m := fun j ↦ out.tail.sent.getD j 0
    let a := pivotA 0 out.positions (fun _ ↦ 1) out.tail.beta
    let b := pivotB 0 out.positions m
    let c := pivotA 2 out.positions (fun _ ↦ 1) out.tail.beta
    let d := pivotB 2 out.positions m
    let nw := cycleWeights w a b c d
    out.tail.value + (a 960 + c 960) =
      weightedDirect (fun j ↦ nw.forward.getD j 0) (column 16 (fun u j ↦ bitF (f u j)) point) +
      weightedDirect (fun j ↦ nw.backward.getD j 0) (column 16 y point) := by
  subst point
  dsimp only
  unfold PositionExit.Holds at holds
  rw [← sum_add_distrib] at holds
  conv at holds => rhs; arg 2; ext i; rw [add_comm]
  let t := column 16 (fun u j ↦ (bitF (Lb (f u) j) : E2)) out.point
  let s := column 16 y out.point
  let m := fun j ↦ out.tail.sent.getD j 0
  have blocks := pivot_blocks 2 out.positions (fun _ ↦ (1:E2)) m
    (aTabA t) (cycleB w.forward (fun _ ↦ 0) t)
    (aTabA s) (cycleB w.backward (fun j ↦ w.direct.getD j 0) s) out.tail.beta
  simp only [mul_one] at blocks
  rw [holds]
  unfold cycleAs cycleBs values
  rw [blocks, cycle_flat, cycle_flat, column_transpose]
  dsimp only [cycleWeights]
  have cancel (a b x z : E2) : (a+x+(b+z))+(a+b) = x+z := by
    calc
      _ = (a+a)+(b+b)+(x+z) := by ac_rfl
      _ = _ := by simp only [CharTwo.add_self_eq_zero, zero_add]
  with_reducible_and_instances exact cancel _ _ _ _

/-- At each Boolean instance, the backward input is the endpoint stripped of iota. -/
noncomputable def backRowAt (last : Bool) (col : Stack) (u : ℕ) : ℕ → Bool :=
  let m := (u/8192)%4
  let e := checkpoint 13 col (yOfB col) (m+1) (u%8192)
  chiB (Lb (sbit (backStart (6*m) e last)))

noncomputable def backEndpoint (last : Bool) (col : Stack) (u : ℕ) : KeccakState :=
  let m := (u/8192)%4
  backEnd (6*m) (checkpoint 13 col (yOfB col) (m+1) (u%8192)) last

theorem column_iota (last : Bool) (col : Stack) (p w : List E2) (hp : p.length = 16) :
    weightedDirect (fun j ↦ w.getD j 0) (column 16 (fun u j ↦ bitF (backRowAt last col u j)) p) =
      weightedDirect (fun j ↦ w.getD j 0) (column 16 (fun u j ↦ bitF (sbit (backEndpoint last col u) j)) p) +
      segmentIota p w (if last then 5 else 4) := by
  rw [weighted_column, weighted_column, segmentIota_eq, ← Six.sum_segmentB (h := 13) hp, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [← mul_add]
  apply congrArg (_ * ·)
  let m := (u/8192)%4
  let ep := checkpoint 13 col (yOfB col) (m+1) (u%8192)
  have hc : backRC (6*m) last = keccakRC.getD (6*m+(if last then 5 else 4)) 0 := by
    cases last <;> rfl
  rw [← sum_iotaBF, weightedDirect, weightedDirect, ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← mul_add]
  have e := back_pre_iota (F := E2) (6*m) ep last j (mem_range.mp hj)
  rw [hc] at e
  exact congrArg (w.getD j 0 * ·) e.symm

end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset

noncomputable def forwardAt (col : Stack) (off u : ℕ) : KeccakState :=
  let m := (u/8192)%4
  roundsFrom (6*m) off (checkpoint 13 col (yOfB col) m (u%8192))

def bitsOf (s : ℕ → ℕ → Bool) (u j : ℕ) : E2 := bitF (s u j)

noncomputable def stateBits (col : Stack) (off u : ℕ) := sbit (forwardAt col off u)

noncomputable def beforeChi (col : Stack) (off u : ℕ) := Lb (stateBits col off u)

noncomputable def cycleHost (last : Bool) (col : Stack) (w : Weights) (pt : List E2)
    (off : ℕ) : List E2 → E2 :=
  eqCubeSumF pt 16 (instanceValue 16 (fun j ↦ w.forward.getD j 0)
    (fun j ↦ w.backward.getD j 0) (fun j ↦ w.direct.getD j 0)
    (bitsOf (beforeChi col off)) (bitsOf (backRowAt last col)) (bitsOf (backRowAt last col)))

theorem cycleFamily {β : Type} (last : Bool) (stk : β → Stack) (w : Weights) (pt : List E2)
    (hp : pt.length = 16) (off : ℕ) :
    EqFamilyF (fun q ↦ cycleHost last (stk q) w pt off) pt 2 :=
  instance_family _ _ hp _ _ _ _ _ _

noncomputable def cycleTablesA (last : Bool) (col : Stack) (off : ℕ) (p : List E2) :=
  cycleAs (column 16 (bitsOf (beforeChi col off)) p) (column 16 (bitsOf (backRowAt last col)) p)

noncomputable def cycleTablesB (last : Bool) (col : Stack) (w : Weights) (off : ℕ) (p : List E2) :=
  cycleBs w (column 16 (bitsOf (beforeChi col off)) p) (column 16 (bitsOf (backRowAt last col)) p)

theorem cycleBridge (last : Bool) (col : Stack) (w : Weights) (pt p : List E2) (off : ℕ)
    (hpt : pt.length = 16) (hp : p.length = 16) :
    cycleHost last col w pt off p =
    positionFamily (cycleTablesA last col off p) (cycleTablesB last col w off p) [] := by
  rw [cycleHost, eqCubeSumF_full _ 16 _ hp hpt, cycleTablesA, cycleTablesB, halves_cycle_start]
  rfl

theorem boolProduct (w : ℕ → E2) (a : ℕ → Bool) :
    weightedProduct w (fun j ↦ bitF (a j)) (fun j ↦ bitF (a j)) =
      weightedDirect w (fun j ↦ bitF (chiB a j)) := by
  unfold weightedProduct weightedDirect
  refine sum_congr rfl fun j _ ↦ congrArg (w j * ·) ?_
  exact (Six.bitF_chiB a j).symm

theorem forwardIota (col : Stack) (off u : ℕ) (hoff : off < 6) (w : List E2) :
    weightedProduct (fun j ↦ w.getD j 0) (bitsOf (beforeChi col off) u)
      (bitsOf (beforeChi col off) u) +
        iotaWF (keccakRC.getD (6*((u/8192)%4)+off) 0) w =
      weightedDirect (fun j ↦ w.getD j 0) (bitsOf (stateBits col (off+1)) u) := by
  let m := (u/8192)%4
  let s := checkpoint 13 col (yOfB col) m (u%8192)
  have hm : m < 4 := Nat.mod_lt _ (by decide)
  have e := @roundsFrom_succ (6*m) off (by omega) s
  change _ = weightedDirect _ (fun j ↦ bitF (sbit (roundsFrom (6*m) (off+1) s) j))
  rw [e, strip_iota]
  apply congrArg (_ + ·)
  exact (sum_iotaBF _ _).symm

theorem cycleStart (last : Bool) (col : Stack) (w : Weights) (p : List E2) (hp : p.length = 16)
    (off : ℕ) (ho : off < 6) :
    cycleHost last col w p off [] + segmentIota p w.forward off =
    linearValue w (column 16 (bitsOf (stateBits col (off+1))) p)
      (column 16 (bitsOf (backRowAt last col)) p)
      (column 16 (bitsOf (fun u ↦ chiB (backRowAt last col u))) p) := by
  rw [cycleHost, instance_start, segmentIota_eq, ← Six.sum_segmentB (h := 13) hp, linearValue,
      weighted_column, weighted_column, weighted_column, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [← mul_add]
  apply congrArg (eqAtF p u * ·)
  simp only [Nat.reducePow]
  rw [add_right_comm, add_right_comm (weightedProduct ..), forwardIota col off u ho w.forward]
  exact congrArg (· + _) (congrArg (_ + ·) (boolProduct _ (backRowAt last col u)))

noncomputable def crossHost (col : Stack) (w : Weights) (p : List E2) : List E2 → E2 :=
  let v := inverseRoundWeights (fun j ↦ w.backward.getD j 0)
  let y := backRowAt true col
  eqCubeSumF p 16 (instanceValue 16 (fun j ↦ w.forward.getD j 0) (fun j ↦ v.getD j 0)
    (fun _ ↦ 0) (bitsOf (beforeChi col 1)) (bitsOf y) (bitsOf (fun u ↦ chiB (y u))))

theorem crossFamily {β : Type} (stk : β → Stack) (w : Weights) (p : List E2) (hp : p.length = 16) :
    EqFamilyF (fun q ↦ crossHost (stk q) w p) p 2 :=
  instance_family _ _ hp _ _ _ _ _ _

noncomputable def crossTablesA (col : Stack) (p : List E2) :=
  crossAs (column 16 (bitsOf (beforeChi col 1)) p) (column 16 (bitsOf (backRowAt true col)) p)

noncomputable def crossTablesB (col : Stack) (w : Weights) (p : List E2) :=
  let v := inverseRoundWeights (fun j ↦ w.backward.getD j 0)
  let y := backRowAt true col
  crossBs w.forward (fun j ↦ v.getD j 0) (column 16 (bitsOf (beforeChi col 1)) p)
    (column 16 (bitsOf y) p) (column 16 (bitsOf (fun u ↦ chiB (y u))) p)

theorem crossBridge (col : Stack) (w : Weights) (pt p : List E2)
    (hpt : pt.length = 16) (hp : p.length = 16) :
    crossHost col w pt p = positionFamily (crossTablesA col p) (crossTablesB col w p) [] := by
  rw [crossHost, eqCubeSumF_full _ 16 _ hp hpt, crossTablesA, crossTablesB, position_nil,
    halves_cross_start]
  simp only [instanceValue, weightedDirect, zero_mul, sum_const_zero, add_zero]

theorem crossStart (col : Stack) (w : Weights) (p : List E2) (hp : p.length = 16) :
    crossHost col w p [] + segmentIota p w.forward 1 =
    weightedDirect (fun j ↦ w.forward.getD j 0) (column 16 (bitsOf (stateBits col 2)) p) +
    weightedDirect (fun j ↦ w.backward.getD j 0)
      (column 16 (bitsOf (fun u ↦ sbit (backEndpoint false col u))) p) := by
  rw [crossHost, instance_start, segmentIota_eq, ← Six.sum_segmentB (h := 13) hp,
    weighted_column, weighted_column, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← mul_add, ← mul_add]
  refine congrArg (eqAtF p u * ·) ?_
  have empty (t : ℕ → E2) : weightedDirect (fun _ ↦ (0:E2)) t = 0 := by
    simp only [weightedDirect, zero_mul, sum_const_zero]
  simp only [Nat.reducePow]
  rw [empty, add_zero, add_right_comm, forwardIota col 1 u (by decide) w.forward]
  apply congrArg (_ + ·)
  let m := (u/8192)%4
  let e := checkpoint 13 col (yOfB col) (m+1) (u%8192)
  exact back_cross_value (fun j ↦ w.backward.getD j 0) (backStart (6*m) e true)

end Lvm6.KBB.Four

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset

structure Boundary where
  point : List E2
  weights : Weights
  value : E2

def crossBoundary (forward backward : List E2) (mask : ℕ → E2) (out : PositionExit) : Boundary :=
  let v := inverseRoundWeights (fun j ↦ backward.getD j 0)
  let m := fun j ↦ out.tail.sent.getD j 0
  let a := pivotA 0 out.positions mask out.tail.beta
  let b := pivotB 0 out.positions m
  let c := pivotA 2 out.positions mask out.tail.beta
  let d := pivotB 2 out.positions m
  ⟨out.point, crossWeights forward (fun j ↦ v.getD j 0) a b c d,
    out.tail.value + (a 960 + c 1600)⟩

def cycleBoundary (last : Bool) (w : Weights) (out : PositionExit) : Boundary :=
  let m := fun j ↦ out.tail.sent.getD j 0
  let a := pivotA 0 out.positions (fun _ ↦ 1) out.tail.beta
  let b := pivotB 0 out.positions m
  let c := pivotA 2 out.positions (fun _ ↦ 1) out.tail.beta
  let d := pivotB 2 out.positions m
  let nw := cycleWeights w a b c d
  ⟨out.point, nw, (out.tail.value + (a 960 + c 960)) +
    segmentIota out.point nw.backward (if last then 5 else 4)⟩

def firstBoundary (s : Start) (o : FirstOut) : Boundary :=
  crossBoundary s.weights s.weights (fun j ↦ (eqAtF s.mask j)⁻¹) ⟨o.point,o.positions,o.tail⟩

noncomputable def Boundary.CrossHolds (x : Boundary) (last : Bool) (off : ℕ) (col : Stack) : Prop :=
  x.value = linearValue x.weights (column 16 (bitsOf (stateBits col off)) x.point)
    (column 16 (bitsOf (backRowAt last col)) x.point)
    (column 16 (bitsOf (fun u ↦ chiB (backRowAt last col u))) x.point)

noncomputable def Boundary.CycleHolds (x : Boundary) (last : Bool) (off : ℕ) (col : Stack) : Prop :=
  x.value = weightedDirect (fun j ↦ x.weights.forward.getD j 0)
      (column 16 (bitsOf (stateBits col off)) x.point) +
    weightedDirect (fun j ↦ x.weights.backward.getD j 0)
      (column 16 (bitsOf (fun u ↦ sbit (backEndpoint last col u))) x.point)

theorem firstBoundaryHolds (s : Start) (o : FirstOut) (q : Stack) (rider : E2)
    (h : PivotHolds o.tail (posA s q o.point o.positions) (posB s q o.point o.positions) rider) :
    o.tail.carry = rider ∧ (firstBoundary s o).CrossHolds false 3 (logicalStack q) := by
  exact first_successor s q o.point o.positions o.tail rider h

private theorem correct_iota (v i t : E2) (h : v+i=t) : t+i=v := by
  rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem bitsOf_eq (f : ℕ → ℕ → Bool) : bitsOf f = fun u j ↦ bitF (f u j) := rfl

theorem cycleBoundaryHolds (last : Bool) (col : Stack) (off : ℕ) (w : Weights) (out : PositionExit)
    (hp : out.point.length = 16)
    (h : out.Holds (cycleTablesA last col off) (cycleTablesB last col w off)) :
    (cycleBoundary last w out).CycleHolds last off col := by
  let f := stateBits col off
  let y := fun u j ↦ (bitF (backRowAt last col u j) : E2)
  have ah : cycleTablesA last col off =
      fun p ↦ cycleAs (column 16 (fun u j ↦ bitF (Lb (f u) j)) p) (column 16 y p) := by
    funext p
    rfl
  have bh : cycleTablesB last col w off =
      fun p ↦ cycleBs w (column 16 (fun u j ↦ bitF (Lb (f u) j)) p) (column 16 y p) := by
    funext p
    rfl
  rw [ah,bh] at h
  have t := cycle_transport w out.point f y out h rfl
  dsimp only at t
  let nw := (cycleBoundary last w out).weights
  have iota := column_iota last col out.point nw.backward hp
  dsimp only [nw,cycleBoundary] at iota
  dsimp only [Boundary.CycleHolds,cycleBoundary]
  rw [t]
  dsimp only [y]
  rw [iota, add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp only [bitsOf_eq,f]

theorem crossBoundaryHolds (col : Stack) (w : Weights) (out : PositionExit)
    (h : out.Holds (crossTablesA col) (crossTablesB col w)) :
    (crossBoundary w.forward w.backward (fun _ ↦ 1) out).CrossHolds true 1 col := by
  unfold PositionExit.Holds at h
  rw [← sum_add_distrib] at h
  conv at h => rhs; arg 2; ext i; rw [add_comm]
  let t := column 16 (bitsOf (beforeChi col 1)) out.point
  let y := column 16 (bitsOf (backRowAt true col)) out.point
  let z := column 16 (bitsOf (fun u ↦ chiB (backRowAt true col u))) out.point
  let m := fun j ↦ out.tail.sent.getD j 0
  let v := fun j ↦ (inverseRoundWeights (fun j ↦ w.backward.getD j 0)).getD j 0
  have blocks := pivot_blocks 4 out.positions (fun _ ↦ (1:E2)) m
    (aTabA t) (cycleB w.forward (fun _ ↦ 0) t) (crossA y) (crossB v y z) out.tail.beta
  simp only [mul_one] at blocks
  dsimp only [Boundary.CrossHolds,crossBoundary]
  rw [h]
  unfold crossTablesA crossTablesB crossAs crossBs values
  rw [blocks]
  have step := cross_step w.forward v (pivotA 0 out.positions (fun _ ↦ 1) out.tail.beta)
    (pivotB 0 out.positions m) (pivotA 2 out.positions (fun _ ↦ 1) out.tail.beta)
    (pivotB 2 out.positions m) (stateBits col 1) y z out.point
  change (_ + _) + _ = _
  rw [show t = column 16 (fun u j ↦ bitF (Lb (stateBits col 1 u) j)) out.point from rfl, step]
  rw [add_comm _ (linearValue ..), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rfl

theorem cycleInitial (x : Boundary) {last : Bool} {off : ℕ} {col : Stack}
    (h : x.CrossHolds last (off+1) col) (hp : x.point.length = 16) (ho : off < 6) :
    x.value + segmentIota x.point x.weights.forward off = cycleHost last col x.weights x.point off [] :=
  correct_iota _ _ _ ((cycleStart last col x.weights x.point hp off ho).trans h.symm)

theorem crossInitial (x : Boundary) {col : Stack} (h : x.CycleHolds false 2 col) (hp : x.point.length = 16) :
    x.value + segmentIota x.point x.weights.forward 1 = crossHost col x.weights x.point [] :=
  correct_iota _ _ _ ((crossStart col x.weights x.point hp).trans h.symm)

end Lvm6.KBB.Four

namespace Lvm6.KBB.Four.Fast
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open Lvm Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.V Lvm6.VBMulti Lvm6.KBB.Six.Fast Finset

abbrev decodeArray (a : Array FE2) := a.toList.map FE2.toE2

theorem readDec (a : Array FE2) (i : ℕ) :
    (a.getD i 0).toE2 = (decodeArray a).getD i 0 := by
  rw [arr_getD_toList,toE2_getD]

def iotaF (point : List FE2) (w : Array FE2) (off : ℕ) : FE2 :=
  let weights := w.toList
  sumF ((List.range 8).map fun m =>
    m2B (eqAtFB (point.drop 13) m) (rcRefF weights (Lvm.keccakRC.getD (6*(m%4)+off) 0)))

theorem iotaDec (p : List FE2) (w : Array FE2) (off : ℕ) :
    (iotaF p w off).toE2 = segmentIota (p.map FE2.toE2) (decodeArray w) off := by
  unfold iotaF
  change _ = sumF ((List.range 8).map fun m => eqAtF ((p.map FE2.toE2).drop 13) m *
    rcRefF (decodeArray w) (Lvm.keccakRC.getD (6*(m%4)+off) 0))
  simp only [decodeArray,← coe_tE,map_sumF,List.map_map,Function.comp_def,m2B_mul,
    eqAtFB_eq,map_mul,map_eqAtF,List.map_drop,map_rcRefF]

structure StartF where
  row : List FE2
  seg : List FE2
  lane : List FE2

def StartF.dec (s : StartF) : Start := ⟨s.row.map FE2.toE2,s.seg.map FE2.toE2,s.lane.map FE2.toE2⟩
def StartF.point (s : StartF) := s.row ++ s.seg
def StartF.mask (s : StartF) := rhoPowFE2 ++ s.lane.drop 2
def StartF.weights (s : StartF) := firstWArrB s.lane

theorem startPoint (s : StartF) : s.point.map FE2.toE2 = s.dec.point := List.map_append ..
theorem startMask (s : StartF) : s.mask.map FE2.toE2 = s.dec.mask := by
  simp only [StartF.mask,Start.mask,StartF.dec,List.map_append,map_rhoPowFE2,List.map_drop]
  rfl
theorem startWeights (s : StartF) : decodeArray s.weights = s.dec.weights := by
  rw [StartF.weights,firstWArrB_eq]; exact firstWArr_dec s.lane

def startF : VF StartF :=
  VF.bind (fE2Samples gC1 13) fun r => VF.bind (fGPoint Six.gSegB 7) fun sl =>
    let s : StartF := ⟨r,sl.take 3,sl.drop 3⟩
    VF.guard (ne01F s.point && ne01F s.mask) (VF.pure s)

theorem startTwin : TwinF StartF.dec starter startF := by
  unfold starter head startF
  simp only [bind_assoc,pure_bind]
  refine tw_bind (tw_e2Samples _ _) fun r => ?_
  refine tw_bind (tw_gPoint _ _) fun sl => ?_
  let s : StartF := ⟨r,sl.take 3,sl.drop 3⟩
  have he : s.dec = (⟨r.map FE2.toE2,(sl.map FE2.toE2).take 3,(sl.map FE2.toE2).drop 3⟩ : Start) := by
    simp [s,StartF.dec,List.map_take,List.map_drop]
  change TwinF _ (VerifierProgram.require _ >>= _) (VF.guard _ _)
  rw [← he]
  exact tw_guardT _ _ (by rw [Bool.and_eq_true,← ne01F_iff,← ne01F_iff,startPoint,startMask]) (tw_pure rfl)

structure FirstF extends PositionF where
  lam : FE2
  scale : FE2

def FirstF.dec (p : FirstF) : FirstOut :=
  ⟨p.point.map FE2.toE2,p.positions.map FE2.toE2,p.tail.dec,p.lam.toE2,p.scale.toE2⟩

def firstF (s : StartF) (ya yb : FE2) : VF FirstF :=
  VF.bind (fE2Sample gC1) fun lam => VF.bind (fE2Sample gC1) fun scale =>
  VF.bind (fPackRoundsN gC3 s.point (iotaF s.point s.weights 3 + scale*(ya + lam*yb))) fun v =>
  VF.bind (fPackRoundsN gC3 s.mask v.1) fun p =>
  VF.bind (pivotF true 6 p.1) fun t => VF.pure ⟨⟨v.2,p.2,t⟩,lam,scale⟩

theorem firstTwin (s : StartF) (ya yb : FE2) :
    TwinF FirstF.dec (firstLayer s.dec ya.toE2 yb.toE2) (firstF s ya yb) := by
  unfold firstLayer firstF
  refine tw_bind (tw_e2Sample gC1) fun lam => tw_bind (tw_e2Sample gC1) fun scale => ?_
  rw [← startPoint,← startMask]
  refine tw_bind (tw_packRoundsNE gC3 s.point _ _ ?_) fun v => tw_bind (tw_packRoundsN gC3 s.mask v.1) fun p =>
    tw_bind (pivotTwin true 6 p.1) fun t => tw_pure rfl
  simp only [toE2_add',toE2_mul',iotaDec,startPoint,startWeights]

structure WeightF where
  forward : Array FE2
  backward : Array FE2
  direct : Array FE2

def WeightF.dec (w : WeightF) : Weights := ⟨decodeArray w.forward,decodeArray w.backward,decodeArray w.direct⟩

def cycleCell (a b : ℕ → FE2) (base : FE2) (w extra : Array FE2) (x y z : ℕ) : FE2 :=
  let atCol := fun i => w.getD (64*(i+5*y)+z) 0
  let linear := m2B base ((atCol x + atCol ((x+3)%5)) + extra.getD (64*(x+5*y)+z) 0)
  let s := fun i => aSlot i y z
  linear + match x with
    | 0 => a (s 0) + m2B (b (s 2)) (atCol 3)
    | 1 => m2B (b (s 0)) (atCol 4) + m2B (b (s 1)) (atCol 0)
    | 2 => a (s 1)
    | 3 => m2B (b (s 1)) (atCol 1) + m2B (b (s 2)) (atCol 2)
    | _ => a (s 2)

def cycleArray (a b : ℕ → FE2) (w extra : Array FE2) : Array FE2 :=
  let base := b 960
  (List.range 1600).toArray.map fun j => cycleCell a b base w extra ((j/64)%5) (j/320) (j%64)

theorem cycleArrayDec (a b : ℕ → FE2) (w extra : Array FE2) :
    decodeArray (cycleArray a b w extra) =
      cycleVector (fun i => (a i).toE2) (fun i => (b i).toE2) (decodeArray w) (fun i => (extra.getD i 0).toE2) := by
  unfold cycleArray decodeArray cycleVector
  rw [Array.toList_map,List.toList_toArray,List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,cycleCell,cycleCoefficient,aW]
  generalize j/64%5 = x
  rcases x with _ | _ | _ | _ | x <;> simp only [m2B_mul,toE2_add',toE2_mul',readDec]

def transposed (a : Array FE2) : Array FE2 := (linearTransposeF a.toList).toArray
theorem transposedDec (a : Array FE2) : decodeArray (transposed a) = linearTransposeF (decodeArray a) := by
  simp only [decodeArray,transposed,List.toList_toArray,← coe_tE,map_linearTransposeF]

def pivotPowers (start : ℕ) (beta : FE2) := Array.ofFn (n := 4) fun i => beta^(start+i.val+1)

def readPivotA (start : ℕ) (eqs powers : Array FE2) (mask : ℕ → FE2) (beta : FE2) (s : ℕ) : FE2 :=
  m2B (m2B (if s/512 < 4 then powers.getD (s/512) 0 else beta^(start+s/512+1))
    (eqs.getD (s%512) 0)) (mask (s%512))

def pivotAF (start : ℕ) (p : List FE2) (mask : ℕ → FE2) (beta : FE2) : ℕ → FE2 :=
  readPivotA start (eqArrB 9 p) (pivotPowers start beta) mask beta

theorem pivotADec (start : ℕ) (p : List FE2) (mask : ℕ → FE2) (beta : FE2) :
    (fun s => (pivotAF start p mask beta s).toE2) =
      pivotA start (p.map FE2.toE2) (fun j => (mask j).toE2) beta.toE2 := by
  funext s
  simp only [pivotAF,pivotA,readPivotA,pivotPowers]
  split <;> rename_i h <;> simp [h,m2B_mul,← coe_tE,map_mul,map_pow,
    eqArrB_getD (n := 9) p (i := s%512) (by omega),map_eqAtF]

def readPivotB (start : ℕ) (eqs : Array FE2) (m : List FE2) (s : ℕ) :=
  m2B (m.getD (start+s/512) 0) (eqs.getD (s%512) 0)

def pivotBF (start : ℕ) (p m : List FE2) : ℕ → FE2 := readPivotB start (eqArrB 9 p) m

private theorem readPivotATable (start : ℕ) (p : List FE2) (mask : ℕ → FE2) (beta : FE2) :
    readPivotA start (eqArrB 9 p) (pivotPowers start beta) mask beta = pivotAF start p mask beta := rfl

private theorem readPivotBTable (start : ℕ) (p m : List FE2) :
    readPivotB start (eqArrB 9 p) m = pivotBF start p m := rfl

theorem pivotBDec (start : ℕ) (p m : List FE2) :
    (fun s => (pivotBF start p m s).toE2) =
      pivotB start (p.map FE2.toE2) (fun j => (m.map FE2.toE2).getD j 0) := by
  funext s
  simp only [pivotBF,readPivotB,pivotB,m2B_mul,toE2_mul',toE2_getD,
    eqArrB_getD (n := 9) p (i := s%512) (by omega),toE2_eqAtF]


def vecF (f : ℕ → FE2) := ((List.range 1600).map f).toArray
theorem vecDec (f : ℕ → FE2) : decodeArray (vecF f) = vector (fun j => (f j).toE2) := by
  simp only [decodeArray,vecF,vector,List.toList_toArray,List.map_map,Function.comp_def]

def crossTablesF (w : Array FE2) (v a b c d : ℕ → FE2) : WeightF :=
  let base := d 1600
  ⟨transposed (cycleArray a b w #[]),vecF (fun j =>
    let u := keccakAlong j 3
    m2B (d u + base) (v u)),vecF (fun j => c (keccakAlong j 4) + m2B base (v j))⟩

theorem crossTablesDec (w : Array FE2) (v a b c d : ℕ → FE2) :
    (crossTablesF w v a b c d).dec = crossWeights (decodeArray w) (fun j => (v j).toE2)
      (fun j => (a j).toE2) (fun j => (b j).toE2) (fun j => (c j).toE2) (fun j => (d j).toE2) := by
  simp [WeightF.dec,crossTablesF,crossWeights,transposedDec,cycleArrayDec,vecDec,crossZ,crossY,
    m2B_mul,toE2_add',toE2_mul',Array.getD_eq_getD_getElem?,toE2_zero']
  exact ⟨rfl,rfl⟩

def cycleTablesF (w : WeightF) (a b c d : ℕ → FE2) : WeightF :=
  ⟨transposed (cycleArray a b w.forward #[]),cycleArray c d w.backward w.direct,#[]⟩

theorem cycleTablesDec (w : WeightF) (a b c d : ℕ → FE2) :
    (cycleTablesF w a b c d).dec = cycleWeights w.dec (fun j => (a j).toE2) (fun j => (b j).toE2)
      (fun j => (c j).toE2) (fun j => (d j).toE2) := by
  have hz : (fun i => ((#[] : Array FE2).getD i 0).toE2) = fun _ => (0:E2) := by
    funext i; simp [Array.getD_eq_getD_getElem?,toE2_zero']
  simp only [WeightF.dec,cycleTablesF,cycleWeights,transposedDec,cycleArrayDec,hz,readDec]
  rfl


structure BoundaryWord where
  point : List FE2
  weights : WeightF
  value : FE2

def BoundaryWord.dec (b : BoundaryWord) : Boundary := ⟨b.point.map FE2.toE2,b.weights.dec,b.value.toE2⟩

/-- The mask and position weight do not depend on the half-table number. -/
def maskedPositionsF (eqs : Array FE2) (mask : ℕ → FE2) : Array FE2 :=
  Array.ofFn (n := 512) fun i => m2B (eqs.getD i.val 0) (mask i.val)

def scaledPositionF (start : ℕ) (eqs powers : Array FE2) (beta : FE2) (s : ℕ) : FE2 :=
  m2B (if s/512<4 then powers.getD (s/512) 0 else beta^(start+s/512+1)) (eqs.getD (s%512) 0)

private theorem scaledMasked (start : ℕ) (eqs powers : Array FE2) (mask : ℕ → FE2) (beta : FE2) :
    scaledPositionF start (maskedPositionsF eqs mask) powers beta =
      readPivotA start eqs powers mask beta := by
  funext s
  have h : s%512<512 := Nat.mod_lt _ (by decide)
  simp only [scaledPositionF,maskedPositionsF,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,h,dite_true,
    Option.getD_some,readPivotA,m2B_mul,mul_assoc]

private theorem scaledUnit (start : ℕ) (eqs powers : Array FE2) (beta : FE2) :
    scaledPositionF start eqs powers beta = readPivotA start eqs powers (fun _ => 1) beta := by
  funext s
  simp only [scaledPositionF,readPivotA,m2B_mul,mul_one]

/-- For a fixed parity pass, the cyclic addresses depend only on the two strides. -/
def columnMoves (a : ZMod 5) : Vector (ℕ × ℕ) 5 := Vector.ofFn fun x =>
  (((x.val : ZMod 5)-a).val, ((x.val : ZMod 5)+a).val)

def rowMoves (b : ZMod 64) : Vector ℕ 64 := Vector.ofFn fun z => ((z.val : ZMod 64)-b).val

def indexedPass (xs : Vector (ℕ × ℕ) 5) (zs : Vector ℕ 64) (t : ColumnTable FE2) : ColumnTable FE2 :=
  Array.ofFn (n := 5) fun x =>
    let pair := xs[x]
    let center := t.getD x.val #[]
    let left := t.getD pair.1 #[]
    let right := t.getD pair.2 #[]
    Array.ofFn (n := 64) fun z => center.getD z.val 0 + left.getD z.val 0 + right.getD zs[z] 0

private theorem indexedPass_eq (a : ZMod 5) (b : ZMod 64) (t : ColumnTable FE2) :
    indexedPass (columnMoves a) (rowMoves b) t = passTable a b t := by
  have hx (x : Fin 5) : x.val % 5 = x.val := Nat.mod_eq_of_lt x.isLt
  have hz (z : Fin 64) : z.val % 64 = z.val := Nat.mod_eq_of_lt z.isLt
  simp [hx,hz,indexedPass,passTable,columnTable,columnAt,parityPass,columnMoves,rowMoves,ZMod.val_natCast]

/-- The cyclic addresses of the seven doubling passes and of the reflection are closed tables. -/
def moves1 : Vector (ℕ × ℕ) 5 × Vector ℕ 64 := (columnMoves 1, rowMoves 1)
def moves2 : Vector (ℕ × ℕ) 5 × Vector ℕ 64 := (columnMoves 2, rowMoves 2)
def moves4 : Vector (ℕ × ℕ) 5 × Vector ℕ 64 := (columnMoves 4, rowMoves 4)
def moves8 : Vector (ℕ × ℕ) 5 × Vector ℕ 64 := (columnMoves 8, rowMoves 8)
def moves16 : Vector (ℕ × ℕ) 5 × Vector ℕ 64 := (columnMoves 16, rowMoves 16)
def moves32 : Vector (ℕ × ℕ) 5 × Vector ℕ 64 := (columnMoves 32, rowMoves 32)
def moves128 : Vector (ℕ × ℕ) 5 × Vector ℕ 64 := (columnMoves 128, rowMoves 128)

def reflectX : Vector ℕ 5 := Vector.ofFn fun x => (-((x.val : ℕ) : ZMod 5)).val
def reflectZ : Vector ℕ 64 := Vector.ofFn fun z => (-((z.val : ℕ) : ZMod 64)).val

/-- Reflection of a stored pass reads two address tables. -/
def reflectTable (t : ColumnTable FE2) : ColumnTable FE2 :=
  Array.ofFn (n := 5) fun x =>
    let col := t.getD reflectX[x] #[]
    Array.ofFn (n := 64) fun z => col.getD reflectZ[z] 0

private theorem reflectTable_eq (t : ColumnTable FE2) :
    reflectTable t = columnTable (reflectColumns (columnAt t)) := by
  simp [reflectTable,reflectX,reflectZ,columnTable,reflectColumns,columnAt]

/-- The sum of two stored passes, cell by cell. -/
def addTables (a b : ColumnTable FE2) : ColumnTable FE2 :=
  Array.ofFn (n := 5) fun x =>
    let p := a.getD x.val #[]
    let q := b.getD x.val #[]
    Array.ofFn (n := 64) fun z => p.getD z.val 0 + q.getD z.val 0

private theorem addTables_eq (a b : ColumnTable FE2) :
    addTables a b = columnTable (columnAt a + columnAt b) := by
  have hx (x : Fin 5) : x.val % 5 = x.val := Nat.mod_eq_of_lt x.isLt
  have hz (z : Fin 64) : z.val % 64 = z.val := Nat.mod_eq_of_lt z.isLt
  simp [hx,hz,addTables,columnTable,columnAt,ZMod.val_natCast]

def indexedRecover (t : ColumnTable FE2) : ColumnTable FE2 :=
  let step := fun (m : Vector (ℕ × ℕ) 5 × Vector ℕ 64) => indexedPass m.1 m.2
  let q := step moves128 (step moves32 (step moves16 (step moves8 (step moves4
    (step moves2 (step moves1 (reflectTable t)))))))
  reflectTable q

private theorem indexedRecover_eq (t : ColumnTable FE2) : indexedRecover t = recoveredTable t := by
  simp only [indexedRecover,moves1,moves2,moves4,moves8,moves16,moves32,moves128,
    indexedPass_eq,reflectTable_eq,recoveredTable]

/-- The input word and correction column at each inverse rho-pi output index. -/
def inverseSlots := Array.ofFn (n := 1600) fun j =>
  let p := rhoPiSrc j.val
  let x : ZMod 5 := (p/64 : ℕ)
  let y : Fin 5 := ⟨p/320%5, Nat.mod_lt _ (by decide)⟩
  let z : ZMod 64 := p
  (gridPos x y z,x.val,z.val)

def fiveParities (w : Array FE2) : ColumnTable FE2 :=
  Array.ofFn (n := 5) fun x => Array.ofFn (n := 64) fun z =>
    let pos := fun y : ℕ => w.getD (64*(x.val + 5*y)+z.val) 0
    pos 0 + (pos 1 + (pos 2 + (pos 3 + pos 4)))

private theorem fiveParities_eq (w : Array FE2) :
    fiveParities w = columnTable (colParities (asGrid fun j => w.getD j 0)) := by
  have hx (x : Fin 5) : x.val % 5 = x.val := Nat.mod_eq_of_lt x.isLt
  have hz (z : Fin 64) : z.val % 64 = z.val := Nat.mod_eq_of_lt z.isLt
  simp [hx,hz,fiveParities,columnTable,colParities,asGrid,gridPos,Fin.sum_univ_succ,ZMod.val_natCast]

def fastInverseWeights (w : Array FE2) : Array FE2 :=
  let c := fiveParities w
  let d := addTables (indexedRecover c) c
  inverseSlots.map fun p => w.getD p.1 0 + (d.getD p.2.1 #[]).getD p.2.2 0

private theorem fastInverseWeights_eq (w : Array FE2) : fastInverseWeights w = inverseWeightsArray w := by
  simp only [fastInverseWeights, addTables_eq, fiveParities_eq, indexedRecover_eq, inverseWeightsArray]
  apply Array.ext
  · simp [inverseSlots]
  · intro j h h'
    have hj : j < 1600 := by simpa [inverseSlots] using h
    simp [inverseSlots,hj,flatGrid,mixColumns,asGrid,columnAt]

def crossExitF (wf wb : Array FE2) (mask : ℕ → FE2) (out : PositionF) : BoundaryWord :=
  let v := fastInverseWeights wb
  let eqs := eqArrB 9 out.positions
  let masked := maskedPositionsF eqs mask
  let a := scaledPositionF 0 masked (pivotPowers 0 out.tail.beta) out.tail.beta
  let b := readPivotB 0 eqs out.tail.sent
  let c := scaledPositionF 2 masked (pivotPowers 2 out.tail.beta) out.tail.beta
  let d := readPivotB 2 eqs out.tail.sent
  ⟨out.point,crossTablesF wf (v.getD · 0) a b c d,out.tail.value + (a 960 + c 1600)⟩

theorem inverseRead (w : Array FE2) (j : ℕ) :
    ((inverseWeightsArray w).getD j 0).toE2 =
      (inverseRoundWeights (fun j => (decodeArray w).getD j 0)).getD j 0 := by
  rw [readDec,decodeArray,← coe_tE,inverseWeightsArray_map]
  simp only [coe_tE,readDec]

theorem crossExitDec (wf wb : Array FE2) (mask : ℕ → FE2) (out : PositionF) :
    (crossExitF wf wb mask out).dec =
      crossBoundary (decodeArray wf) (decodeArray wb) (fun j => (mask j).toE2) out.dec := by
  unfold crossExitF BoundaryWord.dec crossBoundary
  dsimp only
  simp only [fastInverseWeights_eq,scaledMasked,readPivotATable,readPivotBTable]
  simp only [PositionF.dec,PivotF.dec,crossTablesDec,inverseRead,pivotADec,pivotBDec,toE2_add']
  rw [show ∀ n j, (pivotAF n out.positions mask out.tail.beta j).toE2 =
    pivotA n (out.positions.map FE2.toE2) (fun j => (mask j).toE2) out.tail.beta.toE2 j from
    fun n j => congrFun (pivotADec n _ _ _) j]
  rw [show (pivotAF 2 out.positions mask out.tail.beta 1600).toE2 = _ from
    congrFun (pivotADec 2 _ _ _) 1600]

def cycleExitF (last : Bool) (w : WeightF) (out : PositionF) : BoundaryWord :=
  let eqs := eqArrB 9 out.positions
  let a := scaledPositionF 0 eqs (pivotPowers 0 out.tail.beta) out.tail.beta
  let b := readPivotB 0 eqs out.tail.sent
  let c := scaledPositionF 2 eqs (pivotPowers 2 out.tail.beta) out.tail.beta
  let d := readPivotB 2 eqs out.tail.sent
  let nw := cycleTablesF w a b c d
  ⟨out.point,nw,(out.tail.value + (a 960 + c 960)) + iotaF out.point nw.backward (if last then 5 else 4)⟩

private theorem finalIotaDec (p : List FE2) (w : WeightF) (last : Bool) :
    (iotaF p w.backward (if last then 5 else 4)).toE2 =
      segmentIota (p.map FE2.toE2) w.dec.backward (if last then 5 else 4) :=
  iotaDec p w.backward _

theorem cycleExitDec (last : Bool) (w : WeightF) (out : PositionF) :
    (cycleExitF last w out).dec = cycleBoundary last w.dec out.dec := by
  unfold cycleExitF BoundaryWord.dec cycleBoundary
  dsimp only
  simp only [scaledUnit,readPivotATable,readPivotBTable]
  simp only [PositionF.dec,PivotF.dec,toE2_add',finalIotaDec,cycleTablesDec,
    pivotADec,pivotBDec,congrFun (pivotADec 0 out.positions (fun _ => 1) out.tail.beta) 960,
    congrFun (pivotADec 2 out.positions (fun _ => 1) out.tail.beta) 960,toE2_one']

/-- The factor on either side of one Boolean coordinate, already inverted. -/
def inverseFactors (p : List FE2) : List (FE2 × FE2) :=
  p.map fun r => ((1+r)⁻¹, r⁻¹)

def inverseAt : List (FE2 × FE2) → ℕ → FE2
  | [], _ => 1
  | (a,b) :: rs, i => m2B (if i%2=1 then b else a) (inverseAt rs (i/2))

theorem inverseAt_eq (p : List FE2) (i : ℕ) :
    inverseAt (inverseFactors p) i = (Lvm.E2V.eqAtF p i)⁻¹ := by
  induction p generalizing i with
  | nil => simp [inverseFactors,inverseAt,Lvm.E2V.eqAtF]
  | cons r rs ih =>
    change m2B (if i%2=1 then r⁻¹ else (1+r)⁻¹)
        (inverseAt (inverseFactors rs) (i/2)) = _
    rw [m2B_mul,ih,Lvm.E2V.eqAtF,mul_inv_rev]
    split <;> apply mul_comm

def firstExitF (s : StartF) (p : FirstF) : BoundaryWord :=
  let factors := inverseFactors s.mask
  let inv := Array.ofFn (n := 512) fun j => inverseAt factors j.val
  crossExitF s.weights s.weights (fun j =>
    if j<512 then inv.getD j 0 else (eqAtFB s.mask j)⁻¹) p.toPositionF

theorem firstExitDec (s : StartF) (p : FirstF) :
    (firstExitF s p).dec = firstBoundary s.dec p.dec := by
  unfold firstExitF firstBoundary
  rw [crossExitDec,startWeights]
  congr 1
  funext j
  split_ifs with h
  · simp only [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,h,dif_pos,Option.getD_some]
    rw [inverseAt_eq,FE2.toE2_inv,toE2_eqAtF,startMask]
  · rw [eqAtFB_eq,FE2.toE2_inv,toE2_eqAtF,startMask]

end Lvm6.KBB.Four.Fast
