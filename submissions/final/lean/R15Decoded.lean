-- Machine realization of H19 descent. Derived from #140 and #229 Lvm6XInd18.
import R15Heap
import R15Bridge
import Lvm6XDescDec
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option autoImplicit false
namespace Lvm6.X.Wide
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
open Lvm Lvm.FS
open LeanVM.Protocol.Compile (commits VerifierProgram)
open Polynomial Lvm6.Node.R14
theorem decD_of_rep {Tc : CT E2 (0 + 7)} {U : Lvm6.Whir.Tup E2 (0 + 7)} (hR : RepT (2 ^ 17 - 1 + 7) Tc U)
    (x : ℕ) : Lvm6.Whir.H19.decD U x =
      (Tc (fun i ↦ x.testBit (17 + i)) (bitsToNat fun i : Fin 17 ↦ x.testBit i)).re := by
  have hR' : ∀ u, U u = ∑ j : Fin (2 ^ 17 - 1 + 7 + 1), C (Tc u j) * (novM ptK j : E2[X]) := hR
  set u : Fin (0 + 7) → Bool := fun i ↦ x.testBit (17 + i)
  have hs : ∑ j ∈ range (2 ^ 17 + 7), C (Tc u j) * (novM ptK j : E2[X]) =
      ∑ j ∈ range (2 ^ 17 + 7), C (Tc u j) * Lvm6.Whir.novelF j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [novM_eq_novelF (F := E2) (lt_of_lt_of_le (mem_range.1 hj) (by norm_num))]
  simp only [Lvm6.Whir.H19.decD]
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ C (Tc u j) * (novM ptK j : E2[X])) (2 ^ 17 - 1 + 7 + 1),
    show 2 ^ 17 - 1 + 7 + 1 = 2 ^ 17 + 7 by norm_num, hs, lowMsgF_sum_novelF (by norm_num) (by norm_num)]

theorem finish_stack (I : Array Word) (s : St) (U : Tup E2 (0+7))
    (hrp : RepAt s.M (LvD F17 0) (2 ^ 17 - 1 + 7) 256 U)
    (hI : Inv s.M) (hO : s.o = #[]) (hsz : mem6 ≤ s.M.size) :
    Inv (semXIR I finish s).M ∧ (semXIR I finish s).o = #[] ∧
    HeapHoldsH (semXIR I finish s).M (H19.decD U) := by
  obtain ⟨Tc, hR, hC⟩ := hrp
  have hmem : 2^30 ≤ mem6 := by decide
  have hc0 : cols 0 = 838860800 := rfl
  have hs0 : pitch 0 = 524288 := by norm_num [pitch, htH]
  have hst : strideH = 131072 := rfl
  have hcb : colB6 = 67108864 := rfl
  have hreg : regs = 256 := rfl
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  have hsrc : ∀ m < 28, regs ≤ cols 0 + pitch 0 * (2 * m) ∧ cols 0 + pitch 0 * (2 * m) + strideH < 2 ^ 64 ∧
      (cols 0 + pitch 0 * (2 * m) + strideH ≤ colB6 ∨ colB6 + 28 * strideH ≤ cols 0 + pitch 0 * (2 * m)) :=
    fun m hm ↦ by rw [hs0]; omega
  obtain ⟨-, -, f3, f4⟩ := finIR_sem I (fun m ↦ cols 0 + pitch 0 * (2 * m)) hsrc 28 le_rfl s hI (by omega)
  refine ⟨f3, f4.trans hO, finIR_heapHolds I _ hsrc s hI (by omega) _ fun m hm r hr ↦ ?_⟩
  let u : Fin (0 + 7) → Bool := fun i ↦ m.testBit i
  have hu : bitsToNat u = m := bitsToNat_testBit (κ := 0 + 7) (by norm_num; omega)
  have e1 : (fun i : Fin (0 + 7) ↦ (m * strideH + r).testBit (17 + i)) = u := funext fun i ↦ by
    rw [show 17 + (i : ℕ) = i + 17 by omega, ← Nat.testBit_div_two_pow,
      show (m * strideH + r) / 2 ^ 17 = m by rw [hst]; omega]
  have e2 : bitsToNat (fun i : Fin 17 ↦ (m * strideH + r).testBit i) = r := by
    have : (fun i : Fin 17 ↦ (m * strideH + r).testBit i) = fun i : Fin 17 ↦ r.testBit i := funext fun i ↦ by
      have hr' : (m * strideH + r) % 2 ^ 17 = r := by rw [hst]; omega
      conv_rhs => rw [← hr']
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    rw [this]
    exact bitsToNat_testBit (by rw [hst] at hr; omega)
  have hc := hC u 0 (by rw [hu]; show 2 * m + 0 < 256; omega) r (by rw [hst] at hr; norm_num; omega)
  rw [hu, coord0_E2] at hc
  have hc2 : rdK s.M (cols 0 + pitch 0 * (2 * m) + r) = (Tc u r).re := hc
  simp only [stW]
  rw [decD_of_rep hR, e1, e2]
  exact congrArg BF64.toBitVec hc2

theorem pick6_eq_decH {h : List Ev} {cl : StackClaim6} {U : Tup E2 (0 + 7)}
    (hp : (H19.iface24 P17T24).pinned h) (ht : BatchTie H19.iface24 P17T24 cl h) (hU : H19.Back cl h U) :
    pick6 (H19.iface24 P17T24) h = H19.decD U := by
  obtain ⟨hb, hcl⟩ := H19.back_holds cl h U hU.1 hU.2.1 hU.2.2
  have hc : H19.decD U ∈ (H19.iface24 P17T24).cands h := ht _ (by
    rw [H19.iface24, if_pos (openKeyAt_self _)]
    exact hb) hcl
  exact (H19.iface24 P17T24).pinned_sub h hp (pick6_mem ⟨_, hc⟩) hc

def stageOut (mem : ℕ) (c : Digest) (π : Proof) (L : Log) :=
  semXIR (extractorInput c π L).toArray descent (frontSt24 mem (extractorInput c π L))

theorem stageOut_eq (mem : ℕ) (c : Digest) (π : Proof) (L : Log) :
    stageOut mem c π L = semXIR (extractorInput c π L).toArray finish
      (lvRun (extractorInput c π L).toArray (LvD F17) (fillSt24 mem c π L) 4) := by
  unfold stageOut descent
  rw [semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
  have hsteps (I : Array Word) (s : St) : lvRun I (LvD F17) s 4 =
      semXIR I (level 0) (semXIR I (level 1) (semXIR I (level 2) (semXIR I (level 3) s))) := by
    rw [lvRun, lvRun, lvRun, lvRun, lvRun]
    change semXIR I (levelX 0 (LvD F17 0)) (semXIR I (levelX 1 (LvD F17 1))
      (semXIR I (levelX 2 (LvD F17 2)) (semXIR I (levelX 3 (LvD F17 3)) s))) = _
    rw [actual_eq 0 (by decide), actual_eq 1 (by decide), actual_eq 2 (by decide), actual_eq 3 (by decide),
      level_actual, level_actual, level_actual, level_actual]
  rw [hsteps]
  rfl

#print axioms decD_of_rep
#print axioms finish_stack
#print axioms pick6_eq_decH
#print axioms stageOut_eq
end Lvm6.X.Wide
