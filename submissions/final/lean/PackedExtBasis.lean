import PackedBundle0320

-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6.X Lvm6.FD Lvm6.CompactB LeanVM.Parameters
open Lvm6.Subfield32 (Shear gates)
open Lvm6.Subfield32.Machine (basisCode basis_size basis_cost)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Sixteen rows of sixteen normalized basis evaluations. -/
def tableBase : Nat := 2^33 + 2^27
def table : XIR := Lvm6.Subfield32.NTT.wtabNIR 16 tableBase

private theorem table_basis_noLoop (d : Nat) : ∀ gs : List Shear, NoLoopT (basisCode d gs)
  | [] => trivial
  | g :: gs => ⟨trivial, table_basis_noLoop d gs⟩

/-- Each of the sixteen first-row entries runs the 156 elementary
changes of basis and then uses the shared normalized row recurrence. -/
theorem table_static :
    WF table ∧ NoLoopT table ∧ hasOut table = false ∧ sizeIR table = 3040 ∧
    (∀ t, cost table t = 57176) ∧ ∀ z, 202 < z → ¬ Writes table z := by
  have ng : gates.length = 156 := by decide
  refine ⟨Lvm6.Subfield32.Frame.wf_wtabNIR ..,?_,
    Lvm6.Subfield32.Frame.hasOut_wtabNIR' ..,?_,?_,?_⟩
  · simp [table,Lvm6.Subfield32.NTT.wtabNIR,Lvm6.Subfield32.NTT.row0NIR,
      Lvm6.Subfield32.NTT.row0Body,Lvm6.Subfield32.NTT.rowFirst,table_basis_noLoop,
      rowNIR,rowNBody,Lvm.X.invK,Lvm.X.mulK,NoLoopT]
  · simp [table,Lvm6.Subfield32.NTT.wtabNIR,Lvm6.Subfield32.NTT.row0NIR,
      Lvm6.Subfield32.NTT.row0Body,Lvm6.Subfield32.NTT.rowFirst,basis_size,ng,
      rowNIR,rowNBody,Lvm.X.invK,Lvm.X.mulK,sizeIR,len_invKC,len_mulKC,blkSteps]
  · intro t
    simp only [table,Lvm6.Subfield32.NTT.wtabNIR,Lvm6.Subfield32.NTT.row0NIR,
      Lvm6.Subfield32.NTT.row0Body,Lvm6.Subfield32.NTT.rowFirst,basis_cost,ng,
      rowNIR,rowNBody,cost,cost_mulK,cost_invK,blkSteps,List.length_cons,List.length_nil,
      toNat_toWord (by decide : 16 < 2^64),toNat_toWord (by decide : 16-1 < 2^64)] <;> norm_num
  · intro z hz
    exact nw_of_allBelow (by omega : 187 ≤ z) (Lvm6.Subfield32.Frame.allBelow_wtabNIR 16 tableBase)

theorem table_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR I table s
    Inv t.M ∧
    (∀ v < 16, ∀ i < 16, rdK t.M (tableBase+16*v+i) = (wRow Lvm6.Subfield32.point 16 v).getD i 0) ∧
    (∀ z, regs ≤ z → (z < tableBase ∨ tableBase+256 ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  obtain ⟨ht,hf,hi,_⟩ := Lvm6.Subfield32.NTT.wtabNIR_sem (N := 16) I s hs (by decide) (by decide)
    (tb := tableBase) (by decide) (by decide) (le_trans (by decide) hz)
  exact ⟨hi,ht,hf,frame I table s table_static.1 hs 209 (by decide)
    (table_static.2.2.2.2.2 209 (by decide))⟩

theorem table_normW (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR I table s
    ∀ v < 16, ∀ i < 16, rdK t.M (tableBase+16*v+i) =
      Polynomial.eval (Lvm6.Subfield32.point (2^i)) (Lvm.Nb.normW Lvm6.Subfield32.point v) :=
  Lvm6.Subfield32.NTT.wtabNIR_normW (N := 16) I s hs (by decide) (by decide)
    (tb := tableBase) (by decide) (by decide) (le_trans (by decide) hz)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm.X Lvm.Nb Lvm6.X LeanVM.Parameters Lvm6.Subfield32.Whir
open Finset Polynomial
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Identify the reference inverse transform's basis with the normalized
basis used by the terminal polynomial commitments. -/
theorem grid_poly {ℓ : Nat} (hℓ : ℓ ≤ 64) (msg : Nat → K) :
    encPoly Lvm6.Subfield32.point (fun j : Fin (2^ℓ) => msg j.val) =
      ∑ j ∈ Finset.range (2^ℓ), C (msg j) * novel j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => C (msg j) * novel j) (2^ℓ),encPoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val < 2^64 := j.isLt.trans_le (Nat.pow_le_pow_right (by decide) hℓ)
  rw [Lvm6.Subfield32.X.novelX_ptK hj]
  simp

/-- Only the evaluations inside the grid are used. -/
theorem grid_coeffs_of_values {N ℓ : Nat} (hN : N ≤ 64) (hℓ : ℓ ≤ N)
    (P : K[X]) (msg y : Nat → K)
    (hp : P = ∑ j ∈ Finset.range (2^ℓ), C (msg j) * novel j)
    (hy : ∀ i < 2^ℓ, y i = P.eval (Lvm6.Subfield32.point i)) (j : Nat) (hj : j < 2^ℓ) :
    coeffsAt Lvm6.Subfield32.point N ℓ 0 y j = msg j := by
  let c : Fin (2^ℓ) → K := fun i => msg i.val
  have he : encPoly Lvm6.Subfield32.point c = P := (grid_poly (hℓ.trans hN) msg).trans hp.symm
  have hc : ∀ i < 2^ℓ, encN Lvm6.Subfield32.point c i = y i := by
    intro i hi
    rw [← Lvm6.Subfield32.FD.encPoly_eval_K,he,hy i hi]
  exact congrFun (coeffs_unique Lvm6.Subfield32.point_xor (Lvm6.Subfield32.point_injOn_N hN) hℓ y c hc) ⟨j,hj⟩

theorem grid_coeffs {ℓ : Nat} (hℓ : ℓ ≤ 16) (P : K[X]) (msg : Nat → K)
    (hp : P = ∑ j ∈ Finset.range (2^ℓ), C (msg j) * novel j) (j : Nat) (hj : j < 2^ℓ) :
    coeffsAt Lvm6.Subfield32.point 16 ℓ 0 (fun i => P.eval (Lvm6.Subfield32.point i)) j = msg j :=
  grid_coeffs_of_values (by decide) hℓ P msg _ hp (fun _ _ => rfl) j hj

/-- Arbitrary degree-bounded inputs have an exact normalized expansion
given by interpolation on the first additive grid. -/
theorem grid_expansion_of_values {N ℓ : Nat} (hN : N ≤ 64) (hℓ : ℓ ≤ N)
    (P : K[X]) (hp : P.natDegree < 2^ℓ) (y : Nat → K)
    (hy : ∀ i < 2^ℓ, y i = P.eval (Lvm6.Subfield32.point i)) :
    P = ∑ j ∈ Finset.range (2^ℓ), C (coeffsAt Lvm6.Subfield32.point N ℓ 0 y j) * novel j := by
  rw [← grid_poly (hℓ.trans hN) (coeffsAt Lvm6.Subfield32.point N ℓ 0 y)]
  let c := coeffsOfValues Lvm6.Subfield32.point N ℓ y
  change P = encPoly Lvm6.Subfield32.point c
  have hk : 2^ℓ ≤ 2^N := Nat.pow_le_pow_right (by decide) hℓ
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := Finset.range (2^ℓ)) (v := Lvm6.Subfield32.point)
    (Lvm6.Subfield32.FD.ptK_injOn_range (hℓ.trans hN)) ?_ ?_ fun i hi => ?_
  · rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  · rw [Finset.card_range]; exact mem_degreeLT.1 (encPoly_mem (Lvm6.Subfield32.point_injOn_N hN) hk c)
  · rw [Lvm6.Subfield32.FD.encPoly_eval_K,← hy i (Finset.mem_range.mp hi)]
    exact (coeffs_spec Lvm6.Subfield32.point_xor (Lvm6.Subfield32.point_injOn_N hN) hℓ y (Finset.mem_range.mp hi)).symm

theorem grid_expansion {ℓ : Nat} (hℓ : ℓ ≤ 16) (P : K[X]) (hp : P.natDegree < 2^ℓ) :
    P = ∑ j ∈ Finset.range (2^ℓ),
      C (coeffsAt Lvm6.Subfield32.point 16 ℓ 0 (fun i => P.eval (Lvm6.Subfield32.point i)) j) * novel j :=
  grid_expansion_of_values (by decide) hℓ P hp _ (fun _ _ => rfl)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Run the inverse additive transform in place using the existing
16-column table. A is the start of the row of evaluation values. -/
def butterfly (ℓ tb A : Nat) : XIR :=
  .seq (.blk [.const rA0 (toWord A)]) (bflyNIR 16 ℓ tb)

theorem butterfly_static (ℓ tb A : Nat) (hl : ℓ ≤ 16) :
    WF (butterfly ℓ tb A) ∧ NoLoopT (butterfly ℓ tb A) ∧ hasOut (butterfly ℓ tb A) = false ∧
    sizeIR (butterfly ℓ tb A) = 122 ∧
    (∀ t, cost (butterfly ℓ tb A) t = 16+ℓ*(291*2^(ℓ-1)+23)) ∧
    ∀ z, 202 < z → ¬ Writes (butterfly ℓ tb A) z := by
  refine ⟨⟨by simp [WF,Prim.dst,rA0],wf_bflyNIR ..⟩,
    ⟨by simp [NoLoopT],noLoopT_bflyNIR ..⟩,?_,?_,?_,?_⟩
  · rfl
  · rfl
  · intro t
    have he : 2^(ℓ-1) < (2:Nat)^64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [butterfly,cost,cost_bflyNIR 16 ℓ tb t (by decide) he (by omega)]
    simp [cost,blkSteps]; omega
  · intro z hz
    exact not_or.mpr ⟨by simp [Writes,Prim.dst,rA0]; omega,
      Lvm6.FD.bflyNIR_nw_hi 16 ℓ tb (by omega)⟩

theorem butterfly_sem (ℓ tb A : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    {Y : Nat → BF64} (hl : ℓ ≤ 16) (htb : regs ≤ tb) (hdisj : tb+16*16 ≤ A)
    (hb : A+2^ℓ ≤ XB.mem6B) (hz : XB.mem6B ≤ s.M.size)
    (hW : ∀ v < 16, ∀ i < 16, rdK s.M (tb+16*v+i) = (wRow Lvm6.Subfield32.point 16 v).getD i 0)
    (hY : ∀ i < 2^ℓ, rdK s.M (A+i) = Y i) :
    let t := semXIR I (butterfly ℓ tb A) s
    Inv t.M ∧ (∀ i < 2^ℓ, rdK t.M (A+i) = coeffsAt Lvm6.Subfield32.point 16 ℓ 0 Y i) ∧
    (∀ z, regs ≤ z → (z < A ∨ A+2^ℓ ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  let u := semXIR I (.blk [.const rA0 (toWord A)]) s
  have hu : Inv u.M := inv_sem I (by simp [WF,Prim.dst,rA0]) hs
  have hsize : u.M.size = s.M.size := size_sem I _ s
  have he : rd u.M rA0 = toWord A ∧ ∀ z, z ≠ rA0 → rd u.M z = rd s.M z := by
    unfold u
    rw [kc_blk_rd (by simp [Prim.dst,rA0]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z h; simp [h]
  have heap (z : Nat) (h : regs ≤ z) : rd u.M z = rd s.M z :=
    he.2 z (by unfold regs at h; unfold rA0; omega)
  have bound : XB.mem6B < 2^64 := by decide
  have limit : A < 2^64 := (Nat.le_add_right A (2^ℓ)).trans_lt (hb.trans_lt bound)
  obtain ⟨ht,hf,hi⟩ := Lvm6.Subfield32.NTT.bflyNIR_sem I u hu (N := 16) (Y := Y) (A := A) (tb := tb)
    (by decide) hl (by omega) (by omega) (by omega) htb (by omega) (.inl hdisj) he.1
    (fun v hv i hi => (congrArg wK (heap _ (by omega))).trans (hW v hv i hi))
    (fun i hi => (congrArg wK (heap _ (by omega))).trans (hY i hi))
  obtain ⟨hw,_,_,_,_,hn⟩ := butterfly_static ℓ tb A hl
  exact ⟨hi,fun i h => (ht i h).trans (bflyRun_eq Lvm6.Subfield32.point 16 0 ℓ Y h),
    fun z hr ho => (hf z hr ho).trans (heap z hr),
    frame I _ s hw hs 209 (by decide) (hn 209 (by decide))⟩

end Lvm6.Balanced.Basis
