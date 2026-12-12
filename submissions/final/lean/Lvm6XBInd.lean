-- Shape B (B1, 3-level rate-jump WHIR): level 0 and the 3-level descent chain (`midB0`, `ladB_eq`,
-- `grpsOKB0`, `glueDB0`, `rep_start_0B`, `lvRunD_0B`, `finOutB`, `FrontHeapB`, `MachB`, `chainDB`, `mach_ofB`).
import Lvm6WOBOpen
import Lvm6XBDesc
import Lvm6XBOut

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm6.X

/-! ## The 3-level ladder -/

/-- **Shape B's level 0** of the ladder `ladB` (`ht = 23, fold = 6`, next `ht' = 22, fold' = 4`). -/
noncomputable def midB0 : MidLv E2 WtE (2 ^ 23) 6 (2 ^ 22) 4 := Lvm6.midB0L

/-- **`ladB` in terms of `midB0`, `midB1`, `finB`.** -/
theorem ladB_eq : Lvm6.ladB = .mid midB0 (.mid Lvm6.midB1 (.fin Lvm6.finB)) := rfl

theorem midB0_word : midB0.word = wordE true 0 (0 + 6) 23 := rfl

/-! ## Level 0's groups -/

/-- The columns of level 0's round `r` at B1 (`2, 4, 8, 16, 32, 64, 100`). -/
def ncB0 (r : ℕ) : ℕ := if r = 6 then 100 else 2 * 2 ^ r

/-- **`GrpsOK` at shape B's level 0** inside a `≥ 2^32` heap. -/
theorem grpsOKB0 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 32 ≤ sz)
    (hT : TabW M₀ 6 0 (XGB.tbD 0) (XGB.tSD 0) (XGB.bfD 0) 6)
    (hL : ∀ r < 6, (sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) r
      (colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ r)).length = dB 0 + 3) :
    GrpsOK M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ ncB0 sz
      gsB0 0 := by
  have hbf : ∀ k ≤ 6, XGB.bfD 0 k < 2 ^ 64 := fun k hk ↦ by interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 6 → (sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) (r + j)
      (colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ (r + j))).length = dB 0 + 3 :=
    fun r j h ↦ hL (r + j) h
  simp only [gsB0, GrpsOK]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    refine grpOK_of hT hbf (by norm_num) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz)
      (by decide) (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpB0] at hj ⊢; omega)) <;>
    simp only [grpB0] at hj <;> interval_cases j <;> decide +kernel

/-- **Level 0's layout facts at B1** (`2^32` heap, height 23, 6 rounds). -/
theorem layB0 :
    XGB.ht6 0 + 1 ≤ 64 ∧ regs ≤ XGB.BD 0 ∧ fdEnd (XGB.BD 0) (XGB.ht6 0) < 2 ^ 64 ∧
      (XGB.ht6 0 + 1) * (XGB.ht6 0 + 1) ≤ 8 * 2 ^ XGB.ht6 0 ∧ dB 0 + 3 ≤ 2 ^ XGB.ht6 0 ∧
      fdEnd (XGB.BD 0) (XGB.ht6 0) ≤ XGB.colBD 0 ∧ 2 ^ XGB.ht6 0 ≤ XGB.strD 0 ∧ regs ≤ XGB.tbD 0 ∧ regs ≤ XGB.tSD 0 ∧
      XGB.tbD 0 + 2 * 6 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * 6 + 1 < XGB.BD 0 ∧ XGB.colBD 0 + XGB.strD 0 * 100 ≤ 2 ^ 32 := by
  decide +kernel

/-- **Level 0's buffers and tables at B1** (`43 * 2^23 = 360,710,144` row words, `2^32` heap). -/
theorem numB0 :
    (∀ k ≤ 6, regs ≤ XGB.bfD 0 k ∧ XGB.bfD 0 k + bsz 23 0 6 k ≤ 2 ^ 32 ∧ XGB.wB6 0 + 360710144 ≤ XGB.bfD 0 k ∧
      XGB.bfD 0 k + bsz 23 0 6 k ≤ XGB.colBD 0) ∧
    (∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → XGB.bfD 0 k + bsz 23 0 6 k ≤ XGB.bfD 0 k' ∨
      XGB.bfD 0 k' + bsz 23 0 6 k' ≤ XGB.bfD 0 k) ∧
    (∀ k ≤ 6, (XGB.tbD 0 + 2 * 6 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 23 0 6 k ≤ XGB.tbD 0) ∧
      (XGB.tSD 0 + 2 * 6 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 23 0 6 k ≤ XGB.tSD 0)) ∧
    XGB.wB6 0 + 360710144 ≤ XGB.tbD 0 ∧ XGB.tbD 0 + 2 * 6 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * 6 ≤ XGB.colBD 0 ∧
    regs ≤ XGB.wB6 0 ∧ (gsB0.map GroupX.nr).sum = 6 ∧ 100 ≤ ncB0 6 := by
  decide +kernel

/-! ## The glue and the transition at level 0 -/

/-- **The glue at B1's level 0**: from level 1's first 32 columns (`κ' = 13, ℓ' = 4`) and `F.hi 0` (6 scalars). -/
theorem glueDB0 (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (s : St) (hM : Inv s.M)
    (hsz : 2 ^ 32 ≤ s.M.size) {Tc' : CT E2 4} {hv : List E2}
    (hsrc : ColsRepN (2 ^ XGB.kapD 1 - 1 + 4) (2 * 2 ^ 4)
      (fun q x ↦ rdK s.M (XGB.colBD 1 + XGB.strD 1 * q + x)) Tc')
    (hhi : SclOK s.M (F.hi 0) 6 hv) :
    ColsRep (dB 0) (fun q x ↦ rdK (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1)
        (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).M (XGB.colBD 0 + XGB.strD 0 * q + x)) (candC (XGB.kapD 0) Tc' hv) ∧
      (∀ x, regs ≤ x → (x < XGB.colBD 0 ∨ XGB.colBD 0 + 2 * XGB.strD 0 ≤ x) →
        rd (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0)
          (XGB.strD 0)) s).M x = rd s.M x) ∧
      Inv (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).M ∧
      (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).o = s.o := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := XGB.glueLay (i := 0) (by norm_num)
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e4 : (2 : ℕ) ^ 4 = 16 := by norm_num
  have hcw : XGB.wB6 0 ≤ XGB.colBD 0 := by decide +kernel
  obtain ⟨hA1, hA2⟩ := hF.2.1 0 (by norm_num)
  simp only [Nat.zero_add, XGB.rndD] at g0 g1 g2 g3 g4 g5 g6 g7 g8 hA2
  obtain ⟨a1, a2, a3, a4⟩ := glueIR_cols I s hM (κ' := XGB.kapD 1) (ℓ' := 4) (ℓ := 6)
    (colB' := XGB.colBD 1) (str' := XGB.strD 1) (hA := F.hi 0) (colB := XGB.colBD 0) (str := XGB.strD 0)
    g1 g2 hA1 g3 g4 g5 g6 (by omega) (by omega) g8 (Or.inr (by omega)) (Tc := Tc') (hi := hv)
    (fun u i' y hy ↦ hsrc u i' (by have := bitsToNat_lt u; have := i'.isLt; omega) y
      (by have := Nat.one_le_two_pow (n := XGB.kapD 1); omega)) hhi
  refine ⟨fun u i' x hx ↦ ?_, a2, a3, a4⟩
  have hx' : x < 2 ^ (4 + XGB.kapD 1) + 6 := by
    have := Nat.one_le_two_pow (n := XGB.kapD 0)
    simp only [dB, rndB] at hx; rw [g0] at hx this; omega
  rw [g0]
  exact a1 u i' x hx'

/-- **Level 0 starts from `midB0`'s candidate** (`κ' = 13, ℓ' = 4, h = 23, h' = 22, kq = 6, t = 35, c = 5`). -/
theorem rep_start_0B {Tc : CT E2 (0 + 4)} {U : Lvm6.Whir.Tup E2 (0 + 4)} (hR : RepT (2 ^ 13 - 1 + 4) Tc U)
    (hi : List E2) : RepT (dB 0) (candC (XGB.kapD 0) Tc hi) (midB0.L.cand hi U) :=
  rep_cand (ko := 16) (ℓ := 6) (h := 23) (κ' := 13) (ℓ' := 4) (h' := 22) (kq := 6) (t := 35) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

theorem midB0_word_take (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    midB0.word (cs.take (midB0.i + 1)) = wordE true 0 (0 + 6) 23 cs := by
  funext u p
  show wordE true 0 (0 + 6) 23 (cs.take 1) u p = wordE true 0 (0 + 6) 23 cs u p
  simp only [wordE, List.getElem?_take, Nat.zero_lt_one, ite_true]

theorem lvRunD_0B (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (L : LevelX)
    (hL : L = ⟨L.tr, gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩) (s s1 : St) (hsz : 2 ^ 32 ≤ s.M.size) (G : XIR)
    (htrE : L.tr = .seq G (tr0IRB 23 (XGB.wB6 0) (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0))) (hs1e : semXIR I G s = s1)
    (hG1 : Inv s1.M) (hG2 : s1.o = s.o) {Tc : CT E2 0}
    (hG3 : ColsRep (dB 0) (fun q x ↦ rdK s1.M (XGB.colBD 0 + XGB.strD 0 * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → (x < XGB.colBD 0 ∨ XGB.colBD 0 + 2 * XGB.strD 0 ≤ x) → rd s1.M x = rd s.M x)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {rs : List (Rnd E2)}
    (hrows : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 23 ∧
      (∀ p < 2 ^ 23, c.2.2 p = List.replicate 21 0 ++ row p) ∧
      wordE true 0 (0 + 6) 23 [c] = wordE true 0 (0 + 6) 23 cs ∧
      ∀ p < 2 ^ 23, ∀ t < 43, rdK s.M (XGB.wB6 0 + 43 * p + t) = (row p).getD t 0)
    (hch : XGB.ChOK s.M (F.ch 0) 6 rs) :
    XGB.LvRun I 0 L s 23 (dB 0) (XGB.tbD 0) (XGB.tSD 0) 0 6 ncB0 100 0 (domE 23 (by norm_num)) rs
      (midB0.word (cs.take (midB0.i + 1))) Tc := by
  have htr : semXIR I L.tr s = semXIR I (tr0IRB 23 (XGB.wB6 0) (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0)) s1 := by
    rw [htrE, semXIR_seq, hs1e]
  obtain ⟨tr, gs, B, colB, str⟩ := L
  cases hL
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hc0 : XGB.colBD 0 = 2885685328 := rfl
  have hs0 : XGB.strD 0 = 8388608 := by norm_num [XGB.strD, XGB.ht6]
  have e46 : 43 * 2 ^ 23 = 360710144 := by norm_num
  obtain ⟨n1, n2, n3, -, n5, n6, -, -, -⟩ := numB0
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -, -, -⟩ := layB0
  have hs1 : s1.M.size = s.M.size := by
    have := congrArg (fun t : St ↦ t.M.size) htr
    simp only [size_sem] at this
    exact this.symm
  have hcF : ∀ k < 6, regs ≤ F.ch 0 k ∧ F.ch 0 k + 4 ≤ XGB.wB6 0 := fun k hk ↦
    hF.1 0 (by norm_num) k hk
  obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := hrows
  have hrow1 : ∀ p < 2 ^ 23, ∀ t < 43, rdK s1.M (XGB.wB6 0 + 43 * p + t) = (row p).getD t 0 := fun p hp t ht ↦ by
    rw [← hrow p hp t ht]
    simp only [rdK]
    rw [hG4 _ (by omega) (Or.inl (by omega))]
  have hch1 : ∀ k < 6, rdE2 s1.M (F.ch 0 k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      rdE2 s1.M (F.ch 0 k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk ↦ by
    obtain ⟨c1, c2⟩ := hcF k hk
    rw [rdE2_of_frame (hG4 _ c1 (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega))),
      rdE2_of_frame (hG4 _ (by omega) (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega)))]
    exact hch k hk
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := tr0IRB_sem I (h := 23) (by norm_num) (base := XGB.wB6 0) (bf := XGB.bfD 0)
    (ch := F.ch 0) (tb := XGB.tbD 0) (tS := XGB.tSD 0) (rs.map fun r ↦ (r.α, r.β)) s1 hG1 (by omega)
    (by rw [e46, hw0]; norm_num) (Or.inl (by rw [e46]; exact (n1 0 (by norm_num)).2.2.1)) row hrow1
    (cs := [c]) rfl hc1 hcr
    (fun k hk ↦ ⟨(n1 k hk).1, by have := (n1 k hk).2.1; omega, by have := (n1 k hk).2.1; omega⟩)
    (fun k hk ↦ ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n2
    (fun k hk k' hk' ↦ Or.inl (by have := (hcF k hk).2; have := (n1 k' hk').2.2.1; omega)) l8 l9 (Or.inl n5)
    (by omega) (by omega) (by omega) (by omega) n3 hch1
  rw [hweq, ← midB0_word_take cs] at t1
  rw [← htr] at t1 t2 t3 t4 t6
  have hM0 : 2 ^ 32 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
  refine XGB.lvRun_post I 0 ⟨tr, gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩ s s1 (h := 23) rfl (by norm_num)
    (fun x ↦ (∀ k ≤ 6, x < XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 23 0 6 k ≤ x) ∧
      (x < XGB.tbD 0 ∨ XGB.tbD 0 + 2 * 6 ≤ x) ∧ (x < XGB.tSD 0 ∨ XGB.tSD 0 + 2 * 6 ≤ x))
    hG2 hG3 (fun x _ hlx ↦ absurd hlx (Nat.not_lt_zero x)) t1 t2 t3 t4
    (fun x hx ho ↦ t6 x hx ho.1 ho.2.1 ho.2.2)
    (fun x (hx1 : XGB.colBD 0 ≤ x) _ ↦ ⟨fun k hk ↦ Or.inr (by have := (n1 k hk).2.2.2; omega), Or.inr (by omega),
      Or.inr (by omega)⟩) (show regs ≤ XGB.colBD 0 by omega) (fun x hx ↦ absurd hx (Nat.not_lt_zero x))
    (fun k hk ↦ by have := (n1 k hk).2.1; omega) (by norm_num) l1 l4 l2 l3 l5 l6 l7 l8 l9 (Nat.zero_le _)
    (fun hL' ↦ grpsOKB0 _ hM0 t2 hL') numB0.2.2.2.2.2.2.2.1 numB0.2.2.2.2.2.2.2.2

/-! ## The level-0 map at Shape B -/

theorem decDB_of_rep {Tc : CT E2 (0 + 6)} {U : Lvm6.Whir.Tup E2 (0 + 6)} (hR : RepT (2 ^ 17 - 1 + 6) Tc U)
    (x : ℕ) : Lvm6.Whir.decDB U x =
      (Tc (fun i ↦ x.testBit (17 + i)) (bitsToNat fun i : Fin 17 ↦ x.testBit i)).re := by
  have hR' : ∀ u, U u = ∑ j : Fin (2 ^ 17 - 1 + 6 + 1), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) := hR
  set u : Fin (0 + 6) → Bool := fun i ↦ x.testBit (17 + i)
  have hs : ∑ j ∈ range (2 ^ 17 + 6), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) =
      ∑ j ∈ range (2 ^ 17 + 6), Polynomial.C (Tc u j) * Lvm6.Whir.novelF j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [novM_eq_novelF (F := E2) (lt_of_lt_of_le (mem_range.1 hj) (by norm_num))]
  simp only [Lvm6.Whir.decDB]
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2))
    (2 ^ 17 - 1 + 6 + 1), show 2 ^ 17 - 1 + 6 + 1 = 2 ^ 17 + 6 by norm_num, hs,
    lowMsgF_sum_novelF (by norm_num) (by norm_num)]

def FinOutB (fin : XIR) (L0 : LevelX) (n₀ : ℕ) : Prop :=
  ∀ (I : Array Word) (s : St) (U : Whir.Tup E2 (0 + 6)), RepAt s.M L0 (2 ^ 17 - 1 + 6) n₀ U → Inv s.M →
    s.o = #[] → 2 ^ 32 ≤ s.M.size →
    Inv (semXIR I fin s).M ∧ (semXIR I fin s).o = #[] ∧ HeapHoldsB (semXIR I fin s).M (Whir.decDB U)

theorem finOutB (F : FrontA) : FinOutB finXB (LvB F 0) 100 := by
  intro I s U ⟨Tc, hR, hC⟩ hI hO hsz
  have hc0 : XGB.colBD 0 = 2885685328 := rfl
  have hs0 : XGB.strD 0 = 8388608 := by norm_num [XGB.strD, XGB.ht6]
  have hst : laneStrideB = 131072 := rfl
  have hst6 : stride6 = 262144 := rfl
  have hcb : colB6 = 67108864 := rfl
  have hreg : regs = 256 := rfl
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have hsrc : ∀ m < 43, regs ≤ XGB.colBD 0 + XGB.strD 0 * (2 * m) ∧
      XGB.colBD 0 + XGB.strD 0 * (2 * m) + laneStrideB < 2 ^ 64 ∧
      (XGB.colBD 0 + XGB.strD 0 * (2 * m) + laneStrideB ≤ colB6 ∨ colB6 + 43 * laneStrideB ≤ XGB.colBD 0 + XGB.strD 0 * (2 * m)) :=
    fun m hm ↦ by rw [hs0]; try omega
  obtain ⟨f1, -, f3, f4⟩ := finIRB_sem I (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) hsrc 43 (by norm_num) s hI
    (by omega)
  refine ⟨f3, f4.trans hO, fun w hw ↦ ?_⟩
  have hs : 0 < laneStrideB := by simp only [laneStrideB]; norm_num
  have hw46 : w < 43 * laneStrideB := by rw [hst]; omega
  have hm : w / laneStrideB < 43 := (Nat.div_lt_iff_lt_mul hs).2 hw46
  have hw' : w = w / laneStrideB * laneStrideB + w % laneStrideB := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod w laneStrideB).symm
  generalize w / laneStrideB = m at hm hw'
  generalize hr' : w % laneStrideB = r at hw'
  have hr : r < laneStrideB := by rw [← hr']; exact Nat.mod_lt _ hs
  subst hw'
  rw [← Nat.add_assoc, show finXB = finIRB (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 43 from rfl, f1 m hm r hr]
  show _ = (K.lane (Whir.decDB U (m * laneStrideB + r))).toBitVec
  let u : Fin (0 + 6) → Bool := fun i ↦ m.testBit i
  have hu : bitsToNat u = m := bitsToNat_testBit (κ := 0 + 6) (by norm_num; omega)
  have e1 : (fun i : Fin (0 + 6) ↦ (m * laneStrideB + r).testBit (17 + i)) = u := funext fun i ↦ by
    rw [show 17 + (i : ℕ) = i + 17 by omega, ← Nat.testBit_div_two_pow,
      show (m * laneStrideB + r) / 2 ^ 17 = m by rw [hst]; omega]
  have e2 : bitsToNat (fun i : Fin 17 ↦ (m * laneStrideB + r).testBit i) = r := by
    have : (fun i : Fin 17 ↦ (m * laneStrideB + r).testBit i) = fun i : Fin 17 ↦ r.testBit i := funext fun i ↦ by
      have hr' : (m * laneStrideB + r) % 2 ^ 17 = r := by rw [hst]; omega
      conv_rhs => rw [← hr']
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    rw [this]
    exact bitsToNat_testBit (by rw [hst] at hr; omega)
  have hc := hC u 0 (by rw [hu]; show 2 * m + 0 < 100; omega) r (by rw [hst] at hr; norm_num; omega)
  rw [hu, coord0_E2] at hc
  have hc2 : rdK s.M (XGB.colBD 0 + XGB.strD 0 * (2 * m) + r) = (Tc u r).re := hc
  rw [decDB_of_rep hR, e1, e2]
  exact congrArg BF64.toBitVec hc2

/-! ## The 3-level descent's inputs and chain at B1 -/

structure FrontHeapB (F : FrontA) (M : Mem) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs0 : List (Rnd E2)) (o0 : TailOut E2 midB0.L.ko midB0.L.t (2 ^ 23)) (rs1 : List (Rnd E2))
    (o1 : TailOut E2 Lvm6.midB1.L.ko Lvm6.midB1.L.t (2 ^ 22))
    (rs2 : List (Rnd E2)) (sc : List E2) : Prop where
  rows0 : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 23 ∧
    (∀ p < 2 ^ 23, c.2.2 p = List.replicate 21 0 ++ row p) ∧
    wordE true 0 (0 + 6) 23 [c] = wordE true 0 (0 + 6) 23 cs ∧
    ∀ p < 2 ^ 23, ∀ t < 43, rdK M (XGB.wB6 0 + 43 * p + t) = (row p).getD t 0
  w1 : HoldsW M (XGB.wB6 1) 22 (0 + 4) (Lvm6.midB1.word (cs.take (Lvm6.midB1.i + 1)))
  w2 : HoldsW M (XGB.wB6 2) 21 (0 + 5) (Lvm6.finB.word (cs.take (Lvm6.finB.i + 1)))
  ch0 : XGB.ChOK M (F.ch 0) 6 rs0
  ch1 : XGB.ChOK M (F.ch 1) 4 rs1
  ch2 : XGB.ChOK M (F.ch 2) 5 rs2
  hi0 : SclOK M (F.hi 0) 6 o0.hi
  hi1 : SclOK M (F.hi 1) 4 o1.hi
  sc : SclOK M F.s (2 ^ 8 + 5) sc

def RunMidQ {n ℓ n' ℓ' : ℕ} (M : MidLv E2 WtE n ℓ n' ℓ') (l : List Ev) (rs : List (Rnd E2))
    (o : TailOut E2 M.L.ko M.L.t n) (l' : List Ev) : Prop :=
  ∃ l₁ l₃, l = l₁ ++ (l₃ ++ l') ∧ (roundsP chalE2Q M.g ℓ).after l₁ = some (.ret rs) ∧
    (tailP M.L chalE2Q M.ht M.wd M.i M.gO M.gQ (M.vals rs)).after l₃ = some (.ret o)

/-- **The 3-level shape-B descent's machine inputs**. -/
def MachB (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    RunMidQ midB0 l rs0 o0 l1 → RunMidQ Lvm6.midB1 l1 rs1 o1 l2 → RunFin Lvm6.finB l2 rs2 sc →
    XGB.FinIn I 2 (Lv 2) b (XGB.lvRun I Lv s₀ 0) Lvm6.finB (2 * 2 ^ 5) cs rs2 sc ∧
    XGB.GlueIn I 1 (Lv 1) (Lv 2) s₀ b b (XGB.lvRun I Lv s₀ 1) Lvm6.midB1 Lvm6.finB.Fv.d (2 * 2 ^ 5) (2 * 2 ^ 4) cs rs1 o1 ∧
    XGB.GlueIn I 0 (Lv 0) (Lv 1) s₀ b 0 (XGB.lvRun I Lv s₀ 2) midB0 Lvm6.midB1.L.d (2 * 2 ^ 4) n₀ cs rs0 o0

/-- **The three levels chained at B1** (`1,085,645 − 6` agreement on `domE 23`). -/
theorem chainDB (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St) (cl : StackClaim6)
    (hma : cl.Multiaffine 23) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hs : OpenSem WtE chalE2Q Lvm6.ladB (w₀B cl) cl.2 (1061674 - 6) cs l) (hM : MachB I Lv n₀ b s₀ cs l) :
    ∃ U : Tup E2 (0 + 6), DegLE (2 ^ 17 - 1 + 6) U ∧
      1061674 - 6 ≤ (agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 6) 23 cs)).card ∧
      WtE.den (w₀B cl) U = cl.2 ∧ RepAt (XGB.lvRun I Lv s₀ 3).M (Lv 0) (2 ^ 17 - 1 + 6) n₀ U ∧
      Inv (XGB.lvRun I Lv s₀ 3).M ∧ (XGB.lvRun I Lv s₀ 3).o = s₀.o := by
  have hok := Lvm6.ladB_ok
  rw [ladB_eq] at hok hs
  obtain ⟨k0, k1, k2⟩ := hok
  have hw0 : midB0.WOK (w₀B cl) := ⟨rfl, MA_w₀B cl hma⟩
  obtain ⟨rs0, a0, b0, e0, hr0, hG0, o0, c0, l1, f0, ho0, htf0, hs1⟩ := hs
  obtain ⟨rs1, a1, b1, e1, hr1, hG1, o1, c1, l2, f1, ho1, htf1, hs2⟩ := hs1
  obtain ⟨rs2, a2, b2, e2, hr2, hG2, sc, c2, d2, f2, hsc, hA2, hC2⟩ := hs2
  rw [query_rounds_eq] at hr2
  rw [query_readFs_eq] at hsc
  obtain ⟨m2, m1, m0⟩ := hM rs0 o0 l1 rs1 o1 l2 rs2 sc
    ⟨a0, c0, by rw [e0, f0], hr0, ho0⟩ ⟨a1, c1, by rw [e1, f1], hr1, ho1⟩
    ⟨a2, c2, d2, by rw [e2, f2], hr2, hsc⟩
  have hw1 := k0.hglue _ hw0 rs0 o0
  have hw2 := k1.hglue _ hw1 rs1 o1
  have g0 : Agree s₀ (XGB.lvRun I Lv s₀ 0) b := fun _ _ _ ↦ rfl
  obtain ⟨U2, hU2, hA2', hW2, hR2, hI2, hO2, hF2⟩ := XGB.fin_step I 2 (Lv 2) (XGB.lvRun I Lv s₀ 0) Lvm6.finB k2
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ 8 - 1 + 5; norm_num) _ _ cs hw2 rs2 sc hG2 hA2 hC2 m2
  have g1 : Agree s₀ (XGB.lvRun I Lv s₀ 1) b := g0.step hF2
  obtain ⟨U1, hU1, hA1', hW1, hR1, hI1, hO1, hF1⟩ := XGB.mid_step I 1 (Lv 1) (XGB.lvRun I Lv s₀ 1) Lvm6.midB1 _ k1
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ (12 + 1) - 1 + 4; norm_num) _ _ cs hw1 rs1 o1 hG1 htf1 U2 hU2 hA2' hW2
    (m1 U2 hR2 g1 hI2)
  have g2 : Agree s₀ (XGB.lvRun I Lv s₀ 2) b := g1.step hF1
  obtain ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0, -⟩ := XGB.mid_step I 0 (Lv 0) (XGB.lvRun I Lv s₀ 2) midB0 _ k0
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ (16 + 1) - 1 + 6; norm_num) (w₀B cl) cl.2 cs hw0 rs0 o0 hG0 htf0 U1 hU1 hA1'
    hW1 (m0 U1 hR1 g2 hI1)
  have e : midB0.word (cs.take (midB0.i + 1)) = wordE true 0 (0 + 6) 23 cs := midB0_word_take cs
  rw [e] at hA0'
  exact ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0.trans (hO1.trans hO2)⟩

theorem mach_ofB (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (s₀ : St) (hM : Inv s₀.M)
    (hsz : 2 ^ 32 ≤ s₀.M.size) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hH : ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
      RunMidQ midB0 l rs0 o0 l1 → RunMidQ Lvm6.midB1 l1 rs1 o1 l2 → RunFin Lvm6.finB l2 rs2 sc →
      FrontHeapB F s₀.M cs rs0 o0 rs1 o1 rs2 sc) :
    MachB I (LvB F) 100 XGB.bDep s₀ cs l := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have H := hH rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : XGB.bDep = 1384120320 := rfl
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hS : ∀ j, 2 ^ 32 ≤ (XGB.lvRun I (LvB F) s₀ j).M.size := fun j ↦ by rw [XGB.lvRun_size]; exact hsz
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, n15, n16, -⟩ := XGB.num (i := 2) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l12⟩ := XGB.layoutD (i := 2) (by norm_num)
    have hc2 : XGB.colBD 2 = 2839552160 := rfl
    have hs2 : XGB.strD 2 = 2097152 := by norm_num [XGB.strD, XGB.ht6]
    obtain ⟨hs1, hs2b⟩ := hF.2.2
    obtain ⟨a1, a2, a3, a4⟩ := startIR_cols I s₀ hM (κ := 8) (ℓ := 5) (sA := F.s) (colB := XGB.colBD 2)
      (str := XGB.strD 2) (by omega) hs1 (by norm_num [hs2]) (by omega) (by omega) (by omega) (Or.inr (by omega))
      H.sc
    refine ⟨XGB.tbD 2, XGB.tSD 2, XGB.ncD 2, fun _ x ↦ sc.getD x 0, XGB.rep_start_2 sc, ?_⟩
    exact XGB.lvRunD I F hF (i := 2) (by norm_num) (by norm_num) (LvB F 2) rfl rfl (by decide) s₀ _ hsz _ rfl rfl
      a3 a4 (fun u i' x hx ↦ a1 u i' x (by have : XGB.dD 2 = 2 ^ 8 - 1 + 5 := rfl; omega)) a2 H.w2 H.ch2
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    exact ⟨XGB.tbD 1, XGB.tSD 1, XGB.ncD 1, candC (XGB.kapD 1) Tc' o1.hi, XGB.rep_start_1 hR' o1.hi,
      XGB.glueRun I F hF (i := 1) (by norm_num) (by norm_num) rfl (by decide) s₀ _ hA hI (hS 1) hcols H.hi1 H.w1
        H.ch1 rfl rfl⟩
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    have hhb := (hF.2.1 0 (by norm_num)).2
    simp only [XGB.rndD] at hhb
    have hhi : SclOK (XGB.lvRun I (LvB F) s₀ 2).M (F.hi 0) 6 o0.hi :=
      H.hi0.agree hA (hF.2.1 0 (by norm_num)).1 (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := glueDB0 I F hF _ hI (hS 2) hcols hhi
    obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := H.rows0
    refine ⟨XGB.tbD 0, XGB.tSD 0, ncB0, candC (XGB.kapD 0) Tc' o0.hi, rep_start_0B hR' o0.hi, ?_⟩
    exact lvRunD_0B I F hF (LvB F 0) rfl _ _ (hS 2) _ rfl rfl g3 g4 g1 g2
      ⟨row, c, hc1, hcr, hweq, fun p hp t ht ↦ by
        rw [← hrow p hp t ht]; simp only [rdK]; rw [hA _ (by omega) (by omega)]⟩
      (H.ch0.agree hA fun k hk ↦ by have := hF.1 0 (by norm_num) k hk; omega)

end Lvm6.XB
