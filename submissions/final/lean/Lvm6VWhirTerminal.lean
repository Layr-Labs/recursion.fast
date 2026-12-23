import PackedBundle0185Part1
import PackedBundle0169

namespace Lvm6.V

open LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V

/-- Evaluate one block of novel-basis coefficients by splitting on its highest index bit. -/
def novelFoldF (W : List FK) (s : Array FE2) : ℕ → ℕ → FE2
  | 0, base => s.getD base 0
  | bits + 1, base =>
    novelFoldF W s bits base + Typed.KT.mK (novelFoldF W s bits (base + 2 ^ bits)) (W.getD bits 0)

private theorem novN_bit_congr (W : List FK) (j j' : ℕ) :
    ∀ bits, (∀ i < bits, j.testBit i = j'.testBit i) → novN W j bits = novN W j' bits
  | 0, _ => rfl
  | bits+1, h => by
    rw [novN, novN, novN_bit_congr W j j' bits (fun i hi => h i (by omega)), h bits (by omega)]

private theorem novN_low (W : List FK) (bits j : ℕ) (hj : j < 2 ^ bits) :
    novN W j (bits + 1) = novN W j bits := by
  rw [novN, Nat.testBit_lt_two_pow hj]
  simp

private theorem novN_high (W : List FK) (bits j : ℕ) (hj : j < 2 ^ bits) :
    novN W (2 ^ bits + j) (bits + 1) = novN W j bits * W.getD bits 0 := by
  rw [novN, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]
  rw [novN_bit_congr W (2 ^ bits + j) j bits (fun i hi => Nat.testBit_two_pow_add_gt hi j)]
  rfl

theorem novelFoldF_eq (W : List FK) (s : Array FE2) (bits base : ℕ) :
    novelFoldF W s bits base =
      ∑ j ∈ Finset.range (2 ^ bits), s.getD (base + j) 0 * FE2.ofK (novN W j bits) := by
  induction bits generalizing base with
  | zero => simp [novelFoldF, novN, show FE2.ofK (1 : FK) = 1 from rfl]
  | succ bits ih =>
    rw [novelFoldF, ih, ih, Typed.KT.mK_eq, pow_succ, mul_two, Finset.sum_range_add, Finset.sum_mul]
    apply congrArg₂ (fun a b : FE2 => a + b)
    · apply Finset.sum_congr rfl
      intro j hj
      rw [novN_low W bits j (Finset.mem_range.mp hj)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [novN_high W bits j (Finset.mem_range.mp hj), ← Nat.add_assoc]
      have hh (a b : FK) : FE2.ofK (a * b) = FE2.ofK a * FE2.ofK b :=
        map_mul FE2.ofKRingHom a b
      rw [hh, mul_assoc]

private theorem sumR_eq_sum (f : ℕ → FE2) (n : ℕ) : sumR f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => rw [sumR, Finset.sum_range_succ, ih]

private theorem coeffAt_toArray (s : List FE2) (j : ℕ) : s.toArray.getD j 0 = s.getD j 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- Fold the lower coefficients with the novel-basis factors and add the high-degree correction. -/
def terminalValueF (s : Array FE2) (hi : List FE2) (W : List FK) : FE2 :=
  novelFoldF W s 8 0 + highEvalF 8 5 hi W

theorem terminalValueF_eq (s : List FE2) (a : FK) :
    terminalValueF s.toArray (s.drop 256) (nwFH a) = fpolyEvalF 8 5 s (nwF a) := by
  simp only [terminalValueF, nwFH_eq, novelFoldF_eq, Nat.zero_add, coeffAt_toArray, fpolyEvalF, sumR_eq_sum,
    Nat.reducePow]

/-- The final row check shares the coefficient array between every queried row. -/
def finRowsArrayOK (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  let coeffs := s.toArray
  let hi := s.drop 256
  decide (∀ k : Fin 26,
    let position := kOfNat (posNF 17 7 qv k)
    foldRowF (FE2.ofK position) 5 rs (laneF false π r r.os[(k : ℕ)]?) 0 =
      terminalValueF coeffs hi (nwFH position))

theorem finRowsArrayOK_eq : finRowsArrayOK = finRowsOK := by
  funext π rs s qv r
  unfold finRowsArrayOK finRowsOK
  apply decide_eq_decide.mpr
  simp only [terminalValueF_eq]

def fFinArray (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 9 5) fun rs => VF.bind (fE2Reads 261) fun s => VF.bind fSep fun _ => VF.bind (fGrp 17 3) fun qv =>
  VF.bind (fQuery 2 (posListF 17 7 26 qv)) fun r => fun π tr =>
    if finRowsArrayOK π rs s qv r then
      fSumP 2 (fun y => φ (alphasF 5 rs ++ y)) (mleLF 8 s) 8 [] (foldsCF 5 rs σ) π tr
    else none

theorem fFinArray_eq : fFinArray = fFin := by
  funext φ σ
  simp only [fFinArray, fFin, finRowsArrayOK_eq]

end Lvm6.V
