import Descend26
import Ladder26
import Full26
import Subfield32GlueFXBInd
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 4600000
namespace Wide.Priced
open Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open Lvm6.X hiding dD rndD kapD

def finishWide : XIR := finIRB (fun m ↦ cols 0 + 2^26 * (2 * m)) 46
noncomputable def midB0 : MidLvS E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 26) 6 (2 ^ 23) 4 := Lvm6.Subfield32.Deployed.B26.midB0L

theorem ladB_eq : Lvm6.Subfield32.Deployed.B26.ladB = .mid midB0 (.mid Lvm6.Subfield32.Deployed.B26.midB1 (.fin Lvm6.Subfield32.Deployed.B26.finB)) := rfl

theorem midB0_word_take (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    midB0.word (cs.take (midB0.i + 1)) = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 cs := by
  funext u p
  show Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 (cs.take 1) u p = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 cs u p
  simp only [Lvm6.Subfield32.Deployed.wordE, List.getElem?_take, Nat.zero_lt_one, ite_true]

theorem lvRunD_0B (I : Array Word) (F : FrontA) (hF : Lvm6.XGB.CellsOK F) (L : LevelX)
    (hL : L = ⟨L.tr, groupsAt 0, scratch 0, cols 0, stride 0⟩) (s s1 : St) (hsz : 2 ^ 35 ≤ s.M.size) (G : XIR)
    (htrE : L.tr = .seq G (Lvm6.Subfield32.Desc.tr0IRB 26 (Lvm6.XGB.wB6 0) (buff 0) (F.ch 0) (tabA 0) (statA 0))) (hs1e : semXIR I G s = s1)
    (hG1 : Inv s1.M) (hG2 : s1.o = s.o) {Tc : Lvm6.Subfield32.X.CT E2 0}
    (hG3 : ColsRep (dB 0) (fun q x ↦ rdK s1.M (cols 0 + stride 0 * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → (x < cols 0 ∨ cols 0 + 2 * stride 0 ≤ x) → rd s1.M x = rd s.M x)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {rs : List (Rnd E2)}
    (hrows : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 26 ∧
      (∀ p < 2 ^ 26, c.2.2 p = List.replicate 18 0 ++ row p) ∧
      Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 cs ∧
      ∀ p < 2 ^ 26, ∀ t < 46, rdK s.M (Lvm6.XGB.wB6 0 + 46 * p + t) = (row p).getD t 0)
    (hch : Lvm6.XGB.ChOK s.M (F.ch 0) 6 rs) :
    LvRun I 0 L s 26 (dB 0) (tabA 0) (statA 0) 0 6 ncB0 92 0 (Lvm6.Subfield32.Deployed.domE 26 (by norm_num)) rs
      (midB0.word (cs.take (midB0.i + 1))) Tc := by
  have htr : semXIR I L.tr s = semXIR I (Lvm6.Subfield32.Desc.tr0IRB 26 (Lvm6.XGB.wB6 0) (buff 0) (F.ch 0) (tabA 0) (statA 0)) s1 := by
    rw [htrE, semXIR_seq, hs1e]
  obtain ⟨tr, gs, B, colB, str⟩ := L
  cases hL
  have hw0 : Lvm6.XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have e32 : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hc0 : cols 0 = 21005078608 := rfl
  have hs0 : stride 0 = 67108864 := by decide +kernel
  have e46 : 46 * 2 ^ 26 = 3087007744 := by norm_num
  obtain ⟨n1, n2, n3, -, n5, n6, -, -, -⟩ := numB0
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -, -, -⟩ := layB0
  have hs1 : s1.M.size = s.M.size := by
    have := congrArg (fun t : St ↦ t.M.size) htr
    simp only [size_sem] at this
    exact this.symm
  have hcF : ∀ k < 6, regs ≤ F.ch 0 k ∧ F.ch 0 k + 4 ≤ Lvm6.XGB.wB6 0 := fun k hk ↦
    hF.1 0 (by norm_num) k hk
  obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := hrows
  have hrow1 : ∀ p < 2 ^ 26, ∀ t < 46, rdK s1.M (Lvm6.XGB.wB6 0 + 46 * p + t) = (row p).getD t 0 := fun p hp t ht ↦ by
    rw [← hrow p hp t ht]
    simp only [rdK]
    rw [hG4 _ (by omega) (Or.inl (by omega))]
  have hch1 : ∀ k < 6, rdE2 s1.M (F.ch 0 k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      rdE2 s1.M (F.ch 0 k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk ↦ by
    obtain ⟨c1, c2⟩ := hcF k hk
    rw [rdE2_of_frame (hG4 _ c1 (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega))),
      rdE2_of_frame (hG4 _ (by omega) (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega)))]
    exact hch k hk
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := Lvm6.Subfield32.XB.tr0IRB_sem I (h := 26) (by norm_num) (base := Lvm6.XGB.wB6 0) (bf := buff 0)
    (ch := F.ch 0) (tb := tabA 0) (tS := statA 0) (rs.map fun r ↦ (r.α, r.β)) s1 hG1 (by omega)
    (by rw [e46, hw0]; norm_num) (Or.inl (by rw [e46]; exact (n1 0 (by norm_num)).2.2.1)) row hrow1
    (cs := [c]) rfl hc1 hcr
    (fun k hk ↦ ⟨(n1 k hk).1, by have := (n1 k hk).2.1; omega, by have := (n1 k hk).2.1; omega⟩)
    (fun k hk ↦ ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n2
    (fun k hk k' hk' ↦ Or.inl (by have := (hcF k hk).2; have := (n1 k' hk').2.2.1; omega)) l8 l9 (Or.inl n5)
    (by omega) (by omega) (by omega) (by omega) n3 hch1
  rw [hweq, ← midB0_word_take cs] at t1
  rw [← htr] at t1 t2 t3 t4 t6
  have hM0 : 2 ^ 35 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
  refine lvRun_post I 0 ⟨tr, groupsAt 0, scratch 0, cols 0, stride 0⟩ s s1 (h := 26) rfl (by norm_num)
    (fun x ↦ (∀ k ≤ 6, x < buff 0 k ∨ buff 0 k + bsz 26 0 6 k ≤ x) ∧
      (x < tabA 0 ∨ tabA 0 + 2 * 6 ≤ x) ∧ (x < statA 0 ∨ statA 0 + 2 * 6 ≤ x))
    hG2 hG3 (fun x _ hlx ↦ absurd hlx (Nat.not_lt_zero x)) t1 t2 t3 t4
    (fun x hx ho ↦ t6 x hx ho.1 ho.2.1 ho.2.2)
    (fun x (hx1 : cols 0 ≤ x) _ ↦ ⟨fun k hk ↦ Or.inr (by have := (n1 k hk).2.2.2; omega), Or.inr (by omega),
      Or.inr (by omega)⟩) (show regs ≤ cols 0 by omega) (fun x hx ↦ absurd hx (Nat.not_lt_zero x))
    (fun k hk ↦ by have := (n1 k hk).2.1; omega) (by norm_num) l1 l4 l2 l3 l5 (by decide +kernel) l6 l7 l8 l9 (Nat.zero_le _)
    (fun hL' ↦ grpsOKB0 _ hM0 t2 hL') numB0.2.2.2.2.2.2.2.1 numB0.2.2.2.2.2.2.2.2

def FinOutB (fin : XIR) (L0 : LevelX) (n₀ : ℕ) : Prop :=
  ∀ (I : Array Word) (s : St) (U : Lvm6.Whir.Tup E2 (0 + 6)), Lvm6.Subfield32.X.RepAt s.M L0 (2 ^ 17 - 1 + 6) n₀ U → Inv s.M →
    s.o = #[] → 2 ^ 35 ≤ s.M.size →
    Inv (semXIR I fin s).M ∧ (semXIR I fin s).o = #[] ∧ HeapHoldsB (semXIR I fin s).M (Lvm6.Subfield32.Deployed.decDB U)

theorem finOutB (F : FrontA) : FinOutB finishWide (wideLv F 0) 92 := by
  intro I s U ⟨Tc, hR, hC⟩ hI hO hsz
  have hc0 : cols 0 = 21005078608 := rfl
  have hs0 : stride 0 = 67108864 := by decide +kernel
  have hst : laneStrideB = 131072 := rfl
  have hst6 : stride6 = 262144 := rfl
  have hcb : colB6 = 67108864 := rfl
  have hreg : regs = 256 := rfl
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e32 : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
  have hsrc : ∀ m < 46, regs ≤ cols 0 + stride 0 * (2 * m) ∧
      cols 0 + stride 0 * (2 * m) + laneStrideB < 2 ^ 64 ∧
      (cols 0 + stride 0 * (2 * m) + laneStrideB ≤ colB6 ∨ colB6 + 46 * laneStrideB ≤ cols 0 + stride 0 * (2 * m)) :=
    fun m hm ↦ by rw [hs0]; try omega
  obtain ⟨f1, -, f3, f4⟩ := finIRB_sem I (fun m ↦ cols 0 + stride 0 * (2 * m)) hsrc 46 (by norm_num) s hI
    (by omega)
  refine ⟨f3, f4.trans hO, fun w hw hlow ↦ ?_⟩
  have hs : 0 < laneStrideB := by simp only [laneStrideB]; norm_num
  have hw46 : w < 46 * laneStrideB := by rw [hst6] at hw; rw [hst]; omega
  have hm : w / laneStrideB < 46 := (Nat.div_lt_iff_lt_mul hs).2 hw46
  have hw' : w = w / laneStrideB * laneStrideB + w % laneStrideB := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod w laneStrideB).symm
  generalize w / laneStrideB = m at hm hw'
  generalize hr' : w % laneStrideB = r at hw'
  have hr : r < laneStrideB := by rw [← hr']; exact Nat.mod_lt _ hs
  subst hw'
  rw [← Nat.add_assoc, show finishWide = finIRB (fun m ↦ cols 0 + stride 0 * (2 * m)) 46 from rfl, f1 m hm r hr]
  show _ = (K.lane (Lvm6.Subfield32.Deployed.decDB U (m * laneStrideB + r))).toBitVec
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
  have hc := hC u 0 (by rw [hu]; show 2 * m + 0 < 92; omega) r (by rw [hst] at hr; norm_num; omega)
  rw [hu, coord0_E2] at hc
  have hc2 : rdK s.M (cols 0 + stride 0 * (2 * m) + r) = (Tc u r).re := hc
  rw [Lvm6.Subfield32.Deployed.decDB, Lvm6.Whir.transposeAddr_high hlow (by rw [hst] at hw46 ⊢; omega), Lvm6.Subfield32.XB.decDB_of_rep hR, e1, e2]
  exact congrArg BF64.toBitVec hc2

end Wide.Priced
