-- New for H6 (L2, shape B): the shape-B descent's level 0 on the machine. L1's ladder `ladB` is `P17H`'s below level 0
-- (`ladB_eq`, by `rfl`), so levels 1–3 reuse `Lvm6.XG`'s facts verbatim; level 0 folds five lane bits (`midB0`),
-- expands `lanesB`-word rows (23 words, SPEC-B′ T0 §4), and its last decoder round leaves 32 columns. The twins of
-- `Lvm6FXGInd`'s level-0 pieces (`grpsOK`, `glueD`, `lvRunD_0`, `rep_start_0`, `FrontHeap`, `mach_of`) and
-- `Lvm6FXGDesc`'s `Mach`/`chainD`.
import Lvm6WOBOpen
import Lvm6XBDesc
import Lvm6XBOut

/-!
# Level 0 of the shape-B descent

* **`midB0`**, **`ladB_eq`** (`ladB = .mid midB0 (.mid midG1 (.mid midG2 (.fin finG)))`, `rfl`).
* `ncB0` (`2, 4, 8, 16, 32, 32`), **`grpsOKB0`**, `layB0`, `numB0`.
* **`glueDB0`**, **`lvRunD_0B`**, **`rep_start_0B`**.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm6.X

/-! ## The ladder -/

/-- **Shape B's level 0** of the ladder `ladB`. -/
noncomputable def midB0 : MidLv E2 WtE (2 ^ 23) 5 (2 ^ 22) 4 := Lvm6.midB0L

/-- **`ladB` in terms of `midB0`, `midB1`, `midB2`, `finB`.** -/
theorem ladB_eq : Lvm6.ladB = .mid midB0 (.mid Lvm6.midB1 (.mid Lvm6.midB2 (.fin Lvm6.finB))) := rfl

theorem midB0_word : midB0.word = wordE true 0 (0 + 5) 23 := rfl

/-! ## Level 0's groups -/

/-- The columns of level 0's round `r` at shape B (the last round leaves `32` columns). -/
def ncB0 (r : ℕ) : ℕ := if r = 5 then 32 else 2 * 2 ^ r

/-- **`GrpsOK` at shape B's level 0** from X9's round tables and the agreement fact. -/
theorem grpsOKB0 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 31 ≤ sz)
    (hT : TabW M₀ 5 0 (XGB.tbD 0) (XGB.tSD 0) (XGB.bfD 0) 5)
    (hL : ∀ r < 5, (sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) r
      (colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ r)).length = dB 0 + 3) :
    GrpsOK M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ ncB0 sz
      gsB0 0 := by
  have hbf : ∀ k ≤ 5, XGB.bfD 0 k < 2 ^ 64 := fun k hk ↦ by interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 5 → (sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) (r + j)
      (colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ (r + j))).length = dB 0 + 3 :=
    fun r j h ↦ hL (r + j) h
  simp only [gsB0, GrpsOK]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    refine grpOK_of hT hbf (by norm_num) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz)
      (by decide) (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpB0] at hj ⊢; omega)) <;>
    simp only [grpB0] at hj <;> interval_cases j <;> decide +kernel

/-- **Level 0's layout facts at shape B** (`XGB.layoutD 0`'s with five rounds). -/
theorem layB0 :
    XGB.ht6 0 + 1 ≤ 64 ∧ regs ≤ XGB.BD 0 ∧ fdEnd (XGB.BD 0) (XGB.ht6 0) < 2 ^ 64 ∧
      (XGB.ht6 0 + 1) * (XGB.ht6 0 + 1) ≤ 8 * 2 ^ XGB.ht6 0 ∧ dB 0 + 3 ≤ 2 ^ XGB.ht6 0 ∧
      fdEnd (XGB.BD 0) (XGB.ht6 0) ≤ XGB.colBD 0 ∧ 2 ^ XGB.ht6 0 ≤ XGB.strD 0 ∧ regs ≤ XGB.tbD 0 ∧ regs ≤ XGB.tSD 0 ∧
      XGB.tbD 0 + 2 * 5 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * 5 + 1 < XGB.BD 0 ∧ XGB.colBD 0 + XGB.strD 0 * 67 ≤ 2 ^ 31 := by
  decide +kernel

/-- **Level 0's buffers and tables at shape B** (`XGB.num_0`'s with five folds and `lanesB`-word rows). -/
theorem numB0 :
    (∀ k ≤ 5, regs ≤ XGB.bfD 0 k ∧ XGB.bfD 0 k + bsz 23 0 5 k ≤ 2 ^ 31 ∧ XGB.wB6 0 + lanesB * 2 ^ 23 ≤ XGB.bfD 0 k ∧
      XGB.bfD 0 k + bsz 23 0 5 k ≤ XGB.colBD 0) ∧
    (∀ k ≤ 5, ∀ k' ≤ 5, k ≠ k' → XGB.bfD 0 k + bsz 23 0 5 k ≤ XGB.bfD 0 k' ∨
      XGB.bfD 0 k' + bsz 23 0 5 k' ≤ XGB.bfD 0 k) ∧
    (∀ k ≤ 5, (XGB.tbD 0 + 2 * 5 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 23 0 5 k ≤ XGB.tbD 0) ∧
      (XGB.tSD 0 + 2 * 5 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 23 0 5 k ≤ XGB.tSD 0)) ∧
    XGB.wB6 0 + lanesB * 2 ^ 23 ≤ XGB.tbD 0 ∧ XGB.tbD 0 + 2 * 5 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * 5 ≤ XGB.colBD 0 ∧
    regs ≤ XGB.wB6 0 ∧ (gsB0.map GroupX.nr).sum = 5 ∧ 32 ≤ ncB0 5 := by
  decide +kernel

/-! ## The glue and the transition at level 0 -/

/-- **The glue at shape B's level 0**: from level 1's first 32 columns representing `Tc'` and the high part at
`F.hi 0` (five scalars), the start columns hold `candC (kapD 0) Tc' hv`; the heap outside them is kept. -/
theorem glueDB0 (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (s : St) (hM : Inv s.M)
    (hsz : 2 ^ 31 ≤ s.M.size) {Tc' : CT E2 4} {hv : List E2}
    (hsrc : ColsRepN (2 ^ kapD 1 - 1 + 4) (2 * 2 ^ 4)
      (fun q x ↦ rdK s.M (XGB.colBD 1 + XGB.strD 1 * q + x)) Tc')
    (hhi : SclOK s.M (F.hi 0) 5 hv) :
    ColsRep (dB 0) (fun q x ↦ rdK (semXIR I (glueIR (kapD 1) 4 5 (XGB.colBD 1) (XGB.strD 1)
        (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).M (XGB.colBD 0 + XGB.strD 0 * q + x)) (candC (kapD 0) Tc' hv) ∧
      (∀ x, regs ≤ x → (x < XGB.colBD 0 ∨ XGB.colBD 0 + 2 * XGB.strD 0 ≤ x) →
        rd (semXIR I (glueIR (kapD 1) 4 5 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0)
          (XGB.strD 0)) s).M x = rd s.M x) ∧
      Inv (semXIR I (glueIR (kapD 1) 4 5 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).M ∧
      (semXIR I (glueIR (kapD 1) 4 5 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).o = s.o := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := XGB.glueLay (i := 0) (by norm_num)
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have e30 : (2 : ℕ) ^ 31 = 2147483648 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hcw : XGB.wB6 0 ≤ XGB.colBD 0 := by decide +kernel
  have hr0 : X.rndD 0 = 6 := rfl
  obtain ⟨hA1, hA2⟩ := hF.2.1 0 (by norm_num)
  rw [hr0] at hA2 g3
  simp only [Nat.zero_add] at g0 g1 g2 g3 g4 g5 g6 g7 g8
  have hk1 : kapD 1 = 14 := rfl
  have hk0 : kapD 0 = 18 := rfl
  have hc0 : XGB.colBD 0 = 1493172224 := rfl
  have hc1 : XGB.colBD 1 = 1048580160 := rfl
  have hs0 : XGB.strD 0 = 8388608 := by norm_num [XGB.strD, XGB.ht6]
  have hs1 : XGB.strD 1 = 4194304 := by norm_num [XGB.strD, XGB.ht6]
  rw [hk1, hc0, hc1, hs0, hs1] at *
  have hsz' : 1493172224 + 2 * 8388608 ≤ s.M.size := by omega
  obtain ⟨a1, a2, a3, a4⟩ := glueIR_cols I s hM (κ' := kapD 1) (ℓ' := 4) (ℓ := 5)
    (colB' := XGB.colBD 1) (str' := XGB.strD 1) (hA := F.hi 0) (colB := XGB.colBD 0) (str := XGB.strD 0)
    g1 g2 hA1 (by omega) g4 g5 g6 (by omega) (by omega) g8 (Or.inr (by omega)) (Tc := Tc') (hi := hv)
    (fun u i' y hy ↦ hsrc u i' (by have := bitsToNat_lt u; have := i'.isLt; omega) y
      (by have := Nat.one_le_two_pow (n := kapD 1); omega)) hhi
  refine ⟨fun u i' x hx ↦ ?_, a2, a3, a4⟩
  have hx' : x < 2 ^ (4 + kapD 1) + 5 := by
    have := Nat.one_le_two_pow (n := kapD 0)
    simp only [dB, rndB] at hx; rw [g0] at hx this; omega
  rw [g0]
  exact a1 u i' x hx'

/-- **Level 0 starts from `midB0`'s candidate.** -/
theorem rep_start_0B {Tc : CT E2 (0 + 4)} {U : Lvm6.Whir.Tup E2 (0 + 4)} (hR : RepT (2 ^ 14 - 1 + 4) Tc U)
    (hi : List E2) : RepT (dB 0) (candC (kapD 0) Tc hi) (midB0.L.cand hi U) :=
  rep_cand (ko := 17) (ℓ := 5) (h := 23) (κ' := 14) (ℓ' := 4) (h' := 22) (kq := 8) (t := 43) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

/-- Level 0's word at shape B reads commitment `0` only. -/
theorem midB0_word_take (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    midB0.word (cs.take (midB0.i + 1)) = wordE true 0 (0 + 5) 23 cs := by
  funext u p
  show wordE true 0 (0 + 5) 23 (cs.take 1) u p = wordE true 0 (0 + 5) 23 cs u p
  simp only [wordE, List.getElem?_take, Nat.zero_lt_one, ite_true]

/-- **Level 0**: the glue's facts at `s1`, the committed rows of commitment 0 and the challenges in `s` give
`LvRun` (X9's `tr0IR`: the expansion, the folds, the tables). -/
theorem lvRunD_0B (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (L : LevelX)
    (hL : L = ⟨L.tr, gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩) (s s1 : St) (hsz : 2 ^ 31 ≤ s.M.size) (G : XIR)
    (htrE : L.tr = .seq G (tr0IRB lanesB 23 (XGB.wB6 0) (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0)))
    (hs1e : semXIR I G s = s1)
    (hG1 : Inv s1.M) (hG2 : s1.o = s.o) {Tc : CT E2 0}
    (hG3 : ColsRep (dB 0) (fun q x ↦ rdK s1.M (XGB.colBD 0 + XGB.strD 0 * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → (x < XGB.colBD 0 ∨ XGB.colBD 0 + 2 * XGB.strD 0 ≤ x) → rd s1.M x = rd s.M x)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {rs : List (Rnd E2)}
    (hrows : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 23 ∧
      (∀ p < 2 ^ 23, c.2.2 p = List.replicate (64 - lanesB) 0 ++ row p) ∧
      wordE true 0 (0 + 5) 23 [c] = wordE true 0 (0 + 5) 23 cs ∧
      ∀ p < 2 ^ 23, ∀ t < lanesB, rdK s.M (XGB.wB6 0 + lanesB * p + t) = (row p).getD t 0)
    (hch : XGB.ChOK s.M (F.ch 0) 5 rs) :
    XGB.LvRun I 0 L s 23 (dB 0) (XGB.tbD 0) (XGB.tSD 0) 0 5 ncB0 32 0 (domE 23 (by norm_num)) rs
      (midB0.word (cs.take (midB0.i + 1))) Tc := by
  have htr : semXIR I L.tr s =
      semXIR I (tr0IRB lanesB 23 (XGB.wB6 0) (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0)) s1 := by
    rw [htrE, semXIR_seq, hs1e]
  obtain ⟨tr, gs, B, colB, str⟩ := L
  cases hL
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have e30 : (2 : ℕ) ^ 31 = 2147483648 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hc0 : XGB.colBD 0 = 1493172224 := rfl
  have hs0 : XGB.strD 0 = 8388608 := by norm_num [XGB.strD, XGB.ht6]
  have hL : lanesB = 23 := rfl
  have e23 : lanesB * 2 ^ 23 = 192937984 := by rw [hL]; norm_num
  obtain ⟨n1, n2, n3, -, n5, n6, -, -, -⟩ := numB0
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -, -, -⟩ := layB0
  have hs1 : s1.M.size = s.M.size := by
    have := congrArg (fun t : St ↦ t.M.size) htr
    simp only [size_sem] at this
    exact this.symm
  have hcF : ∀ k < 5, regs ≤ F.ch 0 k ∧ F.ch 0 k + 4 ≤ XGB.wB6 0 := fun k hk ↦
    hF.1 0 (by norm_num) k (by show k < 6; omega)
  obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := hrows
  have hrow1 : ∀ p < 2 ^ 23, ∀ t < lanesB, rdK s1.M (XGB.wB6 0 + lanesB * p + t) = (row p).getD t 0 :=
    fun p hp t ht ↦ by
      rw [← hrow p hp t ht]
      simp only [rdK]
      rw [hL] at ht ⊢
      rw [hG4 _ (by omega) (Or.inl (by omega))]
  have hch1 : ∀ k < 5, rdE2 s1.M (F.ch 0 k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      rdE2 s1.M (F.ch 0 k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk ↦ by
    obtain ⟨c1, c2⟩ := hcF k hk
    rw [rdE2_of_frame (hG4 _ c1 (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega))),
      rdE2_of_frame (hG4 _ (by omega) (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega)))]
    exact hch k hk
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := tr0IRB_sem I (L := lanesB) (by rw [hL]; norm_num) (h := 23) (by norm_num)
    (base := XGB.wB6 0) (bf := XGB.bfD 0)
    (ch := F.ch 0) (tb := XGB.tbD 0) (tS := XGB.tSD 0) (rs.map fun r ↦ (r.α, r.β)) s1 hG1 (by omega)
    (by rw [e23, hw0]; norm_num) (Or.inl (n1 0 (by norm_num)).2.2.1) row hrow1
    (cs := [c]) rfl hc1 hcr
    (fun k hk ↦ ⟨(n1 k hk).1, by have := (n1 k hk).2.1; omega, by have := (n1 k hk).2.1; omega⟩)
    (fun k hk ↦ ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n2
    (fun k hk k' hk' ↦ Or.inl (by have := (hcF k hk).2; have := (n1 k' hk').2.2.1; rw [e23] at this; omega))
    l8 l9 (Or.inl n5)
    (by omega) (by omega) (by omega) (by omega) n3 hch1
  rw [hweq, ← midB0_word_take cs] at t1
  rw [← htr] at t1 t2 t3 t4 t6
  have hM0 : 2 ^ 31 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
  refine XGB.lvRun_post I 0 ⟨tr, gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩ s s1 (h := 23) rfl (by norm_num)
    (fun x ↦ (∀ k ≤ 5, x < XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 23 0 5 k ≤ x) ∧
      (x < XGB.tbD 0 ∨ XGB.tbD 0 + 2 * 5 ≤ x) ∧ (x < XGB.tSD 0 ∨ XGB.tSD 0 + 2 * 5 ≤ x))
    hG2 hG3 (fun x _ hlx ↦ absurd hlx (Nat.not_lt_zero x)) t1 t2 t3 t4
    (fun x hx ho ↦ t6 x hx ho.1 ho.2.1 ho.2.2)
    (fun x (hx1 : XGB.colBD 0 ≤ x) _ ↦ ⟨fun k hk ↦ Or.inr (by have := (n1 k hk).2.2.2; omega), Or.inr (by omega),
      Or.inr (by omega)⟩) (show regs ≤ XGB.colBD 0 by omega) (fun x hx ↦ absurd hx (Nat.not_lt_zero x))
    (fun k hk ↦ by have := (n1 k hk).2.1; omega) (by norm_num) l1 l4 l2 l3 l5 l6 l7 l8 l9 (Nat.zero_le _)
    (fun hL' ↦ grpsOKB0 _ hM0 t2 hL') numB0.2.2.2.2.2.2.2.1 numB0.2.2.2.2.2.2.2.2

/-! ## The level-0 map at shape B -/

/-- **W1's `decDB` of a decoded level-0 tuple** reads its novel-basis coefficients (`decD_of_rep` at fold 5). -/
theorem decDB_of_rep {Tc : CT E2 (0 + 5)} {U : Lvm6.Whir.Tup E2 (0 + 5)} (hR : RepT (2 ^ 18 - 1 + 5) Tc U)
    (x : ℕ) : Lvm6.Whir.decDB U x =
      (Tc (fun i ↦ x.testBit (18 + i)) (bitsToNat fun i : Fin 18 ↦ x.testBit i)).re := by
  have hR' : ∀ u, U u = ∑ j : Fin (2 ^ 18 - 1 + 5 + 1), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) := hR
  set u : Fin (0 + 5) → Bool := fun i ↦ x.testBit (18 + i)
  have hs : ∑ j ∈ range (2 ^ 18 + 5), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) =
      ∑ j ∈ range (2 ^ 18 + 5), Polynomial.C (Tc u j) * Lvm6.Whir.novelF j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [novM_eq_novelF (F := E2) (lt_of_lt_of_le (mem_range.1 hj) (by norm_num))]
  simp only [Lvm6.Whir.decDB]
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2))
    (2 ^ 18 - 1 + 5 + 1), show 2 ^ 18 - 1 + 5 + 1 = 2 ^ 18 + 5 by norm_num, hs,
    lowMsgF_sum_novelF (by norm_num) (by norm_num)]

/-- **The output map's fact at shape B**: from level 0's first `n₀` columns representing a level-0 tuple `U` of
degree `≤ 2^18 + 4`, the stack `decDB U`'s slots 0–15 at `colB6`, with `Inv` and no output. -/
def FinOutB (fin : XIR) (L0 : LevelX) (n₀ : ℕ) : Prop :=
  ∀ (I : Array Word) (s : St) (U : Whir.Tup E2 (0 + 5)), RepAt s.M L0 (2 ^ 18 - 1 + 5) n₀ U → Inv s.M →
    s.o = #[] → 2 ^ 31 ≤ s.M.size →
    Inv (semXIR I fin s).M ∧ (semXIR I fin s).o = #[] ∧ HeapHoldsB (semXIR I fin s).M (Whir.decDB U)

/-- **`finXB` writes `decDB U`'s slots 0–15** from level 0's first 32 columns representing `U`. -/
theorem finOutB (F : FrontA) : FinOutB finXB (LvB F 0) 32 := by
  intro I s U ⟨Tc, hR, hC⟩ hI hO hsz
  have hc0 : XGB.colBD 0 = 1493172224 := rfl
  have hs0 : XGB.strD 0 = 8388608 := by norm_num [XGB.strD, XGB.ht6]
  have hst : stride6 = 262144 := rfl
  have hcb : colB6 = 67108864 := rfl
  have hreg : regs = 256 := rfl
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e30 : (2 : ℕ) ^ 31 = 2147483648 := by norm_num
  have hsrc : ∀ m < 34, regs ≤ XGB.colBD 0 + XGB.strD 0 * (2 * m) ∧
      XGB.colBD 0 + XGB.strD 0 * (2 * m) + stride6 < 2 ^ 64 ∧
      (XGB.colBD 0 + XGB.strD 0 * (2 * m) + stride6 ≤ colB6 ∨ colB6 + 34 * stride6 ≤ XGB.colBD 0 + XGB.strD 0 * (2 * m)) :=
    fun m hm ↦ by rw [hs0]; try omega
  obtain ⟨f1, -, f3, f4⟩ := finIR_sem I (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) hsrc 16 (by norm_num) s hI
    (by omega)
  refine ⟨f3, f4.trans hO, fun w hw ↦ ?_⟩
  have hs : 0 < stride6 := by simp only [stride6]; norm_num
  have hm : w / stride6 < 16 := (Nat.div_lt_iff_lt_mul hs).2 hw
  have hw' : w = w / stride6 * stride6 + w % stride6 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod w stride6).symm
  generalize w / stride6 = m at hm hw'
  generalize hr' : w % stride6 = r at hw'
  have hr : r < stride6 := by rw [← hr']; exact Nat.mod_lt _ hs
  subst hw'
  rw [← Nat.add_assoc, show finXB = finIR (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 16 from rfl, f1 m hm r hr]
  show _ = (K.lane (Whir.decDB U (m * stride6 + r))).toBitVec
  let u : Fin (0 + 5) → Bool := fun i ↦ m.testBit i
  have hu : bitsToNat u = m := bitsToNat_testBit (κ := 0 + 5) (by norm_num; omega)
  have e1 : (fun i : Fin (0 + 5) ↦ (m * stride6 + r).testBit (18 + i)) = u := funext fun i ↦ by
    rw [show 18 + (i : ℕ) = i + 18 by omega, ← Nat.testBit_div_two_pow,
      show (m * stride6 + r) / 2 ^ 18 = m by rw [hst]; omega]
  have e2 : bitsToNat (fun i : Fin 18 ↦ (m * stride6 + r).testBit i) = r := by
    have : (fun i : Fin 18 ↦ (m * stride6 + r).testBit i) = fun i : Fin 18 ↦ r.testBit i := funext fun i ↦ by
      have hr' : (m * stride6 + r) % 2 ^ 18 = r := by rw [hst]; omega
      conv_rhs => rw [← hr']
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    rw [this]
    exact bitsToNat_testBit (by rw [hst] at hr; omega)
  have hc := hC u 0 (by rw [hu]; show 2 * m + 0 < 32; omega) r (by rw [hst] at hr; norm_num; omega)
  rw [hu, coord0_E2] at hc
  have hc2 : rdK s.M (XGB.colBD 0 + XGB.strD 0 * (2 * m) + r) = (Tc u r).re := hc
  rw [decDB_of_rep hR, e1, e2]
  exact congrArg BF64.toBitVec hc2

/-! ## The descent's inputs and the chain of the four levels at shape B -/

/-- **The heap the shape-B descent starts from**: level 0's `lanesB`-word rows (W1's `wordE true 0 (0 + 5)` of the
64-word padded rows), levels 1–3's words at `wB6 i`, the challenge pairs (five at level 0), the high parts, the final
scalars. -/
structure FrontHeapB (F : FrontA) (M : Mem) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs0 : List (Rnd E2)) (o0 : TailOut E2 midB0.L.ko midB0.L.t (2 ^ 23)) (rs1 : List (Rnd E2))
    (o1 : TailOut E2 Lvm6.midB1.L.ko Lvm6.midB1.L.t (2 ^ 22)) (rs2 : List (Rnd E2))
    (o2 : TailOut E2 Lvm6.midB2.L.ko Lvm6.midB2.L.t (2 ^ 21))
    (rs3 : List (Rnd E2)) (sc : List E2) : Prop where
  rows0 : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 23 ∧
    (∀ p < 2 ^ 23, c.2.2 p = List.replicate (64 - lanesB) 0 ++ row p) ∧
    wordE true 0 (0 + 5) 23 [c] = wordE true 0 (0 + 5) 23 cs ∧
    ∀ p < 2 ^ 23, ∀ t < lanesB, rdK M (XGB.wB6 0 + lanesB * p + t) = (row p).getD t 0
  w1 : HoldsW M (XGB.wB6 1) 22 (0 + 4) (Lvm6.midB1.word (cs.take (Lvm6.midB1.i + 1)))
  w2 : HoldsW M (XGB.wB6 2) 21 (0 + 4) (Lvm6.midB2.word (cs.take (Lvm6.midB2.i + 1)))
  w3 : HoldsW M (XGB.wB6 3) 20 (0 + 4) (Lvm6.finB.word (cs.take (Lvm6.finB.i + 1)))
  ch0 : XGB.ChOK M (F.ch 0) 5 rs0
  ch1 : XGB.ChOK M (F.ch 1) 4 rs1
  ch2 : XGB.ChOK M (F.ch 2) 4 rs2
  ch3 : XGB.ChOK M (F.ch 3) 4 rs3
  hi0 : SclOK M (F.hi 0) 5 o0.hi
  hi1 : SclOK M (F.hi 1) 4 o1.hi
  hi2 : SclOK M (F.hi 2) 4 o2.hi
  sc : SclOK M F.s (2 ^ 6 + 4) sc

/-- **The shape-B descent's machine inputs** (`XGB.Mach` with level 0 `midB0`). -/
def MachB (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc,
    RunMid midB0 l rs0 o0 l1 → RunMid Lvm6.midB1 l1 rs1 o1 l2 → RunMid Lvm6.midB2 l2 rs2 o2 l3 →
    RunFin Lvm6.finB l3 rs3 sc →
    XGB.FinIn I 3 (Lv 3) b (XGB.lvRun I Lv s₀ 0) Lvm6.finB (2 * 2 ^ 4) cs rs3 sc ∧
    XGB.GlueIn I 2 (Lv 2) (Lv 3) s₀ b b (XGB.lvRun I Lv s₀ 1) Lvm6.midB2 Lvm6.finB.Fv.d (2 * 2 ^ 4) (2 * 2 ^ 4) cs rs2 o2 ∧
    XGB.GlueIn I 1 (Lv 1) (Lv 2) s₀ b b (XGB.lvRun I Lv s₀ 2) Lvm6.midB1 Lvm6.midB2.L.d (2 * 2 ^ 4) (2 * 2 ^ 4) cs rs1 o1 ∧
    XGB.GlueIn I 0 (Lv 0) (Lv 1) s₀ b 0 (XGB.lvRun I Lv s₀ 3) midB0 Lvm6.midB1.L.d (2 * 2 ^ 4) n₀ cs rs0 o0

/-- **The four levels chained at shape B** (the ladder `ladB`): from the opening's facts for a claim multiaffine in
its 23 variables and the machine's inputs, after level 0 the first `n₀` columns represent a level-0 tuple of degree
`≤ 2^18 + 4` agreeing with commitment 0's word on `1,507,524` columns and satisfying the claim. -/
theorem chainDB (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St) (cl : StackClaim6)
    (hma : cl.Multiaffine 23) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hs : OpenSem WtE chalE2 Lvm6.ladB (w₀B cl) cl.2 (1507529 - 5) cs l) (hM : MachB I Lv n₀ b s₀ cs l) :
    ∃ U : Tup E2 (0 + 5), DegLE (2 ^ 18 - 1 + 5) U ∧
      1507529 - 5 ≤ (agree (domE 23 (by norm_num)) U (wordE true 0 (0 + 5) 23 cs)).card ∧
      WtE.den (w₀B cl) U = cl.2 ∧ RepAt (XGB.lvRun I Lv s₀ 4).M (Lv 0) (2 ^ 18 - 1 + 5) n₀ U ∧
      Inv (XGB.lvRun I Lv s₀ 4).M ∧ (XGB.lvRun I Lv s₀ 4).o = s₀.o := by
  have hok := ladB_ok'
  rw [ladB_eq] at hok hs
  obtain ⟨k0, k1, k2, k3⟩ := hok
  have hw0 : midB0.WOK (w₀B cl) := ⟨rfl, MA_w₀B cl hma⟩
  obtain ⟨rs0, a0, b0, e0, hr0, hG0, o0, c0, l1, f0, ho0, htf0, hs1⟩ := hs
  obtain ⟨rs1, a1, b1, e1, hr1, hG1, o1, c1, l2, f1, ho1, htf1, hs2⟩ := hs1
  obtain ⟨rs2, a2, b2, e2, hr2, hG2, o2, c2, l3, f2, ho2, htf2, hs3⟩ := hs2
  obtain ⟨rs3, a3, b3, e3, hr3, hG3, sc, c3, d3, f3, hsc, hA3, hC3⟩ := hs3
  obtain ⟨m3, m2, m1, m0⟩ := hM rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc
    ⟨a0, c0, by rw [e0, f0], hr0, ho0⟩ ⟨a1, c1, by rw [e1, f1], hr1, ho1⟩ ⟨a2, c2, by rw [e2, f2], hr2, ho2⟩
    ⟨a3, c3, d3, by rw [e3, f3], hr3, hsc⟩
  have hw1 := k0.hglue _ hw0 rs0 o0
  have hw2 := k1.hglue _ hw1 rs1 o1
  have hw3 := k2.hglue _ hw2 rs2 o2
  have g0 : Agree s₀ (XGB.lvRun I Lv s₀ 0) b := fun _ _ _ ↦ rfl
  obtain ⟨U3, hU3, hA3', hW3, hR3, hI3, hO3, hF3⟩ := XGB.fin_step I 3 (Lv 3) (XGB.lvRun I Lv s₀ 0) Lvm6.finB k3
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ 6 - 1 + 4; norm_num) _ _ cs hw3 rs3 sc hG3 hA3 hC3 m3
  have g1 : Agree s₀ (XGB.lvRun I Lv s₀ 1) b := g0.step hF3
  obtain ⟨U2, hU2, hA2', hW2, hR2, hI2, hO2, hF2⟩ := XGB.mid_step I 2 (Lv 2) (XGB.lvRun I Lv s₀ 1) Lvm6.midB2 _ k2
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ (9 + 1) - 1 + 4; norm_num) _ _ cs hw2 rs2 o2 hG2 htf2 U3 hU3 hA3' hW3
    (m2 U3 hR3 g1 hI3)
  have g2 : Agree s₀ (XGB.lvRun I Lv s₀ 2) b := g1.step hF2
  obtain ⟨U1, hU1, hA1', hW1, hR1, hI1, hO1, hF1⟩ := XGB.mid_step I 1 (Lv 1) (XGB.lvRun I Lv s₀ 2) Lvm6.midB1 _ k1
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ (13 + 1) - 1 + 4; norm_num) _ _ cs hw1 rs1 o1 hG1 htf1 U2 hU2 hA2' hW2
    (m1 U2 hR2 g2 hI2)
  have g3 : Agree s₀ (XGB.lvRun I Lv s₀ 3) b := g2.step hF1
  obtain ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0, -⟩ := XGB.mid_step I 0 (Lv 0) (XGB.lvRun I Lv s₀ 3) midB0 _ k0
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ (17 + 1) - 1 + 5; norm_num) (w₀B cl) cl.2 cs hw0 rs0 o0 hG0 htf0 U1 hU1 hA1'
    hW1 (m0 U1 hR1 g3 hI1)
  have e : midB0.word (cs.take (midB0.i + 1)) = wordE true 0 (0 + 5) 23 cs := midB0_word_take cs
  rw [e] at hA0'
  exact ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0.trans (hO1.trans (hO2.trans hO3))⟩

/-- **The shape-B descent's machine inputs** from the front's heap facts, for every decomposition of the log
(`XGB.mach_of` with level 0 at fold 5). -/
theorem mach_ofB (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (s₀ : St) (hM : Inv s₀.M)
    (hsz : 2 ^ 31 ≤ s₀.M.size) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hH : ∀ rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc,
      RunMid midB0 l rs0 o0 l1 → RunMid Lvm6.midB1 l1 rs1 o1 l2 → RunMid Lvm6.midB2 l2 rs2 o2 l3 →
      RunFin Lvm6.finB l3 rs3 sc → FrontHeapB F s₀.M cs rs0 o0 rs1 o1 rs2 o2 rs3 sc) :
    MachB I (LvB F) 32 XGB.bDep s₀ cs l := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc r0 r1 r2 r3
  have H := hH rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc r0 r1 r2 r3
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : XGB.bDep = 704643072 := rfl
  have e30 : (2 : ℕ) ^ 31 = 2147483648 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hS : ∀ j, 2 ^ 31 ≤ (XGB.lvRun I (LvB F) s₀ j).M.size := fun j ↦ by rw [XGB.lvRun_size]; exact hsz
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, n15, n16⟩ := XGB.num (i := 3) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l12⟩ := XGB.layoutD (i := 3) (by norm_num)
    have hc3 : XGB.colBD 3 = 1513107648 := rfl
    have hs3 : XGB.strD 3 = 1048576 := by norm_num [XGB.strD, XGB.ht6]
    obtain ⟨hs1, hs2⟩ := hF.2.2
    obtain ⟨a1, a2, a3, a4⟩ := startIR_cols I s₀ hM (κ := 6) (ℓ := 4) (sA := F.s) (colB := XGB.colBD 3)
      (str := XGB.strD 3) (by omega) hs1 (by norm_num [hs3]) (by omega) (by omega) (by omega) (Or.inr (by omega))
      H.sc
    refine ⟨XGB.tbD 3, XGB.tSD 3, X.ncD 3, fun _ x ↦ sc.getD x 0, XGB.rep_start_3 sc, ?_⟩
    exact XGB.lvRunD I F hF (i := 3) (by norm_num) (by norm_num) (LvB F 3) rfl rfl (by decide) s₀ _ hsz _ rfl rfl
      a3 a4 (fun u i' x hx ↦ a1 u i' x (by have : X.dD 3 = 2 ^ 6 - 1 + 4 := rfl; omega)) a2 H.w3 H.ch3
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    exact ⟨XGB.tbD 2, XGB.tSD 2, X.ncD 2, candC (kapD 2) Tc' o2.hi, XGB.rep_start_2 hR' o2.hi,
      XGB.glueRun I F hF (i := 2) (by norm_num) (by norm_num) rfl (by decide) s₀ _ hA hI (hS 1) hcols H.hi2 H.w2
        H.ch2 rfl rfl⟩
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    exact ⟨XGB.tbD 1, XGB.tSD 1, X.ncD 1, candC (kapD 1) Tc' o1.hi, XGB.rep_start_1 hR' o1.hi,
      XGB.glueRun I F hF (i := 1) (by norm_num) (by norm_num) rfl (by decide) s₀ _ hA hI (hS 2) hcols H.hi1 H.w1
        H.ch1 rfl rfl⟩
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    have hr6 : X.rndD 0 = 6 := rfl
    have hhb := (hF.2.1 0 (by norm_num)).2
    rw [hr6] at hhb
    have hhi : SclOK (XGB.lvRun I (LvB F) s₀ 3).M (F.hi 0) 5 o0.hi :=
      H.hi0.agree hA (hF.2.1 0 (by norm_num)).1 (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := glueDB0 I F hF _ hI (hS 3) hcols hhi
    obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := H.rows0
    refine ⟨XGB.tbD 0, XGB.tSD 0, ncB0, candC (kapD 0) Tc' o0.hi, rep_start_0B hR' o0.hi, ?_⟩
    exact lvRunD_0B I F hF (LvB F 0) rfl _ _ (hS 3) _ rfl rfl g3 g4 g1 g2
      ⟨row, c, hc1, hcr, hweq, fun p hp t ht ↦ by
        rw [← hrow p hp t ht]; simp only [rdK]
        have hL : lanesB = 23 := rfl
        rw [hL] at ht ⊢; rw [hA _ (by omega) (by omega)]⟩
      (H.ch0.agree hA fun k hk ↦ by have := hF.1 0 (by norm_num) k (by show k < 6; omega); omega)

end Lvm6.XB
