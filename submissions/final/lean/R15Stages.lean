-- Machine realization of H19 descent. Derived from #140 and #229 Lvm6XInd18.
import R15Induction
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option autoImplicit false
namespace Lvm6.X.Wide
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
theorem lvRun_post (I : Array Word) (i : ℕ) (L : LevelX) (s s1 : St) {h d tb tS J : ℕ} {nc : ℕ → ℕ}
    {nO lo : ℕ} (hh : htH i = h) (hh64 : h ≤ 64) {bf : ℕ → ℕ} {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + J)}
    {Tc : CT E2 0} (Out : ℕ → Prop) (hG2 : s1.o = s.o)
    (hG3 : ColsRep d (fun q x ↦ rdK s1.M (L.colB + L.str * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → x < lo → rd s1.M x = rd s.M x)
    (hT1 : ChainW (semXIR I L.tr s).M h hh64 0 J bf (rs.map fun r ↦ (r.α, r.β)) Q)
    (hT2 : TabW (semXIR I L.tr s).M J 0 tb tS bf J) (hT3 : Inv (semXIR I L.tr s).M)
    (hT4 : (semXIR I L.tr s).o = s1.o)
    (hT5 : ∀ x, regs ≤ x → Out x → rd (semXIR I L.tr s).M x = rd s1.M x)
    (hcolO : ∀ x, L.colB ≤ x → x < L.colB + 2 * L.str → Out x) (hcolR : regs ≤ L.colB)
    (hloO : ∀ x, x < lo → Out x) (hbf : ∀ k ≤ J, bf k < 2 ^ 64) (hJ63 : J < 63)
    (hN64 : htH i + 1 ≤ 64) (hNN : (htH i + 1) * (htH i + 1) ≤ 8 * 2 ^ htH i) (hB : regs ≤ L.B)
    (hE : fdEnd L.B (htH i) < 2 ^ 64) (hd : d + 3 ≤ 2 ^ htH i) (hcol : fdEnd L.B (htH i) ≤ L.colB)
    (hstr : 2 ^ htH i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS) (hlo : lo ≤ L.B)
    (hgs : (∀ r < J, (sbList (semXIR I L.tr s).M (htH i + 1) (htH i) d tS r (colsL (semXIR I L.tr s).M (htH i + 1)
      (htH i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
      GrpsOK (semXIR I L.tr s).M (htH i + 1) (htH i) L.B L.colB L.str d tb tS
        (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0)
    (hJ : (L.gs.map GroupX.nr).sum = J) (hnc : nO ≤ nc J) :
    LvRun I i L s h d tb tS 0 J nc nO lo (domE h hh64) rs Q Tc := by
  refine ⟨hh, hN64, hNN, hB, hE, hd, hcol, hstr, htb, htS, hT3, hT4.trans hG2, hgs, hJ, hnc,
    tblOK_of_chain hh64 J bf _ Q hT1 fun r hr ↦ TabW.entries hT2 hbf (by omega) hr hr, ?_, hlo,
    fun x hx hlx ↦ (hT5 x hx (hloO x hlx)).trans (hG4 x hx hlx)⟩
  intro u i' x hx
  have hu : bitsToNat u = 0 := bitsToNat_fin0 u
  have hi2 := i'.isLt
  have hc : L.str * (2 * bitsToNat u + (i' : ℕ)) + x < 2 * L.str := by
    rw [hu]; rcases (show (i' : ℕ) = 0 ∨ (i' : ℕ) = 1 by omega) with e | e <;> rw [e] <;> omega
  show wK (rd (semXIR I L.tr s).M (L.colB + L.str * (2 * bitsToNat u + i') + x)) = _
  rw [hT5 _ (by omega) (hcolO _ (by omega) (by omega))]
  exact hG3 u i' x hx

def ChOK (M : Mem) (c : ℕ → ℕ) (J : ℕ) (rs : List (Rnd E2)) : Prop :=
  ∀ k < J, rdE2 M (c k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
    rdE2 M (c k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2


def SclOK (M : Mem) (a n : ℕ) (v : List E2) : Prop := ∀ k < n, rdE2 M (a + 2 * k) = v.getD k 0


def CellsOK (F : FrontA) : Prop :=
  (∀ i < 4, ∀ k < rndH i, regs ≤ F.ch i k ∧ F.ch i k + 4 ≤ wB6 0) ∧
    (∀ i < 3, regs ≤ F.hi i ∧ F.hi i + 2 * rndH i + 1 ≤ wB6 0) ∧ regs ≤ F.s ∧ F.s + 2 * (2 ^ 5 + 4) + 1 ≤ wB6 0
structure FrontHeap (F : FrontA) (M : Mem) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs0 : List (Rnd E2)) (o0 : TailOut E2 H19.mid0.L.ko H19.mid0.L.t (2 ^ 19)) (rs1 : List (Rnd E2))
    (o1 : TailOut E2 H19.mid1.L.ko H19.mid1.L.t (2 ^ 16)) (rs2 : List (Rnd E2)) (o2 : TailOut E2 H19.mid2.L.ko H19.mid2.L.t (2 ^ 15))
    (rs4 : List (Rnd E2)) (sc : List E2) :
    Prop where
  rows0 : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 19 ∧ (∀ p < 2 ^ 19, (row p).length = 28) ∧
    (∀ p < 2 ^ 19, c.2.2 p = List.replicate 100 0 ++ row p) ∧
    H19.wordE true 0 (0 + 7) 19 [c] = H19.wordE true 0 (0 + 7) 19 cs ∧
    ∀ p < 2 ^ 19, ∀ t < 28, rdK M (wB6 0 + 28 * p + t) = (row p).getD t 0
  w1 : HoldsW M (wB6 1) 16 (0 + 4) (H19.mid1.word (cs.take (H19.mid1.i + 1)))
  w2 : HoldsW M (wB6 2) 15 (0 + 4) (H19.mid2.word (cs.take (H19.mid2.i + 1)))

  w4 : HoldsW M (wB6 3) 13 (0 + 4) (H19.finD.word (cs.take (H19.finD.i + 1)))
  ch0 : ChOK M (F.ch 0) 7 rs0
  ch1 : ChOK M (F.ch 1) 4 rs1
  ch2 : ChOK M (F.ch 2) 4 rs2

  ch4 : ChOK M (F.ch 3) 4 rs4
  hi0 : SclOK M (F.hi 0) 7 o0.hi
  hi1 : SclOK M (F.hi 1) 4 o1.hi
  hi2 : SclOK M (F.hi 2) 4 o2.hi

  sc : SclOK M F.s (2 ^ 5 + 4) sc
theorem rdE2_agree {s₀ s : St} {b a : ℕ} (hA : Agree s₀ s b) (ha : regs ≤ a) (hb : a + 2 ≤ b) :
    rdE2 s.M a = rdE2 s₀.M a :=
  rdE2_of_frame (hA a ha (by omega)) (hA (a + 1) (by omega) (by omega))

theorem ChOK.agree {s₀ s : St} {b J : ℕ} {c : ℕ → ℕ} {rs : List (Rnd E2)} (h : ChOK s₀.M c J rs)
    (hA : Agree s₀ s b) (hc : ∀ k < J, regs ≤ c k ∧ c k + 4 ≤ b) : ChOK s.M c J rs := fun k hk ↦ by
  obtain ⟨c1, c2⟩ := hc k hk
  rw [rdE2_agree hA c1 (by omega), rdE2_agree hA (by omega) (by omega)]
  exact h k hk

theorem SclOK.agree {s₀ s : St} {b a n : ℕ} {v : List E2} (h : SclOK s₀.M a n v) (hA : Agree s₀ s b)
    (ha : regs ≤ a) (hb : a + 2 * n ≤ b) : SclOK s.M a n v := fun k hk ↦ by
  rw [rdE2_agree hA (by omega) (by omega)]
  exact h k hk
theorem lvRunD (I : Array Word) (F : FrontA) (hF : CellsOK F) {i : ℕ} (h1 : 1 ≤ i) (h5 : i < 4) (L : LevelX)
    (hL : L = ⟨L.tr, gs i, scratch i, cols i, pitch i⟩) {h : ℕ} (hh : htH i = h) (hh64 : h ≤ 64)
    (s s1 : St) (hsz : 2 ^ 30 ≤ s.M.size) (G : XIR)
    (htrE : L.tr = .seq G (trIR (htH i) 0 4 (bf i) (F.ch i) (tb i) (ts i))) (hs1e : semXIR I G s = s1)
    (hG1 : Inv s1.M) (hG2 : s1.o = s.o) {Tc : CT E2 0}
    (hG3 : ColsRep (deg i) (fun q x ↦ rdK s1.M (cols i + pitch i * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → (x < cols i ∨ cols i + 2 * pitch i ≤ x) → rd s1.M x = rd s.M x)
    {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + 4)}
    (hW : HoldsW s.M (wB6 i) h (0 + 4) Q) (hch : ChOK s.M (F.ch i) 4 rs) :
    LvRun I i L s h (deg i) (tb i) (ts i) 0 4 (nc i) (2 * 2 ^ 4) bDep (domE h hh64) rs Q Tc := by
  subst hh
  have htr : semXIR I L.tr s = semXIR I (trIR (htH i) 0 4 (bf i) (F.ch i) (tb i) (ts i)) s1 := by
    rw [htrE, semXIR_seq, hs1e]
  obtain ⟨tr, gs, B, colB, str⟩ := L
  cases hL
  have hw0 : wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : bDep = 331350016 := rfl
  have e30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨n1, n2, n3, -, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16⟩ := num h1 h5
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -, -, -⟩ := layoutD h5
  have hs1 : s1.M.size = s.M.size := by
    have := congrArg (fun t : St ↦ t.M.size) htr
    simp only [size_sem] at this
    exact this.symm
  have hcF : ∀ k < 4, regs ≤ F.ch i k ∧ F.ch i k + 4 ≤ wB6 0 := fun k hk ↦ hF.1 i h5 k (by rw [n1]; exact hk)
  have hW1 : HoldsW s1.M (bf i 0) (htH i) (0 + 4) Q := by
    rw [n14]
    exact hW.of_frame fun x hx1 hx2 ↦ hG4 x (by omega) (Or.inl (by omega))
  have hch1 : ∀ k < 4, rdE2 s1.M (F.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      rdE2 s1.M (F.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk ↦ by
    obtain ⟨c1, c2⟩ := hcF k hk
    rw [rdE2_of_frame (hG4 _ c1 (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega))),
      rdE2_of_frame (hG4 _ (by omega) (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega)))]
    exact hch k hk
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := trIR_sem I hh64 (m := 0) (j := 4) (bf := bf i) (ch := F.ch i)
    (tb := tb i) (tS := ts i) (rs.map fun r ↦ (r.α, r.β)) Q s1 hG1 (by norm_num)
    (fun k hk ↦ ⟨(n5 k hk).1, by have := (n5 k hk).2.1; omega, by have := (n5 k hk).2.1; omega⟩)
    (fun k hk ↦ ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n6
    (fun k hk k' hk1 hk2 ↦ Or.inl (le_trans (hcF k hk).2 (n5 k' hk2).2.2)) l8 l9 (Or.inl n10) (by omega)
    (by omega) (by omega) (by omega) n8 hW1 hch1
  rw [← htr] at t1 t2 t3 t4 t6
  have hM0 : 2 ^ 30 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
  refine lvRun_post I i ⟨tr, gs i, scratch i, cols i, pitch i⟩ s s1 rfl hh64
    (fun x ↦ (∀ k, 1 ≤ k → k ≤ 4 → x < bf i k ∨ bf i k + bsz (htH i) 0 4 k ≤ x) ∧
      (x < tb i ∨ tb i + 2 * 4 ≤ x) ∧ (x < ts i ∨ ts i + 2 * 4 ≤ x))
    hG2 hG3 (fun x hx hlx ↦ hG4 x hx (Or.inl (by have := n9; omega))) t1 t2 t3 t4
    (fun x hx ho ↦ t6 x hx ho.1 ho.2.1 ho.2.2)
    (fun x (hx1 : cols i ≤ x) _ ↦ ⟨fun k k1 k2 ↦ Or.inr (by have := (n7 k k2 k1).2; omega), Or.inr (by omega),
      Or.inr (by omega)⟩) (show regs ≤ cols i by omega)
    (fun x hx ↦ ⟨fun k k1 k2 ↦ Or.inl (by have := (n7 k k2 k1).1; omega), Or.inl (by omega), Or.inl (by omega)⟩)
    (fun k hk ↦ by have := (n5 k hk).2.1; omega) (by norm_num) l1 l4 l2 l3 l5 l6 l7 l8 l9 n12
    (fun hL' ↦ grpsOK h5 _ hM0 (by rw [n1]; exact t2) (fun r hr ↦ hL' r (by rw [n1] at hr; exact hr))) n2 n3




theorem glueD (I : Array Word) (F : FrontA) (hF : CellsOK F) {i : ℕ} (hi : i < 3) (s : St) (hM : Inv s.M)
    (hsz : 2 ^ 30 ≤ s.M.size) {Tc' : CT E2 4} {hv : List E2}
    (hsrc : ColsRepN (2 ^ kap (i + 1) - 1 + 4) (2 * 2 ^ 4)
      (fun q x ↦ rdK s.M (cols (i + 1) + pitch (i + 1) * q + x)) Tc')
    (hhi : SclOK s.M (F.hi i) (rndH i) hv) :
    ColsRep (deg i) (fun q x ↦ rdK (semXIR I (glueIR (kap (i + 1)) 4 (rndH i) (cols (i + 1)) (pitch (i + 1))
        (F.hi i) (cols i) (pitch i)) s).M (cols i + pitch i * q + x)) (candC (kap i) Tc' hv) ∧
      (∀ x, regs ≤ x → (x < cols i ∨ cols i + 2 * pitch i ≤ x) →
        rd (semXIR I (glueIR (kap (i + 1)) 4 (rndH i) (cols (i + 1)) (pitch (i + 1)) (F.hi i) (cols i)
          (pitch i)) s).M x = rd s.M x) ∧
      Inv (semXIR I (glueIR (kap (i + 1)) 4 (rndH i) (cols (i + 1)) (pitch (i + 1)) (F.hi i) (cols i)
        (pitch i)) s).M ∧
      (semXIR I (glueIR (kap (i + 1)) 4 (rndH i) (cols (i + 1)) (pitch (i + 1)) (F.hi i) (cols i)
        (pitch i)) s).o = s.o := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := glueLay hi
  have hw0 : wB6 0 = 134217728 := rfl
  have e30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e4 : (2 : ℕ) ^ 4 = 16 := by norm_num
  have hcw : wB6 0 ≤ cols i := by interval_cases i <;> decide +kernel
  obtain ⟨hA1, hA2⟩ := hF.2.1 i hi
  obtain ⟨a1, a2, a3, a4⟩ := glueIR_cols I s hM (κ' := kap (i + 1)) (ℓ' := 4) (ℓ := rndH i)
    (colB' := cols (i + 1)) (str' := pitch (i + 1)) (hA := F.hi i) (colB := cols i) (str := pitch i)
    g1 g2 hA1 g3 g4 g5 g6 (by omega) (by omega) g8 (Or.inr (by omega)) (Tc := Tc') (hi := hv)
    (fun u i' y hy ↦ hsrc u i' (by have := bitsToNat_lt u; have := i'.isLt; omega) y
      (by have := Nat.one_le_two_pow (n := kap (i + 1)); omega)) hhi
  refine ⟨fun u i' x hx ↦ ?_, a2, a3, a4⟩
  have hx' : x < 2 ^ (4 + kap (i + 1)) + rndH i := by
    have := Nat.one_le_two_pow (n := kap i)
    simp only [deg] at hx; rw [g0] at hx this; omega
  rw [g0]
  exact a1 u i' x hx'




theorem lvRunD_0 (I : Array Word) (F : FrontA) (hF : CellsOK F) (L : LevelX)
    (hL : L = ⟨L.tr, gs 0, scratch 0, cols 0, pitch 0⟩) (s s1 : St) (hsz : 2 ^ 30 ≤ s.M.size) (G : XIR)
    (htrE : L.tr = .seq G (tr0IR 19 (wB6 0) (bf 0) (F.ch 0) (tb 0) (ts 0))) (hs1e : semXIR I G s = s1)
    (hG1 : Inv s1.M) (hG2 : s1.o = s.o) {Tc : CT E2 0}
    (hG3 : ColsRep (deg 0) (fun q x ↦ rdK s1.M (cols 0 + pitch 0 * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → (x < cols 0 ∨ cols 0 + 2 * pitch 0 ≤ x) → rd s1.M x = rd s.M x)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {rs : List (Rnd E2)}
    (hrows : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 19 ∧ (∀ p < 2 ^ 19, (row p).length = 28) ∧
      (∀ p < 2 ^ 19, c.2.2 p = List.replicate 100 0 ++ row p) ∧
      H19.wordE true 0 (0 + 7) 19 [c] = H19.wordE true 0 (0 + 7) 19 cs ∧
      ∀ p < 2 ^ 19, ∀ t < 28, rdK s.M (wB6 0 + 28 * p + t) = (row p).getD t 0)
    (hch : ChOK s.M (F.ch 0) 7 rs) :
    LvRun I 0 L s 19 (deg 0) (tb 0) (ts 0) 0 7 (nc 0) 256 0 (domE 19 (by norm_num)) rs
      (H19.mid0.word (cs.take (H19.mid0.i + 1))) Tc := by
  have htr : semXIR I L.tr s = semXIR I (tr0IR 19 (wB6 0) (bf 0) (F.ch 0) (tb 0) (ts 0)) s1 := by
    rw [htrE, semXIR_seq, hs1e]
  obtain ⟨tr, gs, B, colB, str⟩ := L
  cases hL
  have hw0 : wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have e30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e20 : (2 : ℕ) ^ 19 = 524288 := by norm_num
  have hc0 : cols 0 = 838860800 := rfl
  have hs0 : pitch 0 = 524288 := by norm_num [pitch, htH]
  have e46 : 28 * 2 ^ 19 = 14680064 := by norm_num
  obtain ⟨n1, n2, n3, -, n5, n6, -, -, -, -⟩ := num_0
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -, -, l12⟩ := layoutD (i := 0) (by norm_num)
  have hs1 : s1.M.size = s.M.size := by
    have := congrArg (fun t : St ↦ t.M.size) htr
    simp only [size_sem] at this
    exact this.symm
  have hcF : ∀ k < 7, regs ≤ F.ch 0 k ∧ F.ch 0 k + 4 ≤ wB6 0 := fun k hk ↦ hF.1 0 (by norm_num) k hk
  obtain ⟨row, c, hc1, hw, hcr, hweq, hrow⟩ := hrows
  have hrow1 : ∀ p < 2 ^ 19, ∀ t < 28, rdK s1.M (wB6 0 + 28 * p + t) = (row p).getD t 0 := fun p hp t ht ↦ by
    rw [← hrow p hp t ht]
    simp only [rdK]
    rw [hG4 _ (by omega) (Or.inl (by omega))]
  have hch1 : ∀ k < 7, rdE2 s1.M (F.ch 0 k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      rdE2 s1.M (F.ch 0 k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk ↦ by
    obtain ⟨c1, c2⟩ := hcF k hk
    rw [rdE2_of_frame (hG4 _ c1 (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega))),
      rdE2_of_frame (hG4 _ (by omega) (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega)))]
    exact hch k hk
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := tr0IR_sem I (h := 19) (by norm_num) (base := wB6 0) (bf := bf 0)
    (ch := F.ch 0) (tb := tb 0) (tS := ts 0) (rs.map fun r ↦ (r.α, r.β)) s1 hG1 (by omega)
    (by rw [e46, hw0]; norm_num) (Or.inl (by rw [e46]; exact (n1 0 (by norm_num)).2.2.1)) row hw hrow1
    (cs := [c]) rfl hc1 hcr
    (fun k hk ↦ ⟨(n1 k hk).1, by have := (n1 k hk).2.1; omega, by have := (n1 k hk).2.1; omega⟩)
    (fun k hk ↦ ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n2
    (fun k hk k' hk' ↦ Or.inl (by have := (hcF k hk).2; have := (n1 k' hk').2.2.1; omega)) l8 l9 (Or.inl n5)
    (by omega) (by omega) (by omega) (by omega) n3 hch1
  rw [hweq, ← H19.ladD_word_take cs] at t1
  rw [← htr] at t1 t2 t3 t4 t6
  have hM0 : 2 ^ 30 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
  refine lvRun_post I 0 ⟨tr, gs 0, scratch 0, cols 0, pitch 0⟩ s s1 (h := 19) rfl (by norm_num)
    (fun x ↦ (∀ k ≤ 7, x < bf 0 k ∨ bf 0 k + bsz 19 0 7 k ≤ x) ∧
      (x < tb 0 ∨ tb 0 + 2 * 7 ≤ x) ∧ (x < ts 0 ∨ ts 0 + 2 * 7 ≤ x))
    hG2 hG3 (fun x _ hlx ↦ absurd hlx (Nat.not_lt_zero x)) t1 t2 t3 t4
    (fun x hx ho ↦ t6 x hx ho.1 ho.2.1 ho.2.2)
    (fun x (hx1 : cols 0 ≤ x) _ ↦ ⟨fun k hk ↦ Or.inr (by have := (n1 k hk).2.2.2; omega), Or.inr (by omega),
      Or.inr (by omega)⟩) (show regs ≤ cols 0 by omega) (fun x hx ↦ absurd hx (Nat.not_lt_zero x))
    (fun k hk ↦ by have := (n1 k hk).2.1; omega) (by norm_num) l1 l4 l2 l3 l5 l6 l7 l8 l9 (Nat.zero_le _)
    (fun hL' ↦ grpsOK (i := 0) (by norm_num) _ hM0 t2 hL') num_0.2.2.2.2.2.2.2.1 num_0.2.2.2.2.2.2.2.2.1


#print axioms lvRun_post
#print axioms lvRunD
#print axioms glueD
#print axioms lvRunD_0
end Lvm6.X.Wide
