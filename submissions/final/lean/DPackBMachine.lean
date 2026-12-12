import DPackBTransition
import Lvm6XBInd
import Subfield32GlueXBClose
namespace Lvm6.Subfield32.XB.PackB
open Lvm6.XB
open Lvm6.Subfield32.XB
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm6.X
open Lvm6.Subfield32.Deployed.PackB (synMid)
open Lvm6.Subfield32.X.PackB (transition transition_sem)
private theorem buffer_limit : XGB.bfD 0 0 + 128*2^23+3<2^64 := by decide +kernel
def Lv (F : FrontA) : ℕ → LevelX
  | 0 => ⟨.seq (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0))
      (transition (XGB.ht6 0) (XGB.wB6 0) (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0)),
      Lvm6.Subfield32.Desc.gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩
  | i+1 => Lvm6.Subfield32.Desc.LvD F (i+1)
theorem level_zero (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (L : LevelX)
    (hL : L = ⟨L.tr, Lvm6.Subfield32.Desc.gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩) (s s1 : St) (hsz : 2 ^ 32 ≤ s.M.size) (G : XIR)
    (htrE : L.tr = .seq G (transition 23 (XGB.wB6 0) (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0))) (hs1e : semXIR I G s = s1)
    (hG1 : Inv s1.M) (hG2 : s1.o = s.o) {Tc : Lvm6.Subfield32.X.CT E2 0}
    (hG3 : ColsRep (dB 0) (fun q x ↦ rdK s1.M (XGB.colBD 0 + XGB.strD 0 * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → (x < XGB.colBD 0 ∨ XGB.colBD 0 + 2 * XGB.strD 0 ≤ x) → rd s1.M x = rd s.M x)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {rs : List (Rnd E2)}
    (hrows : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 23 ∧
      (∀ p < 2 ^ 23, c.2.2 p = List.replicate 21 0 ++ row p) ∧
      Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 cs ∧
      ∀ p < 2 ^ 23, ∀ t < 43, rdK s.M (XGB.wB6 0 + 43 * p + t) = (row p).getD t 0)
    (hch : XGB.ChOK s.M (F.ch 0) 6 rs) :
    Lvm6.Subfield32.XGB.LvRun I 0 L s 23 (dB 0) (XGB.tbD 0) (XGB.tSD 0) 0 6 ncB0 100 0 (Lvm6.Subfield32.Deployed.domE 23 (by norm_num)) rs
      (synMid.word (cs.take (synMid.i + 1))) Tc := by
  have htr : semXIR I L.tr s = semXIR I (transition 23 (XGB.wB6 0) (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0)) s1 := by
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
  obtain ⟨n1, n2, n3, -, n5, n6, -, -, -⟩ := Lvm6.Subfield32.XB.numB0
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
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := transition_sem I (h := 23) (by norm_num) (base := XGB.wB6 0) (bf := XGB.bfD 0)
    (ch := F.ch 0) (tb := XGB.tbD 0) (tS := XGB.tSD 0) (rs.map fun r ↦ (r.α, r.β)) s1 hG1 (by omega)
    (by rw [e46, hw0]; norm_num) (Or.inl (by rw [e46]; exact (n1 0 (by norm_num)).2.2.1)) row hrow1
    (cs := [c]) rfl hc1 hcr
    (fun k hk ↦ ⟨(n1 k hk).1, by have := (n1 k hk).2.1; omega, by have := (n1 k hk).2.1; omega⟩)
    (fun k hk ↦ ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n2
    (fun k hk k' hk' ↦ Or.inl (by have := (hcF k hk).2; have := (n1 k' hk').2.2.1; omega)) l8 l9 (Or.inl n5)
    (by omega) (by omega) (by omega) (by omega) n3 buffer_limit (fun u p ↦ Lvm6.Subfield32.Deployed.wordE_im22B _ u p) hch1
  rw [hweq, ← Lvm6.Subfield32.XB.midB0_word_take cs] at t1
  rw [← htr] at t1 t2 t3 t4 t6
  have hM0 : 2 ^ 32 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
  refine Lvm6.Subfield32.XGB.lvRun_post I 0 ⟨tr, Lvm6.Subfield32.Desc.gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩ s s1 (h := 23) rfl (by norm_num)
    (fun x ↦ (∀ k ≤ 6, x < XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 23 0 6 k ≤ x) ∧
      (x < XGB.tbD 0 ∨ XGB.tbD 0 + 2 * 6 ≤ x) ∧ (x < XGB.tSD 0 ∨ XGB.tSD 0 + 2 * 6 ≤ x))
    hG2 hG3 (fun x _ hlx ↦ absurd hlx (Nat.not_lt_zero x)) t1 t2 t3 t4
    (fun x hx ho ↦ t6 x hx ho.1 ho.2.1 ho.2.2)
    (fun x (hx1 : XGB.colBD 0 ≤ x) _ ↦ ⟨fun k hk ↦ Or.inr (by have := (n1 k hk).2.2.2; omega), Or.inr (by omega),
      Or.inr (by omega)⟩) (show regs ≤ XGB.colBD 0 by omega) (fun x hx ↦ absurd hx (Nat.not_lt_zero x))
    (fun k hk ↦ by have := (n1 k hk).2.1; omega) (by norm_num) l1 l4 l2 l3 l5 l6 l7 l8 l9 (Nat.zero_le _)
    (fun hL' ↦ Lvm6.Subfield32.XB.grpsOKB0 _ hM0 t2 hL') Lvm6.Subfield32.XB.numB0.2.2.2.2.2.2.2.1 Lvm6.Subfield32.XB.numB0.2.2.2.2.2.2.2.2


def Mach (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    Lvm6.Subfield32.X.RunMid synMid l rs0 o0 l1 → Lvm6.Subfield32.X.RunMid Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 → Lvm6.Subfield32.X.RunFin Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
    Lvm6.Subfield32.XGB.FinIn I 2 (Lv 2) b (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 0) Lvm6.Subfield32.Deployed.finB (2 * 2 ^ 5) cs rs2 sc ∧
    Lvm6.Subfield32.XGB.GlueIn I 1 (Lv 1) (Lv 2) s₀ b b (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 1) Lvm6.Subfield32.Deployed.midB1 Lvm6.Subfield32.Deployed.finB.Fv.d (2 * 2 ^ 5) (2 * 2 ^ 4) cs rs1 o1 ∧
    Lvm6.Subfield32.XGB.GlueIn I 0 (Lv 0) (Lv 1) s₀ b 0 (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 2) synMid Lvm6.Subfield32.Deployed.midB1.L.d (2 * 2 ^ 4) n₀ cs rs0 o0

theorem machine (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (s₀ : St) (hM : Inv s₀.M)
    (hsz : 2 ^ 32 ≤ s₀.M.size) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hH : ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
      Lvm6.Subfield32.X.RunMid synMid l rs0 o0 l1 → Lvm6.Subfield32.X.RunMid Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 → Lvm6.Subfield32.X.RunFin Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
      Lvm6.Subfield32.XB.FrontHeapB F s₀.M cs rs0 o0 rs1 o1 rs2 sc) :
    Mach I (Lv F) 100 XGB.bDep s₀ cs l := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have H := hH rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : XGB.bDep = 1384120320 := rfl
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hS : ∀ j, 2 ^ 32 ≤ (Lvm6.Subfield32.XGB.lvRun I (Lv F) s₀ j).M.size := fun j ↦ by rw [Lvm6.Subfield32.XGB.lvRun_size]; exact hsz
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, n15, n16, -⟩ := Lvm6.Subfield32.XGB.num (i := 2) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l12⟩ := XGB.layoutD (i := 2) (by norm_num)
    have hc2 : XGB.colBD 2 = 2839552160 := rfl
    have hs2 : XGB.strD 2 = 2097152 := by norm_num [XGB.strD, XGB.ht6]
    obtain ⟨hs1, hs2b⟩ := hF.2.2
    obtain ⟨a1, a2, a3, a4⟩ := startIR_cols I s₀ hM (κ := 8) (ℓ := 5) (sA := F.s) (colB := XGB.colBD 2)
      (str := XGB.strD 2) (by omega) hs1 (by norm_num [hs2]) (by omega) (by omega) (by omega) (Or.inr (by omega))
      H.sc
    refine ⟨XGB.tbD 2, XGB.tSD 2, XGB.ncD 2, fun _ x ↦ sc.getD x 0, Lvm6.Subfield32.XGB.rep_start_2 sc, ?_⟩
    exact Lvm6.Subfield32.XGB.lvRunD I F hF (i := 2) (by norm_num) (by norm_num) (Lv F 2) rfl rfl (by decide) s₀ _ hsz _ rfl rfl
      a3 a4 (fun u i' x hx ↦ a1 u i' x (by have : XGB.dD 2 = 2 ^ 8 - 1 + 5 := rfl; omega)) a2 H.w2 H.ch2
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    exact ⟨XGB.tbD 1, XGB.tSD 1, XGB.ncD 1, candC (XGB.kapD 1) Tc' o1.hi, Lvm6.Subfield32.XGB.rep_start_1 hR' o1.hi,
      Lvm6.Subfield32.XGB.glueRun I F hF (i := 1) (by norm_num) (by norm_num) rfl (by decide) s₀ _ hA hI (hS 1) hcols H.hi1 H.w1
        H.ch1 rfl rfl⟩
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    have hhb := (hF.2.1 0 (by norm_num)).2
    simp only [XGB.rndD] at hhb
    have hhi : SclOK (Lvm6.Subfield32.XGB.lvRun I (Lv F) s₀ 2).M (F.hi 0) 6 o0.hi :=
      H.hi0.agree hA (hF.2.1 0 (by norm_num)).1 (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := glueDB0 I F hF _ hI (hS 2) hcols hhi
    obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := H.rows0
    refine ⟨XGB.tbD 0, XGB.tSD 0, ncB0, candC (XGB.kapD 0) Tc' o0.hi, Lvm6.Subfield32.XB.rep_start_0B hR' o0.hi, ?_⟩
    exact level_zero I F hF (Lv F 0) rfl _ _ (hS 2) _ rfl rfl g3 g4 g1 g2
      ⟨row, c, hc1, hcr, hweq, fun p hp t ht ↦ by
        rw [← hrow p hp t ht]; simp only [rdK]; rw [hA _ (by omega) (by omega)]⟩
      (H.ch0.agree hA fun k hk ↦ by have := hF.1 0 (by norm_num) k hk; omega)

end Lvm6.Subfield32.XB.PackB
