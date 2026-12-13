import Init26
import Join26
import Opening26
import Ladder26
import Full26
import Subfield32GlueFXBInd
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 4600000
namespace Wide.Priced
open Lvm6
open Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open Lvm6.X hiding dD rndD kapD

structure FrontHeapB (F : FrontA) (M : Mem) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs0 : List (Rnd E2)) (o0 : TailOut2 E2 midB0.L.ko midB0.L.t (2 ^ 26)) (rs1 : List (Rnd E2))
    (o1 : TailOut2 E2 Lvm6.Subfield32.Deployed.B26.midB1.L.ko Lvm6.Subfield32.Deployed.B26.midB1.L.t (2 ^ 23))
    (rs2 : List (Rnd E2)) (sc : List E2) : Prop where
  rows0 : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 26 ∧
    (∀ p < 2 ^ 26, c.2.2 p = List.replicate 18 0 ++ row p) ∧
    Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 cs ∧
    ∀ p < 2 ^ 26, ∀ t < 46, rdK M (Lvm6.XGB.wB6 0 + 46 * p + t) = (row p).getD t 0
  w1 : HoldsW M (Wide.Front.wBBwide 1) 23 (0 + 4) (Lvm6.Subfield32.Deployed.B26.midB1.word (cs.take (Lvm6.Subfield32.Deployed.B26.midB1.i + 1)))
  w2 : HoldsW M (Wide.Front.wBBwide 2) 22 (0 + 5) (Lvm6.Subfield32.Deployed.B26.finB.word (cs.take (Lvm6.Subfield32.Deployed.B26.finB.i + 1)))
  ch0 : Lvm6.XGB.ChOK M (F.ch 0) 6 rs0
  ch1 : Lvm6.XGB.ChOK M (F.ch 1) 4 rs1
  ch2 : Lvm6.XGB.ChOK M (F.ch 2) 5 rs2
  hi0 : SclOK M (F.hi 0) 6 o0.hi
  hi1 : SclOK M (F.hi 1) 4 o1.hi
  sc : SclOK M F.s (2 ^ 8 + 5) sc

def MachB (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    RunMidS midB0 l rs0 o0 l1 → RunMidS Lvm6.Subfield32.Deployed.B26.midB1 l1 rs1 o1 l2 → RunFinS Lvm6.Subfield32.Deployed.B26.finB l2 rs2 sc →
    FinIn I 2 (Lv 2) b (lvRun I Lv s₀ 0) Lvm6.Subfield32.Deployed.B26.finB (2 * 2 ^ 5) cs rs2 sc ∧
    GlueIn I 1 (Lv 1) (Lv 2) s₀ b b (lvRun I Lv s₀ 1) Lvm6.Subfield32.Deployed.B26.midB1 Lvm6.Subfield32.Deployed.B26.finB.Fv.d (2 * 2 ^ 5) (2 * 2 ^ 4) cs rs1 o1 ∧
    GlueIn I 0 (Lv 0) (Lv 1) s₀ b 0 (lvRun I Lv s₀ 2) midB0 Lvm6.Subfield32.Deployed.B26.midB1.L.d (2 * 2 ^ 4) n₀ cs rs0 o0

theorem chainDB (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St) (cl : StackClaim6)
    (hma : cl.Multiaffine 23) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hs : OpenSemS Lvm6.Subfield32.Deployed.WtE chalE2T Lvm6.Subfield32.Deployed.B26.ladB (Lvm6.Subfield32.Deployed.B26.w₀B cl) cl.2 (3100005 - 6) cs l) (hM : MachB I Lv n₀ b s₀ cs l) :
    ∃ U : Tup E2 (0 + 6), DegLE (2 ^ 17 - 1 + 6) U ∧
      3100005 - 6 ≤ (agree (Lvm6.Subfield32.Deployed.domE 26 (by norm_num)) U (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 cs)).card ∧
      Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.B26.w₀B cl) U = cl.2 ∧ Lvm6.Subfield32.X.RepAt (lvRun I Lv s₀ 3).M (Lv 0) (2 ^ 17 - 1 + 6) n₀ U ∧
      Inv (lvRun I Lv s₀ 3).M ∧ (lvRun I Lv s₀ 3).o = s₀.o := by
  have hok := Lvm6.Subfield32.Deployed.B26.ladB_ok'
  rw [ladB_eq] at hok hs
  obtain ⟨k0, k1, k2⟩ := hok
  have hw0 : midB0.WOK (Lvm6.Subfield32.Deployed.B26.w₀B cl) := ⟨rfl, Lvm6.Subfield32.Deployed.B26.MA_w₀B cl hma⟩
  obtain ⟨rs0, a0, b0, e0, hr0, hG0, o0, c0, l1, f0, ho0, htf0, hs1⟩ := hs
  obtain ⟨rs1, a1, b1, e1, hr1, hG1, o1, c1, l2, f1, ho1, htf1, hs2⟩ := hs1
  obtain ⟨rs2, a2, b2, e2, hr2, hG2, sc, c2, d2, f2, hsc, hA2, hC2⟩ := hs2
  obtain ⟨m2, m1, m0⟩ := hM rs0 o0 l1 rs1 o1 l2 rs2 sc
    ⟨a0, c0, by rw [e0, f0], hr0, ho0⟩ ⟨a1, c1, by rw [e1, f1], hr1, ho1⟩
    ⟨a2, c2, d2, by rw [e2, f2], hr2, hsc⟩
  have hw1 := k0.hglue _ hw0 rs0 o0
  have hw2 := k1.hglue _ hw1 rs1 o1
  have g0 : Agree s₀ (lvRun I Lv s₀ 0) b := fun _ _ _ ↦ rfl
  obtain ⟨U2, hU2, hA2', hW2, hR2, hI2, hO2, hF2⟩ := fin_step I 2 (Lv 2) (lvRun I Lv s₀ 0) Lvm6.Subfield32.Deployed.B26.finB k2
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ 8 - 1 + 5; norm_num) _ _ cs hw2 rs2 sc hG2 hA2 hC2 m2
  have g1 : Agree s₀ (lvRun I Lv s₀ 1) b := g0.step hF2
  obtain ⟨U1, hU1, hA1', hW1, hR1, hI1, hO1, hF1⟩ := mid_step I 1 (Lv 1) (lvRun I Lv s₀ 1) Lvm6.Subfield32.Deployed.B26.midB1 _ k1
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ (12 + 1) - 1 + 4; norm_num) _ _ cs hw1 rs1 o1 hG1 htf1 U2 hU2 hA2' hW2
    (m1 U2 hR2 g1 hI2)
  have g2 : Agree s₀ (lvRun I Lv s₀ 2) b := g1.step hF1
  obtain ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0, -⟩ := mid_step I 0 (Lv 0) (lvRun I Lv s₀ 2) midB0 _ k0
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ (16 + 1) - 1 + 6; norm_num) (Lvm6.Subfield32.Deployed.B26.w₀B cl) cl.2 cs hw0 rs0 o0 hG0 htf0 U1 hU1 hA1'
    hW1 (m0 U1 hR1 g2 hI1)
  have e : midB0.word (cs.take (midB0.i + 1)) = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 26 cs := midB0_word_take cs
  rw [e] at hA0'
  exact ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0.trans (hO1.trans hO2)⟩

theorem mach_ofB (I : Array Word) (F : FrontA) (hF : Lvm6.XGB.CellsOK F) (s₀ : St) (hM : Inv s₀.M)
    (hsz : 2 ^ 35 ≤ s₀.M.size) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hH : ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
      RunMidS midB0 l rs0 o0 l1 → RunMidS Lvm6.Subfield32.Deployed.B26.midB1 l1 rs1 o1 l2 → RunFinS Lvm6.Subfield32.Deployed.B26.finB l2 rs2 sc →
      FrontHeapB F s₀.M cs rs0 o0 rs1 o1 rs2 sc) :
    MachB I (wideLv F) 92 bound s₀ cs l := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have H := hH rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have hw0 : Lvm6.XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : bound = 4034920448 := rfl
  have e32 : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hS : ∀ j, 2 ^ 35 ≤ (lvRun I (wideLv F) s₀ j).M.size := fun j ↦ by rw [lvRun_size]; exact hsz
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, n15, n16, -⟩ := num (i := 2) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l12⟩ := layoutWide (i := 2) (by norm_num)
    have hc2 : cols 2 = 5490352288 := rfl
    have hs2 : stride 2 = 4194304 := by decide +kernel
    obtain ⟨hs1, hs2b⟩ := hF.2.2
    obtain ⟨a1, a2, a3, a4⟩ := startIR_cols I s₀ hM (κ := 8) (ℓ := 5) (sA := F.s) (colB := cols 2)
      (str := stride 2) (by omega) hs1 (by norm_num [hs2]) (by omega) (by omega) (by omega) (Or.inr (by omega))
      H.sc
    refine ⟨tabA 2, statA 2, Lvm6.XGB.ncD 2, fun _ x ↦ sc.getD x 0, Lvm6.Subfield32.XGB.rep_start_2 sc, ?_⟩
    exact lvRunD I F hF (i := 2) (by norm_num) (by norm_num) (wideLv F 2) rfl rfl (by decide) s₀ _ hsz _ rfl rfl
      a3 a4 (fun u i' x hx ↦ a1 u i' x (by have : Lvm6.XGB.dD 2 = 2 ^ 8 - 1 + 5 := rfl; omega)) a2 H.w2 H.ch2
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    exact ⟨tabA 1, statA 1, Lvm6.XGB.ncD 1, candC (Lvm6.XGB.kapD 1) Tc' o1.hi, Lvm6.Subfield32.XGB.rep_start_1 hR' o1.hi,
      glueRun I F hF (i := 1) (by norm_num) (by norm_num) rfl (by decide) s₀ _ hA hI (hS 1) hcols H.hi1 H.w1
        H.ch1 rfl rfl⟩
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    have hhb := (hF.2.1 0 (by norm_num)).2
    simp only [Lvm6.XGB.rndD] at hhb
    have hhi : SclOK (lvRun I (wideLv F) s₀ 2).M (F.hi 0) 6 o0.hi :=
      H.hi0.agree hA (hF.2.1 0 (by norm_num)).1 (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := glueWide I F hF (i := 0) (by norm_num) _ hI (hS 2) hcols hhi
    obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := H.rows0
    refine ⟨tabA 0, statA 0, ncB0, candC (Lvm6.XGB.kapD 0) Tc' o0.hi, Lvm6.Subfield32.XB.rep_start_0B hR' o0.hi, ?_⟩
    exact lvRunD_0B I F hF (wideLv F 0) rfl _ _ (hS 2) _ rfl rfl g3 g4 g1 g2
      ⟨row, c, hc1, hcr, hweq, fun p hp t ht ↦ by
        rw [← hrow p hp t ht]; simp only [rdK]; rw [hA _ (by omega) (by omega)]⟩
      (H.ch0.agree hA fun k hk ↦ by have := hF.1 0 (by norm_num) k hk; omega)

end Wide.Priced
