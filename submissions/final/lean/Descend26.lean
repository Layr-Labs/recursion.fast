import Step26
import Full26
import Subfield32GlueFXBInd
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 4600000
namespace Wide.Priced
open Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open Lvm6.X hiding dD rndD kapD

open Lvm6.XB (dB)
def bound : ℕ := 1719664640 + shift
def stride (i : ℕ) := 2 ^ ht i
def wideLv (F : FrontA) (i : ℕ) : LevelX :=
  let tr := if i = 0 then Lvm6.Subfield32.Desc.tr0MB (Lvm6.XGB.kapD 1) 4 (cols 1) (2^23) (F.hi 0) (cols 0) (2^26) 26
    (Lvm6.XGB.wB6 0) (buff 0) (F.ch 0) (tabA 0) (statA 0) else if i=1 then
    Lvm6.Subfield32.Desc.trM (Lvm6.XGB.kapD 2) 5 4 (cols 2) (2^22) (F.hi 1) (cols 1) (2^23) 23 (buff 1) (F.ch 1) (tabA 1) (statA 1)
    else Lvm6.Subfield32.Desc.trF (Lvm6.XGB.kapD 2) 5 F.s (cols 2) (2^22) 22 (buff 2) (F.ch 2) (tabA 2) (statA 2)
  ⟨tr, groupsAt i, scratch i, cols i, stride i⟩

theorem actualLevel (i : ℕ) : levelAt i = levelX i (wideLv FDep i) := rfl
theorem small (i : ℕ) (hi : i < 3) : 4096 + dD i + 3 ≤ extra := by
  interval_cases i <;> decide +kernel
theorem layoutWide {i : ℕ} (hi : i < 3) :
    ht i + 1 ≤ 64 ∧ regs ≤ scratch i ∧ fdEnd (scratch i) (ht i) < 2 ^ 64 ∧
      (ht i + 1) * (ht i + 1) ≤ 8 * 2 ^ ht i ∧ dD i + 3 ≤ 2 ^ ht i ∧ fdEnd (scratch i) (ht i) ≤ cols i ∧
      2 ^ ht i ≤ stride i ∧ regs ≤ tabA i ∧ regs ≤ statA i ∧ tabA i + 2 * rndD i ≤ statA i ∧
      statA i + 2 * rndD i + 1 < scratch i ∧ cols i + stride i * 64 ≤ 2 ^ 35 := by
  interval_cases i <;> decide +kernel

theorem glueLayWide {i : ℕ} (hi : i < 2) :
    kapD i = rndD (i + 1) + kapD (i + 1) ∧ regs ≤ cols i ∧ regs ≤ cols (i + 1) ∧
      2 ^ (rndD (i + 1) + kapD (i + 1)) + rndD i ≤ stride i ∧ 2 ^ kapD (i + 1) ≤ stride (i + 1) ∧
      cols i + 3 * stride i < 2 ^ 64 ∧ cols (i + 1) + stride (i + 1) * (2 * 2 ^ rndD (i + 1)) < 2 ^ 64 ∧
      cols i + 2 * stride i ≤ 2 ^ 35 ∧
      (cols i + 2 * stride i ≤ cols (i + 1) ∨ cols (i + 1) + stride (i + 1) * (2 * 2 ^ rndD (i + 1)) ≤ cols i) := by
  interval_cases i <;> decide +kernel
theorem layB0 :
    ht 0 + 1 ≤ 64 ∧ regs ≤ scratch 0 ∧ fdEnd (scratch 0) (ht 0) < 2 ^ 64 ∧
      (ht 0 + 1) * (ht 0 + 1) ≤ 8 * 2 ^ ht 0 ∧ dB 0 + 3 ≤ 2 ^ ht 0 ∧
      fdEnd (scratch 0) (ht 0) ≤ cols 0 ∧ 2 ^ ht 0 ≤ stride 0 ∧ regs ≤ tabA 0 ∧ regs ≤ statA 0 ∧
      tabA 0 + 2 * 6 ≤ statA 0 ∧ statA 0 + 2 * 6 + 1 < scratch 0 ∧ cols 0 + stride 0 * 92 ≤ 2 ^ 35 := by
  decide +kernel

theorem numB0 :
    (∀ k ≤ 6, regs ≤ buff 0 k ∧ buff 0 k + bsz 26 0 6 k ≤ 2 ^ 35 ∧ Lvm6.XGB.wB6 0 + 3087007744 ≤ buff 0 k ∧
      buff 0 k + bsz 26 0 6 k ≤ cols 0) ∧
    (∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → buff 0 k + bsz 26 0 6 k ≤ buff 0 k' ∨
      buff 0 k' + bsz 26 0 6 k' ≤ buff 0 k) ∧
    (∀ k ≤ 6, (tabA 0 + 2 * 6 ≤ buff 0 k ∨ buff 0 k + bsz 26 0 6 k ≤ tabA 0) ∧
      (statA 0 + 2 * 6 ≤ buff 0 k ∨ buff 0 k + bsz 26 0 6 k ≤ statA 0)) ∧
    Lvm6.XGB.wB6 0 + 3087007744 ≤ tabA 0 ∧ tabA 0 + 2 * 6 ≤ statA 0 ∧ statA 0 + 2 * 6 ≤ cols 0 ∧
    regs ≤ Lvm6.XGB.wB6 0 ∧ ((groupsAt 0).map GroupX.nr).sum = 6 ∧ 92 ≤ Lvm6.XB.ncB0 6 := by
  decide +kernel
theorem lvRun_post (I : Array Word) (i : ℕ) (L : LevelX) (s s1 : St) {h d tb tS J : ℕ} {nc : ℕ → ℕ}
    {nO lo : ℕ} (hh : ht i = h) (hh64 : h ≤ 64) {bf : ℕ → ℕ} {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + J)}
    {Tc : Lvm6.Subfield32.X.CT E2 0} (Out : ℕ → Prop) (hG2 : s1.o = s.o)
    (hG3 : ColsRep d (fun q x ↦ rdK s1.M (L.colB + L.str * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → x < lo → rd s1.M x = rd s.M x)
    (hT1 : Lvm6.Subfield32.X.ChainW (semXIR I L.tr s).M h hh64 0 J bf (rs.map fun r ↦ (r.α, r.β)) Q)
    (hT2 : TabW (semXIR I L.tr s).M J 0 tb tS bf J) (hT3 : Inv (semXIR I L.tr s).M)
    (hT4 : (semXIR I L.tr s).o = s1.o)
    (hT5 : ∀ x, regs ≤ x → Out x → rd (semXIR I L.tr s).M x = rd s1.M x)
    (hcolO : ∀ x, L.colB ≤ x → x < L.colB + 2 * L.str → Out x) (hcolR : regs ≤ L.colB)
    (hloO : ∀ x, x < lo → Out x) (hbf : ∀ k ≤ J, bf k < 2 ^ 64) (hJ63 : J < 63)
    (hN64 : ht i + 1 ≤ 64) (hNN : (ht i + 1) * (ht i + 1) ≤ 8 * 2 ^ ht i) (hB : regs ≤ L.B)
    (hE : fdEnd L.B (ht i) < 2 ^ 64) (hd : d + 3 ≤ 2 ^ ht i) (hsmall : 4096 + d + 3 ≤ extra) (hcol : fdEnd L.B (ht i) ≤ L.colB)
    (hstr : 2 ^ ht i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS) (hlo : lo ≤ L.B)
    (hgs : (∀ r < J, (Lvm6.Subfield32.X.sbList (semXIR I L.tr s).M (ht i + 1) (ht i) d tS r (Lvm6.Subfield32.X.colsL (semXIR I L.tr s).M (ht i + 1)
      (ht i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
      GrpsOK (semXIR I L.tr s).M (ht i + 1) (ht i) L.B L.colB L.str d tb tS
        (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0)
    (hJ : (L.gs.map GroupX.nr).sum = J) (hnc : nO ≤ nc J) :
    LvRun I i L s h d tb tS 0 J nc nO lo (Lvm6.Subfield32.Deployed.domE h hh64) rs Q Tc := by
  refine ⟨hh, hN64, hNN, hB, hE, hd, hsmall, hcol, hstr, htb, htS, hT3, hT4.trans hG2, hgs, hJ, hnc,
    Lvm6.Subfield32.X.tblOK_of_chain hh64 J bf _ Q hT1 fun r hr ↦ TabW.entries hT2 hbf (by omega) hr hr, ?_, hlo,
    fun x hx hlx ↦ (hT5 x hx (hloO x hlx)).trans (hG4 x hx hlx)⟩
  intro u i' x hx
  have hu : bitsToNat u = 0 := bitsToNat_fin0 u
  have hi2 := i'.isLt
  have hc : L.str * (2 * bitsToNat u + (i' : ℕ)) + x < 2 * L.str := by
    rw [hu]; rcases (show (i' : ℕ) = 0 ∨ (i' : ℕ) = 1 by omega) with e | e <;> rw [e] <;> omega
  show wK (rd (semXIR I L.tr s).M (L.colB + L.str * (2 * bitsToNat u + i') + x)) = _
  rw [hT5 _ (by omega) (hcolO _ (by omega) (by omega))]
  exact hG3 u i' x hx

theorem num {i : ℕ} (h1 : 1 ≤ i) (h3 : i < 3) :
    ((groupsAt i).map GroupX.nr).sum = Lvm6.XGB.rndD i ∧ 2 * 2 ^ Lvm6.XGB.rndD i ≤ Lvm6.XGB.ncD i (Lvm6.XGB.rndD i) ∧ 1 ≤ Lvm6.XGB.dD i ∧
    (∀ k ≤ Lvm6.XGB.rndD i, regs ≤ buff i k ∧ buff i k + bsz (ht i) 0 (Lvm6.XGB.rndD i) k ≤ 2 ^ 35 ∧ Lvm6.XGB.wB6 0 ≤ buff i k) ∧
    (∀ k ≤ Lvm6.XGB.rndD i, ∀ k' ≤ Lvm6.XGB.rndD i, k ≠ k' → buff i k + bsz (ht i) 0 (Lvm6.XGB.rndD i) k ≤ buff i k' ∨
      buff i k' + bsz (ht i) 0 (Lvm6.XGB.rndD i) k' ≤ buff i k) ∧
    (∀ k ≤ Lvm6.XGB.rndD i, 1 ≤ k → bound ≤ buff i k ∧ buff i k + bsz (ht i) 0 (Lvm6.XGB.rndD i) k ≤ cols i) ∧
    (∀ k ≤ Lvm6.XGB.rndD i, (tabA i + 2 * Lvm6.XGB.rndD i ≤ buff i k ∨ buff i k + bsz (ht i) 0 (Lvm6.XGB.rndD i) k ≤ tabA i) ∧
      (statA i + 2 * Lvm6.XGB.rndD i ≤ buff i k ∨ buff i k + bsz (ht i) 0 (Lvm6.XGB.rndD i) k ≤ statA i)) ∧
    bound ≤ tabA i ∧ tabA i + 2 * Lvm6.XGB.rndD i ≤ statA i ∧ statA i + 2 * Lvm6.XGB.rndD i ≤ cols i ∧ bound ≤ scratch i ∧
    cols i + 2 * stride i ≤ 2 ^ 35 ∧ buff i 0 = Wide.Front.wBBwide i ∧ Wide.Front.wBBwide i + 2 * 2 ^ (ht i + (0 + Lvm6.XGB.rndD i)) ≤ bound ∧
    Lvm6.XGB.wB6 0 ≤ Wide.Front.wBBwide i ∧ Lvm6.XGB.rndD i < 63 := by
  interval_cases i <;> decide +kernel

end Wide.Priced
