import Lvm6XBInd
import Subfield32Good
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueFXBDesc
import Lvm6FXBInd
import Subfield32GlueFXBLv
import Subfield32GlueXDescLv
import Subfield32GlueXDescTr
import Subfield32GlueXInd
import Lvm6XBTr0
import Subfield32GlueXBExp
import Subfield32GlueXGlueRep
import Subfield32GlueXIndChain
import Subfield32GlueXLv18

section
-- Subfield32GlueFXBInd
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XGB
open Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open Lvm6.X

theorem lvRun_post (I : Array Word) (i : ℕ) (L : LevelX) (s s1 : St) {h d tb tS J : ℕ} {nc : ℕ → ℕ}
    {nO lo : ℕ} (hh : Lvm6.XGB.ht6 i = h) (hh64 : h ≤ 64) {bf : ℕ → ℕ} {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + J)}
    {Tc : Lvm6.Subfield32.X.CT E2 0} (Out : ℕ → Prop) (hG2 : s1.o = s.o)
    (hG3 : ColsRep d (fun q x ↦ rdK s1.M (L.colB + L.str * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → x < lo → rd s1.M x = rd s.M x)
    (hT1 : Lvm6.Subfield32.X.ChainW (semXIR I L.tr s).M h hh64 0 J bf (rs.map fun r ↦ (r.α, r.β)) Q)
    (hT2 : TabW (semXIR I L.tr s).M J 0 tb tS bf J) (hT3 : Inv (semXIR I L.tr s).M)
    (hT4 : (semXIR I L.tr s).o = s1.o)
    (hT5 : ∀ x, regs ≤ x → Out x → rd (semXIR I L.tr s).M x = rd s1.M x)
    (hcolO : ∀ x, L.colB ≤ x → x < L.colB + 2 * L.str → Out x) (hcolR : regs ≤ L.colB)
    (hloO : ∀ x, x < lo → Out x) (hbf : ∀ k ≤ J, bf k < 2 ^ 64) (hJ63 : J < 63)
    (hN64 : Lvm6.XGB.ht6 i + 1 ≤ 64) (hNN : (Lvm6.XGB.ht6 i + 1) * (Lvm6.XGB.ht6 i + 1) ≤ 8 * 2 ^ Lvm6.XGB.ht6 i) (hB : regs ≤ L.B)
    (hE : fdEnd L.B (Lvm6.XGB.ht6 i) < 2 ^ 64) (hd : d + 3 ≤ 2 ^ Lvm6.XGB.ht6 i) (hcol : fdEnd L.B (Lvm6.XGB.ht6 i) ≤ L.colB)
    (hstr : 2 ^ Lvm6.XGB.ht6 i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS) (hlo : lo ≤ L.B)
    (hgs : (∀ r < J, (Lvm6.Subfield32.X.sbList (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) d tS r (Lvm6.Subfield32.X.colsL (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1)
      (Lvm6.XGB.ht6 i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
      Lvm6.Subfield32.X.GrpsOK (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str d tb tS
        (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0)
    (hJ : (L.gs.map GroupX.nr).sum = J) (hnc : nO ≤ nc J) :
    Lvm6.Subfield32.XGB.LvRun I i L s h d tb tS 0 J nc nO lo (Lvm6.Subfield32.Deployed.domE h hh64) rs Q Tc := by
  refine ⟨hh, hN64, hNN, hB, hE, hd, hcol, hstr, htb, htS, hT3, hT4.trans hG2, hgs, hJ, hnc,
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
    ((Lvm6.Subfield32.Desc.gsD i).map GroupX.nr).sum = Lvm6.XGB.rndD i ∧ 2 * 2 ^ Lvm6.XGB.rndD i ≤ Lvm6.XGB.ncD i (Lvm6.XGB.rndD i) ∧ 1 ≤ Lvm6.XGB.dD i ∧
    (∀ k ≤ Lvm6.XGB.rndD i, regs ≤ Lvm6.XGB.bfD i k ∧ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ 2 ^ 34 ∧ Lvm6.XGB.wB6 0 ≤ Lvm6.XGB.bfD i k) ∧
    (∀ k ≤ Lvm6.XGB.rndD i, ∀ k' ≤ Lvm6.XGB.rndD i, k ≠ k' → Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ Lvm6.XGB.bfD i k' ∨
      Lvm6.XGB.bfD i k' + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k' ≤ Lvm6.XGB.bfD i k) ∧
    (∀ k ≤ Lvm6.XGB.rndD i, 1 ≤ k → Lvm6.XGB.bDep ≤ Lvm6.XGB.bfD i k ∧ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ Lvm6.XGB.colBD i) ∧
    (∀ k ≤ Lvm6.XGB.rndD i, (Lvm6.XGB.tbD i + 2 * Lvm6.XGB.rndD i ≤ Lvm6.XGB.bfD i k ∨ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ Lvm6.XGB.tbD i) ∧
      (Lvm6.XGB.tSD i + 2 * Lvm6.XGB.rndD i ≤ Lvm6.XGB.bfD i k ∨ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ Lvm6.XGB.tSD i)) ∧
    Lvm6.XGB.bDep ≤ Lvm6.XGB.tbD i ∧ Lvm6.XGB.tbD i + 2 * Lvm6.XGB.rndD i ≤ Lvm6.XGB.tSD i ∧ Lvm6.XGB.tSD i + 2 * Lvm6.XGB.rndD i ≤ Lvm6.XGB.colBD i ∧ Lvm6.XGB.bDep ≤ Lvm6.XGB.BD i ∧
    Lvm6.XGB.colBD i + 2 * Lvm6.XGB.strD i ≤ 2 ^ 34 ∧ Lvm6.XGB.bfD i 0 = Lvm6.XGB.wB6 i ∧ Lvm6.XGB.wB6 i + 2 * 2 ^ (Lvm6.XGB.ht6 i + (0 + Lvm6.XGB.rndD i)) ≤ Lvm6.XGB.bDep ∧
    Lvm6.XGB.wB6 0 ≤ Lvm6.XGB.wB6 i ∧ Lvm6.XGB.rndD i < 63 := by
  interval_cases i <;> decide +kernel

theorem lvRunD (I : Array Word) (F : FrontA) (hF : Lvm6.XGB.CellsOK F) {i : ℕ} (h1 : 1 ≤ i) (h3 : i < 3) (L : LevelX)
    (hL : L = ⟨L.tr, Lvm6.Subfield32.Desc.gsD i, Lvm6.XGB.BD i, Lvm6.XGB.colBD i, Lvm6.XGB.strD i⟩) {h : ℕ} (hh : Lvm6.XGB.ht6 i = h) (hh64 : h ≤ 64)
    (s s1 : St) (hsz : 2 ^ 34 ≤ s.M.size) (G : XIR)
    (htrE : L.tr = .seq G (Lvm6.Subfield32.Desc.trIR (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) (Lvm6.XGB.bfD i) (F.ch i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i))) (hs1e : semXIR I G s = s1)
    (hG1 : Inv s1.M) (hG2 : s1.o = s.o) {Tc : Lvm6.Subfield32.X.CT E2 0}
    (hG3 : ColsRep (Lvm6.XGB.dD i) (fun q x ↦ rdK s1.M (Lvm6.XGB.colBD i + Lvm6.XGB.strD i * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → (x < Lvm6.XGB.colBD i ∨ Lvm6.XGB.colBD i + 2 * Lvm6.XGB.strD i ≤ x) → rd s1.M x = rd s.M x)
    {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + Lvm6.XGB.rndD i)}
    (hW : HoldsW s.M (Lvm6.XGB.wB6 i) h (0 + Lvm6.XGB.rndD i) Q) (hch : Lvm6.XGB.ChOK s.M (F.ch i) (Lvm6.XGB.rndD i) rs) :
    Lvm6.Subfield32.XGB.LvRun I i L s h (Lvm6.XGB.dD i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i) 0 (Lvm6.XGB.rndD i) (Lvm6.XGB.ncD i) (2 * 2 ^ Lvm6.XGB.rndD i) Lvm6.XGB.bDep (Lvm6.Subfield32.Deployed.domE h hh64) rs Q Tc := by
  subst hh
  have htr : semXIR I L.tr s = semXIR I (Lvm6.Subfield32.Desc.trIR (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) (Lvm6.XGB.bfD i) (F.ch i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i)) s1 := by
    rw [htrE, semXIR_seq, hs1e]
  obtain ⟨tr, gs, B, colB, str⟩ := L
  cases hL
  have hw0 : Lvm6.XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : Lvm6.XGB.bDep = 3800000000 := rfl
  have e32 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨n2, n3, -, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := Lvm6.Subfield32.XGB.num h1 h3
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -, -, -⟩ := Lvm6.XGB.layoutD h3
  have hs1 : s1.M.size = s.M.size := by
    have := congrArg (fun t : St ↦ t.M.size) htr
    simp only [size_sem] at this
    exact this.symm
  have hcF : ∀ k < Lvm6.XGB.rndD i, regs ≤ F.ch i k ∧ F.ch i k + 4 ≤ Lvm6.XGB.wB6 0 := fun k hk ↦ hF.1 i h3 k hk
  have hW1 : HoldsW s1.M (Lvm6.XGB.bfD i 0) (Lvm6.XGB.ht6 i) (0 + Lvm6.XGB.rndD i) Q := by
    rw [n14]
    exact hW.of_frame fun x hx1 hx2 ↦ hG4 x (by omega) (Or.inl (by omega))
  have hch1 : ∀ k < Lvm6.XGB.rndD i, rdE2 s1.M (F.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      rdE2 s1.M (F.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk ↦ by
    obtain ⟨c1, c2⟩ := hcF k hk
    rw [rdE2_of_frame (hG4 _ c1 (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega))),
      rdE2_of_frame (hG4 _ (by omega) (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega)))]
    exact hch k hk
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := Lvm6.Subfield32.X.trIR_sem I hh64 (m := 0) (j := Lvm6.XGB.rndD i) (bf := Lvm6.XGB.bfD i) (ch := F.ch i)
    (tb := Lvm6.XGB.tbD i) (tS := Lvm6.XGB.tSD i) (rs.map fun r ↦ (r.α, r.β)) Q s1 hG1 (by omega)
    (fun k hk ↦ ⟨(n5 k hk).1, by have := (n5 k hk).2.1; omega, by have := (n5 k hk).2.1; omega⟩)
    (fun k hk ↦ ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n6
    (fun k hk k' hk1 hk2 ↦ Or.inl (le_trans (hcF k hk).2 (n5 k' hk2).2.2)) l8 l9 (Or.inl n10) (by omega)
    (by omega) (by omega) (by omega) n8 hW1 hch1
  rw [← htr] at t1 t2 t3 t4 t6
  have hM0 : 2 ^ 34 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
  refine Lvm6.Subfield32.XGB.lvRun_post I i ⟨tr, Lvm6.Subfield32.Desc.gsD i, Lvm6.XGB.BD i, Lvm6.XGB.colBD i, Lvm6.XGB.strD i⟩ s s1 rfl hh64
    (fun x ↦ (∀ k, 1 ≤ k → k ≤ Lvm6.XGB.rndD i → x < Lvm6.XGB.bfD i k ∨ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ x) ∧
      (x < Lvm6.XGB.tbD i ∨ Lvm6.XGB.tbD i + 2 * Lvm6.XGB.rndD i ≤ x) ∧ (x < Lvm6.XGB.tSD i ∨ Lvm6.XGB.tSD i + 2 * Lvm6.XGB.rndD i ≤ x))
    hG2 hG3 (fun x hx hlx ↦ hG4 x hx (Or.inl (by have := n9; omega))) t1 t2 t3 t4
    (fun x hx ho ↦ t6 x hx ho.1 ho.2.1 ho.2.2)
    (fun x (hx1 : Lvm6.XGB.colBD i ≤ x) _ ↦ ⟨fun k k1 k2 ↦ Or.inr (by have := (n7 k k2 k1).2; omega), Or.inr (by omega),
      Or.inr (by omega)⟩) (show regs ≤ Lvm6.XGB.colBD i by omega)
    (fun x hx ↦ ⟨fun k k1 k2 ↦ Or.inl (by have := (n7 k k2 k1).1; omega), Or.inl (by omega), Or.inl (by omega)⟩)
    (fun k hk ↦ by have := (n5 k hk).2.1; omega) n17 l1 l4 l2 l3 l5 l6 l7 l8 l9 n12
    (fun hL' ↦ Lvm6.Subfield32.XGB.grpsOK h1 h3 _ hM0 t2 hL') n2 n3

theorem lvRun_size (I : Array Word) (Lv : ℕ → LevelX) (s₀ : St) : ∀ j, (Lvm6.Subfield32.XGB.lvRun I Lv s₀ j).M.size = s₀.M.size
  | 0 => rfl
  | j + 1 => by simp only [Lvm6.Subfield32.XGB.lvRun, size_sem]; exact Lvm6.Subfield32.XGB.lvRun_size I Lv s₀ j

theorem glueRun (I : Array Word) (F : FrontA) (hF : Lvm6.XGB.CellsOK F) {i : ℕ} (h1 : 1 ≤ i) (hi : i < 2) {h : ℕ}
    (hh : Lvm6.XGB.ht6 i = h) (hh64 : h ≤ 64) (s₀ s : St) (hA : Agree s₀ s Lvm6.XGB.bDep) (hI : Inv s.M) (hsz : 2 ^ 34 ≤ s.M.size)
    {Tc' : Lvm6.Subfield32.X.CT E2 (Lvm6.XGB.rndD (i + 1))} (hsrc : ColsRepN (2 ^ Lvm6.XGB.kapD (i + 1) - 1 + Lvm6.XGB.rndD (i + 1)) (2 * 2 ^ Lvm6.XGB.rndD (i + 1))
      (fun q x ↦ rdK s.M (Lvm6.XGB.colBD (i + 1) + Lvm6.XGB.strD (i + 1) * q + x)) Tc')
    {hv : List E2} (hhi : SclOK s₀.M (F.hi i) (Lvm6.XGB.rndD i) hv) {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + Lvm6.XGB.rndD i)}
    (hW : HoldsW s₀.M (Lvm6.XGB.wB6 i) h (0 + Lvm6.XGB.rndD i) Q) (hch : Lvm6.XGB.ChOK s₀.M (F.ch i) (Lvm6.XGB.rndD i) rs)
    (hL : Lvm6.Subfield32.Desc.LvD F i = ⟨(Lvm6.Subfield32.Desc.LvD F i).tr, Lvm6.Subfield32.Desc.gsD i, Lvm6.XGB.BD i, Lvm6.XGB.colBD i, Lvm6.XGB.strD i⟩)
    (htrE : (Lvm6.Subfield32.Desc.LvD F i).tr = .seq (glueIR (Lvm6.XGB.kapD (i + 1)) (Lvm6.XGB.rndD (i + 1)) (Lvm6.XGB.rndD i) (Lvm6.XGB.colBD (i + 1)) (Lvm6.XGB.strD (i + 1)) (F.hi i)
      (Lvm6.XGB.colBD i) (Lvm6.XGB.strD i)) (Lvm6.Subfield32.Desc.trIR (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) (Lvm6.XGB.bfD i) (F.ch i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i))) :
    Lvm6.Subfield32.XGB.LvRun I i (Lvm6.Subfield32.Desc.LvD F i) s h (Lvm6.XGB.dD i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i) 0 (Lvm6.XGB.rndD i) (Lvm6.XGB.ncD i) (2 * 2 ^ Lvm6.XGB.rndD i) Lvm6.XGB.bDep (Lvm6.Subfield32.Deployed.domE h hh64) rs Q
      (candC (Lvm6.XGB.kapD i) Tc' hv) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, n15, n16, -⟩ := Lvm6.Subfield32.XGB.num h1 (by omega)
  have hw0 : Lvm6.XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : Lvm6.XGB.bDep = 3800000000 := rfl
  have hhi' : SclOK s.M (F.hi i) (Lvm6.XGB.rndD i) hv := by
    have := hF.2.1 i hi
    exact hhi.agree hA this.1 (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := Lvm6.XGB.glueD I F hF hi s hI hsz hsrc hhi'
  subst hh
  exact Lvm6.Subfield32.XGB.lvRunD I F hF h1 (by omega) (Lvm6.Subfield32.Desc.LvD F i) hL rfl hh64 s _ hsz _ htrE rfl g3 g4 g1 g2
    (hW.of_frame fun x hx1 hx2 ↦ hA x (by omega) (by omega))
    (hch.agree hA fun k hk ↦ by have := hF.1 i (by omega) k hk; omega)

end Lvm6.Subfield32.XGB

end

section
-- Subfield32GlueXBTr0
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

open Lvm6.X

theorem tr0IRB_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) {base : ℕ} {bf ch : ℕ → ℕ} {tb tS : ℕ}
    (l : List (E2 × E2)) (s : St) (hM : Inv s.M)
    (hb : regs ≤ base) (hb2 : base + 43 * 2 ^ h < 2 ^ 64)
    (hdis0 : base + 43 * 2 ^ h ≤ bf 0 ∨ bf 0 + 128 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrow : ∀ p < 2 ^ h, ∀ t < 43, rdK s.M (base + 43 * p + t) = (row p).getD t 0)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c : ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc : cs[0]? = some c) (hc1 : c.1 = h) (hcr : ∀ p < 2 ^ h, c.2.2 p = List.replicate 21 0 ++ row p)
    (hB : ∀ k ≤ 6, regs ≤ bf k ∧ bf k + bsz h 0 6 k < 2 ^ 64 ∧ bf k + bsz h 0 6 k ≤ s.M.size)
    (hC : ∀ k < 6, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64)
    (hD : ∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → bf k + bsz h 0 6 k ≤ bf k' ∨ bf k' + bsz h 0 6 k' ≤ bf k)
    (hDC : ∀ k < 6, ∀ k' ≤ 6, ch k + 4 ≤ bf k' ∨ bf k' + bsz h 0 6 k' ≤ ch k)
    (htb : regs ≤ tb) (htS : regs ≤ tS) (hd : tb + 2 * 6 ≤ tS ∨ tS + 2 * 6 ≤ tb) (h64 : tb + 2 * 6 < 2 ^ 64)
    (h64' : tS + 2 * 6 < 2 ^ 64) (hs1 : tb + 2 * 6 ≤ s.M.size) (hs2 : tS + 2 * 6 ≤ s.M.size)
    (hDT : ∀ k ≤ 6, (tb + 2 * 6 ≤ bf k ∨ bf k + bsz h 0 6 k ≤ tb) ∧ (tS + 2 * 6 ≤ bf k ∨ bf k + bsz h 0 6 k ≤ tS))
    (hch : ∀ k < 6, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) :
    let s' := semXIR I (Lvm6.Subfield32.Desc.tr0IRB h base bf ch tb tS) s
    Lvm6.Subfield32.X.ChainW s'.M h hh 0 6 bf l (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) h cs) ∧ TabW s'.M 6 0 tb tS bf 6 ∧ Inv s'.M ∧
      s'.o = s.o ∧ s'.M.size = s.M.size ∧
      ∀ x, regs ≤ x → (∀ k ≤ 6, x < bf k ∨ bf k + bsz h 0 6 k ≤ x) →
        (x < tb ∨ tb + 2 * 6 ≤ x) → (x < tS ∨ tS + 2 * 6 ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have e0 : bsz h 0 6 0 = 128 * 2 ^ h := by
    rw [bsz, show h + (0 + 6 - 0) = h + 6 by omega, pow_add]; ring
  obtain ⟨b0, b0', b0s⟩ := hB 0 (by omega)
  rw [e0] at b0' b0s
  obtain ⟨x1, x2, x3, x4⟩ := expIRB_sem I s hM hb hb2 b0 b0' b0s hdis0
  have hW := Lvm6.Subfield32.XB.expIR_holds_wordEB I s hM hb hb2 b0 b0' b0s hdis0 row hrow hc hc1 hcr
  have z1 := size_sem I (expIRB h base (bf 0)) s
  simp only [s', Lvm6.Subfield32.Desc.tr0IRB, semXIR_seq]
  generalize semXIR I (expIRB h base (bf 0)) s = s1 at x1 x2 x3 x4 hW z1
  have hch1 : ∀ k < 6, rdE2 s1.M (ch k) = (l.getD k (0, 0)).1 ∧
      rdE2 s1.M (ch k + 2) = (l.getD k (0, 0)).2 := by
    intro k hk
    obtain ⟨c0, -⟩ := hC k hk
    have hd0 := hDC k hk 0 (by omega)
    rw [e0] at hd0
    simp only [regs] at c0
    have fr : ∀ i < 4, rd s1.M (ch k + i) = rd s.M (ch k + i) := fun i hi ↦
      x4 _ (by simp only [regs]; omega) (by omega)
    obtain ⟨e1, e2⟩ := hch k hk
    refine ⟨(rdE2_of_frame (by simpa using fr 0 (by omega)) (fr 1 (by omega))).trans e1, ?_⟩
    exact (rdE2_of_frame (fr 2 (by omega)) (by rw [Nat.add_assoc]; exact fr 3 (by omega))).trans e2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Lvm6.Subfield32.X.trIR_sem I hh (m := 0) (j := 6) (bf := bf) (ch := ch) l
    (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) h cs) s1 x1 (by omega)
    (fun k hk ↦ by obtain ⟨y1, y2, y3⟩ := hB k hk; exact ⟨y1, y2, by rw [z1]; exact y3⟩) hC hD
    (fun k hk k' _ hk' ↦ hDC k hk k' hk') htb htS hd h64 h64' (by rw [z1]; exact hs1) (by rw [z1]; exact hs2)
    hDT hW hch1
  refine ⟨a1, a2, a3, a4.trans x2, a5.trans z1, fun x hx hk h1 h2 ↦ ?_⟩
  rw [a6 x hx (fun k hk1 hk2 ↦ hk k hk2) h1 h2]
  have := hk 0 (by omega)
  rw [e0] at this
  exact x4 x hx this

end Lvm6.Subfield32.XB

end

set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open Lvm6.X

noncomputable def midB0 : MidLvS E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 23) 6 (2 ^ 22) 4 := Lvm6.Subfield32.Deployed.midB0L

theorem ladB_eq : Lvm6.Subfield32.Deployed.ladB = .mid Lvm6.Subfield32.XB.midB0 (.mid Lvm6.Subfield32.Deployed.midB1 (.fin Lvm6.Subfield32.Deployed.finB)) := rfl

theorem grpsOKB0 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 34 ≤ sz)
    (hT : TabW M₀ 6 0 (XGB.tbD 0) (XGB.tSD 0) (XGB.bfD 0) 6)
    (hL : ∀ r < 6, (Lvm6.Subfield32.X.sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) r
      (Lvm6.Subfield32.X.colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ r)).length = dB 0 + 3) :
    Lvm6.Subfield32.X.GrpsOK M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ ncB0 sz
      Lvm6.Subfield32.Desc.gsB0 0 := by
  have hbf : ∀ k ≤ 6, XGB.bfD 0 k < 2 ^ 64 := fun k hk ↦ by interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 6 → (Lvm6.Subfield32.X.sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) (r + j)
      (Lvm6.Subfield32.X.colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ (r + j))).length = dB 0 + 3 :=
    fun r j h ↦ hL (r + j) h
  simp only [Lvm6.Subfield32.Desc.gsB0, Lvm6.Subfield32.X.GrpsOK]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    refine Lvm6.Subfield32.X.grpOK_of hT hbf (by norm_num) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz)
      (by decide) (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [Lvm6.Subfield32.Desc.grpB0] at hj ⊢; omega)) <;>
    simp only [Lvm6.Subfield32.Desc.grpB0] at hj <;> interval_cases j <;> decide +kernel

theorem numB0 :
    (∀ k ≤ 6, regs ≤ XGB.bfD 0 k ∧ XGB.bfD 0 k + bsz 23 0 6 k ≤ 2 ^ 34 ∧ XGB.wB6 0 + 360710144 ≤ XGB.bfD 0 k ∧
      XGB.bfD 0 k + bsz 23 0 6 k ≤ XGB.colBD 0) ∧
    (∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → XGB.bfD 0 k + bsz 23 0 6 k ≤ XGB.bfD 0 k' ∨
      XGB.bfD 0 k' + bsz 23 0 6 k' ≤ XGB.bfD 0 k) ∧
    (∀ k ≤ 6, (XGB.tbD 0 + 2 * 6 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 23 0 6 k ≤ XGB.tbD 0) ∧
      (XGB.tSD 0 + 2 * 6 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 23 0 6 k ≤ XGB.tSD 0)) ∧
    XGB.wB6 0 + 360710144 ≤ XGB.tbD 0 ∧ XGB.tbD 0 + 2 * 6 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * 6 ≤ XGB.colBD 0 ∧
    regs ≤ XGB.wB6 0 ∧ (Lvm6.Subfield32.Desc.gsB0.map GroupX.nr).sum = 6 ∧ 86 ≤ ncB0 6 := by
  decide +kernel

theorem rep_start_0B {Tc : Lvm6.Subfield32.X.CT E2 (0 + 4)} {U : Lvm6.Whir.Tup E2 (0 + 4)} (hR : Lvm6.Subfield32.X.RepT (2 ^ 12 - 1 + 4) Tc U)
    (hi : List E2) : Lvm6.Subfield32.X.RepT (dB 0) (candC (XGB.kapD 0) Tc hi) (Lvm6.Subfield32.XB.midB0.L.cand hi U) :=
  Lvm6.Subfield32.X.rep_cand (ko := 15) (ℓ := 6) (h := 23) (κ' := 12) (ℓ' := 4) (h' := 22) (kq := 5) (t := 30) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

theorem midB0_word_take (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    Lvm6.Subfield32.XB.midB0.word (cs.take (Lvm6.Subfield32.XB.midB0.i + 1)) = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 cs := by
  funext u p
  show Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 (cs.take 1) u p = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 cs u p
  simp only [Lvm6.Subfield32.Deployed.wordE, List.getElem?_take, Nat.zero_lt_one, ite_true]

theorem lvRunD_0B (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (L : LevelX)
    (hL : L = ⟨L.tr, Lvm6.Subfield32.Desc.gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩) (s s1 : St) (hsz : 2 ^ 34 ≤ s.M.size) (G : XIR)
    (htrE : L.tr = .seq G (Lvm6.Subfield32.Desc.tr0IRB 23 (XGB.wB6 0) (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0))) (hs1e : semXIR I G s = s1)
    (hG1 : Inv s1.M) (hG2 : s1.o = s.o) {Tc : Lvm6.Subfield32.X.CT E2 0}
    (hG3 : ColsRep (dB 0) (fun q x ↦ rdK s1.M (XGB.colBD 0 + XGB.strD 0 * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → (x < XGB.colBD 0 ∨ XGB.colBD 0 + 2 * XGB.strD 0 ≤ x) → rd s1.M x = rd s.M x)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {rs : List (Rnd E2)}
    (hrows : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 23 ∧
      (∀ p < 2 ^ 23, c.2.2 p = List.replicate 21 0 ++ row p) ∧
      Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 cs ∧
      ∀ p < 2 ^ 23, ∀ t < 43, rdK s.M (XGB.wB6 0 + 43 * p + t) = (row p).getD t 0)
    (hch : XGB.ChOK s.M (F.ch 0) 6 rs) :
    Lvm6.Subfield32.XGB.LvRun I 0 L s 23 (dB 0) (XGB.tbD 0) (XGB.tSD 0) 0 6 ncB0 86 0 (Lvm6.Subfield32.Deployed.domE 23 (by norm_num)) rs
      (Lvm6.Subfield32.XB.midB0.word (cs.take (Lvm6.Subfield32.XB.midB0.i + 1))) Tc := by
  have htr : semXIR I L.tr s = semXIR I (Lvm6.Subfield32.Desc.tr0IRB 23 (XGB.wB6 0) (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0)) s1 := by
    rw [htrE, semXIR_seq, hs1e]
  obtain ⟨tr, gs, B, colB, str⟩ := L
  cases hL
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have e32 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hc0 : XGB.colBD 0 = 11000000000 := rfl
  have hs0 : XGB.strD 0 = 8388608 := by norm_num [XGB.strD, XGB.ht6]
  have e60 : 43 * 2 ^ 23 = 360710144 := by norm_num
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
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := Lvm6.Subfield32.XB.tr0IRB_sem I (h := 23) (by norm_num) (base := XGB.wB6 0) (bf := XGB.bfD 0)
    (ch := F.ch 0) (tb := XGB.tbD 0) (tS := XGB.tSD 0) (rs.map fun r ↦ (r.α, r.β)) s1 hG1 (by omega)
    (by rw [e60, hw0]; norm_num) (Or.inl (by rw [e60]; exact (n1 0 (by norm_num)).2.2.1)) row hrow1
    (cs := [c]) rfl hc1 hcr
    (fun k hk ↦ ⟨(n1 k hk).1, by have := (n1 k hk).2.1; omega, by have := (n1 k hk).2.1; omega⟩)
    (fun k hk ↦ ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n2
    (fun k hk k' hk' ↦ Or.inl (by have := (hcF k hk).2; have := (n1 k' hk').2.2.1; omega)) l8 l9 (Or.inl n5)
    (by omega) (by omega) (by omega) (by omega) n3 hch1
  rw [hweq, ← Lvm6.Subfield32.XB.midB0_word_take cs] at t1
  rw [← htr] at t1 t2 t3 t4 t6
  have hM0 : 2 ^ 34 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
  refine Lvm6.Subfield32.XGB.lvRun_post I 0 ⟨tr, Lvm6.Subfield32.Desc.gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩ s s1 (h := 23) rfl (by norm_num)
    (fun x ↦ (∀ k ≤ 6, x < XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 23 0 6 k ≤ x) ∧
      (x < XGB.tbD 0 ∨ XGB.tbD 0 + 2 * 6 ≤ x) ∧ (x < XGB.tSD 0 ∨ XGB.tSD 0 + 2 * 6 ≤ x))
    hG2 hG3 (fun x _ hlx ↦ absurd hlx (Nat.not_lt_zero x)) t1 t2 t3 t4
    (fun x hx ho ↦ t6 x hx ho.1 ho.2.1 ho.2.2)
    (fun x (hx1 : XGB.colBD 0 ≤ x) _ ↦ ⟨fun k hk ↦ Or.inr (by have := (n1 k hk).2.2.2; omega), Or.inr (by omega),
      Or.inr (by omega)⟩) (show regs ≤ XGB.colBD 0 by omega) (fun x hx ↦ absurd hx (Nat.not_lt_zero x))
    (fun k hk ↦ by have := (n1 k hk).2.1; omega) (by norm_num) l1 l4 l2 l3 l5 l6 l7 l8 l9 (Nat.zero_le _)
    (fun hL' ↦ Lvm6.Subfield32.XB.grpsOKB0 _ hM0 t2 hL') Lvm6.Subfield32.XB.numB0.2.2.2.2.2.2.2.1 Lvm6.Subfield32.XB.numB0.2.2.2.2.2.2.2.2

theorem decDB_of_rep {Tc : Lvm6.Subfield32.X.CT E2 (0 + 6)} {U : Lvm6.Whir.Tup E2 (0 + 6)} (hR : Lvm6.Subfield32.X.RepT (2 ^ 16 - 1 + 6) Tc U)
    (x : ℕ) : Lvm6.Subfield32.Deployed.plainDecDB U x =
      (Tc (fun i ↦ x.testBit (16 + i)) (bitsToNat fun i : Fin 16 ↦ x.testBit i)).re := by
  have hR' : ∀ u, U u = ∑ j : Fin (2 ^ 16 - 1 + 6 + 1), Polynomial.C (Tc u j) * (novM Lvm6.Subfield32.point j : Polynomial E2) := hR
  set u : Fin (0 + 6) → Bool := fun i ↦ x.testBit (16 + i)
  have hs : ∑ j ∈ range (2 ^ 16 + 6), Polynomial.C (Tc u j) * (novM Lvm6.Subfield32.point j : Polynomial E2) =
      ∑ j ∈ range (2 ^ 16 + 6), Polynomial.C (Tc u j) * Lvm6.Subfield32.Deployed.novelF j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Lvm6.Subfield32.X.novM_eq_novelF (F := E2) (lt_of_lt_of_le (mem_range.1 hj) (by norm_num))]
  simp only [Lvm6.Subfield32.Deployed.plainDecDB]
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Polynomial.C (Tc u j) * (novM Lvm6.Subfield32.point j : Polynomial E2))
    (2 ^ 16 - 1 + 6 + 1), show 2 ^ 16 - 1 + 6 + 1 = 2 ^ 16 + 6 by norm_num, hs,
    Lvm6.Subfield32.X.lowMsgF_sum_novelF (by norm_num) (by norm_num)]

def FinOutB (fin : XIR) (L0 : LevelX) (n₀ : ℕ) : Prop :=
  ∀ (I : Array Word) (s : St) (U : Whir.Tup E2 (0 + 6)), Lvm6.Subfield32.X.RepAt s.M L0 (2 ^ 16 - 1 + 6) n₀ U → Inv s.M →
    s.o = #[] → 2 ^ 34 ≤ s.M.size →
    Inv (semXIR I fin s).M ∧ (semXIR I fin s).o = #[] ∧ HeapHoldsB (semXIR I fin s).M (Lvm6.Subfield32.Deployed.decDB U)

theorem finOutB (F : FrontA) : Lvm6.Subfield32.XB.FinOutB finXB (Lvm6.Subfield32.Desc.LvB F 0) 86 := by
  intro I s U ⟨Tc, hR, hC⟩ hI hO hsz
  have hc0 : XGB.colBD 0 = 11000000000 := rfl
  have hs0 : XGB.strD 0 = 8388608 := by norm_num [XGB.strD, XGB.ht6]
  have hst : laneStrideB = 65536 := rfl
  have hhs : halfStrideB = 65536 := rfl
  have hcb : colB6 = 67108864 := rfl
  have hreg : regs = 256 := rfl
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e32 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  have hsrc : ∀ m < 43, regs ≤ XGB.colBD 0 + XGB.strD 0 * (2 * m) ∧
      XGB.colBD 0 + XGB.strD 0 * (2 * m) + laneStrideB < 2 ^ 64 ∧
      (XGB.colBD 0 + XGB.strD 0 * (2 * m) + laneStrideB ≤ colB6 ∨ colB6 + 43 * laneStrideB ≤ XGB.colBD 0 + XGB.strD 0 * (2 * m)) :=
    fun m hm ↦ by rw [hs0]; try omega
  obtain ⟨f1, -, f3, f4⟩ := finIRB_sem I (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) hsrc 43 (by norm_num) s hI
    (by omega)
  refine ⟨f3, f4.trans hO, fun w hw ↦ ?_⟩
  have hs : 0 < laneStrideB := by simp only [laneStrideB]; norm_num
  have hw60 : w < 43 * laneStrideB := by rw [hhs] at hw; rw [hst]; exact hw
  have hm : w / laneStrideB < 43 := (Nat.div_lt_iff_lt_mul hs).2 hw60
  have hw' : w = w / laneStrideB * laneStrideB + w % laneStrideB := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod w laneStrideB).symm
  generalize w / laneStrideB = m at hm hw'
  generalize hr' : w % laneStrideB = r at hw'
  have hr : r < laneStrideB := by rw [← hr']; exact Nat.mod_lt _ hs
  subst hw'
  rw [← Nat.add_assoc, show finXB = finIRB (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 43 from rfl, f1 m hm r hr]
  show _ = (K.lane (Lvm6.Subfield32.Deployed.decDB U (m * laneStrideB + r))).toBitVec
  let u : Fin (0 + 6) → Bool := fun i ↦ m.testBit i
  have hu : bitsToNat u = m := bitsToNat_testBit (κ := 0 + 6) (by norm_num; omega)
  have e1 : (fun i : Fin (0 + 6) ↦ (m * laneStrideB + r).testBit (16 + i)) = u := funext fun i ↦ by
    rw [show 16 + (i : ℕ) = i + 16 by omega, ← Nat.testBit_div_two_pow,
      show (m * laneStrideB + r) / 2 ^ 16 = m by rw [hst]; omega]
  have e2 : bitsToNat (fun i : Fin 16 ↦ (m * laneStrideB + r).testBit i) = r := by
    have : (fun i : Fin 16 ↦ (m * laneStrideB + r).testBit i) = fun i : Fin 16 ↦ r.testBit i := funext fun i ↦ by
      have hr' : (m * laneStrideB + r) % 2 ^ 16 = r := by rw [hst]; omega
      conv_rhs => rw [← hr']
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    rw [this]
    exact bitsToNat_testBit (by rw [hst] at hr; omega)
  have hc := hC u 0 (by rw [hu]; show 2 * m + 0 < 86; omega) r (by rw [hst] at hr; norm_num; omega)
  rw [hu, coord0_E2] at hc
  have hc2 : rdK s.M (XGB.colBD 0 + XGB.strD 0 * (2 * m) + r) = (Tc u r).re := hc
  rw [Lvm6.Subfield32.Deployed.decDB, Lvm6.Subfield32.XB.decDB_of_rep hR, e1, e2]
  exact congrArg BF64.toBitVec hc2

structure FrontHeapB (F : FrontA) (M : Mem) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs0 : List (Rnd E2)) (o0 : TailOut2 E2 Lvm6.Subfield32.XB.midB0.L.ko Lvm6.Subfield32.XB.midB0.L.t (2 ^ 23)) (rs1 : List (Rnd E2))
    (o1 : TailOut2 E2 Lvm6.Subfield32.Deployed.midB1.L.ko Lvm6.Subfield32.Deployed.midB1.L.t (2 ^ 22))
    (rs2 : List (Rnd E2)) (sc : List E2) : Prop where
  rows0 : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 23 ∧
    (∀ p < 2 ^ 23, c.2.2 p = List.replicate 21 0 ++ row p) ∧
    Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 cs ∧
    ∀ p < 2 ^ 23, ∀ t < 43, rdK M (XGB.wB6 0 + 43 * p + t) = (row p).getD t 0
  w1 : HoldsW M (XGB.wB6 1) 22 (0 + 4) (Lvm6.Subfield32.Deployed.midB1.word (cs.take (Lvm6.Subfield32.Deployed.midB1.i + 1)))
  w2 : HoldsW M (XGB.wB6 2) 21 (0 + 4) (Lvm6.Subfield32.Deployed.finB.word (cs.take (Lvm6.Subfield32.Deployed.finB.i + 1)))
  ch0 : XGB.ChOK M (F.ch 0) 6 rs0
  ch1 : XGB.ChOK M (F.ch 1) 4 rs1
  ch2 : XGB.ChOK M (F.ch 2) 4 rs2
  hi0 : SclOK M (F.hi 0) 6 o0.hi
  hi1 : SclOK M (F.hi 1) 4 o1.hi
  sc : SclOK M F.s (2 ^ 8 + 4) sc

def MachB (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 l rs0 o0 l1 → Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 → Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
    Lvm6.Subfield32.XGB.FinIn I 2 (Lv 2) b (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 0) Lvm6.Subfield32.Deployed.finB (2 * 2 ^ 4) cs rs2 sc ∧
    Lvm6.Subfield32.XGB.GlueIn I 1 (Lv 1) (Lv 2) s₀ b b (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 1) Lvm6.Subfield32.Deployed.midB1 Lvm6.Subfield32.Deployed.finB.Fv.d (2 * 2 ^ 4) (2 * 2 ^ 4) cs rs1 o1 ∧
    Lvm6.Subfield32.XGB.GlueIn I 0 (Lv 0) (Lv 1) s₀ b 0 (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 2) Lvm6.Subfield32.XB.midB0 Lvm6.Subfield32.Deployed.midB1.L.d (2 * 2 ^ 4) n₀ cs rs0 o0

theorem chainDB (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St) (cl : StackClaim6)
    (hma : cl.Multiaffine 22) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hs : OpenSemS Lvm6.Subfield32.Deployed.WtE chalE2T Lvm6.Subfield32.Deployed.ladB (Lvm6.Subfield32.Deployed.w₀B cl) cl.2 (745553 - 6) cs l) (hM : Lvm6.Subfield32.XB.MachB I Lv n₀ b s₀ cs l) :
    ∃ U : Tup E2 (0 + 6), DegLE (2 ^ 16 - 1 + 6) U ∧
      745553 - 6 ≤ (agree (Lvm6.Subfield32.Deployed.domE 23 (by norm_num)) U (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 cs)).card ∧
      Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.w₀B cl) U = cl.2 ∧ Lvm6.Subfield32.X.RepAt (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 3).M (Lv 0) (2 ^ 16 - 1 + 6) n₀ U ∧
      Inv (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 3).M ∧ (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 3).o = s₀.o := by
  have hok := Lvm6.Subfield32.Deployed.ladB_ok'
  rw [Lvm6.Subfield32.XB.ladB_eq] at hok hs
  obtain ⟨k0, k1, k2⟩ := hok
  have hw0 : Lvm6.Subfield32.XB.midB0.WOK (Lvm6.Subfield32.Deployed.w₀B cl) := ⟨rfl, Lvm6.Subfield32.Deployed.MA_w₀B cl hma⟩
  obtain ⟨rs0, a0, b0, e0, hr0, hG0, o0, c0, l1, f0, ho0, htf0, hs1⟩ := hs
  obtain ⟨rs1, a1, b1, e1, hr1, hG1, o1, c1, l2, f1, ho1, htf1, hs2⟩ := hs1
  obtain ⟨rs2, a2, b2, e2, hr2, hG2, sc, c2, d2, f2, hsc, hA2, hC2⟩ := hs2
  obtain ⟨m2, m1, m0⟩ := hM rs0 o0 l1 rs1 o1 l2 rs2 sc
    ⟨a0, c0, by rw [e0, f0], hr0, ho0⟩ ⟨a1, c1, by rw [e1, f1], hr1, ho1⟩
    ⟨a2, c2, d2, by rw [e2, f2], hr2, hsc⟩
  have hw1 := k0.hglue _ hw0 rs0 o0
  have hw2 := k1.hglue _ hw1 rs1 o1
  have g0 : Agree s₀ (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 0) b := fun _ _ _ ↦ rfl
  obtain ⟨U2, hU2, hA2', hW2, hR2, hI2, hO2, hF2⟩ := Lvm6.Subfield32.XGB.fin_step I 2 (Lv 2) (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 0) Lvm6.Subfield32.Deployed.finB k2
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ 8 - 1 + 4; norm_num) _ _ cs hw2 rs2 sc hG2 hA2 hC2 m2
  have g1 : Agree s₀ (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 1) b := g0.step hF2
  obtain ⟨U1, hU1, hA1', hW1, hR1, hI1, hO1, hF1⟩ := Lvm6.Subfield32.XGB.mid_step I 1 (Lv 1) (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 1) Lvm6.Subfield32.Deployed.midB1 _ k1
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ (11 + 1) - 1 + 4; norm_num) _ _ cs hw1 rs1 o1 hG1 htf1 U2 hU2 hA2' hW2
    (m1 U2 hR2 g1 hI2)
  have g2 : Agree s₀ (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 2) b := g1.step hF1
  obtain ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0, -⟩ := Lvm6.Subfield32.XGB.mid_step I 0 (Lv 0) (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 2) Lvm6.Subfield32.XB.midB0 _ k0
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ (15 + 1) - 1 + 6; norm_num) (Lvm6.Subfield32.Deployed.w₀B cl) cl.2 cs hw0 rs0 o0 hG0 htf0 U1 hU1 hA1'
    hW1 (m0 U1 hR1 g2 hI1)
  have e : Lvm6.Subfield32.XB.midB0.word (cs.take (Lvm6.Subfield32.XB.midB0.i + 1)) = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 23 cs := Lvm6.Subfield32.XB.midB0_word_take cs
  rw [e] at hA0'
  exact ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0.trans (hO1.trans hO2)⟩

theorem mach_ofB (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (s₀ : St) (hM : Inv s₀.M)
    (hsz : 2 ^ 34 ≤ s₀.M.size) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hH : ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
      Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 l rs0 o0 l1 → Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 → Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
      Lvm6.Subfield32.XB.FrontHeapB F s₀.M cs rs0 o0 rs1 o1 rs2 sc) :
    Lvm6.Subfield32.XB.MachB I (Lvm6.Subfield32.Desc.LvB F) 86 XGB.bDep s₀ cs l := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have H := hH rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : XGB.bDep = 3800000000 := rfl
  have e32 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hS : ∀ j, 2 ^ 34 ≤ (Lvm6.Subfield32.XGB.lvRun I (Lvm6.Subfield32.Desc.LvB F) s₀ j).M.size := fun j ↦ by rw [Lvm6.Subfield32.XGB.lvRun_size]; exact hsz
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, n15, n16, -⟩ := Lvm6.Subfield32.XGB.num (i := 2) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l12⟩ := XGB.layoutD (i := 2) (by norm_num)
    have hc2 : XGB.colBD 2 = 8100000000 := rfl
    have hs2 : XGB.strD 2 = 2097152 := by norm_num [XGB.strD, XGB.ht6]
    obtain ⟨hs1, hs2b⟩ := hF.2.2
    obtain ⟨a1, a2, a3, a4⟩ := startIR_cols I s₀ hM (κ := 8) (ℓ := 4) (sA := F.s) (colB := XGB.colBD 2)
      (str := XGB.strD 2) (by omega) hs1 (by norm_num [hs2]) (by omega) (by omega) (by omega) (Or.inr (by omega))
      H.sc
    refine ⟨XGB.tbD 2, XGB.tSD 2, XGB.ncD 2, fun _ x ↦ sc.getD x 0, Lvm6.Subfield32.XGB.rep_start_2 sc, ?_⟩
    exact Lvm6.Subfield32.XGB.lvRunD I F hF (i := 2) (by norm_num) (by norm_num) (Lvm6.Subfield32.Desc.LvB F 2) rfl rfl (by decide) s₀ _ hsz _ rfl rfl
      a3 a4 (fun u i' x hx ↦ a1 u i' x (by have : XGB.dD 2 = 2 ^ 8 - 1 + 4 := rfl; omega)) a2 H.w2 H.ch2
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    exact ⟨XGB.tbD 1, XGB.tSD 1, XGB.ncD 1, candC (XGB.kapD 1) Tc' o1.hi, Lvm6.Subfield32.XGB.rep_start_1 hR' o1.hi,
      Lvm6.Subfield32.XGB.glueRun I F hF (i := 1) (by norm_num) (by norm_num) rfl (by decide) s₀ _ hA hI (hS 1) hcols H.hi1 H.w1
        H.ch1 rfl rfl⟩
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    have hhb := (hF.2.1 0 (by norm_num)).2
    simp only [XGB.rndD] at hhb
    have hhi : SclOK (Lvm6.Subfield32.XGB.lvRun I (Lvm6.Subfield32.Desc.LvB F) s₀ 2).M (F.hi 0) 6 o0.hi :=
      H.hi0.agree hA (hF.2.1 0 (by norm_num)).1 (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := glueDB0 I F hF _ hI (hS 2) hcols hhi
    obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := H.rows0
    refine ⟨XGB.tbD 0, XGB.tSD 0, ncB0, candC (XGB.kapD 0) Tc' o0.hi, Lvm6.Subfield32.XB.rep_start_0B hR' o0.hi, ?_⟩
    exact Lvm6.Subfield32.XB.lvRunD_0B I F hF (Lvm6.Subfield32.Desc.LvB F 0) rfl _ _ (hS 2) _ rfl rfl g3 g4 g1 g2
      ⟨row, c, hc1, hcr, hweq, fun p hp t ht ↦ by
        rw [← hrow p hp t ht]; simp only [rdK]; rw [hA _ (by omega) (by omega)]⟩
      (H.ch0.agree hA fun k hk ↦ by have := hF.1 0 (by norm_num) k hk; omega)

end Lvm6.Subfield32.XB
