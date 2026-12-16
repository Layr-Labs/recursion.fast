import Lvm6FXBInd
import Subfield32Good
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueFXBDesc
import Subfield32GlueFXBLv
import Subfield32GlueXDescLv
import Subfield32GlueXDescTr
import Subfield32GlueXInd
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XGB
open Lvm6.XGB

open Lvm6.FocusWire (fillIRBC fillTabBC)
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
    (∀ k ≤ Lvm6.XGB.rndD i, regs ≤ Lvm6.XGB.bfD i k ∧ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ 2 ^ 36 ∧ Lvm6.XGB.wB6 0 ≤ Lvm6.XGB.bfD i k) ∧
    (∀ k ≤ Lvm6.XGB.rndD i, ∀ k' ≤ Lvm6.XGB.rndD i, k ≠ k' → Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ Lvm6.XGB.bfD i k' ∨
      Lvm6.XGB.bfD i k' + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k' ≤ Lvm6.XGB.bfD i k) ∧
    (∀ k ≤ Lvm6.XGB.rndD i, 1 ≤ k → Lvm6.XGB.bDep ≤ Lvm6.XGB.bfD i k ∧ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ Lvm6.XGB.colBD i) ∧
    (∀ k ≤ Lvm6.XGB.rndD i, (Lvm6.XGB.tbD i + 2 * Lvm6.XGB.rndD i ≤ Lvm6.XGB.bfD i k ∨ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ Lvm6.XGB.tbD i) ∧
      (Lvm6.XGB.tSD i + 2 * Lvm6.XGB.rndD i ≤ Lvm6.XGB.bfD i k ∨ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ Lvm6.XGB.tSD i)) ∧
    Lvm6.XGB.bDep ≤ Lvm6.XGB.tbD i ∧ Lvm6.XGB.tbD i + 2 * Lvm6.XGB.rndD i ≤ Lvm6.XGB.tSD i ∧ Lvm6.XGB.tSD i + 2 * Lvm6.XGB.rndD i ≤ Lvm6.XGB.colBD i ∧ Lvm6.XGB.bDep ≤ Lvm6.XGB.BD i ∧
    Lvm6.XGB.colBD i + 2 * Lvm6.XGB.strD i ≤ 2 ^ 36 ∧ Lvm6.XGB.bfD i 0 = Lvm6.XGB.wB6 i ∧ Lvm6.XGB.wB6 i + 2 * 2 ^ (Lvm6.XGB.ht6 i + (0 + Lvm6.XGB.rndD i)) ≤ Lvm6.XGB.bDep ∧
    Lvm6.XGB.wB6 0 ≤ Lvm6.XGB.wB6 i ∧ Lvm6.XGB.rndD i < 63 := by
  interval_cases i <;> decide +kernel

theorem lvRunD (I : Array Word) (F : FrontA) (hF : Lvm6.XGB.CellsOK F) {i : ℕ} (h1 : 1 ≤ i) (h3 : i < 3) (L : LevelX)
    (hL : L = ⟨L.tr, Lvm6.Subfield32.Desc.gsD i, Lvm6.XGB.BD i, Lvm6.XGB.colBD i, Lvm6.XGB.strD i⟩) {h : ℕ} (hh : Lvm6.XGB.ht6 i = h) (hh64 : h ≤ 64)
    (s s1 : St) (hsz : 2 ^ 36 ≤ s.M.size) (G : XIR)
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
  have hb18 : Lvm6.XGB.bDep = 5600000000 := rfl
  have e32 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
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
  have hM0 : 2 ^ 36 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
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
    (hh : Lvm6.XGB.ht6 i = h) (hh64 : h ≤ 64) (s₀ s : St) (hA : Agree s₀ s Lvm6.XGB.bDep) (hI : Inv s.M) (hsz : 2 ^ 36 ≤ s.M.size)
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
  have hb18 : Lvm6.XGB.bDep = 5600000000 := rfl
  have hhi' : SclOK s.M (F.hi i) (Lvm6.XGB.rndD i) hv := by
    have := hF.2.1 i hi
    exact hhi.agree hA this.1 (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := Lvm6.XGB.glueD I F hF hi s hI hsz hsrc hhi'
  subst hh
  exact Lvm6.Subfield32.XGB.lvRunD I F hF h1 (by omega) (Lvm6.Subfield32.Desc.LvD F i) hL rfl hh64 s _ hsz _ htrE rfl g3 g4 g1 g2
    (hW.of_frame fun x hx1 hx2 ↦ hA x (by omega) (by omega))
    (hch.agree hA fun k hk ↦ by have := hF.1 i (by omega) k hk; omega)

end Lvm6.Subfield32.XGB
