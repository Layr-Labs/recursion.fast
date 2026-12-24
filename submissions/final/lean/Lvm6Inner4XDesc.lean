-- Shared 2-level 64-bit `K` WHIR descent (`ht = [22, 20]`, `fold = [7, 5]`, `κ = [14, 9]`) +
-- 3-mode output (`Leaf4` `b = 0`, Step-2 `Pure4` `b = 1`, Steps-3..15 `Pure4` `b = 2`) for `VInner4` (`0x02`).
-- Zero legacy 3L / P17 / Pure-Leaf_16 imports!
import Lvm6Inner4XFront
import Lvm6Inner4Node
import Lvm6Inner4Out
import PackedBundle0250
import PackedBundle0123
import PackedBundle0208
import BipartiteBridge

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace Lvm6.Inner4Ary.XDesc

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Phases
  Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Out
  Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Q (decode6)
open Lvm6.BipBridge (notStateHit_of_notFullBad)
open scoped ENNReal

attribute [local irreducible] entryK storeM

/-! ## 1. Height-Parametric Level Descent (`levelX4`, `LvRun4`, `fin_step4`, `mid_step4`) -/

/-- Height-parametric level descent (`h = 22` at level 0, `h = 20` at level 1). -/
def levelX4 (h : ℕ) (L : LevelX) : XIR :=
  .seq L.tr (.seq (.blk [.const rRd 0]) (groupsX (h + 1) h L.B L.colB L.str L.gs))

theorem levelX4_sem (I : Array Word) (h : ℕ) (L : LevelX) (M₀ : Mem) (Ss : ℕ → List ℕ) (ys : ℕ → ℕ → ℕ → BF64)
    (Q : ℕ → St → Prop) (hN64 : h + 1 ≤ 64) (hB : regs ≤ L.B) (hcol : fdEnd L.B h ≤ L.colB)
    (hstr : 2 ^ h ≤ L.str) (hQ : ∀ j, HeapPred (Q j)) (s : St)
    (htr : Inv (semXIR I L.tr s).M ∧ Q 0 (semXIR I L.tr s) ∧
      (∀ x, regs ≤ x → x < L.B → rd (semXIR I L.tr s).M x = rd M₀ x))
    (hgs : GroupsSem I (h + 1) h L.B L.colB L.str M₀ Ss ys Q (semXIR I L.tr s).M.size L.gs 0) :
    Q (L.gs.map GroupX.nr).sum (semXIR I (levelX4 h L) s) ∧ Inv (semXIR I (levelX4 h L) s).M ∧
      (semXIR I (levelX4 h L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (levelX4 h L) s).M x = rd M₀ x := by
  obtain ⟨t1, t2, t3⟩ := htr
  rw [levelX4, semXIR_seq, semXIR_seq]
  generalize semXIR I L.tr s = s1 at t1 t2 t3 hgs
  have hs := t1.1; simp only [regs] at hs
  have w0 : WF (.blk [.const rRd 0]) := by simp +decide [WF, Prim.dst, rRd]
  have hM0 := inv_sem I w0 t1
  have z0 := size_sem I (.blk [.const rRd 0]) s1
  have v0 : rd (semXIR I (.blk [.const rRd 0]) s1).M rRd = toWord 0 := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rRd]; omega)]; rfl
  have k0 : ∀ x, regs ≤ x → rd (semXIR I (.blk [.const rRd 0]) s1).M x = rd s1.M x := fun x hx ↦
    rd_blk_of_not_dst I _ s1 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact
      (ne_of_regs hx (by decide)).symm)
  have q0 : Q 0 (semXIR I (.blk [.const rRd 0]) s1) := hQ 0 s1 _ z0 rfl k0 t2
  have o0 : (semXIR I (.blk [.const rRd 0]) s1).o = s1.o := rfl
  generalize semXIR I (.blk [.const rRd 0]) s1 = s2 at hM0 z0 v0 k0 q0 o0
  obtain ⟨b1, b2, b3, -, -, b6⟩ := groupsX_sem I M₀ Ss ys Q (Nat.le_refl _) hN64 hB hcol hstr hQ L.gs 0 s2
    (by rw [z0]; exact hgs) hM0 q0 v0 (fun x hx hxB ↦ by rw [k0 x hx, t3 x hx hxB])
  rw [Nat.zero_add] at b1
  exact ⟨b1, b2, b3.trans o0, b6⟩

theorem levelX4_cols (I : Array Word) (h : ℕ) (L : LevelX) (s : St) {d tb tS : ℕ} (nc : ℕ → ℕ)
    (hN64 : h + 1 ≤ 64) (hB : regs ≤ L.B) (hE : fdEnd L.B h < 2 ^ 64)
    (hNN : (h + 1) * (h + 1) ≤ 8 * 2 ^ h) (hd : d + 3 ≤ 2 ^ h) (hcol : fdEnd L.B h ≤ L.colB)
    (hstr : 2 ^ h ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (htr : Inv (semXIR I L.tr s).M)
    (hgs : GrpsOK (semXIR I L.tr s).M (h + 1) h L.B L.colB L.str d tb tS
      (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0) :
    let M₀ := (semXIR I L.tr s).M
    QL M₀ (h + 1) h L.B L.colB L.str d tb tS (fun q x ↦ rdK M₀ (L.colB + L.str * q + x)) nc
        (L.gs.map GroupX.nr).sum (semXIR I (levelX4 h L) s) ∧ Inv (semXIR I (levelX4 h L) s).M ∧
      (semXIR I (levelX4 h L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (levelX4 h L) s).M x = rd M₀ x := by
  intro M₀
  have hc : regs ≤ L.colB := le_trans hB (le_trans (by simp only [fdEnd]; omega) hcol)
  exact levelX4_sem I h L M₀ _ _ (QL M₀ (h + 1) h L.B L.colB L.str d tb tS
      (fun q x ↦ rdK M₀ (L.colB + L.str * q + x)) nc) hN64 hB hcol hstr
    (fun j ↦ heapPred_QL M₀ _ nc hc j) s
    ⟨htr, ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl⟩
    (groupsSem_L I M₀ _ nc (by omega) (by omega) (by omega) hB hE hNN hd hcol hstr htb htS L.gs 0 hgs)

theorem levelX4_back (I : Array Word) (h : ℕ) (L : LevelX) (s : St) {d tb tS m J : ℕ} (nc : ℕ → ℕ)
    {dom : Fin (2 ^ h) ↪ E2} (hdom : ∀ j, dom j = algebraMap BF64 E2 (ptK j))
    (hN64 : h + 1 ≤ 64) (hB : regs ≤ L.B) (hE : fdEnd L.B h < 2 ^ 64)
    (hNN : (h + 1) * (h + 1) ≤ 8 * 2 ^ h) (hd : d + 3 ≤ 2 ^ h) (hcol : fdEnd L.B h ≤ L.colB)
    (hstr : 2 ^ h ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (htr : Inv (semXIR I L.tr s).M)
    (hlay : (∀ r < J, (sbList (semXIR I L.tr s).M (h + 1) h d tS r (colsL (semXIR I L.tr s).M (h + 1)
      h d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
      GrpsOK (semXIR I L.tr s).M (h + 1) h L.B L.colB L.str d tb tS
        (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0)
    (hJ : (L.gs.map GroupX.nr).sum = J)
    (rs : List (Rnd E2)) (Q : Wd E2 (2 ^ h) (m + J))
    (hT : TblOK (semXIR I L.tr s).M h tb tS dom m J (rs.map fun r ↦ (r.α, r.β)) Q)
    {Ar : ℕ → ℕ} {t : ℕ} {W : Tup E2 (m + J) →ₗ[E2] E2} {σ : E2} {a : ℕ}
    (hG : GoodRs dom Ar d J t rs Q W σ) (hch : ∀ s, t ≤ s → s + 1 < t + J → Ar s ≤ Ar (s + 1) - 1)
    (ha : 0 < J → a ≤ Ar t - 1) (h3 : ∀ s, t ≤ s → s < t + J → d + 3 ≤ Ar s)
    {Tc : CT E2 m} {P : Tup E2 m}
    (hC : ColsRep d (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) Tc)
    (hR : RepT d Tc P) (hP : DegLE d P) (hA : aOut Ar a t J ≤ (agree dom P (foldsQ dom J rs Q)).card)
    (hW : foldsW J rs W P = foldsC J rs σ) :
    ∃ (T : Tup E2 (m + J)) (Tc' : CT E2 (m + J)), RepT d Tc' T ∧ DegLE d T ∧ a ≤ (agree dom T Q).card ∧
      W T = σ ∧ ColsRepN d (nc J) (fun q x ↦ rdK (semXIR I (levelX4 h L) s).M (L.colB + L.str * q + x)) Tc' ∧
      Inv (semXIR I (levelX4 h L) s).M ∧ (semXIR I (levelX4 h L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (levelX4 h L) s).M x = rd (semXIR I L.tr s).M x := by
  have hd1 : d + 1 ≤ 2 ^ h := by omega
  have hlens := lens_back (M₀ := (semXIR I L.tr s).M) (N := h + 1) (tb := tb) (tS := tS) le_rfl hN64 hd1 hdom
    (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) J t rs Q W σ a hG hch ha h3 Tc P hR hP hA hW
    hT hC
  have hgs := hlay hlens
  obtain ⟨hQL, hI, hO, hF⟩ := levelX4_cols I h L s nc hN64 hB hE hNN hd hcol hstr htb htS htr hgs
  obtain ⟨T, hRT, hTd, hTa, hTW⟩ := roundsBackD basisE2 (N := h + 1) le_rfl hN64 hd1 hdom J t rs Q W σ a
    hG hch ha h3 Tc P hR hP hA hW
  have hcols := colsL_descD (M₀ := (semXIR I L.tr s).M) (N := h + 1) (by omega) hN64 hd1
    (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) J _ Q Tc hT hC
  refine ⟨T, _, hRT, hTd, hTa, hTW, fun u k hq x hx ↦ ?_, hI, hO, hF⟩
  rw [hJ] at hQL
  rw [← hcols u k x hx]
  exact hQL.1 _ hq x hx

structure LvRun4 (I : Array Word) (h : ℕ) (L : LevelX) (s : St) (d tb tS m J : ℕ) (nc : ℕ → ℕ) (nO lo : ℕ)
    (dom : Fin (2 ^ h) ↪ E2) (rs : List (Rnd E2)) (Q : Wd E2 (2 ^ h) (m + J)) (Tc : CT E2 m) : Prop where
  hN64 : h + 1 ≤ 64
  hNN : (h + 1) * (h + 1) ≤ 8 * 2 ^ h
  hB : regs ≤ L.B
  hE : fdEnd L.B h < 2 ^ 64
  hd : d + 3 ≤ 2 ^ h
  hcol : fdEnd L.B h ≤ L.colB
  hstr : 2 ^ h ≤ L.str
  htb : regs ≤ tb
  htS : regs ≤ tS
  htr : Inv (semXIR I L.tr s).M
  hO : (semXIR I L.tr s).o = s.o
  hlay : (∀ r < J, (sbList (semXIR I L.tr s).M (h + 1) h d tS r (colsL (semXIR I L.tr s).M (h + 1)
      h d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
    GrpsOK (semXIR I L.tr s).M (h + 1) h L.B L.colB L.str d tb tS
      (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0
  hJ : (L.gs.map GroupX.nr).sum = J
  hnc : nO ≤ nc J
  hT : TblOK (semXIR I L.tr s).M h tb tS dom m J (rs.map fun r ↦ (r.α, r.β)) Q
  hC : ColsRep d (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) Tc
  hlo : lo ≤ L.B
  hfr : ∀ x, regs ≤ x → x < lo → rd (semXIR I L.tr s).M x = rd s.M x

theorem levelX4_run (I : Array Word) (h : ℕ) (L : LevelX) (s : St) {d tb tS m J : ℕ} {nc : ℕ → ℕ} {nO lo : ℕ}
    {dom : Fin (2 ^ h) ↪ E2} (hdom : ∀ j, dom j = algebraMap BF64 E2 (ptK j)) {rs : List (Rnd E2)}
    {Q : Wd E2 (2 ^ h) (m + J)} {Tc : CT E2 m} (H : LvRun4 I h L s d tb tS m J nc nO lo dom rs Q Tc)
    {Ar : ℕ → ℕ} {t : ℕ} {W : Tup E2 (m + J) →ₗ[E2] E2} {σ : E2} {a : ℕ}
    (hG : GoodRs dom Ar d J t rs Q W σ) (hch : ∀ s, t ≤ s → s + 1 < t + J → Ar s ≤ Ar (s + 1) - 1)
    (ha : 0 < J → a ≤ Ar t - 1) (h3 : ∀ s, t ≤ s → s < t + J → d + 3 ≤ Ar s) {P : Tup E2 m}
    (hR : RepT d Tc P) (hP : DegLE d P) (hA : aOut Ar a t J ≤ (agree dom P (foldsQ dom J rs Q)).card)
    (hW : foldsW J rs W P = foldsC J rs σ) :
    ∃ T : Tup E2 (m + J), DegLE d T ∧ a ≤ (agree dom T Q).card ∧ W T = σ ∧
      RepAt (semXIR I (levelX4 h L) s).M L d nO T ∧ Inv (semXIR I (levelX4 h L) s).M ∧
      (semXIR I (levelX4 h L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (levelX4 h L) s).M x = rd s.M x := by
  obtain ⟨T, Tc', h1, h2, h3', h4, h5, h6, h7, h8⟩ := levelX4_back I h L s nc hdom H.hN64 H.hB H.hE H.hNN H.hd
    H.hcol H.hstr H.htb H.htS H.htr H.hlay H.hJ rs Q H.hT hG hch ha h3 H.hC hR hP hA hW
  exact ⟨T, h2, h3', h4, ⟨Tc', h1, h5.mono H.hnc⟩, h6, h7.trans H.hO, fun x hx hlo ↦
    (h8 x hx (lt_of_lt_of_le hlo H.hlo)).trans (H.hfr x hx hlo)⟩

theorem lvRun4_post (I : Array Word) (h : ℕ) (L : LevelX) (s s1 : St) {d tb tS J : ℕ} {nc : ℕ → ℕ}
    {nO lo : ℕ} (hh64 : h ≤ 64) {bf : ℕ → ℕ} {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + J)}
    {Tc : CT E2 0} (Out : ℕ → Prop) (hG2 : s1.o = s.o)
    (hG3 : ColsRep d (fun q x ↦ rdK s1.M (L.colB + L.str * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → x < lo → rd s1.M x = rd s.M x)
    (hT1 : ChainW (semXIR I L.tr s).M h hh64 0 J bf (rs.map fun r ↦ (r.α, r.β)) Q)
    (hT2 : TabW (semXIR I L.tr s).M J 0 tb tS bf J) (hT3 : Inv (semXIR I L.tr s).M)
    (hT4 : (semXIR I L.tr s).o = s1.o)
    (hT5 : ∀ x, regs ≤ x → Out x → rd (semXIR I L.tr s).M x = rd s1.M x)
    (hcolO : ∀ x, L.colB ≤ x → x < L.colB + 2 * L.str → Out x) (hcolR : regs ≤ L.colB)
    (hloO : ∀ x, x < lo → Out x) (hbf : ∀ k ≤ J, bf k < 2 ^ 64) (hJ63 : J < 63)
    (hN64 : h + 1 ≤ 64) (hNN : (h + 1) * (h + 1) ≤ 8 * 2 ^ h) (hB : regs ≤ L.B)
    (hE : fdEnd L.B h < 2 ^ 64) (hd : d + 3 ≤ 2 ^ h) (hcol : fdEnd L.B h ≤ L.colB)
    (hstr : 2 ^ h ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS) (hlo : lo ≤ L.B)
    (hgs : (∀ r < J, (sbList (semXIR I L.tr s).M (h + 1) h d tS r (colsL (semXIR I L.tr s).M (h + 1)
      h d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
      GrpsOK (semXIR I L.tr s).M (h + 1) h L.B L.colB L.str d tb tS
        (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0)
    (hJ : (L.gs.map GroupX.nr).sum = J) (hnc : nO ≤ nc J) :
    LvRun4 I h L s d tb tS 0 J nc nO lo (domE h hh64) rs Q Tc := by
  refine ⟨hN64, hNN, hB, hE, hd, hcol, hstr, htb, htS, hT3, hT4.trans hG2, hgs, hJ, hnc,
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

theorem fin_step4 {WI : WtIface E2} (I : Array Word) (L : LevelX) (s : St)
    {h ℓ nO lo : ℕ} (V : FinLvS E2 WI (2 ^ h) ℓ) {a : ℕ}
    (hchain : ∀ s, V.t₀ ≤ s → s + 1 < V.t₀ + ℓ → (V.par s).A ≤ (V.par (s + 1)).A - 1)
    (ha : 0 < ℓ → a ≤ (V.par V.t₀).A - 1)
    (h3 : ∀ t, V.t₀ ≤ t → t < V.t₀ + ℓ → V.Fv.d + 3 ≤ (V.par t).A)
    (hdom : ∀ j, V.Fv.dom j = algebraMap BF64 E2 (ptK j))
    (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (hw : V.WOK w)
    (rs : List (Rnd E2)) (sc : List E2)
    (hG : GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (V.word (cs.take (V.i + 1))) (WI.den w) σ)
    (hA : aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ ≤
      (agree V.Fv.dom (V.Fv.fpoly sc) (foldsQ V.Fv.dom ℓ rs (V.word (cs.take (V.i + 1))))).card)
    (hC : V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly sc) = foldsC ℓ rs σ)
    (hM : ∃ tb tS nc Tc, RepT V.Fv.d Tc (V.Fv.fpoly sc) ∧
      LvRun4 I h L s V.Fv.d tb tS 0 ℓ nc nO lo V.Fv.dom rs (V.word (cs.take (V.i + 1))) Tc) :
    ∃ U : Tup E2 (0 + ℓ), DegLE V.Fv.d U ∧ a ≤ (agree V.Fv.dom U (V.word (cs.take (V.i + 1)))).card ∧
      WI.den w U = σ ∧ RepAt (semXIR I (levelX4 h L) s).M L V.Fv.d nO U ∧ Inv (semXIR I (levelX4 h L) s).M ∧
      (semXIR I (levelX4 h L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (levelX4 h L) s).M x = rd s.M x := by
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  have hC' := hC hw
  rw [den_wFolds] at hC'
  exact levelX4_run I h L s hdom H hG hchain ha h3 hR (V.Fv.fdeg sc) hA hC'

theorem mid_step4 {WI : WtIface E2} (I : Array Word) (L : LevelX) (s : St)
    {h ℓ n' ℓ' nO lo : ℕ} (M : MidLvS E2 WI (2 ^ h) ℓ n' ℓ') (rest : LadS E2 WI n' ℓ') {a : ℕ}
    (hchain : ∀ s, M.t₀ ≤ s → s + 1 < M.t₀ + ℓ → (M.par s).A ≤ (M.par (s + 1)).A - 1)
    (ha : 0 < ℓ → a ≤ (M.par M.t₀).A - 1)
    (h3 : ∀ t, M.t₀ ≤ t → t < M.t₀ + ℓ → M.L.d + 3 ≤ (M.par t).A)
    (hi' : rest.i = M.i + 1) (hdom' : rest.dom = M.L.dom') (hd' : rest.d = M.L.d')
    (hWH : ∀ w, M.WOK w → ∀ rs hi, WI.den (wFolds WI ℓ rs w) (M.L.hp hi) = 0)
    (den_wGlue : ∀ w, M.WOK w → ∀ rs (o : TailOut2 E2 M.L.ko M.L.t (2 ^ h)),
      WI.den (M.wGlue (wFolds WI ℓ rs w) o) = glued2 M.L (WI.den (wFolds WI ℓ rs w)) o.z o.z' o.lam o.ps)
    (hdom : ∀ j, M.L.dom j = algebraMap BF64 E2 (ptK j))
    (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (hw : M.WOK w)
    (rs : List (Rnd E2)) (o : TailOut2 E2 M.L.ko M.L.t (2 ^ h))
    (hG : GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ)
    (htf : TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o)
    (U : Tup E2 (0 + ℓ')) (hU : DegLE rest.d U)
    (hUa : M.A' ≤ (agree rest.dom U (rest.word (cs.take (rest.i + 1)))).card)
    (hUw : WI.den (M.wGlue (wFolds WI ℓ rs w) o) U = gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)
    (hM : ∃ tb tS nc Tc, RepT M.L.d Tc (M.L.cand o.hi U) ∧
      LvRun4 I h L s M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc) :
    ∃ U₀ : Tup E2 (0 + ℓ), DegLE M.L.d U₀ ∧ a ≤ (agree M.L.dom U₀ (M.word (cs.take (M.i + 1)))).card ∧
      WI.den w U₀ = σ ∧ RepAt (semXIR I (levelX4 h L) s).M L M.L.d nO U₀ ∧ Inv (semXIR I (levelX4 h L) s).M ∧
      (semXIR I (levelX4 h L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (levelX4 h L) s).M x = rd s.M x := by
  obtain ⟨-, htb⟩ := htf
  rw [den_wGlue w hw rs o] at hUw
  have hi : rest.i + 1 = M.i + 2 := by rw [hi']
  rw [hi, hdom'] at hUa
  rw [hd'] at hU
  obtain ⟨hq0, hA⟩ := htb U ((mem_tupleList _ _ _ _ _).mpr ⟨hU, hUa⟩) hUw
  have hWc : WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi U) = foldsC ℓ rs σ := by
    rw [TailIface.cand, map_add, hWH w hw rs o.hi, add_zero]; exact hq0
  rw [den_wFolds] at hWc
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  exact levelX4_run I h L s hdom H hG hchain ha h3 hR (M.L.cand_deg U o.hi hU) hA hWc

/-! ## 2. Level-0 64-bit `K → E2` Expansion (`expIRPure4` 98-lane & `expIRLeaf4` 96-lane Tree96) -/

/-- Generic `K`-lane reverse copy inner loop: copies `M[A], M[A-1], ..., M[A-(K-1)]` to `D, D+2, ..., D+2(K-1)`. -/
def expInnerK (K : ℕ) : XIR :=
  .seq (sIR [.cst xN2 (toWord K)]) (.loopK xC2 xN2 (toWord K) expIn)

theorem wf_expInnerK (K : ℕ) : WF (expInnerK K) := by
  refine ⟨wf_sIR _ (by simp +decide [SOp.Ok, regs, xN2]), ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · simp +decide [expIn, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, xS, xD, xV, xC2, cTmp]
  · exact ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xV, xS]), by simp only [WF]; decide,
      wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xS, xD, x2, cOne])⟩

theorem noLoopT_expInnerK (K : ℕ) : NoLoopT (expInnerK K) := by
  simp [expInnerK, expIn, NoLoopT, noLoopT_sIR]

theorem hasOut_expInnerK (K : ℕ) : hasOut (expInnerK K) = false := by
  simp [expInnerK, expIn, hasOut, hasOut_sIR]

theorem outs_expInnerK (K t : ℕ) : outs (expInnerK K) t = 0 := by
  simp [expInnerK, expIn, outs, outs_sIR]

private theorem sizeIR_zeroIR (n dst : ℕ) : sizeIR (zeroIR n dst) ≤ 30 := by
  simp [zeroIR, zeroBody, sizeIR, blkSteps]

theorem sizeIR_expInnerK (K : ℕ) : sizeIR (expInnerK K) ≤ 50 := by
  simp [expInnerK, expIn, sizeIR, sizeIR_sIR, sSize]

theorem cost_expInnerK (K t : ℕ) (hK : K < 2 ^ 64) : cost (expInnerK K) t = 12 + 17 * K := by
  simp [expInnerK, expIn, cost, cost_sIR, sCost, toNat_toWord hK]; ring

theorem expInnerK_nw (K : ℕ) : ¬ Writes (expInnerK K) xC1 := by
  simp +decide [expInnerK, expIn, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, xN2, xS, xD, xV, xC1, xC2, cTmp]

theorem expInnerK_sem (I : Array Word) (K : ℕ) (hK64 : K < 2 ^ 64) (s : St) (hM : Inv s.M) {A D : ℕ}
    (hS : rd s.M xS = toWord A) (hD : rd s.M xD = toWord D) (h2 : rd s.M x2 = toWord 2)
    (hA : A < 2 ^ 64) (hAr : regs + K ≤ A + 1) (hDr : regs ≤ D) (hD2 : D + 2 * K < 2 ^ 64)
    (hDs : D + 2 * K ≤ s.M.size) (hdis : A < D ∨ D + 2 * K + K ≤ A + 1) :
    let s' := semXIR I (expInnerK K) s
    Inv s'.M ∧ s'.M.size = s.M.size ∧ rd s'.M xS = toWord (A - K) ∧ rd s'.M xD = toWord (D + 2 * K) ∧
      rd s'.M x92 = rd s.M x92 ∧ rd s'.M x36 = rd s.M x36 ∧ rd s'.M x2 = rd s.M x2 ∧
      (∀ k < K, rd s'.M (D + 2 * k) = rd s.M (A - k)) ∧
      ∀ x, regs ≤ x → (x < D ∨ D + 2 * K ≤ x ∨ (x - D) % 2 = 1) → rd s'.M x = rd s.M x := by
  intro s'
  simp only [s', expInnerK, semXIR_seq]
  obtain ⟨b1, b2, b3, -⟩ := sIR_sem I (rd s.M) [.cst xN2 (toWord K)] s (rd s.M) hM
    (by simp +decide [SOp.Ok, regs, xN2]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by simp [sLd, SOp.LdOk])
  have zb := size_sIR I [.cst xN2 (toWord K)] s
  have hN : rd (semXIR I (sIR [.cst xN2 (toWord K)]) s).M xN2 = toWord K := by
    rw [b1 _ (trkB (by decide) (by decide))]; simp [sRun, SOp.step]
  have n1 : ∀ r, Trk r → r ≠ xN2 → rd (semXIR I (sIR [.cst xN2 (toWord K)]) s).M r = rd s.M r := fun r hr hne ↦ by
    rw [b1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
  have hS1 : rd (semXIR I (sIR [.cst xN2 (toWord K)]) s).M xS = toWord A := (n1 _ (trkB (by decide) (by decide)) (by decide)).trans hS
  have hD1 : rd (semXIR I (sIR [.cst xN2 (toWord K)]) s).M xD = toWord D := (n1 _ (trkB (by decide) (by decide)) (by decide)).trans hD
  have h21 : rd (semXIR I (sIR [.cst xN2 (toWord K)]) s).M x2 = toWord 2 := (n1 _ (trkB (by decide) (by decide)) (by decide)).trans h2
  have h92_1 : rd (semXIR I (sIR [.cst xN2 (toWord K)]) s).M x92 = rd s.M x92 := n1 _ (trkB (by decide) (by decide)) (by decide)
  have h36_1 : rd (semXIR I (sIR [.cst xN2 (toWord K)]) s).M x36 = rd s.M x36 := n1 _ (trkB (by decide) (by decide)) (by decide)
  generalize semXIR I (sIR [.cst xN2 (toWord K)]) s = s0 at b2 b3 zb hN hS1 hD1 h21 h92_1 h36_1
  simp only [regs] at hAr hDr
  let P : ℕ → St → Prop := fun k t ↦ Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (A - k) ∧
    rd t.M xD = toWord (D + 2 * k) ∧ rd t.M x92 = rd s.M x92 ∧ rd t.M x36 = rd s.M x36 ∧ rd t.M x2 = rd s.M x2 ∧
    (∀ k' < k, rd t.M (D + 2 * k') = rd s.M (A - k')) ∧
    ∀ x, regs ≤ x → (x < D ∨ D + 2 * k ≤ x ∨ (x - D) % 2 = 1) → rd t.M x = rd s.M x
  have hE0 : ∀ i, i ≠ xC2 → i ≠ cTmp → rd (entryK xC2 xN2 (toWord K) s0.M) i = rd s0.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK xC2 xN2 (toWord K) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK b3 (by decide), by simp only [size_entryK, zb], ?_, ?_, ?_, ?_, ?_,
      fun k hk ↦ absurd hk (Nat.not_lt_zero _), fun x hx _ ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), hS1, Nat.sub_zero]
    · rw [hE0 _ (by decide) (by decide), hD1, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), h92_1]
    · rw [hE0 _ (by decide) (by decide), h36_1]
    · rw [hE0 _ (by decide) (by decide), h21, h2]
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [xC2]; omega) (by simp only [cTmp]; omega), b2 x (by simp only [regs]; omega)]
  have hstep : ∀ k t, k < K → P k t → P (k + 1) (decS xC2 (semXIR I expIn t)) := by
    rintro k t hk ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have ht := i1.1; simp only [regs] at ht
    obtain ⟨pa0, pa1⟩ := expA_run (rd t.M) (rd t.M) (A := A - k) i3 (by omega) (by simp only [regs]; omega)
    rw [expIn, semXIR_seq]
    obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd t.M) [.ld xV xS] t (rd t.M) i1 (by simp +decide [SOp.Ok, Trk, regs, xV, xS])
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) pa0
    have z1 := size_sIR I [.ld xV xS] t
    generalize semXIR I (sIR [.ld xV xS]) t = t1 at a1 a2 a3 z1
    have nA : ∀ r, Trk r → r ≠ xV → rd t1.M r = rd t.M r := fun r hr h ↦ by
      rw [a1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
    rw [semXIR_seq]
    obtain ⟨c1, c2, hM2⟩ := store_sem I t1 a3 (p := xD) (v := xV) (x := D + 2 * k) (by decide) (by decide)
      ((nA _ (trkB (by decide) (by decide)) (by decide)).trans i4) (by simp only [regs]; omega) (by omega)
      (by rw [z1, i2]; omega)
    have z2 := size_sem I (.store xD xV) t1
    generalize semXIR I (.store xD xV) t1 = t2 at c1 c2 hM2 z2
    have r2 : ∀ r, Trk r → r ≠ xV → rd t2.M r = rd t.M r := fun r hr h ↦ by
      have := hr.1; simp only [regs] at this
      rw [c2 r (by omega) (by rcases hr.2 with h' | h' <;> simp only [cTmp] <;> omega), nA r hr h]
    obtain ⟨pb0, pb1, pb2⟩ := expB_run (rd t2.M) (rd t2.M) (A := A - k) (D := D + 2 * k)
      ((r2 _ (trkB (by decide) (by decide)) (by decide)).trans i3)
      ((r2 _ (trkB (by decide) (by decide)) (by decide)).trans i4)
      (((r2 _ (trkB (by decide) (by decide)) (by decide)).trans i7).trans h2)
      (hM2.2 0 (by decide)) (by omega) (by omega)
    obtain ⟨e1, e2, e3, -⟩ := sIR_sem I (rd t2.M) [.op .sub xS xS cOne, .op .add xD xD x2] t2 (rd t2.M) hM2
      (by simp +decide [SOp.Ok, Trk, regs, xS, xD, x2, cOne]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) pb0
    have z3 := size_sIR I [.op .sub xS xS cOne, .op .add xD xD x2] t2
    generalize semXIR I (sIR [.op .sub xS xS cOne, .op .add xD xD x2]) t2 = t3 at e1 e2 e3 z3
    have hd : ∀ x, x ≠ xC2 → rd (decS xC2 t3).M x = rd t3.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have nB : ∀ r, Trk r → r ≠ xS → r ≠ xD → rd t3.M r = rd t2.M r := fun r hr h1 h2 ↦ by
      rw [e1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
    have hH : ∀ x, regs ≤ x → x ≠ D + 2 * k → rd (decS xC2 t3).M x = rd t.M x := fun x hx hx' ↦ by
      simp only [regs] at hx
      rw [hd x (by simp only [xC2]; omega), e2 x (by simp only [regs]; omega),
        c2 x hx' (by simp only [cTmp]; omega), a2 x (by simp only [regs]; omega)]
    have v0 : rd (decS xC2 t3).M (D + 2 * k) = rd s.M (A - k) := by
      rw [hd _ (by simp only [xC2]; omega), e2 _ (by simp only [regs]; omega), c1,
        a1 _ (trkB (by decide) (by decide)), pa1, i9 _ (by simp only [regs]; omega) (by omega)]
    refine ⟨inv_decS e3 (by decide), by rw [size_decS, z3, z2, z1, i2], ?_, ?_, ?_, ?_, ?_, fun k' hk' ↦ ?_,
      fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), pb1]; congr 1
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), pb2]; congr 1
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide), i5]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide), i6]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide), i7]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
      · rw [hH _ (by simp only [regs]; omega) (by omega), i8 k' hk']
      · exact v0
    · rw [hH x hx (by omega), i9 x hx (by omega)]
  exact loopK_run I expIn P s0 b3 (c := xC2) (n := xN2) (K := K) (by decide) (by decide) (by decide) hN hK64 h0 hstep

/-- Pure4 (`98`-lane contiguous) level-0 expansion (`2^h` positions × `98` K-words → `128` E2 lanes = `256` words/pos). -/
def expOutPure4 : XIR :=
  .seq (expInnerK 98) (sIR [.op .add xS xS x92, .op .add xD xD x36])

def expPrePure4 (h base buf : ℕ) : List SOp :=
  [.cst xS (toWord (base + 97)), .cst xD (toWord buf), .cst x2 (toWord 2),
   .cst x92 (toWord 196), .cst x36 (toWord 60), .cst xN1 (toWord (2 ^ h))]

def expIRPure4 (h base buf : ℕ) : XIR :=
  .seq (zeroIR (256 * 2 ^ h) buf) (.seq (sIR (expPrePure4 h base buf)) (.loopK xC1 xN1 (toWord (2 ^ h)) expOutPure4))

theorem wf_expIRPure4 (h base buf : ℕ) : WF (expIRPure4 h base buf) := by
  refine ⟨wf_zeroIR .., wf_sIR _ (by simp +decide [expPrePure4, SOp.Ok, regs, xS, xD, x2, x92, x36, xN1]),
    ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · exact not_or.mpr ⟨expInnerK_nw 98, by simp +decide [Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, xS, xD, x92, x36, xC1, cTmp]⟩
  · exact ⟨wf_expInnerK 98, wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xS, x92, xD, x36])⟩

theorem noLoopT_expIRPure4 (h base buf : ℕ) : NoLoopT (expIRPure4 h base buf) :=
  ⟨noLoopT_zeroIR .., noLoopT_sIR _, noLoopT_expInnerK 98, noLoopT_sIR _⟩

theorem outs_expIRPure4 (h base buf t : ℕ) : outs (expIRPure4 h base buf) t = 0 := by
  simp [expIRPure4, expOutPure4, outs, outs_zeroIR, outs_sIR, outs_expInnerK]

theorem sizeIR_expIRPure4 (h base buf : ℕ) : sizeIR (expIRPure4 h base buf) ≤ 200 := by
  have h1 := sizeIR_zeroIR (256 * 2 ^ h) buf
  have h2 := sizeIR_expInnerK 98
  simp only [expIRPure4, expOutPure4, expPrePure4, sizeIR, sizeIR_sIR, sSize]
  omega

theorem cost_expIRPure4 (h base buf t : ℕ) (hh : 256 * 2 ^ h < 2 ^ 64) :
    cost (expIRPure4 h base buf) t ≤ 40 + 4500 * 2 ^ h := by
  have h1 : 2 ^ h < 2 ^ 64 := by omega
  simp only [expIRPure4, expOutPure4, expPrePure4, cost, cost_zeroIR _ _ t hh, cost_sIR, sCost,
    cost_expInnerK 98 t (by decide), toNat_toWord h1]
  omega

private theorem expStep2_run (H f : ℕ → Word) {A D dS dD : ℕ} (hS : f xS = toWord A) (hD : f xD = toWord D)
    (h92 : f x92 = toWord dS) (h36 : f x36 = toWord dD) :
    sLd H [.op .add xS xS x92, .op .add xD xD x36] f ∧
      sRun H [.op .add xS xS x92, .op .add xD xD x36] f xS = toWord (A + dS) ∧
      sRun H [.op .add xS xS x92, .op .add xD xD x36] f xD = toWord (D + dD) := by
  replace hS : f 190 = toWord A := hS
  replace hD : f 191 = toWord D := hD
  replace h92 : f 194 = toWord dS := h92
  replace h36 : f 195 = toWord dD := h36
  refine ⟨by simp [sLd, SOp.LdOk], ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xS, xD, x92, x36, hS, hD, h92, h36, add_toWord]

theorem expIRPure4_sem (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs + 1 ≤ base)
    (hb2 : base + 98 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 256 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 256 * 2 ^ h ≤ s.M.size) (hdis : base + 98 * 2 ^ h ≤ buf ∨ buf + 256 * 2 ^ h ≤ base) :
    let s' := semXIR I (expIRPure4 h base buf) s
    Inv s'.M ∧ s'.o = s.o ∧
      (∀ p < 2 ^ h, ∀ k < 128,
        rd s'.M (buf + 2 * (128 * p + k)) = (if k < 98 then rd s.M (base + 98 * p + 97 - k) else 0) ∧
        rd s'.M (buf + 2 * (128 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have hs := hM.1; have hH : 2 ^ h < 2 ^ 64 := by omega
  simp only [regs] at hb hbuf hs
  have ho : s'.o = s.o := sem_o I _ s (by simp [expIRPure4, expOutPure4, hasOut, hasOut_sIR, hasOut_expInnerK, zeroIR, zeroBody])
  suffices H : Inv s'.M ∧
      (∀ p < 2 ^ h, ∀ k < 128,
        rd s'.M (buf + 2 * (128 * p + k)) = (if k < 98 then rd s.M (base + 98 * p + 97 - k) else 0) ∧
        rd s'.M (buf + 2 * (128 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x from
    ⟨H.1, ho, H.2.1, H.2.2⟩
  simp only [s', expIRPure4, semXIR_seq]
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s hM (n := 256 * 2 ^ h) (dst := buf) (by omega)
    (by simp only [regs]; omega) hbuf2 hsz
  have z1 := size_sem I (zeroIR (256 * 2 ^ h) buf) s
  generalize semXIR I (zeroIR (256 * 2 ^ h) buf) s = s1 at c1 c2 c3 z1
  have hpre : sLd (rd s1.M) (expPrePure4 h base buf) (rd s1.M) ∧
      sRun (rd s1.M) (expPrePure4 h base buf) (rd s1.M) xS = toWord (base + 97) ∧
      sRun (rd s1.M) (expPrePure4 h base buf) (rd s1.M) xD = toWord buf ∧
      sRun (rd s1.M) (expPrePure4 h base buf) (rd s1.M) x2 = toWord 2 ∧
      sRun (rd s1.M) (expPrePure4 h base buf) (rd s1.M) x92 = toWord 196 ∧
      sRun (rd s1.M) (expPrePure4 h base buf) (rd s1.M) x36 = toWord 60 ∧
      sRun (rd s1.M) (expPrePure4 h base buf) (rd s1.M) xN1 = toWord (2 ^ h) := by
    refine ⟨by simp [expPrePure4, sLd, SOp.LdOk], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [↓reduceIte, Nat.reduceEqDiff, expPrePure4, sRun, SOp.step, Function.update_apply, xS, xD, x2, x92, x36, xN1]
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s1.M) (expPrePure4 h base buf) s1 (rd s1.M) c3
    (by simp +decide [expPrePure4, SOp.Ok, regs, xS, xD, x2, x92, x36, xN1]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hpre.1
  have z2 := size_sIR I (expPrePure4 h base buf) s1
  have q1 := (a1 xS (trkB (by decide) (by decide))).trans hpre.2.1
  have q2 := (a1 xD (trkB (by decide) (by decide))).trans hpre.2.2.1
  have q3 := (a1 x2 (trkB (by decide) (by decide))).trans hpre.2.2.2.1
  have q4 := (a1 x92 (trkB (by decide) (by decide))).trans hpre.2.2.2.2.1
  have q5 := (a1 x36 (trkB (by decide) (by decide))).trans hpre.2.2.2.2.2.1
  have q6 := (a1 xN1 (trkB (by decide) (by decide))).trans hpre.2.2.2.2.2.2
  generalize semXIR I (sIR (expPrePure4 h base buf)) s1 = s0 at a2 a3 z2 q1 q2 q3 q4 q5 q6
  have hS0 : ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * 2 ^ h ≤ x) → rd s0.M x = rd s.M x := fun x hx hx' ↦ by
    rw [a2 x hx, c2 x hx hx']
  have hZ0 : ∀ j < 256 * 2 ^ h, rd s0.M (buf + j) = 0 := fun j hj ↦ by
    rw [a2 _ (by simp only [regs]; omega), c1 j hj]
  let Q : ℕ → St → Prop := fun p t ↦ Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (base + 98 * p + 97) ∧
    rd t.M xD = toWord (buf + 256 * p) ∧ rd t.M x2 = toWord 2 ∧ rd t.M x92 = toWord 196 ∧ rd t.M x36 = toWord 60 ∧
    (∀ p' < p, ∀ k < 128, rd t.M (buf + 256 * p' + 2 * k) = (if k < 98 then rd s.M (base + 98 * p' + 97 - k) else 0) ∧
      rd t.M (buf + 256 * p' + 2 * k + 1) = 0) ∧
    ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * p ≤ x) → rd t.M x = rd s0.M x
  have hE0 : ∀ i, i ≠ xC1 → i ≠ cTmp → rd (entryK xC1 xN1 (toWord (2 ^ h)) s0.M) i = rd s0.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : Q 0 ⟨entryK xC1 xN1 (toWord (2 ^ h)) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK a3 (by decide), by simp only [size_entryK, z2, z1], ?_, ?_, ?_, ?_, ?_,
      fun p' hp' ↦ absurd hp' (Nat.not_lt_zero _), fun x hx _ ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), q1, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), q2, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), q3]
    · rw [hE0 _ (by decide) (by decide), q4]
    · rw [hE0 _ (by decide) (by decide), q5]
    · simp only [regs] at hx; rw [hE0 _ (by simp only [xC1]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ p t, p < 2 ^ h → Q p t → Q (p + 1) (decS xC1 (semXIR I expOutPure4 t)) := by
    rintro p t hp ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have ht := i1.1; simp only [regs] at ht
    rw [expOutPure4, semXIR_seq]
    have hp1 : 98 * p + 98 ≤ 98 * 2 ^ h := by omega
    have hp2 : 256 * p + 256 ≤ 256 * 2 ^ h := by omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := expInnerK_sem I 98 (by decide) t i1
      (A := base + 98 * p + 97) (D := buf + 256 * p) i3 i4 i5 (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expInnerK 98) t = t2 at g1 g2 g3 g4 g5 g6 g7 g8 g9
    obtain ⟨e0, e1, e2⟩ := expStep2_run (rd t2.M) (rd t2.M) g3 g4 (g5.trans i6) (g6.trans i7)
    obtain ⟨d1, d2, d3, -⟩ := sIR_sem I (rd t2.M) [.op .add xS xS x92, .op .add xD xD x36] t2 (rd t2.M) g1
      (by simp +decide [SOp.Ok, Trk, regs, xS, xD, x92, x36]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) e0
    have z4 := size_sIR I [.op .add xS xS x92, .op .add xD xD x36] t2
    generalize semXIR I (sIR [.op .add xS xS x92, .op .add xD xD x36]) t2 = t3 at d1 d2 d3 z4
    have hd : ∀ x, x ≠ xC1 → rd (decS xC1 t3).M x = rd t3.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have nC : ∀ r, Trk r → r ≠ xS → r ≠ xD → rd t3.M r = rd t2.M r := fun r hr h1 h2 ↦ by
      rw [d1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
    have hT : ∀ x, regs ≤ x → rd (decS xC1 t3).M x = rd t2.M x := fun x hx ↦ by
      simp only [regs] at hx; rw [hd x (by simp only [xC1]; omega), d2 x (by simp only [regs]; omega)]
    refine ⟨inv_decS d3 (by decide), by rw [size_decS, z4, g2, i2], ?_, ?_, ?_, ?_, ?_,
      fun p' hp' k hk ↦ ?_, fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), d1 _ (trkB (by decide) (by decide)), e1]; congr 1; omega
    · exact (hd _ (by decide)).trans ((d1 _ (trkB (by decide) (by decide))).trans (e2.trans (congrArg toWord (by omega))))
    · rw [hd _ (by decide), nC _ (trkB (by decide) (by decide)) (by decide) (by decide), g7, i5]
    · rw [hd _ (by decide), nC _ (trkB (by decide) (by decide)) (by decide) (by decide), g5, i6]
    · rw [hd _ (by decide), nC _ (trkB (by decide) (by decide)) (by decide) (by decide), g6, i7]
    · rw [hT _ (by simp only [regs]; omega), hT _ (by simp only [regs]; omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp' with hp' | hpeq
      · rw [g9 _ (by simp only [regs]; omega) (Or.inl (by omega)),
          g9 _ (by simp only [regs]; omega) (Or.inl (by omega))]
        exact i8 p' hp' k hk
      · rw [hpeq]
        constructor
        · by_cases hk98 : k < 98
          · rw [ite_eq_left hk98, g8 k hk98, i9 _ (by simp only [regs]; omega) (by omega),
              hS0 _ (by simp only [regs]; omega) (by omega)]
          · rw [ite_eq_right hk98, g9 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
              i9 _ (by simp only [regs]; omega) (Or.inr (by omega)),
              show buf + 256 * p + 2 * k = buf + (256 * p + 2 * k) by omega, hZ0 _ (by omega)]
        · rw [g9 _ (by simp only [regs]; omega) (Or.inr (Or.inr (by omega))),
            i9 _ (by simp only [regs]; omega) (Or.inr (by omega)),
            show buf + 256 * p + 2 * k + 1 = buf + (256 * p + 2 * k + 1) by omega, hZ0 _ (by omega)]
    · rw [hT x hx, g9 x hx (by omega), i9 x hx (by omega)]
  obtain ⟨f1, -, -, -, -, -, -, f8, f9⟩ := loopK_run I expOutPure4 Q s0 a3 (c := xC1) (n := xN1) (K := 2 ^ h)
    (by decide) (by decide) (by decide) q6 hH h0 hstep
  refine ⟨f1, fun p hp k hk ↦ ?_, fun x hx hx' ↦ (f9 x hx hx').trans (hS0 x hx hx')⟩
  rw [show buf + 2 * (128 * p + k) = buf + 256 * p + 2 * k by ring]
  exact f8 p hp k hk

/-- Leaf4 (`96`-lane `Tree96` sparse) level-0 expansion (`2^h` positions × `96` K-words → `128` E2 lanes = `256` words/pos).
Layout: lanes `0..63` = `row[95..32]`, lanes `64+16q+r` (`q < 4, r < 8`) = `row[31-(8q+r)]`, lanes `64+16q+8..15` = `0`. -/
def expChunk8 : XIR := .seq (expInnerK 8) (sIR [.op .add xD xD x36])

def expOutLeaf4 : XIR :=
  .seq (expInnerK 64)
  (.seq expChunk8
  (.seq expChunk8
  (.seq expChunk8
  (.seq expChunk8
        (sIR [.op .add xS xS x92])))))

def expPreLeaf4 (h base buf : ℕ) : List SOp :=
  [.cst xS (toWord (base + 95)), .cst xD (toWord buf), .cst x2 (toWord 2),
   .cst x92 (toWord 192), .cst x36 (toWord 16), .cst xN1 (toWord (2 ^ h))]

def expIRLeaf4 (h base buf : ℕ) : XIR :=
  .seq (zeroIR (256 * 2 ^ h) buf) (.seq (sIR (expPreLeaf4 h base buf)) (.loopK xC1 xN1 (toWord (2 ^ h)) expOutLeaf4))

theorem wf_expChunk8 : WF expChunk8 :=
  ⟨wf_expInnerK 8, wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xD, x36])⟩

theorem expChunk8_nw : ¬ Writes expChunk8 xC1 :=
  not_or.mpr ⟨expInnerK_nw 8, by simp +decide [Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, xD, x36, xC1, cTmp]⟩

theorem wf_expIRLeaf4 (h base buf : ℕ) : WF (expIRLeaf4 h base buf) := by
  refine ⟨wf_zeroIR .., wf_sIR _ (by simp +decide [expPreLeaf4, SOp.Ok, regs, xS, xD, x2, x92, x36, xN1]),
    ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · exact not_or.mpr ⟨expInnerK_nw 64, not_or.mpr ⟨expChunk8_nw, not_or.mpr ⟨expChunk8_nw, not_or.mpr ⟨expChunk8_nw,
      not_or.mpr ⟨expChunk8_nw, by simp +decide [Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, xS, x92, xC1, cTmp]⟩⟩⟩⟩⟩
  · exact ⟨wf_expInnerK 64, wf_expChunk8, wf_expChunk8, wf_expChunk8, wf_expChunk8,
      wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, xS, x92])⟩

theorem noLoopT_expIRLeaf4 (h base buf : ℕ) : NoLoopT (expIRLeaf4 h base buf) :=
  ⟨noLoopT_zeroIR .., noLoopT_sIR _, noLoopT_expInnerK 64,
   ⟨noLoopT_expInnerK 8, noLoopT_sIR _⟩, ⟨noLoopT_expInnerK 8, noLoopT_sIR _⟩,
   ⟨noLoopT_expInnerK 8, noLoopT_sIR _⟩, ⟨noLoopT_expInnerK 8, noLoopT_sIR _⟩, noLoopT_sIR _⟩

theorem outs_expIRLeaf4 (h base buf t : ℕ) : outs (expIRLeaf4 h base buf) t = 0 := by
  simp [expIRLeaf4, expOutLeaf4, expChunk8, outs, outs_zeroIR, outs_sIR, outs_expInnerK]

theorem sizeIR_expIRLeaf4 (h base buf : ℕ) : sizeIR (expIRLeaf4 h base buf) ≤ 350 := by
  have h1 := sizeIR_zeroIR (256 * 2 ^ h) buf
  have h2 := sizeIR_expInnerK 64
  have h3 := sizeIR_expInnerK 8
  simp only [expIRLeaf4, expOutLeaf4, expChunk8, expPreLeaf4, sizeIR, sizeIR_sIR, sSize]
  omega

theorem cost_expIRLeaf4 (h base buf t : ℕ) (hh : 256 * 2 ^ h < 2 ^ 64) :
    cost (expIRLeaf4 h base buf) t ≤ 40 + 4500 * 2 ^ h := by
  have h1 : 2 ^ h < 2 ^ 64 := by omega
  simp only [expIRLeaf4, expOutLeaf4, expChunk8, expPreLeaf4, cost, cost_zeroIR _ _ t hh, cost_sIR, sCost,
    cost_expInnerK 64 t (by decide), cost_expInnerK 8 t (by decide), toNat_toWord h1]
  omega

private theorem expChunk8_sem (I : Array Word) (s : St) (hM : Inv s.M) {A D : ℕ}
    (hS : rd s.M xS = toWord A) (hD : rd s.M xD = toWord D) (h2 : rd s.M x2 = toWord 2)
    (h36 : rd s.M x36 = toWord 16) (hA : A < 2 ^ 64) (hAr : regs + 8 ≤ A + 1)
    (hDr : regs ≤ D) (hD2 : D + 32 < 2 ^ 64) (hDs : D + 32 ≤ s.M.size)
    (hdis : A < D ∨ D + 24 ≤ A + 1) :
    let s' := semXIR I expChunk8 s
    Inv s'.M ∧ s'.M.size = s.M.size ∧ rd s'.M xS = toWord (A - 8) ∧ rd s'.M xD = toWord (D + 32) ∧
      rd s'.M x92 = rd s.M x92 ∧ rd s'.M x36 = toWord 16 ∧ rd s'.M x2 = toWord 2 ∧
      (∀ k < 8, rd s'.M (D + 2 * k) = rd s.M (A - k)) ∧
      ∀ x, regs ≤ x → (x < D ∨ D + 16 ≤ x ∨ (x - D) % 2 = 1) → rd s'.M x = rd s.M x := by
  intro s'
  simp only [s', expChunk8, semXIR_seq]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := expInnerK_sem I 8 (by decide) s hM hS hD h2 hA hAr hDr
    (by omega) (by omega) (by omega)
  generalize semXIR I (expInnerK 8) s = t1 at g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hstep : sLd (rd t1.M) [.op .add xD xD x36] (rd t1.M) ∧
      sRun (rd t1.M) [.op .add xD xD x36] (rd t1.M) xD = toWord (D + 32) := by
    have hD1 : rd t1.M 191 = toWord (D + 16) := g4
    have h36' : rd t1.M 195 = toWord 16 := g6.trans h36
    refine ⟨by simp [sLd, SOp.LdOk], ?_⟩
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xD, x36, hD1, h36', add_toWord]
  obtain ⟨d1, d2, d3, -⟩ := sIR_sem I (rd t1.M) [.op .add xD xD x36] t1 (rd t1.M) g1
    (by simp +decide [SOp.Ok, Trk, regs, xD, x36]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hstep.1
  have zd := size_sIR I [.op .add xD xD x36] t1
  have nD : ∀ r, Trk r → r ≠ xD → rd (semXIR I (sIR [.op .add xD xD x36]) t1).M r = rd t1.M r := fun r hr hne ↦ by
    rw [d1 r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
  refine ⟨d3, zd.trans g2, (nD _ (trkB (by decide) (by decide)) (by decide)).trans g3,
    (d1 _ (trkB (by decide) (by decide))).trans hstep.2,
    (nD _ (trkB (by decide) (by decide)) (by decide)).trans g5,
    ((nD _ (trkB (by decide) (by decide)) (by decide)).trans g6).trans h36,
    ((nD _ (trkB (by decide) (by decide)) (by decide)).trans g7).trans h2,
    fun k hk => by rw [d2 _ (by simp only [regs] at hDr ⊢; omega), g8 k hk],
    fun x hx hx' => by rw [d2 x hx, g9 x hx hx']⟩

theorem expIRLeaf4_sem (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs + 1 ≤ base)
    (hb2 : base + 96 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 256 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 256 * 2 ^ h ≤ s.M.size) (hdis : base + 96 * 2 ^ h ≤ buf ∨ buf + 256 * 2 ^ h ≤ base) :
    let s' := semXIR I (expIRLeaf4 h base buf) s
    Inv s'.M ∧ s'.o = s.o ∧
      (∀ p < 2 ^ h, ∀ k < 128,
        rd s'.M (buf + 2 * (128 * p + k)) =
          (match leaf4LaneIdx k with | some idx => rd s.M (base + 96 * p + (95 - idx)) | none => 0) ∧
        rd s'.M (buf + 2 * (128 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have hs := hM.1; have hH : 2 ^ h < 2 ^ 64 := by omega
  simp only [regs] at hb hbuf hs
  have ho : s'.o = s.o := sem_o I _ s (by simp [expIRLeaf4, expOutLeaf4, expChunk8, hasOut, hasOut_sIR, hasOut_expInnerK, zeroIR, zeroBody])
  suffices H : Inv s'.M ∧
      (∀ p < 2 ^ h, ∀ k < 128,
        rd s'.M (buf + 2 * (128 * p + k)) =
          (match leaf4LaneIdx k with | some idx => rd s.M (base + 96 * p + (95 - idx)) | none => 0) ∧
        rd s'.M (buf + 2 * (128 * p + k) + 1) = 0) ∧
      ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * 2 ^ h ≤ x) → rd s'.M x = rd s.M x from
    ⟨H.1, ho, H.2.1, H.2.2⟩
  simp only [s', expIRLeaf4, semXIR_seq]
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s hM (n := 256 * 2 ^ h) (dst := buf) (by omega)
    (by simp only [regs]; omega) hbuf2 hsz
  have z1 := size_sem I (zeroIR (256 * 2 ^ h) buf) s
  generalize semXIR I (zeroIR (256 * 2 ^ h) buf) s = s1 at c1 c2 c3 z1
  have hpre : sLd (rd s1.M) (expPreLeaf4 h base buf) (rd s1.M) ∧
      sRun (rd s1.M) (expPreLeaf4 h base buf) (rd s1.M) xS = toWord (base + 95) ∧
      sRun (rd s1.M) (expPreLeaf4 h base buf) (rd s1.M) xD = toWord buf ∧
      sRun (rd s1.M) (expPreLeaf4 h base buf) (rd s1.M) x2 = toWord 2 ∧
      sRun (rd s1.M) (expPreLeaf4 h base buf) (rd s1.M) x92 = toWord 192 ∧
      sRun (rd s1.M) (expPreLeaf4 h base buf) (rd s1.M) x36 = toWord 16 ∧
      sRun (rd s1.M) (expPreLeaf4 h base buf) (rd s1.M) xN1 = toWord (2 ^ h) := by
    refine ⟨by simp [expPreLeaf4, sLd, SOp.LdOk], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [↓reduceIte, Nat.reduceEqDiff, expPreLeaf4, sRun, SOp.step, Function.update_apply, xS, xD, x2, x92, x36, xN1]
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s1.M) (expPreLeaf4 h base buf) s1 (rd s1.M) c3
    (by simp +decide [expPreLeaf4, SOp.Ok, regs, xS, xD, x2, x92, x36, xN1]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hpre.1
  have z2 := size_sIR I (expPreLeaf4 h base buf) s1
  have q1 := (a1 xS (trkB (by decide) (by decide))).trans hpre.2.1
  have q2 := (a1 xD (trkB (by decide) (by decide))).trans hpre.2.2.1
  have q3 := (a1 x2 (trkB (by decide) (by decide))).trans hpre.2.2.2.1
  have q4 := (a1 x92 (trkB (by decide) (by decide))).trans hpre.2.2.2.2.1
  have q5 := (a1 x36 (trkB (by decide) (by decide))).trans hpre.2.2.2.2.2.1
  have q6 := (a1 xN1 (trkB (by decide) (by decide))).trans hpre.2.2.2.2.2.2
  generalize semXIR I (sIR (expPreLeaf4 h base buf)) s1 = s0 at a2 a3 z2 q1 q2 q3 q4 q5 q6
  have hS0 : ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * 2 ^ h ≤ x) → rd s0.M x = rd s.M x := fun x hx hx' ↦ by
    rw [a2 x hx, c2 x hx hx']
  have hZ0 : ∀ j < 256 * 2 ^ h, rd s0.M (buf + j) = 0 := fun j hj ↦ by
    rw [a2 _ (by simp only [regs]; omega), c1 j hj]
  let Q : ℕ → St → Prop := fun p t ↦ Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M xS = toWord (base + 96 * p + 95) ∧
    rd t.M xD = toWord (buf + 256 * p) ∧ rd t.M x2 = toWord 2 ∧ rd t.M x92 = toWord 192 ∧ rd t.M x36 = toWord 16 ∧
    (∀ p' < p, ∀ k < 128,
      rd t.M (buf + 256 * p' + 2 * k) =
        (match leaf4LaneIdx k with | some idx => rd s.M (base + 96 * p' + (95 - idx)) | none => 0) ∧
      rd t.M (buf + 256 * p' + 2 * k + 1) = 0) ∧
    ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * p ≤ x) → rd t.M x = rd s0.M x
  have hE0 : ∀ i, i ≠ xC1 → i ≠ cTmp → rd (entryK xC1 xN1 (toWord (2 ^ h)) s0.M) i = rd s0.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : Q 0 ⟨entryK xC1 xN1 (toWord (2 ^ h)) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK a3 (by decide), by simp only [size_entryK, z2, z1], ?_, ?_, ?_, ?_, ?_,
      fun p' hp' ↦ absurd hp' (Nat.not_lt_zero _), fun x hx _ ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), q1, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), q2, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), q3]
    · rw [hE0 _ (by decide) (by decide), q4]
    · rw [hE0 _ (by decide) (by decide), q5]
    · simp only [regs] at hx; rw [hE0 _ (by simp only [xC1]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ p t, p < 2 ^ h → Q p t → Q (p + 1) (decS xC1 (semXIR I expOutLeaf4 t)) := by
    rintro p t hp ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    have ht := i1.1; simp only [regs] at ht
    rw [expOutLeaf4, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq, semXIR_seq]
    have hp1 : 96 * p + 96 ≤ 96 * 2 ^ h := by omega
    have hp2 : 256 * p + 256 ≤ 256 * 2 ^ h := by omega
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := expInnerK_sem I 64 (by decide) t i1
      (A := base + 96 * p + 95) (D := buf + 256 * p) i3 i4 i5 (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I (expInnerK 64) t = t1 at a1 a2 a3 a4 a5 a6 a7 a8 a9
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := expChunk8_sem I t1 a1
      (A := base + 96 * p + 31) (D := buf + 256 * p + 128) (a3.trans (congrArg toWord (by omega)))
      (a4.trans (congrArg toWord (by omega))) (a7.trans i5) (a6.trans i7) (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I expChunk8 t1 = t2 at b1 b2 b3 b4 b5 b6 b7 b8 b9
    obtain ⟨c1', c2', c3', c4', c5', c6', c7', c8', c9'⟩ := expChunk8_sem I t2 b1
      (A := base + 96 * p + 23) (D := buf + 256 * p + 160) (b3.trans (congrArg toWord (by omega)))
      (b4.trans (congrArg toWord (by omega))) b7 b6 (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I expChunk8 t2 = t3 at c1' c2' c3' c4' c5' c6' c7' c8' c9'
    obtain ⟨d1', d2', d3', d4', d5', d6', d7', d8', d9'⟩ := expChunk8_sem I t3 c1'
      (A := base + 96 * p + 15) (D := buf + 256 * p + 192) (c3'.trans (congrArg toWord (by omega)))
      (c4'.trans (congrArg toWord (by omega))) c7' c6' (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I expChunk8 t3 = t4 at d1' d2' d3' d4' d5' d6' d7' d8' d9'
    obtain ⟨e1', e2', e3', e4', e5', e6', e7', e8', e9'⟩ := expChunk8_sem I t4 d1'
      (A := base + 96 * p + 7) (D := buf + 256 * p + 224) (d3'.trans (congrArg toWord (by omega)))
      (d4'.trans (congrArg toWord (by omega))) d7' d6' (by omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by omega) (by omega) (by omega)
    generalize semXIR I expChunk8 t4 = t5 at e1' e2' e3' e4' e5' e6' e7' e8' e9'
    have h92_5 : rd t5.M x92 = toWord 192 := (e5'.trans (d5'.trans (c5'.trans (b5.trans (a5.trans i6)))))
    have hstepS : sLd (rd t5.M) [.op .add xS xS x92] (rd t5.M) ∧
        sRun (rd t5.M) [.op .add xS xS x92] (rd t5.M) xS = toWord (base + 96 * (p + 1) + 95) := by
      have hS5 : rd t5.M 190 = toWord (base + 96 * p + 7 - 8) := e3'
      have h92' : rd t5.M 194 = toWord 192 := h92_5
      refine ⟨by simp [sLd, SOp.LdOk], ?_⟩
      simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, xS, x92, hS5, h92', add_toWord]
      congr 1; omega
    obtain ⟨f1', f2', f3', -⟩ := sIR_sem I (rd t5.M) [.op .add xS xS x92] t5 (rd t5.M) e1'
      (by simp +decide [SOp.Ok, Trk, regs, xS, x92]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hstepS.1
    have zf := size_sIR I [.op .add xS xS x92] t5
    generalize semXIR I (sIR [.op .add xS xS x92]) t5 = t6 at f1' f2' f3' zf
    have hd : ∀ x, x ≠ xC1 → rd (decS xC1 t6).M x = rd t6.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have nS : ∀ r, Trk r → r ≠ xS → rd t6.M r = rd t5.M r := fun r hr hne ↦ by
      rw [f1' r hr, sRun_frame _ _ _ _ (by simp [SOp.dst]; omega)]
    have hT : ∀ x, regs ≤ x → rd (decS xC1 t6).M x = rd t5.M x := fun x hx ↦ by
      simp only [regs] at hx; rw [hd x (by simp only [xC1]; omega), f2' x (by simp only [regs]; omega)]
    have hfrS : ∀ x, regs ≤ x → (x < buf ∨ buf + 256 * 2 ^ h ≤ x) →
        rd t4.M x = rd s.M x ∧ rd t3.M x = rd s.M x ∧ rd t2.M x = rd s.M x ∧ rd t1.M x = rd s.M x ∧ rd t.M x = rd s.M x := fun x hx hxo => by
      have ht0 : rd t.M x = rd s.M x := (i9 x hx (by omega)).trans (hS0 x hx hxo)
      have ht1 : rd t1.M x = rd s.M x := (a9 x hx (by omega)).trans ht0
      have ht2 : rd t2.M x = rd s.M x := (b9 x hx (by omega)).trans ht1
      have ht3 : rd t3.M x = rd s.M x := (c9' x hx (by omega)).trans ht2
      have ht4 : rd t4.M x = rd s.M x := (d9' x hx (by omega)).trans ht3
      exact ⟨ht4, ht3, ht2, ht1, ht0⟩
    refine ⟨inv_decS f3' (by decide), by rw [size_decS, zf, e2', d2', c2', b2, a2, i2], ?_, ?_, ?_, ?_, ?_,
      fun p' hp' k hk ↦ ?_, fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), f1' _ (trkB (by decide) (by decide)), hstepS.2]
    · exact (hd _ (by decide)).trans ((nS _ (trkB (by decide) (by decide)) (by decide)).trans (e4'.trans (congrArg toWord (by omega))))
    · rw [hd _ (by decide), nS _ (trkB (by decide) (by decide)) (by decide), e7']
    · rw [hd _ (by decide), nS _ (trkB (by decide) (by decide)) (by decide), h92_5]
    · rw [hd _ (by decide), nS _ (trkB (by decide) (by decide)) (by decide), e6']
    · rw [hT _ (by simp only [regs]; omega), hT _ (by simp only [regs]; omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp' with hp' | hpeq
      · have hprev : ∀ y, y < buf + 256 * p → regs ≤ y → rd t5.M y = rd t.M y := fun y hy hrg =>
          (e9' y hrg (Or.inl (by omega))).trans <| (d9' y hrg (Or.inl (by omega))).trans <|
            (c9' y hrg (Or.inl (by omega))).trans <| (b9 y hrg (Or.inl (by omega))).trans <|
              a9 y hrg (Or.inl (by omega))
        rw [hprev _ (by omega) (by simp only [regs]; omega), hprev _ (by omega) (by simp only [regs]; omega)]
        exact i8 p' hp' k hk
      · rw [hpeq]
        constructor
        · by_cases hk64 : k < 64
          · simp only [leaf4LaneIdx, hk64, ↓reduceIte]
            rw [e9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
              d9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
              c9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
              b9 _ (by simp only [regs]; omega) (Or.inl (by omega)),
              a8 k hk64, show base + 96 * p + 95 - k = base + 96 * p + (95 - k) by omega]
            exact (hfrS _ (by simp only [regs]; omega) (by omega)).2.2.2.2
          · have hk128 : k < 128 := hk
            simp only [leaf4LaneIdx, hk64, hk128, ↓reduceIte]
            set q := (k - 64) / 16
            set r := (k - 64) % 16
            have hq4 : q < 4 := by omega
            by_cases hr8 : r < 8
            · simp only [hr8, ↓reduceIte]
              have hkEq : k = 64 + 16 * q + r := by omega
              rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with hq | hq | hq | hq <;> rw [hq] at hkEq ⊢
              · rw [e9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                  d9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                  c9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                  show buf + 256 * p + 2 * k = (buf + 256 * p + 128) + 2 * r by omega,
                  b8 r hr8, show base + 96 * p + 31 - r = base + 96 * p + (95 - (64 + 8 * 0 + r)) by omega]
                exact (hfrS _ (by simp only [regs]; omega) (by omega)).2.2.2.1
              · rw [e9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                  d9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                  show buf + 256 * p + 2 * k = (buf + 256 * p + 160) + 2 * r by omega,
                  c8' r hr8, show base + 96 * p + 23 - r = base + 96 * p + (95 - (64 + 8 * 1 + r)) by omega]
                exact (hfrS _ (by simp only [regs]; omega) (by omega)).2.2.1
              · rw [e9' _ (by simp only [regs]; omega) (Or.inl (by omega)),
                  show buf + 256 * p + 2 * k = (buf + 256 * p + 192) + 2 * r by omega,
                  d8' r hr8, show base + 96 * p + 15 - r = base + 96 * p + (95 - (64 + 8 * 2 + r)) by omega]
                exact (hfrS _ (by simp only [regs]; omega) (by omega)).2.1
              · rw [show buf + 256 * p + 2 * k = (buf + 256 * p + 224) + 2 * r by omega,
                  e8' r hr8, show base + 96 * p + 7 - r = base + 96 * p + (95 - (64 + 8 * 3 + r)) by omega]
                exact (hfrS _ (by simp only [regs]; omega) (by omega)).1
            · simp only [hr8, ↓reduceIte]
              have hkEq : k = 64 + 16 * q + r := by omega
              rw [e9' _ (by simp only [regs]; omega) (by omega),
                d9' _ (by simp only [regs]; omega) (by omega),
                c9' _ (by simp only [regs]; omega) (by omega),
                b9 _ (by simp only [regs]; omega) (by omega),
                a9 _ (by simp only [regs]; omega) (Or.inr (Or.inl (by omega))),
                i9 _ (by simp only [regs]; omega) (Or.inr (by omega)),
                show buf + 256 * p + 2 * k = buf + (256 * p + 2 * k) by omega, hZ0 _ (by omega)]
        · rw [e9' _ (by simp only [regs]; omega) (by omega),
            d9' _ (by simp only [regs]; omega) (by omega),
            c9' _ (by simp only [regs]; omega) (by omega),
            b9 _ (by simp only [regs]; omega) (by omega),
            a9 _ (by simp only [regs]; omega) (by omega),
            i9 _ (by simp only [regs]; omega) (Or.inr (by omega)),
            show buf + 256 * p + 2 * k + 1 = buf + (256 * p + 2 * k + 1) by omega, hZ0 _ (by omega)]
    · rw [hT x hx, e9' x hx (by omega), d9' x hx (by omega), c9' x hx (by omega),
        b9 x hx (by omega), a9 x hx (by omega), i9 x hx (by omega)]
  obtain ⟨f1, -, -, -, -, -, -, f8, f9⟩ := loopK_run I expOutLeaf4 Q s0 a3 (c := xC1) (n := xN1) (K := 2 ^ h)
    (by decide) (by decide) (by decide) q6 hH h0 hstep
  refine ⟨f1, fun p hp k hk ↦ ?_, fun x hx hx' ↦ (f9 x hx hx').trans (hS0 x hx hx')⟩
  rw [show buf + 2 * (128 * p + k) = buf + 256 * p + 2 * k by ring]
  exact f8 p hp k hk

/-! ## 3. Shared 2-Level Layout (`ht = [22, 20]`, `fold = [7, 5]`, `κ = [14, 9]`) -/

def ht4 : ℕ → ℕ
  | 0 => 22
  | _ => 20

def rnd4 : ℕ → ℕ
  | 0 => 7
  | _ => 5

def kap4 : ℕ → ℕ
  | 0 => 14
  | _ => 9

def d4 (i : ℕ) : ℕ := 2 ^ kap4 i - 1 + rnd4 i

/-- Boundary below which level 1 never writes (`wB4 1 + 64 * 2^20 = 620,756,992 < 630,000,000`). -/
def bDep4 : ℕ := 630000000

/-- Buffers `k = 0..rnd4 i` of level `i`, strictly disjoint and inside `< 4.4B < bX4 < mem6B = 2^36`. -/
def bf4 : ℕ → ℕ → ℕ
  | 0, k => [900000000, 1973741824, 2510612736, 2779048192, 2913265920, 2980374784, 3013929216, 3030706432].getD k 0
  | _, k => [553648128, 630000000, 663554432, 680331648, 688720256, 692914560].getD k 0

def tb4 : ℕ → ℕ
  | 0 => 3040000000
  | _ => 696000000

def tS4 (i : ℕ) : ℕ := tb4 i + 16

def B4 : ℕ → ℕ
  | 0 => 3040000128
  | _ => 696000128

def colB4 : ℕ → ℕ
  | 0 => 3300000000
  | _ => 760000000

def str4 (i : ℕ) : ℕ := 2 ^ ht4 i

def grp4 (i nr n K : ℕ) : GroupX :=
  ⟨sbIR (ht4 i + 1) (ht4 i) (B4 i) (colB4 i) (str4 i) (d4 i) (tS4 i) K, ldF (tb4 i) (B4 i) (ht4 i),
    nr, n, d4 i + 3⟩

/-- Level `1` (`5` rds, `64` cols): 1 group `[5×64]`. Level `0` (`7` rds, `256` cols): 2 groups `[4×32, 3×256]`. -/
def gs4 : ℕ → List GroupX
  | 0 => [grp4 0 4 32 16, grp4 0 3 256 128]
  | _ => [grp4 1 5 64 32]

def nc4 (_ r : ℕ) : ℕ := 2 * 2 ^ r

/-! ## 4. Mode/Size Guards, Shared 2-Level Descent, and 3-Mode Output (`decInner4`) -/

/-- Scratch registers for `VInner4` dispatch (`75..79`, disjoint from `rA=64, rLen=65, rK=66`). -/
def rMode4 : ℕ := 75
def rM1 : ℕ := 76
def rM2 : ℕ := 77
def rOk4 : ℕ := 78
def rModeF : ℕ := 79

/-- Sets `M[dst] := [I[6] == k]`. -/
def modeEqIR (k dst : ℕ) : XIR :=
  .seq (readAt rMode4 6) (.blk [.const rK (toWord k), .op .eq dst rMode4 rK])

/-- Sets `M[rOk4] := [(I[6] == 0 ∧ I[4] == pzLeaf4) ∨ ((I[6] == 1 ∨ I[6] == 2) ∧ I[4] == pzPure4)]`. -/
def chkOkInner4IR : XIR :=
  .seq (readAt rLen 4)
  (.seq (readAt rMode4 6)
    (.blk [.const rK 0, .op .eq rM1 rMode4 rK,
           .const rK (toWord pzLeaf4), .op .eq rM2 rLen rK,
           .op .and rOk4 rM1 rM2,
           .const rK 1, .op .eq rM1 rMode4 rK,
           .const rK 2, .op .eq rM2 rMode4 rK,
           .op .or rM1 rM1 rM2,
           .const rK (toWord pzPure4), .op .eq rM2 rLen rK,
           .op .and rM1 rM1 rM2,
           .op .or rOk4 rOk4 rM1]))

/-- Mode-dispatched level-0 expansion (`b = 0` → `expIRLeaf4`, `b ∈ {1, 2}` → `expIRPure4`). -/
def expBranch4 : XIR :=
  .seq (modeEqIR 0 rModeF) (.ite rModeF (expIRLeaf4 22 (wB4 0) (bf4 0 0)) (expIRPure4 22 (wB4 0) (bf4 0 0)))

/-- Shared 2-level WHIR descent (`Lv4 FDep4 1` then `Lv4 FDep4 0`). -/
def Lv4 (F : FrontA) : ℕ → LevelX
  | 0 => ⟨.seq (glueIR 9 5 7 (colB4 1) (str4 1) (F.hi 0) (colB4 0) (str4 0))
            (.seq expBranch4 (trIR 22 0 7 (bf4 0) (F.ch 0) (tb4 0) (tS4 0))),
          gs4 0, B4 0, colB4 0, str4 0⟩
  | _ => ⟨trF 9 5 F.s (colB4 1) (str4 1) 20 (bf4 1) (F.ch 1) (tb4 1) (tS4 1),
          gs4 1, B4 1, colB4 1, str4 1⟩

/-- Shared 2-level descent program. -/
def descInner4 : XIR :=
  .seq (levelX4 20 (Lv4 FDep4 1)) (levelX4 22 (Lv4 FDep4 0))

/-- Level-0 lane stride (`2^14 = 16,384` words). -/
def stride4 : ℕ := 16384

/-- Copy `k` level-0 real-part lanes (`2^14` words each) into `colB6 + m * 2^14`. -/
def finIR4 (src : ℕ → ℕ) : ℕ → XIR
  | 0 => .blk []
  | k + 1 => .seq (finIR4 src k) (mcpIR stride4 (src k) 1 (colB6 + k * stride4))

/-- Copy first `64` lanes (`2^20` words = all `Leaf4` tree slots `0..3`) into `colB6`. -/
def finLeaf4X : XIR := finIR4 (fun m ↦ colB4 0 + str4 0 * (2 * m)) 64

/-- `Leaf4` (`b = 0`) output stage: copy 64 lanes to `colB6` + `leafOutIR (2^17) colB6 (2^18)`. -/
def leaf4OutAllIR : XIR := .seq finLeaf4X (leafOutIR (2 ^ 17) colB6 (2 ^ 18))

/-- Signature offset inside `tB6` for `VInner4` `Pure4` children (`14 * 2^11 = 28,672`). -/
def sBInner4_4 : ℕ := tB6 + 14 * 2 ^ 11

/-- Copy 2 consecutive level-0 lanes (`m0, m0 + 1`, `2^15 = 32,768` words) into `tB6`. -/
def copy2Lanes4 (m0 : ℕ) : XIR :=
  .seq (mcpIR stride4 (colB4 0 + str4 0 * (2 * m0)) 1 tB6)
       (mcpIR stride4 (colB4 0 + str4 0 * (2 * (m0 + 1))) 1 (tB6 + stride4))

/-- `Pure4` (`b ∈ {1, 2}`) output stage: tag `1`, `c'` (`12..15`), `h` (`8..11`),
Copy 0 (`lanes 20..21` → `leaf4OutSpec` if `b = 1`, `pure4OutSpec` if `b = 2`),
Copy 1 (`lanes 22..23` → `leaf4OutSpec`). -/
def pure4OutAllIR : XIR :=
  .seq (emit6IR (toWord 1))
  (.seq (tcp6IR 12 4)
  (.seq (tcp6IR 8 4)
  (.seq (copy2Lanes4 20)
  (.seq (.seq (modeEqIR 2 rModeF)
          (.ite rModeF (child4OutIR pure4OutSpec tB6 sBInner4_4)
                       (child4OutIR leaf4OutSpec tB6 sBInner4_4)))
  (.seq (copy2Lanes4 22)
        (child4OutIR leaf4OutSpec tB6 sBInner4_4))))))

/-- 3-mode output dispatch (`b = 0` → `leaf4OutAllIR`, `b ∈ {1, 2}` → `pure4OutAllIR`). -/
def outBranch4 : XIR :=
  .seq (modeEqIR 0 rModeF) (.ite rModeF leaf4OutAllIR pure4OutAllIR)

/-- Mode-dispatched front (`b = 0` → `frontIRLeaf4`, `b ∈ {1, 2}` → `frontIRPure4`). -/
def frontBranch4 : XIR :=
  .seq (modeEqIR 0 rModeF) (.ite rModeF frontIRLeaf4 frontIRPure4)

/-- **Full self-guarded 3-mode `VInner4` (`0x02`) extractor IR (`decInner4`)**. -/
def decInner4 : XIR :=
  .seq chkOkInner4IR
    (.ite rOk4 (.seq frontBranch4 (.seq descInner4 outBranch4)) (.blk []))

/-! ## 5. Mode-Guard Semantics, Layout Facts, and Structural/Size/Cost Obligations (`DecOk4`) -/

theorem wf_modeEqIR (k dst : ℕ) (hd : 4 < dst) (hd2 : dst < regs) : WF (modeEqIR k dst) := by
  refine ⟨⟨by simp +decide [WF, rA], by simp +decide [WF, rMode4, regs]⟩, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · simp +decide [Prim.dst, rK, regs]
  · simp only [Prim.dst]; omega

theorem wf_chkOkInner4IR : WF chkOkInner4IR := by
  simp +decide [chkOkInner4IR, readAt, WF, Prim.dst, rA, rLen, rMode4, rK, rM1, rM2, rOk4, regs]

theorem noLoopT_modeEqIR (k dst : ℕ) : NoLoopT (modeEqIR k dst) := by
  simp [modeEqIR, readAt, NoLoopT]

theorem noLoopT_chkOkInner4IR : NoLoopT chkOkInner4IR := by
  simp [chkOkInner4IR, readAt, NoLoopT]

theorem hasOut_modeEqIR (k dst : ℕ) : hasOut (modeEqIR k dst) = false := by
  simp [modeEqIR, readAt, hasOut]

theorem hasOut_chkOkInner4IR : hasOut chkOkInner4IR = false := by
  simp [chkOkInner4IR, readAt, hasOut]

theorem outs_modeEqIR (k dst t : ℕ) : outs (modeEqIR k dst) t = 0 := by
  simp [modeEqIR, readAt, outs]

theorem outs_chkOkInner4IR (t : ℕ) : outs chkOkInner4IR t = 0 := by
  simp [chkOkInner4IR, readAt, outs]

theorem sizeIR_modeEqIR (k dst : ℕ) : sizeIR (modeEqIR k dst) = 7 := by
  simp [modeEqIR, readAt, sizeIR, blkSteps]

theorem sizeIR_chkOkInner4IR : sizeIR chkOkInner4IR ≤ 50 := by
  decide

theorem cost_modeEqIR (k dst t : ℕ) : cost (modeEqIR k dst) t = 7 := by
  simp [modeEqIR, readAt, cost, blkSteps]

theorem cost_chkOkInner4IR (t : ℕ) : cost chkOkInner4IR t ≤ 50 := by
  simp [chkOkInner4IR, readAt, cost, blkSteps]

private theorem modeEqIR_sem (I : Array Word) (s : St) (hM : Inv s.M) (k : ℕ) :
    let s' := semXIR I (modeEqIR k rModeF) s
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
      rd s'.M rModeF = (if I.getD 6 0 == toWord k then 1 else 0) ∧
      ∀ x, regs ≤ x → rd s'.M x = rd s.M x := by
  intro s'
  have hs := hM.1; simp only [regs] at hs
  have hwf := wf_modeEqIR k rModeF (by decide) (by decide)
  have hinv := inv_sem I hwf hM
  have hsz := size_sem I (modeEqIR k rModeF) s
  have ho : s'.o = s.o := sem_o I _ s (hasOut_modeEqIR k rModeF)
  refine ⟨hinv, ho, hsz, ?_, fun x hx => ?_⟩
  · simp only [s', modeEqIR, readAt, semXIR_seq, semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
    simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rA, rMode4, rK, rModeF]; omega))
      only [rd_set_self, rd_set_ne, BitVec.toNat_ofNat]
    have h6 : (6 : ℕ) % 2 ^ 64 = 6 := by decide
    rw [h6]; simp only [beq_iff_eq]
  · simp only [regs] at hx
    simp only [s', modeEqIR, readAt, semXIR_seq, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [rA, rMode4, rK, rModeF]; omega)) only [rd_set_ne]

private theorem word_and_eq_one_iff (a b : Word) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a &&& b) = 1 ↔ a = 1 ∧ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem word_or_eq_one_iff (a b : Word) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a ||| b) = 1 ↔ a = 1 ∨ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem word_bit01 (p : Bool) : (if p then (1 : Word) else 0) = 0 ∨ (if p then (1 : Word) else 0) = 1 := by
  cases p <;> simp

private theorem chkOkInner4IR_sem (I : Array Word) (s : St) (hM : Inv s.M) :
    let s' := semXIR I chkOkInner4IR s
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
      (rd s'.M rOk4 ≠ 0 ↔
        (I.getD 6 0 = 0 ∧ I.getD 4 0 = toWord pzLeaf4) ∨
        ((I.getD 6 0 = 1 ∨ I.getD 6 0 = 2) ∧ I.getD 4 0 = toWord pzPure4)) ∧
      ∀ x, regs ≤ x → rd s'.M x = rd s.M x := by
  intro s'
  have hs := hM.1; simp only [regs] at hs
  have hinv := inv_sem I wf_chkOkInner4IR hM
  have hsz := size_sem I chkOkInner4IR s
  have ho : s'.o = s.o := sem_o I _ s hasOut_chkOkInner4IR
  refine ⟨hinv, ho, hsz, ?_, fun x hx => ?_⟩
  · have hval : rd s'.M rOk4 =
        (((if I.getD 6 0 == 0 then (1 : Word) else 0) &&& (if I.getD 4 0 == toWord pzLeaf4 then 1 else 0)) |||
         (((if I.getD 6 0 == 1 then (1 : Word) else 0) ||| (if I.getD 6 0 == 2 then 1 else 0)) &&&
          (if I.getD 4 0 == toWord pzPure4 then 1 else 0))) := by
      simp only [s', chkOkInner4IR, readAt, semXIR_seq, semXIR, runPrims, List.foldl, Prim.run, XOp.eval]
      simp (disch := first | decide | (simp only [Array.size_setIfInBounds, rA, rLen, rMode4, rK, rM1, rM2, rOk4]; omega))
        only [rd_set_self, rd_set_ne, BitVec.toNat_ofNat]
      have h4 : (4 : ℕ) % 2 ^ 64 = 4 := by decide
      have h6 : (6 : ℕ) % 2 ^ 64 = 6 := by decide
      rw [h4, h6]; simp only [beq_iff_eq]
    rw [hval]
    set a := I.getD 6 0 == 0
    set b := I.getD 4 0 == toWord pzLeaf4
    set c1 := I.getD 6 0 == 1
    set c2 := I.getD 6 0 == 2
    set d := I.getD 4 0 == toWord pzPure4
    have hcases : ((((if a then (1 : Word) else 0) &&& (if b then 1 else 0)) |||
        (((if c1 then (1 : Word) else 0) ||| (if c2 then 1 else 0)) &&& (if d then 1 else 0))) ≠ 0) ↔
        ((a = true ∧ b = true) ∨ ((c1 = true ∨ c2 = true) ∧ d = true)) := by
      cases a <;> cases b <;> cases c1 <;> cases c2 <;> cases d <;> decide
    rw [hcases]
    simp only [a, b, c1, c2, d, beq_iff_eq]
  · simp only [regs] at hx
    simp only [s', chkOkInner4IR, readAt, semXIR_seq, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [rA, rLen, rMode4, rK, rM1, rM2, rOk4]; omega)) only [rd_set_ne]

/-! ### Layout Arithmetic & `GrpsOK` for `VInner4` (`ht = [22, 20]`, `fold = [7, 5]`) -/

private theorem num4_1 :
    ((gs4 1).map GroupX.nr).sum = 5 ∧ 64 ≤ nc4 1 5 ∧ 1 ≤ d4 1 ∧
    (∀ k ≤ 5, regs ≤ bf4 1 k ∧ bf4 1 k + bsz 20 0 5 k ≤ 2 ^ 36 ∧ wB4 0 ≤ bf4 1 k) ∧
    (∀ k ≤ 5, ∀ k' ≤ 5, k ≠ k' → bf4 1 k + bsz 20 0 5 k ≤ bf4 1 k' ∨ bf4 1 k' + bsz 20 0 5 k' ≤ bf4 1 k) ∧
    (∀ k ≤ 5, 1 ≤ k → bDep4 ≤ bf4 1 k ∧ bf4 1 k + bsz 20 0 5 k ≤ colB4 1) ∧
    (∀ k ≤ 5, (tb4 1 + 10 ≤ bf4 1 k ∨ bf4 1 k + bsz 20 0 5 k ≤ tb4 1) ∧
      (tS4 1 + 10 ≤ bf4 1 k ∨ bf4 1 k + bsz 20 0 5 k ≤ tS4 1)) ∧
    bDep4 ≤ tb4 1 ∧ tb4 1 + 10 ≤ tS4 1 ∧ tS4 1 + 11 < B4 1 ∧ bDep4 ≤ B4 1 ∧
    fdEnd (B4 1) 20 ≤ colB4 1 ∧ colB4 1 + str4 1 * 64 ≤ 2 ^ 36 ∧ bf4 1 0 = wB4 1 := by
  decide +kernel

private theorem num4_0 :
    ((gs4 0).map GroupX.nr).sum = 7 ∧ 256 ≤ nc4 0 7 ∧ 1 ≤ d4 0 ∧
    (∀ k ≤ 7, regs ≤ bf4 0 k ∧ bf4 0 k + bsz 22 0 7 k ≤ 2 ^ 36 ∧
      colB4 1 + str4 1 * 64 ≤ bf4 0 k ∧ bf4 0 k + bsz 22 0 7 k ≤ colB4 0) ∧
    (∀ k ≤ 7, ∀ k' ≤ 7, k ≠ k' → bf4 0 k + bsz 22 0 7 k ≤ bf4 0 k' ∨ bf4 0 k' + bsz 22 0 7 k' ≤ bf4 0 k) ∧
    (∀ k ≤ 7, (tb4 0 + 14 ≤ bf4 0 k ∨ bf4 0 k + bsz 22 0 7 k ≤ tb4 0) ∧
      (tS4 0 + 14 ≤ bf4 0 k ∨ bf4 0 k + bsz 22 0 7 k ≤ tS4 0)) ∧
    tb4 0 + 14 ≤ tS4 0 ∧ tS4 0 + 15 < B4 0 ∧ fdEnd (B4 0) 22 ≤ colB4 0 ∧
    colB4 0 + str4 0 * 256 ≤ 2 ^ 36 ∧ wB4 0 + 98 * 2 ^ 22 ≤ bDep4 := by
  decide +kernel

private theorem grpsOK4 {i : ℕ} (hi : i < 2) {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ (rnd4 i) 0 (tb4 i) (tS4 i) (bf4 i) (rnd4 i))
    (hL : ∀ r < rnd4 i, (sbList M₀ (ht4 i + 1) (ht4 i) (d4 i) (tS4 i) r
      (colsL M₀ (ht4 i + 1) (ht4 i) (d4 i) (tb4 i) (tS4 i) C₀ r)).length = d4 i + 3) :
    GrpsOK M₀ (ht4 i + 1) (ht4 i) (B4 i) (colB4 i) (str4 i) (d4 i) (tb4 i) (tS4 i) C₀ (nc4 i) sz (gs4 i) 0 := by
  have hbf : ∀ k ≤ rnd4 i, bf4 i k < 2 ^ 64 := fun k hk ↦ by
    interval_cases i <;> simp only [rnd4] at hk <;> interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < rnd4 i → (sbList M₀ (ht4 i + 1) (ht4 i) (d4 i) (tS4 i) (r + j)
      (colsL M₀ (ht4 i + 1) (ht4 i) (d4 i) (tb4 i) (tS4 i) C₀ (r + j))).length = d4 i + 3 :=
    fun r j h ↦ hL (r + j) h
  interval_cases i
  · simp only [gs4, GrpsOK]
    refine ⟨?_, ?_, trivial⟩
    · refine grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ by simp only [grp4] at hj; interval_cases j <;> decide +kernel)
        (fun j hj ↦ hL' 0 j (by simp only [grp4, rnd4] at hj ⊢; omega))
    · refine grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ by simp only [grp4] at hj; interval_cases j <;> decide +kernel)
        (fun j hj ↦ hL' (0 + 4) j (by simp only [grp4, rnd4] at hj ⊢; omega))
  · simp only [gs4, GrpsOK]
    refine ⟨grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
      (fun j hj ↦ by simp only [grp4] at hj; interval_cases j <;> decide +kernel)
      (fun j hj ↦ hL' 0 j (by simp only [grp4, rnd4] at hj ⊢; omega)), trivial⟩

/-! ### Structural, Cost, Output, and Size Bounds for `decInner4` -/

private theorem groupX4_struct_cost {i : ℕ} (hi : i < 2) (g : GroupX) (K : ℕ)
    (hsb : g.sb = sbIR (ht4 i + 1) (ht4 i) (B4 i) (colB4 i) (str4 i) (d4 i) (tS4 i) K)
    (hld : g.ld = ldF (tb4 i) (B4 i) (ht4 i)) (hm : g.m = d4 i + 3) (hK : K ≤ g.n) (hK64 : K < 2 ^ 64)
    (hnr : g.nr ≤ 7) (hn : g.n ≤ 256) :
    WF (groupX (ht4 i + 1) (ht4 i) (B4 i) (colB4 i) (str4 i) g) ∧
    NoLoopT (groupX (ht4 i + 1) (ht4 i) (B4 i) (colB4 i) (str4 i) g) ∧
    (∀ t, outs (groupX (ht4 i + 1) (ht4 i) (B4 i) (colB4 i) (str4 i) g) t = 0) ∧
    ∀ t, cost (groupX (ht4 i + 1) (ht4 i) (B4 i) (colB4 i) (str4 i) g) t ≤
      g.nr * (lamCost (ht4 i + 1) (ht4 i) (d4 i + 3) + 2 ^ 30 + 23) +
      g.nr * g.n * (laneCost (ht4 i + 1) (ht4 i) (d4 i + 3) + XGB.ldCap + 25 + 13 * 2 ^ ht4 i + 5200 * 2 ^ ht4 i) + 10 := by
  have h24 : ht4 i ≤ 24 := by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
  have hd : d4 i + 3 ≤ 2 ^ ht4 i := by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide +kernel
  have hp : 2 ^ ht4 i ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) h24
  have hsbP : LoopPart g.sb (2 ^ 30 + g.n * (5200 * 2 ^ ht4 i)) := by
    rw [hsb]
    refine ⟨⟨wf_sbIR .., noLoopT_sbIR .., fun t ↦ outs_sbIR .., fun t ↦ ?_⟩, allBelow_sbIR ..⟩
    rw [cost_sbIR _ _ _ _ _ _ _ _ t (by omega) (lt_of_le_of_lt hp (by norm_num)) (by omega) hK64]
    have h1 := XGB.sbCost_le24 (K := K) h24 (show d4 i + 1 ≤ 2 ^ ht4 i by omega)
    have h2 := Nat.mul_le_mul_right (5200 * 2 ^ ht4 i) hK
    omega
  have hldP : LoopPart g.ld XGB.ldCap := by
    rw [hld]; exact ⟨XGB.ldF_part24 _ _ h24, allBelow_ldF ..⟩
  obtain ⟨hwf, hnl, hout⟩ := groupX_struct (N := ht4 i + 1) (ℓ := ht4 i) (B := B4 i) (colB := colB4 i) (str := str4 i) hsbP hldP
  refine ⟨hwf, hnl, hout, fun t ↦ ?_⟩
  have hnr64 : g.nr < 2 ^ 64 := by omega
  have hn64 : g.n < 2 ^ 64 := by omega
  have hmm : g.m ≤ 2 ^ ht4 i := by rw [hm]; exact hd
  rw [cost_groupX _ _ _ _ _ t g hnr64,
    cost_roundL _ _ _ _ _ t g le_rfl (by omega) (by omega) (by omega) hn64, hm]
  have hX : cost g.ld t + laneCost (ht4 i + 1) (ht4 i) (d4 i + 3) + 25 + 13 * 2 ^ ht4 i ≤
      laneCost (ht4 i + 1) (ht4 i) (d4 i + 3) + XGB.ldCap + 25 + 13 * 2 ^ ht4 i := by
    have := hldP.cost t; omega
  have hR : cost g.sb t + lamCost (ht4 i + 1) (ht4 i) (d4 i + 3) + 20 +
      g.n * (cost g.ld t + laneCost (ht4 i + 1) (ht4 i) (d4 i + 3) + 25 + 13 * 2 ^ ht4 i) + 3 ≤
      (lamCost (ht4 i + 1) (ht4 i) (d4 i + 3) + 2 ^ 30 + 23) +
        g.n * (laneCost (ht4 i + 1) (ht4 i) (d4 i + 3) + XGB.ldCap + 25 + 13 * 2 ^ ht4 i + 5200 * 2 ^ ht4 i) := by
    have := Nat.mul_le_mul_left g.n hX; have := hsbP.cost t
    have := Nat.mul_add g.n (laneCost (ht4 i + 1) (ht4 i) (d4 i + 3) + XGB.ldCap + 25 + 13 * 2 ^ ht4 i)
      (5200 * 2 ^ ht4 i)
    omega
  calc 10 + g.nr * (cost g.sb t + lamCost (ht4 i + 1) (ht4 i) (d4 i + 3) + 20 +
        g.n * (cost g.ld t + laneCost (ht4 i + 1) (ht4 i) (d4 i + 3) + 25 + 13 * 2 ^ ht4 i) + 3)
      ≤ 10 + g.nr * ((lamCost (ht4 i + 1) (ht4 i) (d4 i + 3) + 2 ^ 30 + 23) +
        g.n * (laneCost (ht4 i + 1) (ht4 i) (d4 i + 3) + XGB.ldCap + 25 + 13 * 2 ^ ht4 i + 5200 * 2 ^ ht4 i)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hR) _
    _ = _ := by ring

private theorem lv0_tr4_part : PartOk (Lv4 FDep4 0).tr (2 ^ 41) := by
  have hg := glueIR_part 9 5 7 (colB4 1) (str4 1) (FDep4.hi 0) (colB4 0) (str4 0) (by decide) (by decide)
  have tw := part_tabsIR 7 0 (tb4 0) (tS4 0) (bf4 0) 0 7
  refine ⟨⟨hg.wf, ⟨wf_modeEqIR 0 rModeF (by decide) (by decide), wf_expIRLeaf4 .., wf_expIRPure4 ..⟩, wf_foldsIR .., tw.1⟩,
    ⟨hg.noLoopT, ⟨noLoopT_modeEqIR 0 rModeF, noLoopT_expIRLeaf4 .., noLoopT_expIRPure4 ..⟩, noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [Lv4, expBranch4, trIR, outs, hg.outs, outs_modeEqIR, outs_expIRLeaf4, outs_expIRPure4,
      outs_foldsIR, (part_tabsIR 7 0 (tb4 0) (tS4 0) (bf4 0) t 7).2.2.1, max_self, Nat.add_zero]
  · have cg := hg.cost t
    have ceL := cost_expIRLeaf4 22 (wB4 0) (bf4 0 0) t (by decide)
    have ceP := cost_expIRPure4 22 (wB4 0) (bf4 0 0) t (by decide)
    have cf := cost_foldsIR_le 22 t 0 7 (bf4 0) (FDep4.ch 0) (by decide)
    have ct := (part_tabsIR 7 0 (tb4 0) (tS4 0) (bf4 0) t 7).2.2.2
    simp only [Lv4, expBranch4, trIR, cost, cost_modeEqIR, ceL, ceP]
    norm_num at cg cf ct ⊢
    omega

theorem descInner4_struct_cost :
    WF descInner4 ∧ NoLoopT descInner4 ∧ (∀ t, outs descInner4 t = 0) ∧
    (∀ t, cost descInner4 t ≤ 2 ^ 47) := by
  have ht1 : PartOk (Lv4 FDep4 1).tr trCap :=
    trF_part 9 5 FDep4.s (colB4 1) (str4 1) 20 (bf4 1) (FDep4.ch 1) (tb4 1) (tS4 1) (by decide) (by decide) (by decide)
  have ht0 : PartOk (Lv4 FDep4 0).tr (2 ^ 41) := lv0_tr4_part
  have hg1 := groupX4_struct_cost (i := 1) (by decide) (grp4 1 5 64 32) 32 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have hg0a := groupX4_struct_cost (i := 0) (by decide) (grp4 0 4 32 16) 16 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have hg0b := groupX4_struct_cost (i := 0) (by decide) (grp4 0 3 256 128) 128 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact ⟨⟨ht1.wf, by simp +decide [WF], hg1.1, by simp [groupsX, WF]⟩,
      ⟨ht0.wf, by simp +decide [WF], hg0a.1, hg0b.1, by simp [groupsX, WF]⟩⟩
  · exact ⟨⟨ht1.noLoopT, trivial, hg1.2.1, trivial⟩,
      ⟨ht0.noLoopT, trivial, hg0a.2.1, hg0b.2.1, trivial⟩⟩
  · have ho1 := ht1.outs t; have ho0 := ht0.outs t
    have hg1o := hg1.2.2.1 t; have hg0ao := hg0a.2.2.1 t; have hg0bo := hg0b.2.2.1 t
    simp only [descInner4, levelX4, groupsX, outs, Lv4, gs4] at ho1 ho0 ⊢
    simp only [ht4] at hg1o hg0ao hg0bo
    rw [ho1, ho0, hg1o, hg0ao, hg0bo]
  · have c1 := ht1.cost t; have c0 := ht0.cost t
    have cg1 := hg1.2.2.2 t; have cg0a := hg0a.2.2.2 t; have cg0b := hg0b.2.2.2 t
    set B1 := 5 * (lamCost 21 20 (d4 1 + 3) + 2 ^ 30 + 23) +
      5 * 64 * (laneCost 21 20 (d4 1 + 3) + XGB.ldCap + 25 + 13 * 2 ^ 20 + 5200 * 2 ^ 20) + 10
    set B0a := 4 * (lamCost 23 22 (d4 0 + 3) + 2 ^ 30 + 23) +
      4 * 32 * (laneCost 23 22 (d4 0 + 3) + XGB.ldCap + 25 + 13 * 2 ^ 22 + 5200 * 2 ^ 22) + 10
    set B0b := 3 * (lamCost 23 22 (d4 0 + 3) + 2 ^ 30 + 23) +
      3 * 256 * (laneCost 23 22 (d4 0 + 3) + XGB.ldCap + 25 + 13 * 2 ^ 22 + 5200 * 2 ^ 22) + 10
    have hnum : trCap + 2 ^ 41 + B1 + B0a + B0b + 20 ≤ 2 ^ 47 := by decide +kernel
    change (cost (Lv4 FDep4 1).tr t + (1 + (cost (groupX 21 20 (B4 1) (colB4 1) (str4 1) (grp4 1 5 64 32)) t + 1 + 1) + 1) + 1) +
      (cost (Lv4 FDep4 0).tr t + (1 + (cost (groupX 23 22 (B4 0) (colB4 0) (str4 0) (grp4 0 4 32 16)) t +
        (cost (groupX 23 22 (B4 0) (colB4 0) (str4 0) (grp4 0 3 256 128)) t + 1 + 1) + 1) + 1) + 1) + 1 ≤ 2 ^ 47
    simp only [ht4] at cg1 cg0a cg0b
    change _ ≤ B1 at cg1; change _ ≤ B0a at cg0a; change _ ≤ B0b at cg0b
    generalize cost (Lv4 FDep4 1).tr t = x1 at c1 ⊢
    generalize cost (Lv4 FDep4 0).tr t = x0 at c0 ⊢
    generalize cost (groupX 21 20 (B4 1) (colB4 1) (str4 1) (grp4 1 5 64 32)) t = y1 at cg1 ⊢
    generalize cost (groupX 23 22 (B4 0) (colB4 0) (str4 0) (grp4 0 4 32 16)) t = y0a at cg0a ⊢
    generalize cost (groupX 23 22 (B4 0) (colB4 0) (str4 0) (grp4 0 3 256 128)) t = y0b at cg0b ⊢
    generalize trCap = C1 at c1 hnum
    generalize B1 = Z1 at cg1 hnum; generalize B0a = Z2 at cg0a hnum; generalize B0b = Z3 at cg0b hnum
    omega

theorem finIR4_part (src : ℕ → ℕ) : ∀ k, PartOk (finIR4 src k) (k * (17 + 13 * stride4) + 1)
  | 0 => ⟨by simp [finIR4, WF], by simp [finIR4, NoLoopT], fun _ ↦ by simp [finIR4, outs],
      fun _ ↦ by simp [finIR4, cost, blkSteps]⟩
  | k + 1 => by
    have ih := finIR4_part src k
    refine ⟨⟨ih.wf, wf_mcpIR ..⟩, ⟨ih.noLoopT, noLoopT_mcpIR ..⟩, fun t ↦ ?_, fun t ↦ ?_⟩
    · simp only [finIR4, outs, ih.outs, outs_mcpIR, Nat.add_zero]
    · have h1 := ih.cost t
      simp only [finIR4, cost, cost_mcpIR _ _ _ _ t (show stride4 < 2 ^ 64 by decide)]
      nlinarith

theorem sizeIR_finIR4 (src : ℕ → ℕ) : ∀ k, sizeIR (finIR4 src k) = 1 + 31 * k
  | 0 => rfl
  | k + 1 => by
    simp only [finIR4, sizeIR, sizeIR_finIR4 src k]
    rw [show sizeIR (mcpIR stride4 (src k) 1 (colB6 + k * stride4)) = 30 from rfl]; ring

theorem outBranch4_struct_cost :
    WF outBranch4 ∧ NoLoopT outBranch4 ∧ (∀ t, outs outBranch4 t ≤ outCap) ∧
    (∀ t, cost outBranch4 t ≤ 30000000) ∧ sizeIR outBranch4 ≤ 65000 := by
  have hfin := finIR4_part (fun m ↦ colB4 0 + str4 0 * (2 * m)) 64
  have hwfL : WF leaf4OutAllIR := ⟨hfin.wf, wf_leafOutIR ..⟩
  have hnlL : NoLoopT leaf4OutAllIR := ⟨hfin.noLoopT, noLoopT_leafOutIR ..⟩
  have hwfP : WF pure4OutAllIR :=
    ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_tcp6IR _ _, ⟨wf_mcpIR .., wf_mcpIR ..⟩,
     ⟨wf_modeEqIR 2 rModeF (by decide) (by decide), wf_child4OutIR plan4OutOk_pure4 tB6 sBInner4_4,
      wf_child4OutIR plan4OutOk_leaf4 tB6 sBInner4_4⟩,
     ⟨wf_mcpIR .., wf_mcpIR ..⟩, wf_child4OutIR plan4OutOk_leaf4 tB6 sBInner4_4⟩
  have hnlP : NoLoopT pure4OutAllIR :=
    ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT],
     ⟨noLoopT_mcpIR .., noLoopT_mcpIR ..⟩,
     ⟨noLoopT_modeEqIR 2 rModeF, noLoopT_child4OutIR _ _ _, noLoopT_child4OutIR _ _ _⟩,
     ⟨noLoopT_mcpIR .., noLoopT_mcpIR ..⟩, noLoopT_child4OutIR _ _ _⟩
  refine ⟨⟨wf_modeEqIR 0 rModeF (by decide) (by decide), hwfL, hwfP⟩,
    ⟨noLoopT_modeEqIR 0 rModeF, hnlL, hnlP⟩, fun t => ?_, fun t => ?_, ?_⟩
  · have hp := (pure4Out_caps tB6 sBInner4_4 t).2.1
    have hl := (leaf4Out_caps tB6 sBInner4_4 t).2.1
    have ot1 : outs (tcp6IR 12 4) t = 4 := by simp [tcp6IR, tcp6Body, outs, toNat_toWord (by decide : 4 < 2 ^ 64)]
    have ot2 : outs (tcp6IR 8 4) t = 4 := by simp [tcp6IR, tcp6Body, outs, toNat_toWord (by decide : 4 < 2 ^ 64)]
    have hlo : outs (leafOutIR (2 ^ 17) colB6 (2 ^ 18)) t = 2 + 4 * 2 ^ 17 :=
      outs_leafOutIR (2 ^ 17) colB6 (2 ^ 18) t (by decide)
    simp only [outBranch4, leaf4OutAllIR, pure4OutAllIR, copy2Lanes4, finLeaf4X, outs, outs_modeEqIR,
      hfin.outs, hlo, emit6IR, ot1, ot2, outs_mcpIR, outCap]
    omega
  · have cf := hfin.cost t
    simp only [stride4] at cf
    have hp := (pure4Out_caps tB6 sBInner4_4 t).2.2
    have hl := (leaf4Out_caps tB6 sBInner4_4 t).2.2
    have ct1 : cost (tcp6IR 12 4) t ≤ 100 := by simp [tcp6IR, tcp6Body, cost, blkSteps, toNat_toWord (by decide : 4 < 2 ^ 64)]
    have ct2 : cost (tcp6IR 8 4) t ≤ 100 := by simp [tcp6IR, tcp6Body, cost, blkSteps, toNat_toWord (by decide : 4 < 2 ^ 64)]
    have ce : cost (emit6IR (toWord 1)) t ≤ 10 := by simp [emit6IR, cost, blkSteps]
    have hlc : cost (leafOutIR (2 ^ 17) colB6 (2 ^ 18)) t = 22 + 28 * 2 ^ 17 :=
      cost_leafOutIR (2 ^ 17) colB6 (2 ^ 18) t (by decide)
    have cm1 : ∀ src dst, cost (mcpIR stride4 src 1 dst) t = 16 + 13 * stride4 := fun src dst =>
      cost_mcpIR stride4 src 1 dst t (by decide)
    simp only [outBranch4, leaf4OutAllIR, pure4OutAllIR, copy2Lanes4, finLeaf4X, cost, cost_modeEqIR,
      hlc, cm1]
    simp only [stride4]
    omega
  · have hp := (pure4Out_caps tB6 sBInner4_4 0).1
    have hl := (leaf4Out_caps tB6 sBInner4_4 0).1
    have sf := sizeIR_finIR4 (fun m ↦ colB4 0 + str4 0 * (2 * m)) 64
    have h1 : sizeIR (emit6IR (toWord 1)) ≤ 5 := by decide
    have h2 : sizeIR (tcp6IR 12 4) ≤ 100 := by decide
    have h3 : sizeIR (tcp6IR 8 4) ≤ 100 := by decide
    have h4 : ∀ src dst, sizeIR (mcpIR stride4 src 1 dst) = 30 := fun _ _ => rfl
    simp only [outBranch4, leaf4OutAllIR, pure4OutAllIR, copy2Lanes4, finLeaf4X, sizeIR,
      sizeIR_modeEqIR, sf, sizeIR_leafOutIR, h4]
    omega

private theorem sizeIR_wtab_fwd_21 : sizeIR (wtabNIR 21 (tbA' (B4 1) 20)) + sizeIR (fwdNIR 21 20 (tbA' (B4 1) 20)) ≤ 6000 := by
  decide +kernel

private theorem sizeIR_wtab_fwd_23 : sizeIR (wtabNIR 23 (tbA' (B4 0) 22)) + sizeIR (fwdNIR 23 22 (tbA' (B4 0) 22)) ≤ 6000 := by
  decide +kernel

private theorem sizeIR_lam_lane_21 : sizeIR (lamIR 21 20 0 0) + sizeIR (laneIR 21 20 0 0) ≤ 25000 := by
  decide +kernel

private theorem sizeIR_lam_lane_23 : sizeIR (lamIR 23 22 0 0) + sizeIR (laneIR 23 22 0 0) ≤ 25000 := by
  decide +kernel

theorem sizeIR_descInner4_le : sizeIR descInner4 ≤ 120000 := by
  have htr1 : sizeIR (Lv4 FDep4 1).tr ≤ trSz := sizeIR_trF_le 9 5 FDep4.s (colB4 1) (str4 1) 20 (bf4 1) (FDep4.ch 1) (tb4 1) (tS4 1) (by decide)
  have htr0 : sizeIR (Lv4 FDep4 0).tr ≤ 6000 := by
    have hL := sizeIR_expIRLeaf4 22 (wB4 0) (bf4 0 0)
    have hP := sizeIR_expIRPure4 22 (wB4 0) (bf4 0 0)
    simp only [Lv4, expBranch4, trIR, sizeIR, sizeIR_glueIR, sizeIR_modeEqIR, sizeIR_foldsIR, sizeIR_tabsIR]
    omega
  have hgrp1 : sizeIR (groupX 21 20 (B4 1) (colB4 1) (str4 1) (grp4 1 5 64 32)) ≤ 33000 := by
    rw [sizeIR_groupX, sizeIR_lamIR_free, sizeIR_laneIR_free]
    simp only [grp4, ht4, sizeIR_ldF, Nat.reduceAdd]
    have hsb := sizeIR_sbIR_le 21 20 (B4 1) (colB4 1) (str4 1) (d4 1) (tS4 1) 32
    have hw := sizeIR_wtab_fwd_21
    have hl := sizeIR_lam_lane_21
    omega
  have hgrp0 : ∀ nr n K, sizeIR (groupX 23 22 (B4 0) (colB4 0) (str4 0) (grp4 0 nr n K)) ≤ 33000 := fun nr n K => by
    rw [sizeIR_groupX, sizeIR_lamIR_free, sizeIR_laneIR_free]
    simp only [grp4, ht4, sizeIR_ldF, Nat.reduceAdd]
    have hsb := sizeIR_sbIR_le 23 22 (B4 0) (colB4 0) (str4 0) (d4 0) (tS4 0) K
    have hw := sizeIR_wtab_fwd_23
    have hl := sizeIR_lam_lane_23
    omega
  have hg0a := hgrp0 4 32 16
  have hg0b := hgrp0 3 256 128
  change (sizeIR (Lv4 FDep4 1).tr + (1 + (sizeIR (groupX 21 20 (B4 1) (colB4 1) (str4 1) (grp4 1 5 64 32)) + 1 + 1) + 1) + 1) +
    (sizeIR (Lv4 FDep4 0).tr + (1 + (sizeIR (groupX 23 22 (B4 0) (colB4 0) (str4 0) (grp4 0 4 32 16)) +
      (sizeIR (groupX 23 22 (B4 0) (colB4 0) (str4 0) (grp4 0 3 256 128)) + 1 + 1) + 1) + 1) + 1) + 1 ≤ 120000
  have htrSz : trSz = 8192 := rfl
  omega

/-- Structural & budget obligations for `decInner4` (unconditional `BoundsOk` on every domain tape!). -/
structure DecOk4 (dec : XIR) : Prop where
  wf : WF dec
  bounds : ∀ c (π : Proof) (L : Log) (s : St), π.size < 2 ^ 64 → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 → Inv s.M →
    XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length dec s
  cost : ∀ t, cost dec t ≤ 2 ^ 48 - 2 ^ 36 - 1000 + 8000 * t
  outs : ∀ t, outs dec t ≤ outCap

private theorem sizeInnerBudget (check leaf pureIR desc output : XIR)
    (hc : sizeIR check ≤ 50) (hl : sizeIR leaf ≤ 40000) (hp : sizeIR pureIR ≤ 25000)
    (hd : sizeIR desc ≤ 120000) (ho : sizeIR output ≤ 65000) :
    sizeIR (.seq check (.ite rOk4
      (.seq (.seq (modeEqIR 0 rModeF) (.ite rModeF leaf pureIR)) (.seq desc output)) (.blk []))) ≤
        255000 := by
  have hblk : blkSteps ([] : List Prim).length ≤ 10 := by decide
  simp only [sizeIR,sizeIR_modeEqIR]
  omega

theorem sizeIR_decInner4_le : sizeIR decInner4 ≤ 255000 :=
  sizeInnerBudget chkOkInner4IR frontIRLeaf4 frontIRPure4 descInner4 outBranch4
    sizeIR_chkOkInner4IR sizeIR_frontIRLeaf4_le sizeIR_frontIRPure4_le sizeIR_descInner4_le
    outBranch4_struct_cost.2.2.2.2

private theorem boundsOk_of_noLoopT' {I : Array Word} {t : ℕ} :
    ∀ {p : XIR}, NoLoopT p → ∀ s, BoundsOk I t p s
  | .blk _, _, _ => trivial
  | .load _ _, _, _ => trivial
  | .store _ _, _, _ => trivial
  | .input _ _, _, _ => trivial
  | .out _, _, _ => trivial
  | .seq p q, ⟨h1, h2⟩, s => ⟨boundsOk_of_noLoopT' h1 s, boundsOk_of_noLoopT' h2 _⟩
  | .ite _ p q, ⟨h1, h2⟩, s => by rw [BoundsOk]; split_ifs <;> [exact boundsOk_of_noLoopT' h2 s; exact boundsOk_of_noLoopT' h1 s]
  | .loopK _ _ _ b, h, s => fun _ _ => boundsOk_of_noLoopT' (p := b) h _
  | .loopT _ _ _ _, h, _ => False.elim h

theorem decOk4_main : DecOk4 decInner4 where
  wf := ⟨wf_chkOkInner4IR,
    ⟨⟨wf_modeEqIR 0 rModeF (by decide) (by decide), wf_frontIRLeaf4, wf_frontIRPure4⟩,
     descInner4_struct_cost.1, outBranch4_struct_cost.1⟩,
    by simp [WF]⟩
  bounds c π L s hlenPi hq ht hInv hMem := by
    set I := (extractorInput c π L).toArray
    have hchkB : BoundsOk I (extractorInput c π L).length chkOkInner4IR s :=
      boundsOk_of_noLoopT' noLoopT_chkOkInner4IR _
    obtain ⟨hM1, -, hsz1, hok1, -⟩ := chkOkInner4IR_sem I s hInv
    refine ⟨hchkB, ?_⟩
    generalize semXIR I chkOkInner4IR s = s1 at hM1 hsz1 hok1 ⊢
    rw [BoundsOk]
    split_ifs with h0
    · exact boundsOk_of_noLoopT' (by simp [NoLoopT]) _
    · have hok : (I.getD 6 0 = 0 ∧ I.getD 4 0 = toWord pzLeaf4) ∨
          ((I.getD 6 0 = 1 ∨ I.getD 6 0 = 2) ∧ I.getD 4 0 = toWord pzPure4) := hok1.mp h0
      have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
      have hmodeB : BoundsOk I (extractorInput c π L).length (modeEqIR 0 rModeF) s1 :=
        boundsOk_of_noLoopT' (noLoopT_modeEqIR 0 rModeF) _
      obtain ⟨hM2, -, hsz2, hmf2, -⟩ := modeEqIR_sem I s1 hM1 0
      have h0w : (toWord 0 : Word) = 0 := rfl
      rw [h0w] at hmf2
      have hfb : BoundsOk I (extractorInput c π L).length frontBranch4 s1 := by
        refine ⟨hmodeB, ?_⟩
        generalize semXIR I (modeEqIR 0 rModeF) s1 = s2 at hM2 hsz2 hmf2 ⊢
        rw [BoundsOk]
        split_ifs with hf0
        · have hne0 : I.getD 6 0 ≠ 0 := by
            intro heq; rw [heq] at hmf2; simp only [beq_self_eq_true, ↓reduceIte] at hmf2
            rw [hmf2] at hf0; exact absurd hf0 (by decide)
          have hszP : π.size = pzPure4 := by
            rcases hok with ⟨h6, _⟩ | ⟨_, h4⟩
            · exact absurd h6 hne0
            · rw [hI4] at h4
              have := congrArg BitVec.toNat h4
              rwa [toNat_toWord hlenPi, toNat_toWord (by decide : pzPure4 < 2 ^ 64)] at this
          exact boundsOk_of_safe (safe_frontIRPure4 c π L hszP hq ht) wf_frontIRPure4 s2 hM2
        · have heq0 : I.getD 6 0 = 0 := by
            by_contra hne
            have hbf : (I.getD 6 0 == 0) = false := beq_false_of_ne hne
            rw [hbf] at hmf2; simp only [Bool.false_eq_true, ↓reduceIte] at hmf2
            exact hf0 hmf2
          have hszL : π.size = pzLeaf4 := by
            rcases hok with ⟨_, h4⟩ | ⟨h6, _⟩
            · rw [hI4] at h4
              have := congrArg BitVec.toNat h4
              rwa [toNat_toWord hlenPi, toNat_toWord (by decide : pzLeaf4 < 2 ^ 64)] at this
            · rcases h6 with h1 | h2 <;> (rw [heq0] at *; exact absurd (by assumption) (by decide))
          exact boundsOk_of_safe (safe_frontIRLeaf4 c π L hszL hq ht) wf_frontIRLeaf4 s2 hM2
      exact ⟨hfb, boundsOk_of_noLoopT' descInner4_struct_cost.2.1 _,
        boundsOk_of_noLoopT' outBranch4_struct_cost.2.1 _⟩
  cost t := by
    have hchk := cost_chkOkInner4IR t
    have hfL := cost_frontIRLeaf4_le t
    have hfP := cost_frontIRPure4_le t
    have hd := descInner4_struct_cost.2.2.2 t
    have ho := outBranch4_struct_cost.2.2.2.1 t
    have hblk0 : blkSteps ([] : List Prim).length ≤ 10 := by decide
    simp only [decInner4, frontBranch4, cost, cost_modeEqIR]
    have h48 : (2 : ℕ) ^ 48 - 2 ^ 36 - 1000 = 281406257232920 := by norm_num
    rw [h48]
    generalize cost chkOkInner4IR t = c0 at hchk ⊢
    generalize cost frontIRLeaf4 t = c1 at hfL ⊢
    generalize cost frontIRPure4 t = c2 at hfP ⊢
    generalize cost descInner4 t = c3 at hd ⊢
    generalize cost outBranch4 t = c4 at ho ⊢
    omega
  outs t := by
    have ho := outBranch4_struct_cost.2.2.1 t
    simp only [decInner4, frontBranch4, outs, outs_chkOkInner4IR, outs_modeEqIR,
      outs_frontIRLeaf4, outs_frontIRPure4, descInner4_struct_cost.2.2.1]
    omega

/-! ## 6. End-to-End 3-Mode Extraction Soundness (`decInner4_sem`) -/

private theorem bitsToNat_whir_eq {κ : ℕ} (u : Fin κ → Bool) :
    Lvm6.Subfield32.Whir.bitsToNat u = bitsToNat u := rfl

private theorem holdsW_rows4_1 {M : Mem} {capBytes : ByteArray} {L : Log}
    (hrow : ∀ p < 2 ^ 20, ∀ t < 64, rdK M (wB4 1 + 64 * p + t) = (word4Of L capBytes 20 512 p).getD t 0)
    (c0 : ℕ × ℕ × LeanVM.Protocol.Compile.Word) :
    HoldsW M (wB4 1) 20 (0 + 5) (finLeaf4Std.word ([c0, (20, 64, word4Of L capBytes 20 512)].take (finLeaf4Std.i + 1))) := by
  intro p u
  have hu : bitsToNat u < 32 := bitsToNat_lt u
  have hp := p.isLt
  have a0 := hrow p hp (2 * bitsToNat u) (by omega)
  have a1 := hrow p hp (2 * bitsToNat u + 1) (by omega)
  show Lvm6.X.rdE2 M (wB4 1 + 2 * (↑p * 2 ^ 5 + bitsToNat u)) =
    word4K lane4E2 1 (0 + 5) 20 ([c0, (20, 64, word4Of L capBytes 20 512)].take 2) u p
  simp only [word4K, List.take_succ_cons, List.take_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
    lane4E2, Nat.mod_eq_of_lt hp, bitsToNat_whir_eq]
  rw [show wB4 1 + 2 * (↑p * 2 ^ 5 + bitsToNat u) = wB4 1 + 64 * ↑p + 2 * bitsToNat u by ring,
    Lvm6.X.rdE2, show wB4 1 + 64 * (p : ℕ) + 2 * bitsToNat u + 1 = wB4 1 + 64 * p + (2 * bitsToNat u + 1) by omega,
    a0, a1]

private theorem holdsW_rows4_0_leaf {M : Mem} {capBytes : ByteArray} {L : Log}
    (hv : ∀ p < 2 ^ 22, ∀ k < 128,
      rd M (bf4 0 0 + 2 * (128 * p + k)) =
        (match leaf4LaneIdx k with | some idx => (word4Of L capBytes 22 768 p).getD (95 - idx) 0 | none => 0).toBitVec ∧
      rd M (bf4 0 0 + 2 * (128 * p + k) + 1) = 0)
    (c1 : ℕ × ℕ × LeanVM.Protocol.Compile.Word) :
    HoldsW M (bf4 0 0) 22 (0 + 7)
      (midLeaf4Std.word ([(22, 96, word4Of L capBytes 22 768), c1].take (midLeaf4Std.i + 1))) := by
  intro p u
  have hu : bitsToNat u < 128 := bitsToNat_lt u
  obtain ⟨e0, e1⟩ := hv p p.2 (bitsToNat u) hu
  show Lvm6.X.rdE2 M (bf4 0 0 + 2 * (↑p * 2 ^ 7 + bitsToNat u)) =
    word4K lane4KTree96 0 (0 + 7) 22 ([(22, 96, word4Of L capBytes 22 768), c1].take 1) u p
  simp only [word4K, List.take_succ_cons, List.take_zero, List.getElem?_cons_zero,
    lane4KTree96, Nat.mod_eq_of_lt p.2, bitsToNat_whir_eq]
  rw [show bf4 0 0 + 2 * (↑p * 2 ^ 7 + bitsToNat u) = bf4 0 0 + 2 * (128 * ↑p + bitsToNat u) by ring,
    Lvm6.X.rdE2, rdK, rdK, e0, e1]
  cases hidx : leaf4LaneIdx (bitsToNat u) with
  | none =>
    simp only [hidx]
    apply QuadraticAlgebra.ext
    · exact BF64.ofBitVec_toBitVec 0
    · rfl
  | some idx =>
    simp only [hidx, QuadraticAlgebra.algebraMap_eq]
    apply QuadraticAlgebra.ext
    · exact BF64.ofBitVec_toBitVec _
    · rfl

private theorem holdsW_rows4_0_pure {M : Mem} {capBytes : ByteArray} {L : Log}
    (hv : ∀ p < 2 ^ 22, ∀ k < 128,
      rd M (bf4 0 0 + 2 * (128 * p + k)) =
        (if k < 98 then (word4Of L capBytes 22 784 p).getD (97 - k) 0 else 0).toBitVec ∧
      rd M (bf4 0 0 + 2 * (128 * p + k) + 1) = 0)
    (c1 : ℕ × ℕ × LeanVM.Protocol.Compile.Word) :
    HoldsW M (bf4 0 0) 22 (0 + 7)
      (midPure4Std.word ([(22, 98, word4Of L capBytes 22 784), c1].take (midPure4Std.i + 1))) := by
  intro p u
  have hu : bitsToNat u < 128 := bitsToNat_lt u
  obtain ⟨e0, e1⟩ := hv p p.2 (bitsToNat u) hu
  show Lvm6.X.rdE2 M (bf4 0 0 + 2 * (↑p * 2 ^ 7 + bitsToNat u)) =
    word4K (lane4KContig 98) 0 (0 + 7) 22 ([(22, 98, word4Of L capBytes 22 784), c1].take 1) u p
  simp only [word4K, List.take_succ_cons, List.take_zero, List.getElem?_cons_zero,
    lane4KContig, Nat.mod_eq_of_lt p.2, bitsToNat_whir_eq]
  rw [show bf4 0 0 + 2 * (↑p * 2 ^ 7 + bitsToNat u) = bf4 0 0 + 2 * (128 * ↑p + bitsToNat u) by ring,
    Lvm6.X.rdE2, rdK, rdK, e0, e1]
  split_ifs with hk
  · rw [QuadraticAlgebra.algebraMap_eq]
    apply QuadraticAlgebra.ext
    · exact BF64.ofBitVec_toBitVec _
    · rfl
  · apply QuadraticAlgebra.ext
    · exact BF64.ofBitVec_toBitVec 0
    · rfl

private theorem dec4_of_rep {Tc : CT E2 (0 + 7)} {U : Tup E2 (0 + 7)} (hR : RepT (d4 0) Tc U) (x : ℕ) :
    dec4 U x = (Tc (fun i ↦ x.testBit (14 + i)) (bitsToNat fun i : Fin 14 ↦ x.testBit i)).re := by
  have hR' : ∀ u, U u = ∑ j : Fin (2 ^ 14 - 1 + 7 + 1), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) := hR
  set u : Fin (0 + 7) → Bool := fun i ↦ x.testBit (14 + i)
  have hs : ∑ j ∈ Finset.range (2 ^ 14 + 7), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) =
      ∑ j ∈ Finset.range (2 ^ 14 + 7), Polynomial.C (Tc u j) * Lvm6.Whir.novelF j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [novM_eq_novelF (F := E2) (lt_of_lt_of_le (Finset.mem_range.1 hj) (by norm_num))]
  simp only [dec4]
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2)) (2 ^ 14 - 1 + 7 + 1),
    show 2 ^ 14 - 1 + 7 + 1 = 2 ^ 14 + 7 by norm_num, hs, lowMsgF_sum_novelF (by norm_num) (by norm_num)]

private theorem fdep4_bounds (i k : ℕ) (hi : i < 2) (hk : k < 7) :
    (∀ o < 4, regs ≤ FDep4.ch i k + o ∧ FDep4.ch i k + o < bDep4 ∧ FDep4.ch i k + o < colB4 1) ∧
    FDep4.ch i k + 4 < 2 ^ 64 ∧ FDep4.ch i k + 4 ≤ wB4 0 ∧ FDep4.ch i k + 4 ≤ bDep4 := by
  simp only [FDep4, regs, wB4, bDep4, colB4]
  refine ⟨fun o ho => by omega, by omega, by omega, by omega⟩

private theorem fdep4_hi_bounds (k : ℕ) (hk : k < 7) :
    regs ≤ FDep4.hi 0 + 2 * k ∧ FDep4.hi 0 + 2 * k < bDep4 ∧
    regs ≤ FDep4.hi 0 + 2 * k + 1 ∧ FDep4.hi 0 + 2 * k + 1 < bDep4 := by
  simp only [FDep4, regs, bDep4]; omega

private noncomputable def mid4Of (isPure : Bool) : MidLvS E2 WtE (2 ^ 22) 7 (2 ^ 20) 5 :=
  mid4KStd (if isPure then lane4KContig 98 else lane4KTree96)
    (2 ^ 48) (2 ^ 64) (2 ^ 43) (2 ^ 48) foldNeedInner4 64
    (if isPure then whir4_pure_static449.levels else whir4_leaf_static449.levels)
    13 7 22 9 5 20 5 27 5 (24137 - 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem fin4_par_facts :
    (∀ s, finLeaf4Std.t₀ ≤ s → s + 1 < finLeaf4Std.t₀ + 5 →
      (finLeaf4Std.par s).A ≤ (finLeaf4Std.par (s + 1)).A - 1) ∧
    (0 < 5 → 24137 - 5 ≤ (finLeaf4Std.par finLeaf4Std.t₀).A - 1) ∧
    (∀ t, finLeaf4Std.t₀ ≤ t → t < finLeaf4Std.t₀ + 5 → finLeaf4Std.Fv.d + 3 ≤ (finLeaf4Std.par t).A) := by
  refine ⟨fun s h1 h2 => ?_, by decide +kernel, fun t h1 h2 => ?_⟩
  · change 1 ≤ s at h1; change s + 1 < 6 at h2
    have hs : s < 5 := by omega
    interval_cases s <;> decide +kernel
  · change 1 ≤ t at h1; change t < 6 at h2
    interval_cases t <;> decide +kernel

private theorem mid4_par_facts (isPure : Bool) :
    (∀ s, (mid4Of isPure).t₀ ≤ s → s + 1 < (mid4Of isPure).t₀ + 7 →
      ((mid4Of isPure).par s).A ≤ ((mid4Of isPure).par (s + 1)).A - 1) ∧
    (0 < 7 → 264080 - 7 ≤ ((mid4Of isPure).par (mid4Of isPure).t₀).A - 1) ∧
    (∀ t, (mid4Of isPure).t₀ ≤ t → t < (mid4Of isPure).t₀ + 7 →
      (mid4Of isPure).L.d + 3 ≤ ((mid4Of isPure).par t).A) := by
  cases isPure
  · refine ⟨fun s h1 h2 => ?_, by decide +kernel, fun t h1 h2 => ?_⟩
    · change 1 ≤ s at h1; change s + 1 < 8 at h2; have hs : s < 7 := by omega
      interval_cases s <;> decide +kernel
    · change 1 ≤ t at h1; change t < 8 at h2
      interval_cases t <;> decide +kernel
  · refine ⟨fun s h1 h2 => ?_, by decide +kernel, fun t h1 h2 => ?_⟩
    · change 1 ≤ s at h1; change s + 1 < 8 at h2; have hs : s < 7 := by omega
      interval_cases s <;> decide +kernel
    · change 1 ≤ t at h1; change t < 8 at h2
      interval_cases t <;> decide +kernel

private theorem leaf4LaneIdx_lt {k idx : ℕ} (h : leaf4LaneIdx k = some idx) : idx < 96 := by
  unfold leaf4LaneIdx at h; split_ifs at h <;> simp at h <;> omega

/-- Shared 2-level descent semantics: given the front heap state `sf`, proves that `descInner4`
produces `U0` in `colB4 0` representing `pick4 laneFn h` (`256` columns = `128` `E2` lanes)! -/
private theorem descInner4_sem_core {I : Array Word} {L : Log} {h : List Ev} {isPure : Bool}
    {cap0 cap1 : ByteArray} {cl : StackClaim6} {N₀ : ℕ}
    {rs0 : List (Rnd E2)} {o0 : TailOut2 E2 13 27 (2 ^ 22)} {rs1 : List (Rnd E2)} {sc : List E2}
    (hI6 : if isPure then I.getD 6 0 ≠ 0 else I.getD 6 0 = 0)
    (hcm : commits h = [(22, if isPure then 98 else 96, word4Of L cap0 22 (if isPure then 784 else 768)),
                        (20, 64, word4Of L cap1 20 512)])
    (hma : cl.Multiaffine 21)
    (hG0 : GoodRs (mid4Of isPure).L.dom (fun t => ((mid4Of isPure).par t).A) (mid4Of isPure).L.d 7
      (mid4Of isPure).t₀ rs0 ((mid4Of isPure).word ((commits h).take 1)) (WtE.den (w₀4 cl)) cl.2)
    (htf0 : TailFacts2 (mid4Of isPure).L
      (foldsQ (mid4Of isPure).L.dom 7 rs0 ((mid4Of isPure).word ((commits h).take 1)))
      (finLeaf4Std.word ((commits h).take 2))
      (WtE.den (wFolds WtE 7 rs0 (w₀4 cl))) (foldsC 7 rs0 cl.2)
      (aOut (fun t => ((mid4Of isPure).par t).A) (264080 - 7) (mid4Of isPure).t₀ 7)
      (mid4Of isPure).A' o0)
    (hG1 : GoodRs finLeaf4Std.Fv.dom (fun t => (finLeaf4Std.par t).A) finLeaf4Std.Fv.d 5 finLeaf4Std.t₀ rs1
      (finLeaf4Std.word ((commits h).take 2))
      (WtE.den ((mid4Of isPure).wGlue (wFolds WtE 7 rs0 (w₀4 cl)) o0))
      (gluedCSum (foldsC 7 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum))
    (hA1 : aOut (fun t => (finLeaf4Std.par t).A) (mid4Of isPure).A' finLeaf4Std.t₀ 5 ≤
      (agree finLeaf4Std.Fv.dom (finLeaf4Std.Fv.fpoly sc)
        (foldsQ finLeaf4Std.Fv.dom 5 rs1 (finLeaf4Std.word ((commits h).take 2)))).card)
    (hC1 : finLeaf4Std.WOK ((mid4Of isPure).wGlue (wFolds WtE 7 rs0 (w₀4 cl)) o0) →
      WtE.den (wFolds WtE 5 rs1 ((mid4Of isPure).wGlue (wFolds WtE 7 rs0 (w₀4 cl)) o0))
        (finLeaf4Std.Fv.fpoly sc) =
      foldsC 5 rs1 (gluedCSum (foldsC 7 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum))
    (sf : St) (hMf : Inv sf.M) (hOf : sf.o = #[]) (hszf : 2 ^ 36 ≤ sf.M.size)
    (hr0 : ∀ p < 2 ^ 22, ∀ t < (if isPure then 98 else 96),
      rdK sf.M (wB4 0 + (if isPure then 98 else 96) * p + t) =
        (word4Of L cap0 22 (if isPure then 784 else 768) p).getD t 0)
    (hr1 : ∀ p < 2 ^ 20, ∀ t < 64,
      rdK sf.M (wB4 1 + 64 * p + t) = (word4Of L cap1 20 512 p).getD t 0)
    (hch0 : ∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β)
    (hhi0 : ∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0)
    (hch1 : ∀ k < 5, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β)
    (hsc1 : ∀ k < 517, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) :
    let sl0 := semXIR I descInner4 sf
    ∃ U0 : Tup E2 (0 + 7),
      DegLE (2 ^ 14 - 1 + 7) U0 ∧
      264080 - 7 ≤ (agree (domE 22 (by norm_num)) U0
        (word4K (if isPure then lane4KContig 98 else lane4KTree96) 0 (0 + 7) 22 (commits h))).card ∧
      WtE.den (w₀4 cl) U0 = cl.2 ∧
      Inv sl0.M ∧ sl0.o = #[] ∧ sl0.M.size = sf.M.size ∧
      ∀ m < 128, ∀ r < stride4,
        rd sl0.M (colB4 0 + str4 0 * (2 * m) + r) = (dec4 U0 (m * stride4 + r)).toBitVec := by
  intro sl0
  have hw0 : (mid4Of isPure).WOK (w₀4 cl) := ⟨rfl, MA_w₀4 cl hma⟩
  have hw1 : finLeaf4Std.WOK ((mid4Of isPure).wGlue (wFolds WtE 7 rs0 (w₀4 cl)) o0) :=
    hglue_E2Std_2L (by norm_num) (w₀4 cl) hw0 rs0 o0
  obtain ⟨n1_1, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14⟩ := num4_1
  obtain ⟨n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11⟩ := num4_0
  -- Level 1 (`fin_step4`)
  have hW1 : HoldsW sf.M (wB4 1) 20 (0 + 5) (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1))) := by
    rw [hcm]; exact holdsW_rows4_1 hr1 _
  have hsc0 : SclOK sf.M FDep4.s (2 ^ 9 + 5) sc := fun k hk => hsc1 k (lt_of_lt_of_le hk (by decide))
  obtain ⟨st1, st2, st3, st4⟩ := startIR_cols I sf hMf (κ := 9) (ℓ := 5) (sA := FDep4.s) (colB := colB4 1)
    (str := str4 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : colB4 1 + 2 * str4 1 ≤ 2 ^ 36) hszf) (Or.inr (by decide)) hsc0
  generalize hs1a_eq : semXIR I (startIR 9 5 FDep4.s (colB4 1) (str4 1)) sf = s1a at st1 st2 st3 st4
  have hsz1a : 2 ^ 36 ≤ s1a.M.size := by rw [← hs1a_eq, size_sem]; exact hszf
  have hW1a : HoldsW s1a.M (bf4 1 0) 20 (0 + 5) (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1))) := by
    rw [n1_14]; exact hW1.of_frame fun x hx1 hx2 => st2 x (le_trans (by decide : regs ≤ wB4 1) hx1)
      (Or.inl (lt_of_lt_of_le hx2 (by decide : wB4 1 + 2 * (2 ^ 20 * 2 ^ (0 + 5)) ≤ colB4 1)))
  have hch1a : ∀ k < 5, Lvm6.X.rdE2 s1a.M (FDep4.ch 1 k) = ((rs1.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      Lvm6.X.rdE2 s1a.M (FDep4.ch 1 k + 2) = ((rs1.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk => by
    have hb := (fdep4_bounds 1 k (by decide) (Nat.lt_trans hk (by decide))).1
    have hmap : ((rs1.map fun r ↦ (r.α, r.β)).getD k (0, 0)) = ((rs1.getD k default).α, (rs1.getD k default).β) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rs1[k]? <;> rfl
    have e0 := st2 _ (hb 0 (by decide)).1 (Or.inl (hb 0 (by decide)).2.2)
    have e1 := st2 _ (hb 1 (by decide)).1 (Or.inl (hb 1 (by decide)).2.2)
    have e2 := st2 _ (hb 2 (by decide)).1 (Or.inl (hb 2 (by decide)).2.2)
    have e3 := st2 _ (hb 3 (by decide)).1 (Or.inl (hb 3 (by decide)).2.2)
    rw [Nat.add_zero] at e0
    have h21 : FDep4.ch 1 k + 2 + 1 = FDep4.ch 1 k + 3 := rfl
    rw [hmap, rdE2_of_frame e0 e1, rdE2_of_frame e2 (h21 ▸ e3)]
    exact hch1 k hk
  obtain ⟨t1a, t1b, t1c, t1d, t1e, t1f⟩ := trIR_sem I (h := 20) (by decide) (m := 0) (j := 5)
    (rs1.map fun r ↦ (r.α, r.β)) _ s1a st3 (by norm_num)
    (fun k hk => ⟨(n1_4 k hk).1, lt_of_le_of_lt (n1_4 k hk).2.1 (by norm_num), (n1_4 k hk).2.1.trans hsz1a⟩)
    (fun k hk => ⟨(fdep4_bounds 1 k (by decide) (Nat.lt_trans hk (by decide))).1 0 (by decide) |>.1,
      (fdep4_bounds 1 k (by decide) (Nat.lt_trans hk (by decide))).2.1⟩) n1_5
    (fun k hk k' _ hk' => Or.inl (le_trans (fdep4_bounds 1 k (by decide) (Nat.lt_trans hk (by decide))).2.2.1 (n1_4 k' hk').2.2))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : tb4 1 + 10 ≤ 2 ^ 36) hsz1a) (le_trans (by decide : tS4 1 + 10 ≤ 2 ^ 36) hsz1a)
    n1_7 hW1a hch1a
  have hLv1 : LvRun4 I 20 (Lv4 FDep4 1) sf (d4 1) (tb4 1) (tS4 1) 0 5 (nc4 1) 64 bDep4
      (domE 20 (by norm_num)) rs1 (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1))) (fun _ x ↦ sc.getD x 0) := by
    have hchEq1 : (fun k => FDep4.ch 1 k + 0) = FDep4.ch 1 := funext fun _ => Nat.add_zero _
    have htr1 : semXIR I (Lv4 FDep4 1).tr sf =
        semXIR I (trIR 20 0 5 (bf4 1) (FDep4.ch 1) (tb4 1) (tS4 1)) s1a := by
      change semXIR I (trF 9 5 FDep4.s (colB4 1) (str4 1) 20 (bf4 1) (FDep4.ch 1) (tb4 1) (tS4 1)) sf = _
      rw [trF, semXIR_seq, hs1a_eq]
    rw [hchEq1, ← htr1] at t1a t1b t1c t1d t1f
    refine lvRun4_post I 20 (Lv4 FDep4 1) sf s1a (by decide)
      (Out := fun x => (∀ k, 1 ≤ k → k ≤ 5 → x < bf4 1 k ∨ bf4 1 k + bsz 20 0 5 k ≤ x) ∧
        (x < tb4 1 ∨ tb4 1 + 10 ≤ x) ∧ (x < tS4 1 ∨ tS4 1 + 10 ≤ x))
      st4 (fun u i' x hx => st1 u i' x (lt_of_lt_of_le hx (by decide)))
      (fun x hx hlo => st2 x hx (Or.inl (lt_of_lt_of_le hlo (by decide : bDep4 ≤ colB4 1))))
      t1a t1b t1c t1d (fun x hx ho => t1f x hx ho.1 ho.2.1 ho.2.2)
      (fun x hx1 _ => ⟨fun k hk1 hk2 => Or.inr (le_trans (n1_6 k hk2 hk1).2 hx1),
        Or.inr (le_trans (by decide : tb4 1 + 10 ≤ colB4 1) hx1),
        Or.inr (le_trans (by decide : tS4 1 + 10 ≤ colB4 1) hx1)⟩) (by decide)
      (fun x hx => ⟨fun k hk1 hk2 => Or.inl (lt_of_lt_of_le hx (n1_6 k hk2 hk1).1),
        Or.inl (lt_of_lt_of_le hx n1_8), Or.inl (lt_of_lt_of_le hx (by decide : bDep4 ≤ tS4 1))⟩)
      (fun k hk => lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (n1_4 k hk).2.1) (by norm_num))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) n1_12 (by decide) (by decide) (by decide) n1_11
      (fun hL => grpsOK4 (i := 1) (by decide) _ (by rw [show (semXIR I (Lv4 FDep4 1).tr sf).M.size = sf.M.size from size_sem ..]; exact hszf) t1b hL)
      n1_1 n1_2
  obtain ⟨U1, hU1, hA1', hW1', ⟨Tc1, hRc1, hCc1⟩, hI1, hO1, hF1⟩ :=
    fin_step4 I (Lv4 FDep4 1) sf finLeaf4Std fin4_par_facts.1 fin4_par_facts.2.1 fin4_par_facts.2.2
      (fun _ => rfl) _ _ (commits h) hw1 rs1 sc hG1 hA1 hC1
      ⟨tb4 1, tS4 1, nc4 1, _, rep_fpoly (κ := 9) (ℓ := 5) (by norm_num) (by norm_num) sc, hLv1⟩
  generalize hsl1_eq : semXIR I (levelX4 20 (Lv4 FDep4 1)) sf = sl1 at hCc1 hI1 hO1 hF1
  have hszL1 : 2 ^ 36 ≤ sl1.M.size := by rw [← hsl1_eq, size_sem]; exact hszf
  -- Level 0 (`mid_step4`): `glueIR 9 5 7 ; expBranch4 ; trIR 22 0 7`
  have hhi0' : SclOK sl1.M (FDep4.hi 0) 7 o0.hi := fun k hk => by
    have hb := fdep4_hi_bounds k hk
    rw [rdE2_of_frame (hF1 _ hb.1 hb.2.1) (hF1 _ hb.2.2.1 hb.2.2.2)]; exact hhi0 k hk
  obtain ⟨g1, g2, g3, g4⟩ := glueIR_cols I sl1 hI1 (κ' := 9) (ℓ' := 5) (ℓ := 7) (colB' := colB4 1) (str' := str4 1)
    (hA := FDep4.hi 0) (colB := colB4 0) (str := str4 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : colB4 0 + 2 * str4 0 ≤ 2 ^ 36) hszL1)
    (Or.inr (by decide)) (Or.inr (by decide))
    (fun u i' x hx => hCc1 u i' (lt_of_lt_of_le (Nat.add_lt_add_left i'.isLt _) (by have := bitsToNat_lt u; exact Nat.add_le_of_le_sub (by decide) (by have h := Nat.mul_le_mul_left 2 (Nat.le_sub_one_of_lt this); exact le_trans h (by decide)))) x (lt_of_lt_of_le hx (by decide))) hhi0'
  generalize hs0a_eq : semXIR I (glueIR 9 5 7 (colB4 1) (str4 1) (FDep4.hi 0) (colB4 0) (str4 0)) sl1 = s0a at g1 g2 g3 g4
  have hsz0a : 2 ^ 36 ≤ s0a.M.size := by rw [← hs0a_eq, size_sem]; exact hszL1
  have hW0_and_exp :
      let s0b := semXIR I expBranch4 s0a
      Inv s0b.M ∧ s0b.o = s0a.o ∧ s0b.M.size = s0a.M.size ∧
      HoldsW s0b.M (bf4 0 0) 22 (0 + 7) ((mid4Of isPure).word ((commits h).take ((mid4Of isPure).i + 1))) ∧
      ∀ x, regs ≤ x → (x < bf4 0 0 ∨ bf4 0 0 + bsz 22 0 7 0 ≤ x) → rd s0b.M x = rd s0a.M x := by
    intro s0b
    have hbsz0 : bsz 22 0 7 0 = 256 * 2 ^ 22 := by decide
    obtain ⟨em1, em2, em3, em4, em5⟩ := modeEqIR_sem I s0a g3 0
    have hfrW0 : ∀ p < 2 ^ 22, ∀ t < (if isPure then 98 else 96),
        rd (semXIR I (modeEqIR 0 rModeF) s0a).M (wB4 0 + (if isPure then 98 else 96) * p + t) =
          ((word4Of L cap0 22 (if isPure then 784 else 768) p).getD t 0).toBitVec := fun p hp t ht' => by
      have hlt : wB4 0 + (if isPure then 98 else 96) * p + t < bDep4 := by
        cases isPure
        · simp only [Bool.false_eq_true, ↓reduceIte] at ht' ⊢
          have hmul : 96 * p + t < 96 * 2 ^ 22 := by
            have := Nat.mul_le_mul_left 96 (Nat.le_sub_one_of_lt hp)
            have : 96 * (2 ^ 22 - 1) + 96 = 96 * 2 ^ 22 := by decide
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht' _) (le_trans (Nat.add_le_add_right ‹_› 96) (le_of_eq this))
          exact lt_of_lt_of_le (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left hmul _) (by decide)
        · simp only [↓reduceIte] at ht' ⊢
          have hmul : 98 * p + t < 98 * 2 ^ 22 := by
            have := Nat.mul_le_mul_left 98 (Nat.le_sub_one_of_lt hp)
            have : 98 * (2 ^ 22 - 1) + 98 = 98 * 2 ^ 22 := by decide
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht' _) (le_trans (Nat.add_le_add_right ‹_› 98) (le_of_eq this))
          exact lt_of_lt_of_le (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left hmul _) (by decide)
      have hrg : regs ≤ wB4 0 + (if isPure then 98 else 96) * p + t :=
        le_trans (by decide : regs ≤ wB4 0) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      rw [em5 _ hrg, g2 _ hrg (Or.inl (lt_of_lt_of_le hlt (by decide : bDep4 ≤ colB4 0))), hF1 _ hrg hlt]
      have hk := hr0 p hp t ht'
      simp only [rdK, wK] at hk
      rw [← hk, BF64.toBitVec_ofBitVec]
    simp only [s0b, expBranch4, semXIR_seq, semXIR_ite]
    cases isPure
    · simp only [Bool.false_eq_true, ↓reduceIte] at hI6 hcm hfrW0 ⊢
      have hcond : rd (semXIR I (modeEqIR 0 rModeF) s0a).M rModeF ≠ 0 := by rw [em4, hI6]; decide
      rw [ite_eq_right hcond]
      obtain ⟨e1, e2, e3, e4⟩ := expIRLeaf4_sem I (semXIR I (modeEqIR 0 rModeF) s0a) em1
        (h := 22) (base := wB4 0) (buf := bf4 0 0) (by decide) (by decide) (by decide) (by decide)
        (le_trans (by decide : bf4 0 0 + 256 * 2 ^ 22 ≤ 2 ^ 36) (em3.symm ▸ hsz0a)) (Or.inl (by decide))
      refine ⟨e1, e2.trans em2, (size_sem ..).trans em3, ?_, fun x hx hxo => (e4 x hx (hbsz0 ▸ hxo)).trans (em5 x hx)⟩
      rw [hcm]
      refine holdsW_rows4_0_leaf (fun p hp k hk => ?_) _
      obtain ⟨ea, eb⟩ := e3 p hp k hk
      refine ⟨?_, eb⟩
      rw [ea]
      cases hidx : leaf4LaneIdx k with
      | none => rfl
      | some idx =>
        have hlt96 : idx < 96 := leaf4LaneIdx_lt hidx
        exact hfrW0 p hp (95 - idx) (by clear * - hlt96; omega)
    · simp only [↓reduceIte] at hI6 hcm hfrW0 ⊢
      have hcond : rd (semXIR I (modeEqIR 0 rModeF) s0a).M rModeF = 0 := by
        have h0 : (toWord 0 : Word) = 0 := rfl
        rw [em4, h0, beq_false_of_ne hI6]; rfl
      rw [ite_eq_left hcond]
      obtain ⟨e1, e2, e3, e4⟩ := expIRPure4_sem I (semXIR I (modeEqIR 0 rModeF) s0a) em1
        (h := 22) (base := wB4 0) (buf := bf4 0 0) (by decide) (by decide) (by decide) (by decide)
        (le_trans (by decide : bf4 0 0 + 256 * 2 ^ 22 ≤ 2 ^ 36) (em3.symm ▸ hsz0a)) (Or.inl (by decide))
      refine ⟨e1, e2.trans em2, (size_sem ..).trans em3, ?_, fun x hx hxo => (e4 x hx (hbsz0 ▸ hxo)).trans (em5 x hx)⟩
      rw [hcm]
      refine holdsW_rows4_0_pure (fun p hp k hk => ?_) _
      obtain ⟨ea, eb⟩ := e3 p hp k hk
      refine ⟨?_, eb⟩
      rw [ea]
      split_ifs with hk98
      · rw [show wB4 0 + 98 * p + 97 - k = wB4 0 + 98 * p + (97 - k) by clear * - hk98; omega]
        exact hfrW0 p hp (97 - k) (by clear * - hk98; omega)
      · rfl
  obtain ⟨eb1, eb2, eb3, hW0b, eb5⟩ := hW0_and_exp
  generalize hs0b_eq : semXIR I expBranch4 s0a = s0b at eb1 eb2 eb3 hW0b eb5
  have hsz0b : 2 ^ 36 ≤ s0b.M.size := by rw [eb3]; exact hsz0a
  have hch0b : ∀ k < 7, Lvm6.X.rdE2 s0b.M (FDep4.ch 0 k) = ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      Lvm6.X.rdE2 s0b.M (FDep4.ch 0 k + 2) = ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk => by
    have hb := (fdep4_bounds 0 k (by decide) hk).1
    have hmap : ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)) = ((rs0.getD k default).α, (rs0.getD k default).β) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rs0[k]? <;> rfl
    have hcell : ∀ y, regs ≤ y → y < bDep4 → rd s0b.M y = rd sf.M y := fun y hy1 hy2 => by
      rw [eb5 y hy1 (Or.inl (lt_of_lt_of_le hy2 (by decide : bDep4 ≤ bf4 0 0))),
        g2 y hy1 (Or.inl (lt_of_lt_of_le hy2 (by decide : bDep4 ≤ colB4 0))), hF1 y hy1 hy2]
    have e0 := hcell _ (hb 0 (by decide)).1 (hb 0 (by decide)).2.1
    have e1 := hcell _ (hb 1 (by decide)).1 (hb 1 (by decide)).2.1
    have e2 := hcell _ (hb 2 (by decide)).1 (hb 2 (by decide)).2.1
    have e3 := hcell _ (hb 3 (by decide)).1 (hb 3 (by decide)).2.1
    rw [Nat.add_zero] at e0
    have h21 : FDep4.ch 0 k + 2 + 1 = FDep4.ch 0 k + 3 := rfl
    rw [hmap, rdE2_of_frame e0 e1, rdE2_of_frame e2 (h21 ▸ e3)]
    exact hch0 k hk
  obtain ⟨t0a, t0b, t0c, t0d, t0e, t0f⟩ := trIR_sem I (h := 22) (by decide) (m := 0) (j := 7)
    (rs0.map fun r ↦ (r.α, r.β)) ((mid4Of isPure).word ((commits h).take ((mid4Of isPure).i + 1))) s0b eb1 (by norm_num)
    (fun k hk => ⟨(n0_4 k hk).1, lt_of_le_of_lt (n0_4 k hk).2.1 (by norm_num), (n0_4 k hk).2.1.trans hsz0b⟩)
    (fun k hk => ⟨(fdep4_bounds 0 k (by decide) hk).1 0 (by decide) |>.1, (fdep4_bounds 0 k (by decide) hk).2.1⟩) n0_5
    (fun k hk k' _ hk' => Or.inl (le_trans (fdep4_bounds 0 k (by decide) hk).2.2.2
      (le_trans (by decide : bDep4 ≤ colB4 1 + str4 1 * 64) (n0_4 k' hk').2.2.1)))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : tb4 0 + 14 ≤ 2 ^ 36) hsz0b) (le_trans (by decide : tS4 0 + 14 ≤ 2 ^ 36) hsz0b)
    n0_6 hW0b hch0b
  have hLv0 : LvRun4 I 22 (Lv4 FDep4 0) sl1 (d4 0) (tb4 0) (tS4 0) 0 7 (nc4 0) 256 0
      (domE 22 (by norm_num)) rs0 ((mid4Of isPure).word ((commits h).take ((mid4Of isPure).i + 1))) (candC 14 Tc1 o0.hi) := by
    have hchEq0 : (fun k => FDep4.ch 0 k + 0) = FDep4.ch 0 := funext fun _ => Nat.add_zero _
    have htr0 : semXIR I (Lv4 FDep4 0).tr sl1 =
        semXIR I (trIR 22 0 7 (bf4 0) (FDep4.ch 0) (tb4 0) (tS4 0)) s0b := by
      change semXIR I (.seq (glueIR 9 5 7 (colB4 1) (str4 1) (FDep4.hi 0) (colB4 0) (str4 0))
        (.seq expBranch4 (trIR 22 0 7 (bf4 0) (FDep4.ch 0) (tb4 0) (tS4 0)))) sl1 = _
      rw [semXIR_seq, hs0a_eq, semXIR_seq, hs0b_eq]
    rw [hchEq0, ← htr0] at t0a t0b t0c t0d t0f
    refine lvRun4_post I 22 (Lv4 FDep4 0) sl1 s0a (by decide)
      (Out := fun x => (∀ k ≤ 7, x < bf4 0 k ∨ bf4 0 k + bsz 22 0 7 k ≤ x) ∧
        (x < tb4 0 ∨ tb4 0 + 14 ≤ x) ∧ (x < tS4 0 ∨ tS4 0 + 14 ≤ x))
      g4 (fun u i' x hx => g1 u i' x (lt_of_lt_of_le hx (by decide)))
      (fun _ _ h0 => absurd h0 (Nat.not_lt_zero _))
      t0a t0b t0c (t0d.trans eb2) (fun x hx ho => (t0f x hx (fun k _ hk => ho.1 k hk) ho.2.1 ho.2.2).trans (eb5 x hx (ho.1 0 (Nat.zero_le 7))))
      (fun x hx1 _ => ⟨fun k hk => Or.inr (le_trans (n0_4 k hk).2.2.2 hx1),
        Or.inr (le_trans (by decide : tb4 0 + 14 ≤ colB4 0) hx1),
        Or.inr (le_trans (by decide : tS4 0 + 14 ≤ colB4 0) hx1)⟩) (by decide)
      (fun _ h0 => absurd h0 (Nat.not_lt_zero _))
      (fun k hk => lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (n0_4 k hk).2.1) (by norm_num))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) n0_9 (by decide) (by decide) (by decide) (Nat.zero_le _)
      (fun hL => grpsOK4 (i := 0) (by decide) _ (by rw [show (semXIR I (Lv4 FDep4 0).tr sl1).M.size = sl1.M.size from size_sem ..]; exact hszL1) t0b hL)
      n0_1 n0_2
  have hrep0 : RepT ((mid4Of isPure).L.d) (candC 14 Tc1 o0.hi) ((mid4Of isPure).L.cand o0.hi U1) :=
    rep_cand (ko := 13) (ℓ := 7) (h := 22) (κ' := 9) (ℓ' := 5) (h' := 20) (kq := 5) (t := 27) (c := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hRc1 o0.hi
  obtain ⟨U0, hU0, hA0, hW0, ⟨Tc0, hRc0, hCc0⟩, hI0, hO0, -⟩ :=
    mid_step4 I (Lv4 FDep4 0) sl1 (mid4Of isPure) (.fin finLeaf4Std)
      (mid4_par_facts isPure).1 (mid4_par_facts isPure).2.1 (mid4_par_facts isPure).2.2
      rfl rfl rfl (fun w hw rs hi => hWH_E (by norm_num) w hw rs hi)
      (fun w hw rs o => den_wGlueE2Std_2L 13 7 22 9 5 20 5 27 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (wFolds WtE 7 rs w) (by rw [wFolds_fst]; exact hw.1) o)
      (fun _ => rfl) (w₀4 cl) cl.2 (commits h) hw0 rs0 o0 hG0 htf0 U1 hU1 hA1' hW1'
      ⟨tb4 0, tS4 0, nc4 0, candC 14 Tc1 o0.hi, hrep0, hLv0⟩
  have hsl0Eq : sl0 = semXIR I (levelX4 22 (Lv4 FDep4 0)) sl1 := by
    simp only [sl0, descInner4, semXIR_seq, hsl1_eq]
  rw [hsl0Eq]
  have hword0 : (mid4Of isPure).word ((commits h).take ((mid4Of isPure).i + 1)) =
      word4K (if isPure then lane4KContig 98 else lane4KTree96) 0 (0 + 7) 22 (commits h) := by
    funext u p
    simp only [mid4Of, mid4KStd, word4K, List.getElem?_take, show 0 < 0 + 1 by decide, ↓reduceIte]
  rw [hword0] at hA0
  refine ⟨U0, hU0, hA0, hW0, hI0, hO0.trans (hO1.trans hOf), (size_sem ..).trans (by rw [← hsl1_eq, size_sem]), ?_⟩
  intro m hm r hr
  let u : Fin (0 + 7) → Bool := fun k ↦ m.testBit k
  have hu : bitsToNat u = m := bitsToNat_testBit (κ := 0 + 7) (by clear * - hm; norm_num; omega)
  have e1 : (fun k : Fin (0 + 7) ↦ (m * stride4 + r).testBit (14 + k)) = u := funext fun k ↦ by
    have hdiv : (m * stride4 + r) / 2 ^ 14 = m := by clear * - hr; simp only [stride4] at hr ⊢; omega
    rw [show 14 + (k : ℕ) = k + 14 by omega, ← Nat.testBit_div_two_pow, hdiv]
  have e2 : bitsToNat (fun k : Fin 14 ↦ (m * stride4 + r).testBit k) = r := by
    have hmod : (m * stride4 + r) % 2 ^ 14 = r := by clear * - hr; simp only [stride4] at hr ⊢; omega
    have : (fun k : Fin 14 ↦ (m * stride4 + r).testBit k) = fun k : Fin 14 ↦ r.testBit k := funext fun k ↦ by
      have hk : (k : ℕ) < 14 := k.isLt
      have htb := Nat.testBit_mod_two_pow (m * stride4 + r) 14 k
      simp only [decide_eq_true hk, Bool.true_and, hmod] at htb
      exact htb.symm
    rw [this]; exact bitsToNat_testBit (κ := 14) (by clear * - hr; simp only [stride4] at hr; omega)
  have hStrLe : stride4 ≤ (mid4Of isPure).L.d + 1 := by cases isPure <;> decide
  have hc := hCc0 u 0 (by rw [hu]; clear * - hm; omega) r (lt_of_lt_of_le hr hStrLe)
  dsimp only [Lv4] at hc
  rw [hu, Fin.val_zero, Nat.add_zero, coord0_E2] at hc
  rw [dec4_of_rep hRc0, e1, e2]
  have hbf : wK (rd (semXIR I (levelX4 22 (Lv4 FDep4 0)) sl1).M (colB4 0 + str4 0 * (2 * m) + r)) = (Tc0 u r).re := hc
  rw [← hbf, wK, BF64.toBitVec_ofBitVec]

/-! ### Output Semantics Helpers (`finIR4_sem`, `child4_fits`, `hdr4` Tape Bridges) -/

private theorem finIR4_sem (I : Array Word) (src : ℕ → ℕ)
    (hsrc : ∀ m < 64, regs ≤ src m ∧ src m + stride4 < 2 ^ 64 ∧
      (src m + stride4 ≤ colB6 ∨ colB6 + 64 * stride4 ≤ src m)) :
    ∀ k ≤ 64, ∀ s : St, Inv s.M → colB6 + 64 * stride4 ≤ s.M.size →
      (∀ m < k, ∀ r < stride4, rd (semXIR I (finIR4 src k) s).M (colB6 + m * stride4 + r) = rd s.M (src m + r)) ∧
      (∀ x, regs ≤ x → (x < colB6 ∨ colB6 + k * stride4 ≤ x) → rd (semXIR I (finIR4 src k) s).M x = rd s.M x) ∧
      Inv (semXIR I (finIR4 src k) s).M ∧ (semXIR I (finIR4 src k) s).o = s.o
  | 0, _, s, hM, _ => by
    have e : semXIR I (finIR4 src 0) s = s := by simp [finIR4, semXIR, runPrims]
    rw [e]; exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ ↦ rfl, hM, rfl⟩
  | k + 1, hk, s, hM, hsz => by
    obtain ⟨a1, a2, a3, a4⟩ := finIR4_sem I src hsrc k (by omega) s hM hsz
    obtain ⟨r1, r2, r3⟩ := hsrc k (by omega)
    have z1 := size_sem I (finIR4 src k) s
    simp only [stride4, colB6, regs] at r1 r2 r3 hsz
    simp only [finIR4, semXIR_seq]
    generalize semXIR I (finIR4 src k) s = s1 at a1 a2 a3 a4 z1
    obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s1 a3 (n := stride4) (src := src k) (str := 1)
      (dst := colB6 + k * stride4)
      (by decide)
      (by simp only [stride4]; omega)
      (by norm_num)
      (by simp only [regs, colB6]; omega)
      (by simp only [colB6, stride4]; omega)
      (by simp only [colB6, stride4]; omega)
      (fun i hi => by simp only [colB6, stride4] at hi ⊢; omega)
      (fun i _ => by simp only [regs]; omega)
    have c4 := sem_o I (mcpIR stride4 (src k) 1 (colB6 + k * stride4)) s1 (hasOut_mcpIR _ _ _ _)
    refine ⟨fun m hm r hr ↦ ?_, fun x hx hxo ↦ ?_, c3, c4.trans a4⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · rw [c2 _ (by simp only [regs, colB6]; omega) (Or.inl (by nlinarith)), a1 m hm r hr]
      · rw [c1 r hr, Nat.one_mul, a2 _ (by simp only [regs]; omega) (by simp only [colB6, stride4] at hr ⊢; omega)]
    · rw [c2 x hx (hxo.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (by nlinarith))),
        a2 x hx (hxo.elim Or.inl (fun h ↦ Or.inr (by nlinarith)))]

private theorem copy2Lanes4_sem (I : Array Word) (m0 : ℕ) (hm0 : m0 + 1 < 128) (s : St) (hM : Inv s.M)
    (hsz : tB6 + 2 * stride4 ≤ s.M.size) :
    let s' := semXIR I (copy2Lanes4 m0) s
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
      (∀ r < stride4, rd s'.M (tB6 + r) = rd s.M (colB4 0 + str4 0 * (2 * m0) + r)) ∧
      (∀ r < stride4, rd s'.M (tB6 + stride4 + r) = rd s.M (colB4 0 + str4 0 * (2 * (m0 + 1)) + r)) ∧
      ∀ x, regs ≤ x → (x < tB6 ∨ tB6 + 2 * stride4 ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  simp only [s', copy2Lanes4, semXIR_seq]
  simp only [tB6, stride4] at hsz
  obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s hM (n := stride4) (src := colB4 0 + str4 0 * (2 * m0)) (str := 1)
    (dst := tB6)
    (by decide)
    (by simp only [colB4, str4, ht4, stride4]; omega)
    (by norm_num)
    (by decide)
    (by decide)
    (by simp only [tB6, stride4]; omega)
    (fun i hi => Or.inr (by simp only [tB6, colB4, str4, ht4, stride4] at hi ⊢; omega))
    (fun i _ => by simp only [regs, colB4, str4, ht4]; omega)
  have o1 := sem_o I (mcpIR stride4 (colB4 0 + str4 0 * (2 * m0)) 1 tB6) s (hasOut_mcpIR _ _ _ _)
  have z1 := size_sem I (mcpIR stride4 (colB4 0 + str4 0 * (2 * m0)) 1 tB6) s
  generalize semXIR I (mcpIR stride4 (colB4 0 + str4 0 * (2 * m0)) 1 tB6) s = s1 at c1 c2 c3 o1 z1
  have hsz1 : 70057984 + 2 * 16384 ≤ s1.M.size := by rw [z1]; exact hsz
  obtain ⟨d1, d2, d3⟩ := mcpIR_sem I s1 c3 (n := stride4) (src := colB4 0 + str4 0 * (2 * (m0 + 1))) (str := 1)
    (dst := tB6 + stride4)
    (by decide)
    (by simp only [colB4, str4, ht4, stride4]; omega)
    (by norm_num)
    (by decide)
    (by decide)
    (by simp only [tB6, stride4]; omega)
    (fun i hi => Or.inr (by simp only [tB6, colB4, str4, ht4, stride4] at hi ⊢; omega))
    (fun i _ => by simp only [regs, colB4, str4, ht4]; omega)
  have o2 := sem_o I (mcpIR stride4 (colB4 0 + str4 0 * (2 * (m0 + 1))) 1 (tB6 + stride4)) s1 (hasOut_mcpIR _ _ _ _)
  have z2 := size_sem I (mcpIR stride4 (colB4 0 + str4 0 * (2 * (m0 + 1))) 1 (tB6 + stride4)) s1
  refine ⟨d3, o2.trans o1, z2.trans z1, fun r hr => ?_, fun r hr => ?_, fun x hx hxo => ?_⟩
  · rw [d2 _ (by simp only [regs, tB6]; omega) (Or.inl (by simp only [stride4] at hr ⊢; omega)), c1 r hr, Nat.one_mul]
  · rw [d1 r hr, Nat.one_mul, c2 _ (by simp only [regs, colB4, str4, ht4]; omega) (Or.inr (by simp only [tB6, colB4, str4, ht4, stride4]; omega))]
  · rw [d2 x hx (by simp only [tB6, stride4] at hxo ⊢; omega), c2 x hx (by simp only [tB6, stride4] at hxo ⊢; omega)]

private theorem readEntries_len_and_bound4 (B : List UInt8) : ∀ (o : ℕ) (ls : List ℕ),
    (Lvm.QLink.readEntries B o ls).length = ls.length ∧
    ∀ e ∈ Lvm.QLink.readEntries B o ls, ∃ len ∈ ls, e.1.size ≤ len
  | _, [] => ⟨rfl, fun _ h => by cases h⟩
  | o, len :: ls => by
    obtain ⟨hl, hb⟩ := readEntries_len_and_bound4 B (o + 40 + len) ls
    refine ⟨by simp [Lvm.QLink.readEntries, hl], fun e he => ?_⟩
    simp only [Lvm.QLink.readEntries, List.mem_cons] at he
    rcases he with rfl | hmem
    · refine ⟨len, by simp, ?_⟩
      show ((B.drop (o + 8)).take len).length ≤ len
      exact List.length_take_le len _
    · obtain ⟨l', hl', hle⟩ := hb e hmem
      exact ⟨l', by simp [hl'], hle⟩

private theorem child4_fits_plan {P : List Lvm6.Q.PE6} (hLen : P.length < 2 ^ 16)
    (hMax : P.all (fun e => decide (e.len < 2 ^ 32)) = true)
    (ws : List Word) (f : ℕ → Lvm.FK) (b : ℕ) :
    let tr := Lvm6.Q.decode6 P ws
    Signed.Fits ⟨reassemble4 P tr, tr, Lvm.QSig.sigAt' f b⟩ := by
  intro tr
  obtain ⟨hTrLen, hTrB⟩ := readEntries_len_and_bound4 (wordsBytes ws) 1 (P.map Lvm6.Q.PE6.len)
  have hTrSize : ∀ e ∈ tr, e.1.size < 2 ^ 32 := fun e he => by
    obtain ⟨len, hmem, hle⟩ := hTrB e he
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hmem
    have hlt := of_decide_eq_true (List.all_eq_true.mp hMax pe hpe)
    omega
  have hEach : ∀ i < P.length, (contrib4 tr i (P.getD i default)).length ≤ 2 ^ 32 := fun i _ => by
    have hle : (contrib4 tr i (P.getD i default)).length ≤ (tr.getD i default).1.size :=
      contrib4_length_le tr i (P.getD i default)
    have hQ : (tr.getD i default).1.size < 2 ^ 32 := by
      rw [List.getD_eq_getElem?_getD]
      cases hget : tr[i]? with
      | none => simp [default]
      | some e => exact hTrSize e (List.mem_of_getElem? hget)
    omega
  have hBody : (bodyTo4 tr P P.length).length ≤ P.length * 2 ^ 32 := by
    unfold bodyTo4
    rw [List.length_flatMap]
    have hle : ∀ l : List ℕ, (∀ i ∈ l, i < P.length) →
        (l.map fun i => (contrib4 tr i (P.getD i default)).length).sum ≤ l.length * 2 ^ 32 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        have ha := hEach a (hl a (by simp))
        have hrest := ih (fun x hx => hl x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    simpa using hle (List.range P.length) (fun i hi => List.mem_range.mp hi)
  refine ⟨?_, ?_, fun e he => (hTrSize e he).trans (by decide), BitVec.isLt _,
    by simp [Lvm.QSig.sigAt'], by simp [Lvm.QSig.sigAt']⟩
  · change (bodyTo4 tr P P.length).length < 2 ^ 64
    have hmul : P.length * 2 ^ 32 < 2 ^ 16 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hLen (by decide)
    omega
  · change tr.length < 2 ^ 64
    rw [show tr.length = P.length by simpa [tr, Lvm6.Q.decode6] using hTrLen]
    omega

private theorem planPure4_ok_fits :
    planPure4_t7.length < 2 ^ 16 ∧
    planPure4_t7.all (fun e => decide (e.len < 2 ^ 32)) = true := by
  decide +kernel

private theorem planLeaf4_ok_fits :
    planLeaf4_t8.length < 2 ^ 16 ∧
    planLeaf4_t8.all (fun e => decide (e.len < 2 ^ 32)) = true := by
  decide +kernel

private theorem tape_word_u64At {c : Digest} {π : Proof} {L : Log} (h16 : 16 ≤ π.size) :
    (extractorInput c π L).toArray.getD 6 0 = toWord (Lvm.u64At π 8) := by
  rw [show (6 : ℕ) = 5 + 1 by rfl, tape_word (by omega),
    show Lvm.u64At π 8 = (Lvm.laneAt π 8).toNat from rfl, Lvm.VEq.toNat_laneAt,
    ← Fin.sum_univ_eq_sum_range]
  refine congrArg toWord (Finset.sum_congr rfl fun k _ => ?_)
  have hlt : 8 * 1 + k.val < π.data.size := by change 8 * 1 + k.val < π.size; omega
  have hlt8 : 8 + k.val < π.data.size := by change 8 + k.val < π.size; omega
  have hget : π.get! (8 + k.val) = π.data[8 + k.val]'hlt8 := by
    change π.data.getD (8 + k.val) 0 = _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt8, Option.getD_some]
  rw [hget, List.getD_eq_getElem?_getD, Array.getElem?_toList,
    Array.getElem?_eq_getElem hlt, Option.getD_some]

private theorem tape_digest4_eq {c : Digest} {π : Proof} {L : Log} {off w n : ℕ}
    (hoff : off = 8 * w) (hn : off + 32 ≤ n) (hsz : n ≤ π.size) :
    (List.range 4).map (fun j => (extractorInput c π L).toArray.getD (5 + w + j) 0) =
      packBytes (Lvm.digestAt (π.extract 0 n) off).toList := by
  have hl : (Lvm.digestAt (π.extract 0 n) off).toList.length = 32 := by simp
  refine List.ext_getElem (by rw [List.length_map, List.length_range, packBytes_length, hl]) fun j h1 h2 => ?_
  have hj4 : j < 4 := by simp at h1; exact h1
  rw [List.getElem_map, List.getElem_range, packBytes_getElem, show 5 + w + j = 5 + (w + j) by omega,
    tape_word (by omega)]
  refine congrArg toWord (Finset.sum_congr rfl fun k hk => ?_)
  rw [Finset.mem_range] at hk
  have hlt : 8 * (w + j) + k < n := by omega
  have hltPi : 8 * (w + j) + k < π.size := by omega
  have hidxEq : off + (8 * j + k) = 8 * (w + j) + k := by omega
  have hgetD : (Lvm.digestAt (π.extract 0 n) off).toList.getD (8 * j + k) 0 =
      (π.extract 0 n).get! (off + (8 * j + k)) := by
    have hlt32 : 8 * j + k < 32 := by omega
    rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList,
      Vector.getElem?_eq_getElem hlt32, Option.getD_some]
    simp [Lvm.digestAt]
  rw [hgetD, hidxEq]
  have hszEx : (π.extract 0 n).size = n := by simp [ByteArray.size_extract, hsz]
  have hidxEx : 8 * (w + j) + k < (π.extract 0 n).size := by rw [hszEx]; exact hlt
  have hget : ∀ (b : ByteArray) (i : ℕ) (hi : i < b.size), b.get! i = b[i]'hi := fun b i hi => by
    change b.data.getD i 0 = b.data[i]'hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  rw [hget (π.extract 0 n) (8 * (w + j) + k) hidxEx, ByteArray.getElem_extract]
  simp only [Nat.zero_add]
  have hlist : π.data.toList.getD (8 * (w + j) + k) 0 = π[8 * (w + j) + k]'hltPi := by
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList,
      Array.getElem?_eq_getElem (show 8 * (w + j) + k < π.data.size from hltPi), Option.getD_some]
    rfl
  rw [hlist]

private theorem hdrOkWith4_facts {vk c : Digest} {hdr : ByteArray}
    (hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c hdr = true) :
    Lvm.digestAt hdr 88 = vk ∧
    (Lvm.u64At hdr 8 = 0 →
      Lvm.u64At hdr 16 = 2 ^ 17 ∧ Lvm.digestAt hdr 56 = Lvm.zeroDigest ∧
      c = leafStmt (Lvm.digestAt hdr 24) (2 ^ 17)) ∧
    ((Lvm.u64At hdr 8 = 1 ∨ Lvm.u64At hdr 8 = 2) →
      Lvm.u64At hdr 16 = 0 ∧ c = nodeStmt (Lvm.digestAt hdr 56) (Lvm.digestAt hdr 24)) := by
  unfold hdrOkWith4 at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  obtain ⟨⟨_, hvk⟩, hmode⟩ := hhdr
  refine ⟨hvk, fun hb0 => ?_, fun hb12 => ?_⟩
  · simp only [hb0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hmode
    exact ⟨hmode.1, hmode.2.1, hmode.1 ▸ hmode.2.2⟩
  · rcases hb12 with hb1 | hb2
    · simp only [hb1, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, Bool.true_or, decide_eq_true_eq] at hmode
      exact hmode
    · simp only [hb2, show (2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, Bool.or_true, decide_eq_true_eq] at hmode
      exact hmode

private theorem u64At_extract_8_desc {π : Proof} {n : ℕ} (hn : 16 ≤ n) (hsz : n ≤ π.size) :
    Lvm.u64At (π.extract 0 n) 8 = Lvm.u64At π 8 := by
  show (Lvm.laneAt (π.extract 0 n) 8).toNat = (Lvm.laneAt π 8).toNat
  rw [Lvm.VEq.toNat_laneAt, Lvm.VEq.toNat_laneAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : 8 + i.val < n := by omega
  have h1 : (π.extract 0 n).size = n := by simp [ByteArray.size_extract, hsz]
  have hget : ∀ (b : ByteArray) (k : ℕ) (hk : k < b.size), b.get! k = b[k]'hk := fun b k hk => by
    change b.data.getD k 0 = b.data[k]'hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
  rw [hget (π.extract 0 n) (8 + i.val) (by rw [h1]; exact hi), hget π (8 + i.val) (by omega),
    ByteArray.getElem_extract]; simp

private theorem hdr4OfProof_digs (π : Proof) :
    (hdr4OfProof π).h = Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 24 ∧
    (hdr4OfProof π).c' = Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 56 ∧
    (hdr4OfProof π).vk = Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 88 := by
  have hrdD : ∀ (b : ByteArray) (o : ℕ), Lvm6.rdD (Lvm.Replay.bl b) o = Lvm.digestAt b o := fun b o => by
    apply Vector.ext; intro i hi
    simp only [Lvm6.rdD, Lvm.FS.dg, Lvm.digestAt, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, Lvm.Replay.get!_bl]
  unfold hdr4OfProof hdrView4 modeHdrLen4
  split_ifs <;> exact ⟨hrdD _ 24, hrdD _ 56, hrdD _ 88⟩

private theorem z2Of4_0_f (lyL lyP : Lvm.Typed.Lay) (x : Hdr4) (q : Lvm6.Stack) :
    z2Of4 lyL lyP false x q 0 =
      zViewOf4 (tiLeaf4At 0 lyL) (pwCopy0 false x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiLeaf4At 0 lyL))) q := rfl

private theorem z2Of4_0_t (lyL lyP : Lvm.Typed.Lay) (x : Hdr4) (q : Lvm6.Stack) :
    z2Of4 lyL lyP true x q 0 =
      zViewOf4 (tiPure4Of lyL lyP) (pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiPure4Of lyL lyP))) q := rfl

private theorem z2Of4_1_d (lyL lyP : Lvm.Typed.Lay) (isB2 : Bool) (x : Hdr4) (q : Lvm6.Stack) :
    z2Of4 lyL lyP isB2 x q 1 =
      zViewOf4 (tiLeaf4At 1 lyL) (pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 lyL))) q := rfl

private theorem guardGate4_eq_d (hKs : ksRegAffInner4B = true) :
    guardGate4 FInner4Concrete = guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) := by
  funext π acc; simp [guardGate4, FInner4Concrete, hKs]

private theorem pure4OutAllIR_sem (I : Array Word) (isB2 : Bool)
    (hI6 : I.getD 6 0 = toWord (if isB2 then 2 else 1))
    (c' h : Digest)
    (hCpTape : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes c'.toList)
    (hHTape : (List.range 4).map (fun j => I.getD (8 + j) 0) = packBytes h.toList)
    (U0 : Tup E2 (0 + 7)) (sl0 : St)
    (hI0 : Inv sl0.M) (hO0 : sl0.o = #[]) (hszL0 : 2 ^ 36 ≤ sl0.M.size)
    (hCols : ∀ m < 128, ∀ r < stride4, rd sl0.M (colB4 0 + str4 0 * (2 * m) + r) = (dec4 U0 (m * stride4 + r)).toBitVec) :
    let P0 := if isB2 then planPure4_t7 else planLeaf4_t8
    let p0 : Signed := ⟨reassemble4 P0 (decode6 P0 (wsOfQ4 0 (dec4 U0))), decode6 P0 (wsOfQ4 0 (dec4 U0)), sigOfQ4 0 (dec4 U0)⟩
    let p1 : Signed := ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 (wsOfQ4 1 (dec4 U0))), decode6 planLeaf4_t8 (wsOfQ4 1 (dec4 U0)), sigOfQ4 1 (dec4 U0)⟩
    decodeWit (semXIR I outBranch4 sl0).o.toList = some (.node c' h p0 p1) := by
  intro P0 p0 p1
  obtain ⟨om1, om2, om3, om4, om5⟩ := modeEqIR_sem I sl0 hI0 0
  have homF : rd (semXIR I (modeEqIR 0 rModeF) sl0).M rModeF = 0 := by
    rw [om4, hI6]; cases isB2 <;> decide
  have houtEq : semXIR I outBranch4 sl0 = semXIR I pure4OutAllIR (semXIR I (modeEqIR 0 rModeF) sl0) := by
    simp only [outBranch4, semXIR_seq, semXIR_ite, ite_eq_left homF]
  rw [houtEq]
  generalize semXIR I (modeEqIR 0 rModeF) sl0 = s0 at om1 om2 om3 om5 ⊢
  have hO_s0 : s0.o.toList = [] := by rw [om2, hO0]
  have hsz_s0 : 2 ^ 36 ≤ s0.M.size := by rw [om3]; exact hszL0
  simp only [pure4OutAllIR, semXIR_seq]
  obtain ⟨e1, f1⟩ := emit6IR_sem I s0 om1 (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) om1
  have z1 := size_sem I (emit6IR (toWord 1)) s0
  have g1 : ∀ y, regs ≤ y → rd (semXIR I (emit6IR (toWord 1)) s0).M y = rd s0.M y :=
    fun y hy => f1 y (by simp only [oW6, regs] at hy ⊢; omega)
  generalize semXIR I (emit6IR (toWord 1)) s0 = q1 at e1 i1 z1 g1 ⊢
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I q1 i1 (a := 12) (n := 4) (by norm_num)
  have z2 := size_sem I (tcp6IR 12 4) q1
  have g2 : ∀ y, regs ≤ y → rd (semXIR I (tcp6IR 12 4) q1).M y = rd q1.M y :=
    fun y hy => f2 y (by simp only [oW6, regs] at hy ⊢; omega) (by simp only [oP6, regs] at hy ⊢; omega)
      (by simp only [oN6, regs] at hy ⊢; omega) (by simp only [oC6, regs] at hy ⊢; omega)
      (by simp only [cTmp, regs] at hy ⊢; omega)
  generalize semXIR I (tcp6IR 12 4) q1 = q2 at e2 i2 z2 g2 ⊢
  obtain ⟨e3, f3, i3, -⟩ := tcp6IR_sem I q2 i2 (a := 8) (n := 4) (by norm_num)
  have z3 := size_sem I (tcp6IR 8 4) q2
  have g3 : ∀ y, regs ≤ y → rd (semXIR I (tcp6IR 8 4) q2).M y = rd q2.M y :=
    fun y hy => f3 y (by simp only [oW6, regs] at hy ⊢; omega) (by simp only [oP6, regs] at hy ⊢; omega)
      (by simp only [oN6, regs] at hy ⊢; omega) (by simp only [oC6, regs] at hy ⊢; omega)
      (by simp only [cTmp, regs] at hy ⊢; omega)
  generalize semXIR I (tcp6IR 8 4) q2 = q3 at e3 i3 z3 g3 ⊢
  have G3 : ∀ y, regs ≤ y → rd q3.M y = rd sl0.M y := fun y hy => (g3 y hy).trans ((g2 y hy).trans ((g1 y hy).trans (om5 y hy)))
  have hsz3 : tB6 + 2 * stride4 ≤ q3.M.size := by rw [z3, z2, z1]; exact le_trans (by decide) hsz_s0
  obtain ⟨c4i, c4o, c4z, c4a, c4b, c4fr⟩ := copy2Lanes4_sem I 20 (by decide) q3 i3 hsz3
  generalize semXIR I (copy2Lanes4 20) q3 = q4 at c4i c4o c4z c4a c4b c4fr ⊢
  obtain ⟨m5i, m5o, m5z, m5f, m5fr⟩ := modeEqIR_sem I q4 c4i 2
  generalize semXIR I (modeEqIR 2 rModeF) q4 = q5a at m5i m5o m5z m5f m5fr ⊢
  have hrw0 : ∀ j < 2 ^ 15, rd q5a.M (tB6 + j) = (dec4 U0 (2 ^ 15 * 10 + j)).toBitVec := fun j hj => by
    rw [m5fr _ (by simp only [regs, tB6]; omega)]
    by_cases hj14 : j < stride4
    · rw [c4a j hj14, G3 _ (by simp only [regs, colB4, str4, ht4]; omega),
        hCols 20 (by decide) j hj14]; rfl
    · rw [show tB6 + j = tB6 + stride4 + (j - stride4) by simp only [stride4] at hj14 ⊢; omega,
        c4b (j - stride4) (by simp only [stride4] at hj hj14 ⊢; omega),
        G3 _ (by simp only [regs, colB4, str4, ht4]; omega),
        hCols 21 (by decide) (j - stride4) (by simp only [stride4] at hj hj14 ⊢; omega)]
      rw [show 21 * stride4 + (j - stride4) = 2 ^ 15 * 10 + j by simp only [stride4] at hj14 ⊢; omega]
  have hsig0 : sigOf (rd q5a.M) sBInner4_4 = sigOfQ4 0 (dec4 U0) := by
    refine sigOf_eq_sigAt4 (v := fun a => FK.ofBF64 (dec4 U0 (174 * 2 ^ 11 + (a - sigI4.sg))))
      (W := rd q5a.M) (a := sigI4.sg) (b := sBInner4_4) fun t ht' => ?_
    rw [Nat.add_sub_cancel_left, show sBInner4_4 + t = tB6 + (14 * 2 ^ 11 + t) by simp only [sBInner4_4, tB6]; omega,
      hrw0 (14 * 2 ^ 11 + t) (by omega), show 2 ^ 15 * 10 + (14 * 2 ^ 11 + t) = 174 * 2 ^ 11 + t by omega]
    rfl
  have hch0 :
      let q5 := semXIR I (.ite rModeF (child4OutIR pure4OutSpec tB6 sBInner4_4) (child4OutIR leaf4OutSpec tB6 sBInner4_4)) q5a
      q5.o.toList = q5a.o.toList ++ signedWords p0 ∧
      (∀ y, regs ≤ y → rd q5.M y = rd q5a.M y) ∧ Inv q5.M ∧ q5.M.size = q5a.M.size := by
    cases isB2
    · have hm5F : rd q5a.M rModeF = 0 := by rw [m5f, hI6]; decide
      simp only [semXIR_ite, ite_eq_left hm5F]
      obtain ⟨e5, g5, i5⟩ := child4OutIR_sem I plan4OutOk_leaf4 q5a m5i (tB := tB6) (sB := sBInner4_4)
        (by decide) (by decide) (by decide) (by decide)
      have htr : readTrace6 (blkLens leaf4OutSpec.trBlks) (fun u => rd q5a.M (tB6 + u)) =
          decode6 planLeaf4_t8 (wsOfQ4 0 (dec4 U0)) := by
        let W : ℕ → Word := fun j => (dec4 U0 (2 ^ 15 * 10 + j)).toBitVec
        have hws : wsOfQ4 0 (dec4 U0) = (List.range (2 ^ 15)).map W := rfl
        rw [hws, decode6_leaf4_eq W]
        refine readTrace6_congr _ fun j hj => ?_
        have hTot : 6 + lanesOf (blkLens leaf4OutSpec.trBlks) = 27024 := (plan4OutFacts_of_ok plan4OutOk_leaf4).hTot
        exact hrw0 j (by omega)
      refine ⟨?_, g5, i5, size_sem ..⟩
      rw [e5, htr, hsig0]; rfl
    · have hm5T : rd q5a.M rModeF ≠ 0 := by rw [m5f, hI6]; decide
      simp only [semXIR_ite, ite_eq_right hm5T]
      obtain ⟨e5, g5, i5⟩ := child4OutIR_sem I plan4OutOk_pure4 q5a m5i (tB := tB6) (sB := sBInner4_4)
        (by decide) (by decide) (by decide) (by decide)
      have htr : readTrace6 (blkLens pure4OutSpec.trBlks) (fun u => rd q5a.M (tB6 + u)) =
          decode6 planPure4_t7 (wsOfQ4 0 (dec4 U0)) := by
        let W : ℕ → Word := fun j => (dec4 U0 (2 ^ 15 * 10 + j)).toBitVec
        have hws : wsOfQ4 0 (dec4 U0) = (List.range (2 ^ 15)).map W := rfl
        rw [hws, decode6_pure4_eq W]
        refine readTrace6_congr _ fun j hj => ?_
        have hTot : 6 + lanesOf (blkLens pure4OutSpec.trBlks) = 19758 := (plan4OutFacts_of_ok plan4OutOk_pure4).hTot
        exact hrw0 j (by omega)
      refine ⟨?_, g5, i5, size_sem ..⟩
      rw [e5, htr, hsig0]; rfl
  obtain ⟨e5, g5, i5, z5⟩ := hch0
  generalize semXIR I (.ite rModeF (child4OutIR pure4OutSpec tB6 sBInner4_4) (child4OutIR leaf4OutSpec tB6 sBInner4_4)) q5a = q5 at e5 g5 i5 z5 ⊢
  have hsz5 : tB6 + 2 * stride4 ≤ q5.M.size := by rw [z5, m5z, c4z]; exact hsz3
  obtain ⟨c6i, c6o, c6z, c6a, c6b, -⟩ := copy2Lanes4_sem I 22 (by decide) q5 i5 hsz5
  generalize semXIR I (copy2Lanes4 22) q5 = q6 at c6i c6o c6z c6a c6b ⊢
  obtain ⟨e7, -, -⟩ := child4OutIR_sem I plan4OutOk_leaf4 q6 c6i (tB := tB6) (sB := sBInner4_4)
    (by decide) (by decide) (by decide) (by decide)
  have hP1eq :
      let tr := readTrace6 (blkLens leaf4OutSpec.trBlks) (fun u => rd q6.M (tB6 + u))
      (⟨reassemble4 planLeaf4_t8 tr, tr, sigOf (rd q6.M) sBInner4_4⟩ : Signed) = p1 := by
    have G5 : ∀ y, colB4 0 ≤ y → rd q5.M y = rd sl0.M y := fun y hy => by
      have hrg : regs ≤ y := by simp only [regs, colB4] at hy ⊢; omega
      rw [g5 y hrg, m5fr y hrg, c4fr y hrg (Or.inr (by simp only [colB4, tB6, stride4] at hy ⊢; omega)), G3 y hrg]
    have hrw : ∀ j < 2 ^ 15, rd q6.M (tB6 + j) = (dec4 U0 (2 ^ 15 * 11 + j)).toBitVec := fun j hj => by
      by_cases hj14 : j < stride4
      · rw [c6a j hj14, G5 _ (by simp only [colB4]; omega), hCols 22 (by decide) j hj14]; rfl
      · rw [show tB6 + j = tB6 + stride4 + (j - stride4) by simp only [stride4] at hj14 ⊢; omega,
          c6b (j - stride4) (by simp only [stride4] at hj hj14 ⊢; omega),
          G5 _ (by simp only [colB4]; omega),
          hCols 23 (by decide) (j - stride4) (by simp only [stride4] at hj hj14 ⊢; omega)]
        rw [show 23 * stride4 + (j - stride4) = 2 ^ 15 * 11 + j by simp only [stride4] at hj14 ⊢; omega]
    have htr : readTrace6 (blkLens leaf4OutSpec.trBlks) (fun u => rd q6.M (tB6 + u)) =
        decode6 planLeaf4_t8 (wsOfQ4 1 (dec4 U0)) := by
      let W : ℕ → Word := fun j => (dec4 U0 (2 ^ 15 * 11 + j)).toBitVec
      have hws : wsOfQ4 1 (dec4 U0) = (List.range (2 ^ 15)).map W := rfl
      rw [hws, decode6_leaf4_eq W]
      refine readTrace6_congr _ fun j hj => ?_
      have hTot : 6 + lanesOf (blkLens leaf4OutSpec.trBlks) = 27024 := (plan4OutFacts_of_ok plan4OutOk_leaf4).hTot
      exact hrw j (by omega)
    have hsig : sigOf (rd q6.M) sBInner4_4 = sigOfQ4 1 (dec4 U0) := by
      refine sigOf_eq_sigAt4 (v := fun a => FK.ofBF64 (dec4 U0 (190 * 2 ^ 11 + (a - sigI4.sg))))
        (W := rd q6.M) (a := sigI4.sg) (b := sBInner4_4) fun t ht' => ?_
      rw [Nat.add_sub_cancel_left, show sBInner4_4 + t = tB6 + (14 * 2 ^ 11 + t) by simp only [sBInner4_4, tB6]; omega,
        hrw (14 * 2 ^ 11 + t) (by omega), show 2 ^ 15 * 11 + (14 * 2 ^ 11 + t) = 190 * 2 ^ 11 + t by omega]
      rfl
    dsimp only [p1]; rw [htr, hsig]
  have hout : (semXIR I (child4OutIR leaf4OutSpec tB6 sBInner4_4) q6).o.toList = witWords (.node c' h p0 p1) := by
    rw [e7, hP1eq, c6o, e5, m5o, c4o, e3, e2, e1, hO_s0, hCpTape, hHTape]
    simp only [witWords, List.append_assoc, List.cons_append, List.nil_append]
  rw [hout]
  have hfits0 : p0.Fits := by
    cases isB2
    · exact child4_fits_plan planLeaf4_ok_fits.1 planLeaf4_ok_fits.2 _ _ _
    · exact child4_fits_plan planPure4_ok_fits.1 planPure4_ok_fits.2 _ _ _
  exact decodeWit_witWords _ ⟨hfits0, child4_fits_plan planLeaf4_ok_fits.1 planLeaf4_ok_fits.2 _ _ _⟩


private theorem sem_dec_ok {I : Array Word} {s : St} {chk p q r : XIR}
    (h : rd (semXIR I chk s).M rOk4 ≠ 0) :
    semXIR I (.seq chk (.ite rOk4 (.seq p (.seq q r)) (.blk []))) s =
      semXIR I r (semXIR I q (semXIR I p (semXIR I chk s))) := by
  simp only [semXIR_seq, semXIR_ite, ite_eq_right h]

private theorem sem_front_yes {I : Array Word} {s : St} {p q : XIR}
    (h : rd (semXIR I (modeEqIR 0 rModeF) s).M rModeF ≠ 0) :
    semXIR I (.seq (modeEqIR 0 rModeF) (.ite rModeF p q)) s =
      semXIR I p (semXIR I (modeEqIR 0 rModeF) s) := by
  simp only [semXIR_seq, semXIR_ite, ite_eq_right h]

private theorem sem_front_no {I : Array Word} {s : St} {p q : XIR}
    (h : rd (semXIR I (modeEqIR 0 rModeF) s).M rModeF = 0) :
    semXIR I (.seq (modeEqIR 0 rModeF) (.ite rModeF p q)) s =
      semXIR I q (semXIR I (modeEqIR 0 rModeF) s) := by
  simp only [semXIR_seq, semXIR_ite, ite_eq_left h]

private theorem frontIRLeaf4_next {c : Digest} {π : Proof} {L : Log} {h : List Ev} {cl : StackClaim6}
    (hs : π.size = pzLeaf4)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L)
    (hfor : List.Forall₂ (EvSrc4 fsQLeaf4 π L) srcsLeaf4 h)
    {N₀ : ℕ} {rs0 : List (Rnd E2)} {o0 : TailOut2 E2 13 27 (2 ^ 22)}
    {rs1 : List (Rnd E2)} {sc : List E2} {w1 : LeanVM.Protocol.Compile.Word}
    (hcap1 : h[N₀ + 57]? = some (.commit 20 64 w1))
    (hrs0 : ∀ k < 7, ∃ c c' : E, h[N₀ + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 7 * k + 6]? = some (.sample c') ∧
      (rs0.getD k default).α = e2OfE c ∧ (rs0.getD k default).β = e2OfE c')
    (hhi0 : ∀ k < 7, ∃ x : E, h[N₀ + 49 + k]? = some (.read x) ∧ o0.hi.getD k 0 = e2OfE x)
    (hrs1 : ∀ k < 5, ∃ c c' : E, h[N₀ + 98 + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 98 + 7 * k + 6]? = some (.sample c') ∧
      (rs1.getD k default).α = e2OfE c ∧ (rs1.getD k default).β = e2OfE c')
    (hsc1 : ∀ k < 517, ∃ x : E, h[N₀ + 98 + 35 + k]? = some (.read x) ∧ sc.getD k 0 = e2OfE x)
    (s₀ : St) (hM₀ : Inv s₀.M) (hO₀ : s₀.o = #[]) (hsz₀ : bX4 + L.length + L.length ≤ s₀.M.size) :
    ∃ sf : St, semXIR (extractorInput c π L).toArray frontIRLeaf4 s₀ = sf ∧
    Inv sf.M ∧ sf.o = #[] ∧ sf.M.size = s₀.M.size ∧
    (∀ p < 2 ^ 22, ∀ t < 96, rdK sf.M (wB4 0 + 96 * p + t) = (word4Of L (π.extract 824 2872) 22 768 p).getD t 0) ∧
    (∀ p < 2 ^ 20, ∀ t < 64, rdK sf.M (wB4 1 + 64 * p + t) = (word4Of L (π.extract 53200 55248) 20 512 p).getD t 0) ∧
    (∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β) ∧
    (∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0) ∧
    (∀ k < 5, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β) ∧
    (∀ k < 517, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) :=
  ⟨_, rfl, frontIRLeaf4_sem (cl := cl) hs hq ht nh hfor hcap1 hrs0 hhi0 hrs1 hsc1 s₀ hM₀ hO₀ hsz₀⟩

private theorem frontIRPure4_next {c : Digest} {π : Proof} {L : Log} {h : List Ev} {cl : StackClaim6}
    (hs : π.size = pzPure4)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L)
    (hfor : List.Forall₂ (EvSrc4 fsQPure4 π L) srcsPure4 h)
    {N₀ : ℕ} {rs0 : List (Rnd E2)} {o0 : TailOut2 E2 13 27 (2 ^ 22)}
    {rs1 : List (Rnd E2)} {sc : List E2} {w1 : LeanVM.Protocol.Compile.Word}
    (hcap1 : h[N₀ + 57]? = some (.commit 20 64 w1))
    (hrs0 : ∀ k < 7, ∃ c c' : E, h[N₀ + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 7 * k + 6]? = some (.sample c') ∧
      (rs0.getD k default).α = e2OfE c ∧ (rs0.getD k default).β = e2OfE c')
    (hhi0 : ∀ k < 7, ∃ x : E, h[N₀ + 49 + k]? = some (.read x) ∧ o0.hi.getD k 0 = e2OfE x)
    (hrs1 : ∀ k < 5, ∃ c c' : E, h[N₀ + 98 + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 98 + 7 * k + 6]? = some (.sample c') ∧
      (rs1.getD k default).α = e2OfE c ∧ (rs1.getD k default).β = e2OfE c')
    (hsc1 : ∀ k < 517, ∃ x : E, h[N₀ + 98 + 35 + k]? = some (.read x) ∧ sc.getD k 0 = e2OfE x)
    (s₀ : St) (hM₀ : Inv s₀.M) (hO₀ : s₀.o = #[]) (hsz₀ : bX4 + L.length + L.length ≤ s₀.M.size) :
    ∃ sf : St, semXIR (extractorInput c π L).toArray frontIRPure4 s₀ = sf ∧
    Inv sf.M ∧ sf.o = #[] ∧ sf.M.size = s₀.M.size ∧
    (∀ p < 2 ^ 22, ∀ t < 98, rdK sf.M (wB4 0 + 98 * p + t) = (word4Of L (π.extract 840 2888) 22 784 p).getD t 0) ∧
    (∀ p < 2 ^ 20, ∀ t < 64, rdK sf.M (wB4 1 + 64 * p + t) = (word4Of L (π.extract 19120 21168) 20 512 p).getD t 0) ∧
    (∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β) ∧
    (∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0) ∧
    (∀ k < 5, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β) ∧
    (∀ k < 517, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) :=
  ⟨_, rfl, frontIRPure4_sem (cl := cl) hs hq ht nh hfor hcap1 hrs0 hhi0 hrs1 hsc1 s₀ hM₀ hO₀ hsz₀⟩

private theorem descInner4_next {I : Array Word} {L : Log} {h : List Ev} {isPure : Bool}
    {cap0 cap1 : ByteArray} {cl : StackClaim6} {N₀ : ℕ}
    {rs0 : List (Rnd E2)} {o0 : TailOut2 E2 13 27 (2 ^ 22)} {rs1 : List (Rnd E2)} {sc : List E2}
    (hI6 : if isPure then I.getD 6 0 ≠ 0 else I.getD 6 0 = 0)
    (hcm : commits h = [(22, if isPure then 98 else 96, word4Of L cap0 22 (if isPure then 784 else 768)),
                        (20, 64, word4Of L cap1 20 512)])
    (hma : cl.Multiaffine 21)
    (hG0 : GoodRs (mid4Of isPure).L.dom (fun t => ((mid4Of isPure).par t).A) (mid4Of isPure).L.d 7
      (mid4Of isPure).t₀ rs0 ((mid4Of isPure).word ((commits h).take 1)) (WtE.den (w₀4 cl)) cl.2)
    (htf0 : TailFacts2 (mid4Of isPure).L
      (foldsQ (mid4Of isPure).L.dom 7 rs0 ((mid4Of isPure).word ((commits h).take 1)))
      (finLeaf4Std.word ((commits h).take 2))
      (WtE.den (wFolds WtE 7 rs0 (w₀4 cl))) (foldsC 7 rs0 cl.2)
      (aOut (fun t => ((mid4Of isPure).par t).A) (264080 - 7) (mid4Of isPure).t₀ 7)
      (mid4Of isPure).A' o0)
    (hG1 : GoodRs finLeaf4Std.Fv.dom (fun t => (finLeaf4Std.par t).A) finLeaf4Std.Fv.d 5 finLeaf4Std.t₀ rs1
      (finLeaf4Std.word ((commits h).take 2))
      (WtE.den ((mid4Of isPure).wGlue (wFolds WtE 7 rs0 (w₀4 cl)) o0))
      (gluedCSum (foldsC 7 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum))
    (hA1 : aOut (fun t => (finLeaf4Std.par t).A) (mid4Of isPure).A' finLeaf4Std.t₀ 5 ≤
      (agree finLeaf4Std.Fv.dom (finLeaf4Std.Fv.fpoly sc)
        (foldsQ finLeaf4Std.Fv.dom 5 rs1 (finLeaf4Std.word ((commits h).take 2)))).card)
    (hC1 : finLeaf4Std.WOK ((mid4Of isPure).wGlue (wFolds WtE 7 rs0 (w₀4 cl)) o0) →
      WtE.den (wFolds WtE 5 rs1 ((mid4Of isPure).wGlue (wFolds WtE 7 rs0 (w₀4 cl)) o0))
        (finLeaf4Std.Fv.fpoly sc) =
      foldsC 5 rs1 (gluedCSum (foldsC 7 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum))
    (sf : St) (hMf : Inv sf.M) (hOf : sf.o = #[]) (hszf : 2 ^ 36 ≤ sf.M.size)
    (hr0 : ∀ p < 2 ^ 22, ∀ t < (if isPure then 98 else 96),
      rdK sf.M (wB4 0 + (if isPure then 98 else 96) * p + t) =
        (word4Of L cap0 22 (if isPure then 784 else 768) p).getD t 0)
    (hr1 : ∀ p < 2 ^ 20, ∀ t < 64,
      rdK sf.M (wB4 1 + 64 * p + t) = (word4Of L cap1 20 512 p).getD t 0)
    (hch0 : ∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β)
    (hhi0 : ∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0)
    (hch1 : ∀ k < 5, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β)
    (hsc1 : ∀ k < 517, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) :
    ∃ sl0 : St, semXIR I descInner4 sf = sl0 ∧
    ∃ U0 : Tup E2 (0 + 7),
      DegLE (2 ^ 14 - 1 + 7) U0 ∧
      264080 - 7 ≤ (agree (domE 22 (by norm_num)) U0
        (word4K (if isPure then lane4KContig 98 else lane4KTree96) 0 (0 + 7) 22 (commits h))).card ∧
      WtE.den (w₀4 cl) U0 = cl.2 ∧
      Inv sl0.M ∧ sl0.o = #[] ∧ sl0.M.size = sf.M.size ∧
      ∀ m < 128, ∀ r < stride4,
        rd sl0.M (colB4 0 + str4 0 * (2 * m) + r) = (dec4 U0 (m * stride4 + r)).toBitVec :=
  ⟨_, rfl, descInner4_sem_core (isPure := isPure) (cap0 := cap0) (cap1 := cap1) (N₀ := N₀) hI6 hcm hma hG0 htf0 hG1 hA1 hC1 sf hMf hOf hszf hr0 hr1 hch0 hhi0 hch1 hsc1⟩

/-- **End-to-end 3-mode `VInner4` (`0x02`) XRAM extractor soundness (`decInner4_sem`)**:
for any accepted `Leaf4` (`b = 0`), Step-2 `Pure4` (`b = 1`), or Steps-3..15 `Pure4` (`b = 2`) proof,
`decInner4` halts with a valid `Wit` satisfying `RecursionFast.Rel acc c w` for every `acc` extending `VInner4Acc vk`! -/
theorem decInner4_sem {acc : Digest → Signed → Bool} {vk c : Digest} {π : Proof} {L : Log}
    {b : ℕ} {nsFin : NS4} {h : List Ev}
    (hMono : ∀ c' p, VInner4Acc vk c' p = true → acc c' p = true)
    (hGuard : guardInner4All = true) (hKs : ksRegAffInner4B = true)
    (hbMode : b = 0 ∨ b = 1 ∨ b = 2) (hbEq : Lvm.u64At π 8 = b)
    (h16 : 16 ≤ π.size) (hszHdr : modeHdrLen4 π ≤ π.size)
    (hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true)
    (hExt : ExtInner4 b (hdr4OfProof π) h) (hRG : RGInner4 b h) (hW : WalkHist4 L π b nsFin h)
    (hfb : ¬ FullBad L) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s₀ : St) (hM₀ : Inv s₀.M) (hO₀ : s₀.o = #[])
    (hsz₀ : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s₀.M.size) :
    ∃ w : Wit, decodeWit (semXIR (extractorInput c π L).toArray decInner4 s₀).o.toList = some w ∧
      RecursionFast.Rel acc c w := by
  set I := (extractorInput c π L).toArray
  obtain ⟨hpiSz, hfor, hcm⟩ := walkHist4_align hbMode h16 hszHdr hbEq hW
  have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hI6 : I.getD 6 0 = toWord b := by rw [← hbEq]; exact tape_word_u64At h16
  have hszBX : bX4 + L.length + L.length ≤ s₀.M.size := by
    have hlog : 5 * L.length ≤ (extractorInput c π L).length := by
      have := length_logEntries L; rw [tape_eq]; simp only [List.length_append, logWords, List.length_cons]; omega
    simp only [bX4, XB.mem6B, mpwX] at hsz₀ ⊢; omega
  have hsz36 : 2 ^ 36 ≤ s₀.M.size := by simp only [XB.mem6B] at hsz₀; omega
  obtain ⟨hM1, hO1, hS1, hok1, -⟩ := chkOkInner4IR_sem I s₀ hM₀
  have hdecEq : semXIR I decInner4 s₀ =
      semXIR I outBranch4 (semXIR I descInner4 (semXIR I frontBranch4 (semXIR I chkOkInner4IR s₀))) := by
    have hOkTrue : rd (semXIR I chkOkInner4IR s₀).M rOk4 ≠ 0 := by
      rw [hok1, hI4, hI6, hpiSz]
      rcases hbMode with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨Or.inl rfl, rfl⟩
      · exact Or.inr ⟨Or.inr rfl, rfl⟩
    exact sem_dec_ok hOkTrue
  rw [hdecEq]
  generalize semXIR I chkOkInner4IR s₀ = s1 at hM1 hO1 hS1 ⊢
  obtain ⟨hM2, hO2, hS2, hmf2, -⟩ := modeEqIR_sem I s1 hM1 0
  have hO2' : (semXIR I (modeEqIR 0 rModeF) s1).o = #[] := hO2.trans (hO1.trans hO₀)
  have hszBX2 : bX4 + L.length + L.length ≤ (semXIR I (modeEqIR 0 rModeF) s1).M.size := by rw [hS2, hS1]; exact hszBX
  have hsz36_2 : 2 ^ 36 ≤ (semXIR I (modeEqIR 0 rModeF) s1).M.size := by rw [hS2, hS1]; exact hsz36
  rcases hbMode with rfl | rfl | rfl
  · -- Mode `b = 0` (`Leaf4`)
    simp only [↓reduceIte] at hpiSz hfor hcm
    have hmfT : rd (semXIR I (modeEqIR 0 rModeF) s1).M rModeF ≠ 0 := by rw [hmf2, hI6]; decide
    have hfrEq : semXIR I frontBranch4 s1 = semXIR I frontIRLeaf4 (semXIR I (modeEqIR 0 rModeF) s1) := by
      exact sem_front_yes (q := frontIRPure4) hmfT
    rw [hfrEq]
    generalize semXIR I (modeEqIR 0 rModeF) s1 = s2 at hM2 hO2' hszBX2 hsz36_2 ⊢
    obtain ⟨hpin, cl, hma, htie, N₀, -, -, hOsem⟩ := hRG
    obtain ⟨rs0, o0, rs1, sc, w1, hcap1, hG0, htf0, hG1, hA1, hC1, hrs0, hhi0, hrs1, hsc1⟩ :=
      open4_seg (M := midLeaf4Std) rfl rfl rfl rfl rfl rfl rfl hOsem
    obtain ⟨sf, h_sf, hMf, hOf, hSf, hr0, hr1, hc0, hhi, hc1, hsc⟩ :=
      frontIRLeaf4_next (cl := cl) hpiSz hq ht (notStateHit_of_notFullBad hfb) hfor hcap1 hrs0 hhi0 hrs1 hsc1
        s2 hM2 hO2' hszBX2
    rw [h_sf]
    obtain ⟨sl0, h_sl0, U0, hU0, hA0, hW0, hI0, hO0, hS0, hCols⟩ :=
      descInner4_next (isPure := false) (cap0 := π.extract 824 2872) (cap1 := π.extract 53200 55248) (N₀ := N₀)
        (by rw [hI6]; rfl) hcm hma hG0 htf0 hG1 hA1 hC1 sf hMf hOf (by rw [hSf]; exact hsz36_2)
        hr0 hr1 hc0 hhi hc1 hsc
    rw [h_sl0]
    have hszL0 : 2 ^ 36 ≤ sl0.M.size := by rw [hS0, hSf]; exact hsz36_2
    -- Output `b = 0` (`finLeaf4X` + `leafOutIR`)
    obtain ⟨om1, om2, om3, om4, om5⟩ := modeEqIR_sem I sl0 hI0 0
    have homT : rd (semXIR I (modeEqIR 0 rModeF) sl0).M rModeF ≠ 0 := by rw [om4, hI6]; decide
    have houtEq : semXIR I outBranch4 sl0 =
        semXIR I (leafOutIR (2 ^ 17) colB6 (2 ^ 18)) (semXIR I finLeaf4X (semXIR I (modeEqIR 0 rModeF) sl0)) := by
      exact (sem_front_yes (p := leaf4OutAllIR) (q := pure4OutAllIR) homT).trans (semXIR_seq ..)
    rw [houtEq]
    have hsrc : ∀ m < 64, regs ≤ colB4 0 + str4 0 * (2 * m) ∧ colB4 0 + str4 0 * (2 * m) + stride4 < 2 ^ 64 ∧
        (colB4 0 + str4 0 * (2 * m) + stride4 ≤ colB6 ∨ colB6 + 64 * stride4 ≤ colB4 0 + str4 0 * (2 * m)) :=
      fun m hm => by simp only [regs, colB4, str4, ht4, stride4, colB6]; omega
    obtain ⟨fi1, -, fi3, fi4⟩ := finIR4_sem I (fun m ↦ colB4 0 + str4 0 * (2 * m)) hsrc 64 le_rfl _ om1
      ((by decide : colB6 + 64 * stride4 ≤ 2 ^ 36).trans (om3.symm ▸ hszL0))
    set sfin := semXIR I finLeaf4X (semXIR I (modeEqIR 0 rModeF) sl0)
    obtain ⟨lo1, -, -⟩ := leafOutIR_sem I sfin fi3 (n := 2 ^ 17) (colB := colB6) (S := 2 ^ 18)
      (by simp [regs, colB6]) (by simp [colB6])
    have hOfin : sfin.o.toList = [] := by rw [show sfin.o = #[] from fi4.trans (om2.trans hO0)]
    have hcols : xs6 (2 ^ 17) (fun m r => rd sfin.M (colB6 + m * 2 ^ 18 + r)) = blocksOfAt 17 (dec4 U0) := by
      rw [← xs6_colsOf 17 (dec4 U0)]
      unfold xs6
      refine List.map_congr_left fun i hi => ?_
      have hi' : i < 2 ^ 17 := List.mem_range.mp hi
      have hcell : ∀ s < 4, rd sfin.M (colB6 + s * 2 ^ 18 + (2 ^ 17 + i)) = colsOf 17 (dec4 U0) s (2 ^ 17 + i) := by
        intro s hs4
        set xw := 2 ^ 17 + i + 2 ^ 18 * s
        set m := xw / 16384
        set r := xw % 16384
        have hm64 : m < 64 := by omega
        have hr14 : r < stride4 := Nat.mod_lt _ (by decide)
        have haddr : colB6 + s * 2 ^ 18 + (2 ^ 17 + i) = colB6 + m * stride4 + r := by simp only [stride4]; omega
        rw [haddr, show sfin = semXIR I (finIR4 (fun m => colB4 0 + str4 0 * (2 * m)) 64) (semXIR I (modeEqIR 0 rModeF) sl0) from rfl,
          fi1 m hm64 r hr14, om5 _ (by simp only [regs, colB4, str4, ht4]; omega), hCols m (by omega) r hr14]
        have hxw : m * stride4 + r = xw := by simp only [stride4]; omega
        rw [hxw]; rfl
      refine congrArg digW ?_
      unfold blkW; dsimp only
      rw [hcell 0 (by decide), hcell 1 (by decide), hcell 2 (by decide), hcell 3 (by decide)]
    have hpick : pick4 lane4KTree96 h = dec4 U0 :=
      pick4_eq_dec4 hpin htie (fun cs u p => word4KTree96_im_zero 0 7 22 cs u p) hU0 hA0 hW0
    obtain ⟨q, hqC, hTreeOk⟩ := hExt
    have hqEq : q = dec4 U0 := (pick4_eq_of_mem hpin hqC).symm.trans hpick
    subst hqEq
    have hroot : dataRoot (blocksOfAt 17 (dec4 U0)) = (hdr4OfProof π).h := Lvm6.K.treeOkG_sound hTreeOk
    have hml : modeHdrLen4 π = hdrLen4 43 := by simp [modeHdrLen4, hbEq]
    have hu8H : Lvm.u64At (π.extract 0 (modeHdrLen4 π)) 8 = 0 := by
      rw [u64At_extract_8_desc (by rw [hml]; unfold hdrLen4; decide) hszHdr, hbEq]
    have hCStmt := ((hdrOkWith4_facts hhdr).2.1 hu8H).2.2
    have hxH := (hdr4OfProof_digs π).1
    refine ⟨.leaf (blocksOfAt 17 (dec4 U0)), ?_, ?_⟩
    · rw [lo1, hOfin, List.nil_append, hcols]
      exact decodeWit_witWords _ (by simp [Wit.Fits, length_blocksOfAt])
    · show (blocksOfAt 17 (dec4 U0)).length ≤ leafCap ∧ c = leafStmt (dataRoot (blocksOfAt 17 (dec4 U0))) (blocksOfAt 17 (dec4 U0)).length
      have hlenB : (blocksOfAt 17 (dec4 U0)).length = 2 ^ 17 := by simp [blocksOfAt]
      exact ⟨by rw [hlenB]; unfold leafCap; decide, by rw [hroot, hxH, hlenB]; exact hCStmt⟩
  · -- Mode `b = 1` (`Pure4` Step-2: `Leaf4 + Leaf4`)
    simp only [show (1 = 0) = false by decide] at hpiSz hfor hcm hRG
    have hmfF : rd (semXIR I (modeEqIR 0 rModeF) s1).M rModeF = 0 := by rw [hmf2, hI6]; decide
    have hfrEq : semXIR I frontBranch4 s1 = semXIR I frontIRPure4 (semXIR I (modeEqIR 0 rModeF) s1) := by
      exact sem_front_no (p := frontIRLeaf4) hmfF
    rw [hfrEq]
    generalize semXIR I (modeEqIR 0 rModeF) s1 = s2 at hM2 hO2' hszBX2 hsz36_2 ⊢
    obtain ⟨hpin, cl, hma, htie, N₀, -, -, hOsem⟩ := hRG
    obtain ⟨rs0, o0, rs1, sc, w1, hcap1, hG0, htf0, hG1, hA1, hC1, hrs0, hhi0, hrs1, hsc1⟩ :=
      open4_seg (M := midPure4Std) rfl rfl rfl rfl rfl rfl rfl hOsem
    obtain ⟨sf, h_sf, hMf, hOf, hSf, hr0, hr1, hc0, hhi, hc1, hsc⟩ :=
      frontIRPure4_next (cl := cl) hpiSz hq ht (notStateHit_of_notFullBad hfb) hfor hcap1 hrs0 hhi0 hrs1 hsc1
        s2 hM2 hO2' hszBX2
    rw [h_sf]
    obtain ⟨sl0, h_sl0, U0, hU0, hA0, hW0, hI0, hO0, hS0, hCols⟩ :=
      descInner4_next (isPure := true) (cap0 := π.extract 840 2888) (cap1 := π.extract 19120 21168) (N₀ := N₀)
        (by rw [hI6]; decide) hcm hma hG0 htf0 hG1 hA1 hC1 sf hMf hOf (by rw [hSf]; exact hsz36_2)
        hr0 hr1 hc0 hhi hc1 hsc
    rw [h_sl0]
    have hszL0 : 2 ^ 36 ≤ sl0.M.size := by rw [hS0, hSf]; exact hsz36_2
    have hpick : pick4 (lane4KContig 98) h = dec4 U0 :=
      pick4_eq_dec4 hpin htie (fun cs u p => word4KContig_im_zero 98 0 7 22 cs u p) hU0 hA0 hW0
    obtain ⟨q, hqC, hS, hT⟩ := hExt
    have hqEq : q = dec4 U0 := (pick4_eq_of_mem hpin hqC).symm.trans hpick
    subst hqEq
    set x := hdr4OfProof π
    have hml : modeHdrLen4 π = hdrLen4 44 := by simp [modeHdrLen4, hbEq]
    have hu8H : Lvm.u64At (π.extract 0 (modeHdrLen4 π)) 8 = 1 := by
      rw [u64At_extract_8_desc (by rw [hml]; unfold hdrLen4; decide) hszHdr, hbEq]
    obtain ⟨hvkH, -, hNode⟩ := hdrOkWith4_facts hhdr
    have hCStmt : c = nodeStmt (Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 56) (Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 24) :=
      (hNode (Or.inl hu8H)).2
    have hxH := (hdr4OfProof_digs π).1
    have hxCp := (hdr4OfProof_digs π).2.1
    have hxVk : x.vk = vk := (hdr4OfProof_digs π).2.2.trans hvkH
    -- Child 0 (`Leaf4`, `c'`) & Child 1 (`Leaf4`, `h`) via `leaf4_childOk_of_wiring_explicit`
    obtain ⟨hW0', hW1', -⟩ := hT
    simp only [qCopy0, layCopy0, Bool.false_eq_true, ↓reduceIte] at hW0'
    rw [z2Of4_0_f] at hW0'
    rw [z2Of4_1_d] at hW1'
    have hpw0_1 : pwCopy0 false x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 1) = 1 := by unfold pwCopy0; rw [ite_eq_left rfl]
    have hpw0_C : ∀ l < 4, pwCopy0 false x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 7 + l) = digWordK x.c' l := fun l hl => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 7 + l - (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 7) = l by omega]
    have hpw0_V : ∀ l < 4, pwCopy0 false x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 11 + l) = digWordK vk l := fun l hl => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 11 + l - (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 11) = l by omega, hxVk]
    have hCh0 := leaf4_childOk_of_wiring_explicit (copy := 0) (isB2 := false) (Or.inl rfl) hGuard hS
      (fun _ => rfl) hpw0_1 hpw0_C hpw0_V hW0'
    have hpw1_1 : pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 1) = 1 := by unfold pwCopy1; rw [ite_eq_left rfl]
    have hpw1_C : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l) = digWordK x.h l := fun l hl => by
      unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7) = l by omega]
    have hpw1_V : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l) = digWordK vk l := fun l hl => by
      unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11) = l by omega, hxVk]
    have hCh1 := leaf4_childOk_of_wiring_explicit (copy := 1) (isB2 := false) (Or.inr rfl) hGuard hS
      (fun hc => by omega) hpw1_1 hpw1_C hpw1_V hW1'
    rw [← guardGate4_eq_d hKs] at hCh0 hCh1
    let p0 : Signed := ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 (wsOfQ4 0 (dec4 U0))),
      decode6 planLeaf4_t8 (wsOfQ4 0 (dec4 U0)), sigOfQ4 0 (dec4 U0)⟩
    let p1 : Signed := ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 (wsOfQ4 1 (dec4 U0))),
      decode6 planLeaf4_t8 (wsOfQ4 1 (dec4 U0)), sigOfQ4 1 (dec4 U0)⟩
    have hRel : RecursionFast.Rel acc c (.node x.c' x.h p0 p1) :=
      ⟨by rw [hxCp, hxH]; exact hCStmt,
       hMono _ _ (accWith_VInner4Fast_of_childOk4 hCh0),
       hMono _ _ (accWith_VInner4Fast_of_childOk4 hCh1)⟩
    -- Output `b = 1` (`pure4OutAllIR`, Copy 0 = `leaf4OutSpec`, Copy 1 = `leaf4OutSpec`)
    have hCpTape : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes x.c'.toList := by
      rw [hxCp]; exact tape_digest4_eq (off := 56) (w := 7) (n := modeHdrLen4 π) rfl (by rw [hml]; unfold hdrLen4; decide) hszHdr
    have hHTape : (List.range 4).map (fun j => I.getD (8 + j) 0) = packBytes x.h.toList := by
      rw [hxH]; exact tape_digest4_eq (off := 24) (w := 3) (n := modeHdrLen4 π) rfl (by rw [hml]; unfold hdrLen4; decide) hszHdr
    exact ⟨.node x.c' x.h p0 p1,
      pure4OutAllIR_sem I false hI6 x.c' x.h hCpTape hHTape U0 sl0 hI0 hO0 hszL0 hCols, hRel⟩
  · -- Mode `b = 2` (`Pure4` Steps 3..15: `Pure4 + Leaf4`)
    simp only [show (2 = 0) = false by decide] at hpiSz hfor hcm hRG
    have hmfF : rd (semXIR I (modeEqIR 0 rModeF) s1).M rModeF = 0 := by rw [hmf2, hI6]; decide
    have hfrEq : semXIR I frontBranch4 s1 = semXIR I frontIRPure4 (semXIR I (modeEqIR 0 rModeF) s1) := by
      exact sem_front_no (p := frontIRLeaf4) hmfF
    rw [hfrEq]
    generalize semXIR I (modeEqIR 0 rModeF) s1 = s2 at hM2 hO2' hszBX2 hsz36_2 ⊢
    obtain ⟨hpin, cl, hma, htie, N₀, -, -, hOsem⟩ := hRG
    obtain ⟨rs0, o0, rs1, sc, w1, hcap1, hG0, htf0, hG1, hA1, hC1, hrs0, hhi0, hrs1, hsc1⟩ :=
      open4_seg (M := midPure4Std) rfl rfl rfl rfl rfl rfl rfl hOsem
    obtain ⟨sf, h_sf, hMf, hOf, hSf, hr0, hr1, hc0, hhi, hc1, hsc⟩ :=
      frontIRPure4_next (cl := cl) hpiSz hq ht (notStateHit_of_notFullBad hfb) hfor hcap1 hrs0 hhi0 hrs1 hsc1
        s2 hM2 hO2' hszBX2
    rw [h_sf]
    obtain ⟨sl0, h_sl0, U0, hU0, hA0, hW0, hI0, hO0, hS0, hCols⟩ :=
      descInner4_next (isPure := true) (cap0 := π.extract 840 2888) (cap1 := π.extract 19120 21168) (N₀ := N₀)
        (by rw [hI6]; decide) hcm hma hG0 htf0 hG1 hA1 hC1 sf hMf hOf (by rw [hSf]; exact hsz36_2)
        hr0 hr1 hc0 hhi hc1 hsc
    rw [h_sl0]
    have hszL0 : 2 ^ 36 ≤ sl0.M.size := by rw [hS0, hSf]; exact hsz36_2
    have hpick : pick4 (lane4KContig 98) h = dec4 U0 :=
      pick4_eq_dec4 hpin htie (fun cs u p => word4KContig_im_zero 98 0 7 22 cs u p) hU0 hA0 hW0
    obtain ⟨q, hqC, hS, hT⟩ := hExt
    have hqEq : q = dec4 U0 := (pick4_eq_of_mem hpin hqC).symm.trans hpick
    subst hqEq
    set x := hdr4OfProof π
    have hml : modeHdrLen4 π = hdrLen4 44 := by simp [modeHdrLen4, hbEq]
    have hu8H : Lvm.u64At (π.extract 0 (modeHdrLen4 π)) 8 = 2 := by
      rw [u64At_extract_8_desc (by rw [hml]; unfold hdrLen4; decide) hszHdr, hbEq]
    obtain ⟨hvkH, -, hNode⟩ := hdrOkWith4_facts hhdr
    have hCStmt : c = nodeStmt (Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 56) (Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 24) :=
      (hNode (Or.inr hu8H)).2
    have hxH := (hdr4OfProof_digs π).1
    have hxCp := (hdr4OfProof_digs π).2.1
    have hxVk : x.vk = vk := (hdr4OfProof_digs π).2.2.trans hvkH
    have hxAccLen : x.accIn.1.length = 44 := by
      unfold x hdr4OfProof modeHdrLen4
      simp only [hbEq, show (2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, hdrView4,
        List.length_map, List.length_range]
    -- Child 0 (`Pure4`, `c'`) via `pure4_childOk_of_wiring_explicit` & Child 1 (`Leaf4`, `h`) via `leaf4_childOk_of_wiring_explicit`
    obtain ⟨hW0', hW1', hPhi⟩ := hT
    simp only [qCopy0, layCopy0, ↓reduceIte] at hW0'
    rw [z2Of4_0_t] at hW0'
    rw [z2Of4_1_d] at hW1'
    have htiP : tiPure4Of layLeaf4 layPure4 = tiPure4 := rfl
    rw [htiP] at hW0'
    have hpw0_1 : pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
        (Lvm6.QD.pubBase tiPure4 + 1) = 1 := by unfold pwCopy0; rw [ite_eq_left rfl]
    have hpw0_C : ∀ l < 4, pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
        (Lvm6.QD.pubBase tiPure4 + 7 + l) = digWordK x.c' l := fun l hl => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase tiPure4 + 7 + l - (Lvm6.QD.pubBase tiPure4 + 7) = l by omega]
    have hpw0_V : ∀ l < 4, pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
        (Lvm6.QD.pubBase tiPure4 + 11 + l) = digWordK vk l := fun l hl => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase tiPure4 + 11 + l - (Lvm6.QD.pubBase tiPure4 + 11) = l by omega, hxVk]
    have hpw0_Acc : ∀ j < 90, pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
        (Lvm6.QD.pubBase tiPure4 + 15 + j) =
        (((List.range 44).flatMap fun i => e2WordsFK (x.accIn.1.getD i 0)) ++ e2WordsFK x.accIn.2).getD j 0 := fun j hj => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by simp; omega),
        show Lvm6.QD.pubBase tiPure4 + 15 + j - (Lvm6.QD.pubBase tiPure4 + 15) = j by omega]; rfl
    have hCh0 := pure4_childOk_of_wiring_explicit hGuard hKs hxAccLen hPhi hS hpw0_1 hpw0_C hpw0_V hpw0_Acc hW0'
    have hpw1_1 : pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 1) = 1 := by unfold pwCopy1; rw [ite_eq_left rfl]
    have hpw1_C : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l) = digWordK x.h l := fun l hl => by
      unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7) = l by omega]
    have hpw1_V : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l) = digWordK vk l := fun l hl => by
      unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11) = l by omega, hxVk]
    have hCh1 := leaf4_childOk_of_wiring_explicit (copy := 1) (isB2 := true) (Or.inr rfl) hGuard hS
      (fun hc => by omega) hpw1_1 hpw1_C hpw1_V hW1'
    rw [← guardGate4_eq_d hKs] at hCh0 hCh1
    let p0 : Signed := ⟨reassemble4 planPure4_t7 (decode6 planPure4_t7 (wsOfQ4 0 (dec4 U0))),
      decode6 planPure4_t7 (wsOfQ4 0 (dec4 U0)), sigOfQ4 0 (dec4 U0)⟩
    let p1 : Signed := ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 (wsOfQ4 1 (dec4 U0))),
      decode6 planLeaf4_t8 (wsOfQ4 1 (dec4 U0)), sigOfQ4 1 (dec4 U0)⟩
    have hRel : RecursionFast.Rel acc c (.node x.c' x.h p0 p1) :=
      ⟨by rw [hxCp, hxH]; exact hCStmt,
       hMono _ _ (accWith_VInner4Fast_of_childOk4 hCh0),
       hMono _ _ (accWith_VInner4Fast_of_childOk4 hCh1)⟩
    -- Output `b = 2` (`pure4OutAllIR`, Copy 0 = `pure4OutSpec`, Copy 1 = `leaf4OutSpec`)
    have hCpTape : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes x.c'.toList := by
      rw [hxCp]; exact tape_digest4_eq (off := 56) (w := 7) (n := modeHdrLen4 π) rfl (by rw [hml]; unfold hdrLen4; decide) hszHdr
    have hHTape : (List.range 4).map (fun j => I.getD (8 + j) 0) = packBytes x.h.toList := by
      rw [hxH]; exact tape_digest4_eq (off := 24) (w := 3) (n := modeHdrLen4 π) rfl (by rw [hml]; unfold hdrLen4; decide) hszHdr
    exact ⟨.node x.c' x.h p0 p1,
      pure4OutAllIR_sem I true hI6 x.c' x.h hCpTape hHTape U0 sl0 hI0 hO0 hszL0 hCols, hRel⟩

end Lvm6.Inner4Ary.XDesc
