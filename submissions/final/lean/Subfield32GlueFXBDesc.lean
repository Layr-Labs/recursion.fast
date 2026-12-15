import Lvm6FXBDesc
import Subfield32Good
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueXDescBack
import Subfield32GlueXDescGroups
import Subfield32GlueXDescLv
import Subfield32GlueXInd
import Subfield32GlueXIndChain
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XGB
open Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner Polynomial

open LeanVM.Protocol.Compile (Ev)

open scoped ENNReal

open Lvm6.X

theorem levelX_sem (I : Array Word) (i : ℕ) (L : LevelX) (M₀ : Mem) (Ss : ℕ → List ℕ) (ys : ℕ → ℕ → ℕ → BF64)
    (Q : ℕ → St → Prop) (hN64 : Lvm6.XGB.ht6 i + 1 ≤ 64) (hB : regs ≤ L.B) (hcol : fdEnd L.B (Lvm6.XGB.ht6 i) ≤ L.colB)
    (hstr : 2 ^ Lvm6.XGB.ht6 i ≤ L.str) (hQ : ∀ j, HeapPred (Q j)) (s : St)
    (htr : Inv (semXIR I L.tr s).M ∧ Q 0 (semXIR I L.tr s) ∧
      (∀ x, regs ≤ x → x < L.B → rd (semXIR I L.tr s).M x = rd M₀ x))
    (hgs : Lvm6.Subfield32.X.GroupsSem I (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str M₀ Ss ys Q (semXIR I L.tr s).M.size L.gs 0) :
    Q (L.gs.map GroupX.nr).sum (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s) ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd M₀ x := by
  obtain ⟨t1, t2, t3⟩ := htr
  rw [Lvm6.Subfield32.Desc.levelX, semXIR_seq, semXIR_seq]
  generalize semXIR I L.tr s = s1 at t1 t2 t3 hgs
  have hs := t1.1
  simp only [regs] at hs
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
  obtain ⟨b1, b2, b3, -, -, b6⟩ := Lvm6.Subfield32.X.groupsX_sem I M₀ Ss ys Q (Nat.le_refl _) hN64 hB hcol hstr hQ L.gs 0 s2
    (by rw [z0]; exact hgs) hM0 q0 v0 (fun x hx hxB ↦ by rw [k0 x hx, t3 x hx hxB])
  rw [Nat.zero_add] at b1
  exact ⟨b1, b2, b3.trans o0, b6⟩

theorem levelX_cols (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {d tb tS : ℕ} (nc : ℕ → ℕ)
    (hN64 : Lvm6.XGB.ht6 i + 1 ≤ 64) (hB : regs ≤ L.B) (hE : fdEnd L.B (Lvm6.XGB.ht6 i) < 2 ^ 64)
    (hNN : (Lvm6.XGB.ht6 i + 1) * (Lvm6.XGB.ht6 i + 1) ≤ 8 * 2 ^ Lvm6.XGB.ht6 i) (hd : d + 3 ≤ 2 ^ Lvm6.XGB.ht6 i) (hcol : fdEnd L.B (Lvm6.XGB.ht6 i) ≤ L.colB)
    (hstr : 2 ^ Lvm6.XGB.ht6 i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (htr : Inv (semXIR I L.tr s).M)
    (hgs : Lvm6.Subfield32.X.GrpsOK (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str d tb tS
      (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0) :
    let M₀ := (semXIR I L.tr s).M
    Lvm6.Subfield32.X.QL M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str d tb tS (fun q x ↦ rdK M₀ (L.colB + L.str * q + x)) nc
        (L.gs.map GroupX.nr).sum (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s) ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd M₀ x := by
  intro M₀
  have hc : regs ≤ L.colB := le_trans hB (le_trans (by simp only [fdEnd]; omega) hcol)
  exact Lvm6.Subfield32.XGB.levelX_sem I i L M₀ _ _ (Lvm6.Subfield32.X.QL M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str d tb tS
      (fun q x ↦ rdK M₀ (L.colB + L.str * q + x)) nc) hN64 hB hcol hstr
    (fun j ↦ Lvm6.Subfield32.X.heapPred_QL M₀ _ nc hc j) s
    ⟨htr, ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl⟩
    (Lvm6.Subfield32.X.groupsSem_L I M₀ _ nc (by omega) (by omega) (by omega) hB hE hNN hd hcol hstr htb htS L.gs 0 hgs)

theorem levelX_back (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h d tb tS m J : ℕ} (nc : ℕ → ℕ)
    (hh : Lvm6.XGB.ht6 i = h) {dom : Fin (2 ^ h) ↪ E2} (hdom : ∀ j, dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j))
    (hN64 : Lvm6.XGB.ht6 i + 1 ≤ 64) (hB : regs ≤ L.B) (hE : fdEnd L.B (Lvm6.XGB.ht6 i) < 2 ^ 64)
    (hNN : (Lvm6.XGB.ht6 i + 1) * (Lvm6.XGB.ht6 i + 1) ≤ 8 * 2 ^ Lvm6.XGB.ht6 i) (hd : d + 3 ≤ 2 ^ Lvm6.XGB.ht6 i) (hcol : fdEnd L.B (Lvm6.XGB.ht6 i) ≤ L.colB)
    (hstr : 2 ^ Lvm6.XGB.ht6 i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (htr : Inv (semXIR I L.tr s).M)
    (hlay : (∀ r < J, (Lvm6.Subfield32.X.sbList (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) d tS r (Lvm6.Subfield32.X.colsL (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1)
      (Lvm6.XGB.ht6 i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
      Lvm6.Subfield32.X.GrpsOK (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str d tb tS
        (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0)
    (hJ : (L.gs.map GroupX.nr).sum = J)
    (rs : List (Rnd E2)) (Q : Wd E2 (2 ^ h) (m + J))
    (hT : TblOK (semXIR I L.tr s).M h tb tS dom m J (rs.map fun r ↦ (r.α, r.β)) Q)
    {Ar : ℕ → ℕ} {t : ℕ} {W : Tup E2 (m + J) →ₗ[E2] E2} {σ : E2} {a : ℕ}
    (hG : GoodRs dom Ar d J t rs Q W σ) (hch : ∀ s, t ≤ s → s + 1 < t + J → Ar s ≤ Ar (s + 1) - 1)
    (ha : 0 < J → a ≤ Ar t - 1) (h3 : ∀ s, t ≤ s → s < t + J → d + 3 ≤ Ar s)
    {Tc : Lvm6.Subfield32.X.CT E2 m} {P : Tup E2 m}
    (hC : ColsRep d (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) Tc)
    (hR : Lvm6.Subfield32.X.RepT d Tc P) (hP : DegLE d P) (hA : aOut Ar a t J ≤ (agree dom P (foldsQ dom J rs Q)).card)
    (hW : foldsW J rs W P = foldsC J rs σ) :
    ∃ (T : Tup E2 (m + J)) (Tc' : Lvm6.Subfield32.X.CT E2 (m + J)), Lvm6.Subfield32.X.RepT d Tc' T ∧ DegLE d T ∧ a ≤ (agree dom T Q).card ∧
      W T = σ ∧ ColsRepN d (nc J) (fun q x ↦ rdK (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M (L.colB + L.str * q + x)) Tc' ∧
      Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧ (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd (semXIR I L.tr s).M x := by
  subst hh
  have hd1 : d + 1 ≤ 2 ^ Lvm6.XGB.ht6 i := by omega
  have hlens := Lvm6.Subfield32.X.lens_back (M₀ := (semXIR I L.tr s).M) (N := Lvm6.XGB.ht6 i + 1) (tb := tb) (tS := tS) le_rfl hN64 hd1 hdom
    (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) J t rs Q W σ a hG hch ha h3 Tc P hR hP hA hW
    hT hC
  have hgs := hlay hlens
  obtain ⟨hQL, hI, hO, hF⟩ := Lvm6.Subfield32.XGB.levelX_cols I i L s nc hN64 hB hE hNN hd hcol hstr htb htS htr hgs
  obtain ⟨T, hRT, hTd, hTa, hTW⟩ := Lvm6.Subfield32.X.roundsBackD basisE2 (N := Lvm6.XGB.ht6 i + 1) le_rfl hN64 hd1 hdom J t rs Q W σ a
    hG hch ha h3 Tc P hR hP hA hW
  have hcols := Lvm6.Subfield32.X.colsL_descD (M₀ := (semXIR I L.tr s).M) (N := Lvm6.XGB.ht6 i + 1) (by omega) hN64 hd1
    (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) J _ Q Tc hT hC
  refine ⟨T, _, hRT, hTd, hTa, hTW, fun u k hq x hx ↦ ?_, hI, hO, hF⟩
  rw [← hcols u k x hx]
  rw [hJ] at hQL
  exact hQL.1 _ hq x hx

structure LvRun (I : Array Word) (i : ℕ) (L : LevelX) (s : St) (h d tb tS m J : ℕ) (nc : ℕ → ℕ) (nO lo : ℕ)
    (dom : Fin (2 ^ h) ↪ E2) (rs : List (Rnd E2)) (Q : Wd E2 (2 ^ h) (m + J)) (Tc : Lvm6.Subfield32.X.CT E2 m) : Prop where
  hh : Lvm6.XGB.ht6 i = h
  hN64 : Lvm6.XGB.ht6 i + 1 ≤ 64
  hNN : (Lvm6.XGB.ht6 i + 1) * (Lvm6.XGB.ht6 i + 1) ≤ 8 * 2 ^ Lvm6.XGB.ht6 i
  hB : regs ≤ L.B
  hE : fdEnd L.B (Lvm6.XGB.ht6 i) < 2 ^ 64
  hd : d + 3 ≤ 2 ^ Lvm6.XGB.ht6 i
  hcol : fdEnd L.B (Lvm6.XGB.ht6 i) ≤ L.colB
  hstr : 2 ^ Lvm6.XGB.ht6 i ≤ L.str
  htb : regs ≤ tb
  htS : regs ≤ tS
  htr : Inv (semXIR I L.tr s).M
  hO : (semXIR I L.tr s).o = s.o
  hlay : (∀ r < J, (Lvm6.Subfield32.X.sbList (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) d tS r (Lvm6.Subfield32.X.colsL (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1)
      (Lvm6.XGB.ht6 i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
    Lvm6.Subfield32.X.GrpsOK (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str d tb tS
      (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0
  hJ : (L.gs.map GroupX.nr).sum = J
  hnc : nO ≤ nc J
  hT : TblOK (semXIR I L.tr s).M h tb tS dom m J (rs.map fun r ↦ (r.α, r.β)) Q
  hC : ColsRep d (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) Tc
  hlo : lo ≤ L.B
  hfr : ∀ x, regs ≤ x → x < lo → rd (semXIR I L.tr s).M x = rd s.M x

theorem levelX_run (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h d tb tS m J : ℕ} {nc : ℕ → ℕ} {nO lo : ℕ}
    {dom : Fin (2 ^ h) ↪ E2} (hdom : ∀ j, dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j)) {rs : List (Rnd E2)}
    {Q : Wd E2 (2 ^ h) (m + J)} {Tc : Lvm6.Subfield32.X.CT E2 m} (H : Lvm6.Subfield32.XGB.LvRun I i L s h d tb tS m J nc nO lo dom rs Q Tc)
    {Ar : ℕ → ℕ} {t : ℕ} {W : Tup E2 (m + J) →ₗ[E2] E2} {σ : E2} {a : ℕ}
    (hG : GoodRs dom Ar d J t rs Q W σ) (hch : ∀ s, t ≤ s → s + 1 < t + J → Ar s ≤ Ar (s + 1) - 1)
    (ha : 0 < J → a ≤ Ar t - 1) (h3 : ∀ s, t ≤ s → s < t + J → d + 3 ≤ Ar s) {P : Tup E2 m}
    (hR : Lvm6.Subfield32.X.RepT d Tc P) (hP : DegLE d P) (hA : aOut Ar a t J ≤ (agree dom P (foldsQ dom J rs Q)).card)
    (hW : foldsW J rs W P = foldsC J rs σ) :
    ∃ T : Tup E2 (m + J), DegLE d T ∧ a ≤ (agree dom T Q).card ∧ W T = σ ∧
      Lvm6.Subfield32.X.RepAt (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M L d nO T ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd s.M x := by
  obtain ⟨T, Tc', h1, h2, h3', h4, h5, h6, h7, h8⟩ := Lvm6.Subfield32.XGB.levelX_back I i L s nc H.hh hdom H.hN64 H.hB H.hE H.hNN H.hd
    H.hcol H.hstr H.htb H.htS H.htr H.hlay H.hJ rs Q H.hT hG hch ha h3 H.hC hR hP hA hW
  exact ⟨T, h2, h3', h4, ⟨Tc', h1, h5.mono H.hnc⟩, h6, h7.trans H.hO, fun x hx hlo ↦
    (h8 x hx (lt_of_lt_of_le hlo H.hlo)).trans (H.hfr x hx hlo)⟩

section Steps

variable {WI : WtIface E2} {εmax : ℝ≥0∞}

theorem fin_step (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ nO lo : ℕ} (V : FinLvS E2 WI (2 ^ h) ℓ) {a : ℕ}
    (hok : FinOKS εmax V a) (hdom : ∀ j, V.Fv.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j)) (hd1 : 1 ≤ V.Fv.d)
    (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (hw : V.WOK w) (rs : List (Rnd E2)) (sc : List E2)
    (hG : GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (V.word (cs.take (V.i + 1))) (WI.den w) σ)
    (hA : aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ ≤
      (agree V.Fv.dom (V.Fv.fpoly sc) (foldsQ V.Fv.dom ℓ rs (V.word (cs.take (V.i + 1))))).card)
    (hC : V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly sc) = foldsC ℓ rs σ)
    (hM : ∃ tb tS nc Tc, Lvm6.Subfield32.X.RepT V.Fv.d Tc (V.Fv.fpoly sc) ∧
      Lvm6.Subfield32.XGB.LvRun I i L s h V.Fv.d tb tS 0 ℓ nc nO lo V.Fv.dom rs (V.word (cs.take (V.i + 1))) Tc) :
    ∃ U : Tup E2 (0 + ℓ), DegLE V.Fv.d U ∧ a ≤ (agree V.Fv.dom U (V.word (cs.take (V.i + 1)))).card ∧
      WI.den w U = σ ∧ Lvm6.Subfield32.X.RepAt (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M L V.Fv.d nO U ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd s.M x := by
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  have hC' := hC hw
  rw [den_wFolds] at hC'
  exact Lvm6.Subfield32.XGB.levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (V.Fv.fdeg sc) hA hC'

theorem mid_step (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ n' ℓ' nO lo : ℕ}
    (M : MidLvS E2 WI (2 ^ h) ℓ n' ℓ') (rest : LadS E2 WI n' ℓ') {a : ℕ}
    (hok : MidOKS εmax M a rest.i rest.dom rest.d rest.WOK) (hdom : ∀ j, M.L.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j))
    (hd1 : 1 ≤ M.L.d) (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (hw : M.WOK w)
    (rs : List (Rnd E2)) (o : TailOut2 E2 M.L.ko M.L.t (2 ^ h))
    (hG : GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ)
    (htf : TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o)
    (U : Tup E2 (0 + ℓ')) (hU : DegLE rest.d U)
    (hUa : M.A' ≤ (agree rest.dom U (rest.word (cs.take (rest.i + 1)))).card)
    (hUw : WI.den (M.wGlue (wFolds WI ℓ rs w) o) U = gluedC2 (foldsC ℓ rs σ) o.y o.y' o.lam o.c)
    (hM : ∃ tb tS nc Tc, Lvm6.Subfield32.X.RepT M.L.d Tc (M.L.cand o.hi U) ∧
      Lvm6.Subfield32.XGB.LvRun I i L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc) :
    ∃ U₀ : Tup E2 (0 + ℓ), DegLE M.L.d U₀ ∧ a ≤ (agree M.L.dom U₀ (M.word (cs.take (M.i + 1)))).card ∧
      WI.den w U₀ = σ ∧ Lvm6.Subfield32.X.RepAt (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M L M.L.d nO U₀ ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd s.M x := by
  obtain ⟨-, htb, hc⟩ := htf
  rw [hok.den_wGlue w hw rs o, hc] at hUw
  have hi : rest.i + 1 = M.i + 2 := by rw [hok.hi']
  rw [hi, hok.hdom'] at hUa
  rw [hok.hd'] at hU
  obtain ⟨hq, hA⟩ := htb U ((mem_tupleList _ _ _ _ _).mpr ⟨hU, hUa⟩) hUw
  have hq0 := congrFun hq 0
  simp only [coefQ2, Fin.cons_zero, Pi.zero_apply] at hq0
  have hWc : WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi U) = foldsC ℓ rs σ := by
    rw [TailIface.cand, map_add, hok.hWH w hw rs o.hi, add_zero]
    exact sub_eq_zero.mp hq0
  rw [den_wFolds] at hWc
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  exact Lvm6.Subfield32.XGB.levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (M.L.cand_deg U o.hi hU) hA hWc

end Steps

def GlueIn (I : Array Word) (k : ℕ) (L Lp : LevelX) (s₀ : St) (b lo : ℕ) (s : St) {h ℓ n' ℓ' : ℕ}
    (M : MidLvS E2 Lvm6.Subfield32.Deployed.WtE (2 ^ h) ℓ n' ℓ') (d' nP nO : ℕ) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs : List (Rnd E2)) (o : TailOut2 E2 M.L.ko M.L.t (2 ^ h)) : Prop :=
  ∀ U : Tup E2 (0 + ℓ'), Lvm6.Subfield32.X.RepAt s.M Lp d' nP U → Agree s₀ s b → Inv s.M → ∃ tb tS nc Tc, Lvm6.Subfield32.X.RepT M.L.d Tc (M.L.cand o.hi U) ∧
    Lvm6.Subfield32.XGB.LvRun I k L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc

def FinIn (I : Array Word) (k : ℕ) (L : LevelX) (lo : ℕ) (s : St) {h ℓ : ℕ} (V : FinLvS E2 Lvm6.Subfield32.Deployed.WtE (2 ^ h) ℓ) (nO : ℕ)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (rs : List (Rnd E2)) (sc : List E2) : Prop :=
  ∃ tb tS nc Tc, Lvm6.Subfield32.X.RepT V.Fv.d Tc (V.Fv.fpoly sc) ∧
    Lvm6.Subfield32.XGB.LvRun I k L s h V.Fv.d tb tS 0 ℓ nc nO lo V.Fv.dom rs (V.word (cs.take (V.i + 1))) Tc

def RunMidS {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ') (l : List Ev) (rs : List (Rnd E2))
    (o : TailOut2 E2 M.L.ko M.L.t n) (l' : List Ev) : Prop :=
  ∃ l₁ l₃, l = l₁ ++ (l₃ ++ l') ∧ (roundsPT chalE2T M.Tf ℓ).after l₁ = some (.ret rs) ∧
    (tailP2 M.L chalE2T M.ht M.wd M.i M.TO M.TQ (M.vals rs)).after l₃ = some (.ret o)

def RunFinS {n ℓ : ℕ} (V : FinLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ) (l : List Ev) (rs : List (Rnd E2)) (sc : List E2) : Prop :=
  ∃ l₁ l₃ l₄, l = l₁ ++ (l₃ ++ l₄) ∧ (roundsPT chalE2T V.Tf ℓ).after l₁ = some (.ret rs) ∧
    (readFs chalE2T.toChalIface V.Fv.nf).after l₃ = some (.ret sc)

def lvRun (I : Array Word) (Lv : ℕ → LevelX) (s₀ : St) : ℕ → St
  | 0 => s₀
  | j + 1 => semXIR I (Lvm6.Subfield32.Desc.levelX (2 - j) (Lv (2 - j))) (Lvm6.Subfield32.XGB.lvRun I Lv s₀ j)

end Lvm6.Subfield32.XGB
