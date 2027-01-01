-- Stage 2D (EV-HPQ2 + FROB6): EV10 extractor descent (`descentBody2`, `chainPQ2`, `descend_from_filledEV`).
import HPQ2VS
import Lvm6XInd18
import Lvm6XIndOk18
import Lvm6WhirPQ2Iface
import Lvm6XFrontIn
import Lvm6XCorrect

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

namespace EVDescent

open RecursionFast Lvm Lvm.X Lvm.Nb Lvm6 Lvm6.X Lvm6.FD Lvm6.Whir
open Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ.Int
open Lvm6.Whir.PQ.Rep Lvm6.Whir.PQ2Iface Lvm6.Whir.PQ.Inner17
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir.AffineCombiner (DegLE agree)
open Finset

/-- **The EV10 descent body**: `HPQ2VS.bld` -> `HPQ2BLD.Int.x2PD` -> `levelX 1` -> `levelX 0` -> `finX`. -/
def descentBody2 : XIR :=
  .seq (.seq bld x2PD)
    (.seq (levelX 1 (LvD FDep 1)) (.seq (levelX 0 (LvD FDep 0)) finX))

theorem wf_descentBody2 : WF descentBody2 := by
  have h1 : WF bld := (Lvm6.Subfield32.Static.wellFormed_iff _).1 bld_checked.1
  have h2 : WF x2PD := (Lvm6.Subfield32.Static.wellFormed_iff _).1 Lvm6.Whir.PQ.X13.wellFormed_x2PQ2_17
  have h3 : WF (.seq (levelX 1 (LvD FDep 1)) (.seq (levelX 0 (LvD FDep 0)) finX)) := (descOk6 FDep).wf.2
  exact ⟨⟨h1, h2⟩, h3⟩

theorem noLoopT_descentBody2 : NoLoopT descentBody2 := by
  have h1 : NoLoopT bld := (Lvm6.Subfield32.Static.fixed_iff _).1 bld_checked.2.1
  have h2 : NoLoopT x2PD := (Lvm6.Subfield32.Static.fixed_iff _).1 Lvm6.Whir.PQ.X13.fixed_x2PQ2_17
  have h3 : NoLoopT (.seq (levelX 1 (LvD FDep 1)) (.seq (levelX 0 (LvD FDep 0)) finX)) := (descOk6 FDep).noLoopT.2
  exact ⟨⟨h1, h2⟩, h3⟩

theorem outs_descentBody2 (t : ℕ) : outs descentBody2 t = 0 := by
  have h1 : outs bld t = 0 := Lvm6.Subfield32.Static.outs_zero _ t bld_checked.2.2.1
  have h2 : outs x2PD t = 0 := Lvm6.Subfield32.Static.outs_zero _ t Lvm6.Whir.PQ.X13.hasOutF_x2PQ2_17
  have h3 : outs (.seq (levelX 1 (LvD FDep 1)) (.seq (levelX 0 (LvD FDep 0)) finX)) t = 0 := by
    have h := (descOk6 FDep).outs t
    change outs (levelX 2 (LvD FDep 2)) t + outs (.seq (levelX 1 (LvD FDep 1)) (.seq (levelX 0 (LvD FDep 0)) finX)) t = 0 at h
    omega
  change (outs bld t + outs x2PD t) + outs (.seq (levelX 1 (LvD FDep 1)) (.seq (levelX 0 (LvD FDep 0)) finX)) t = 0
  omega

private theorem sizeIR_descent_aux (a b c d : XIR)
    (ha : sizeIR a ≤ 245000) (hb : sizeIR b ≤ 2 ^ 13 + 1 * 42330 + 4)
    (hc : sizeIR c ≤ 2 ^ 13 + 5 * 42330 + 4) (hd : sizeIR d ≤ 2 ^ 13) :
    sizeIR (.seq a (.seq b (.seq c d))) ≤ 523570 := by
  simp only [sizeIR_seq]
  omega

theorem sizeIR_descentBody2 : sizeIR descentBody2 ≤ 523570 := by
  have ht : sizeIR (.seq bld x2PD) ≤ 245000 := terminalPrice.2
  have h0 := sizeIR_levelX_le (levelSz FDep (i := 0) (by norm_num))
  have h1 := sizeIR_levelX_le (levelSz FDep (i := 1) (by norm_num))
  simp only [gCap, trSz] at h0 h1
  have hf : sizeIR finX ≤ 2 ^ 13 := by rw [finX, sizeIR_finIR]; norm_num
  exact sizeIR_descent_aux _ _ _ _ ht h1 h0 hf

theorem cost_descentBody2 (t : ℕ) : cost descentBody2 t ≤ 66000000000000 := by
  have hfix : NoLoopT (.seq bld x2PD) := noLoopT_descentBody2.1
  have ht : cost (.seq bld x2PD) t ≤ 22000000000000 := by
    rw [Lvm6.Subfield32.Static.cost_fixed _ t hfix]
    exact terminalPrice.1
  have hrest : cost (.seq (levelX 1 (LvD FDep 1)) (.seq (levelX 0 (LvD FDep 0)) finX)) t ≤ 43980465111040 := by
    have hd := (descOk6 FDep).cost t
    have dc := descCost6_le
    change cost (levelX 2 (LvD FDep 2)) t +
      cost (.seq (levelX 1 (LvD FDep 1)) (.seq (levelX 0 (LvD FDep 0)) finX)) t + 1 ≤ _ at hd
    omega
  have e : cost descentBody2 t = cost (.seq bld x2PD) t +
      cost (.seq (levelX 1 (LvD FDep 1)) (.seq (levelX 0 (LvD FDep 0)) finX)) t + 1 := rfl
  omega

/-! ## Level 2 (`B32`) -> Level 1 (`ptK`) Glue & Mid Step -/

/-- The 512 low `B32` novel-basis coefficients of a level-2 tuple `U : Tup E2 (0 + 4)`. -/
noncomputable def lowTc (U : Tup E2 (0 + 4)) : CT E2 (0 + 4) :=
  fun u x => if x < 512 then Lvm6.Subfield32.Deployed.lowMsgF 9 (U u) (fun i => x.testBit i) else 0

/-- **`RepT` of `mid1PQ_17.L.cand hi U`** from `lowTc U` (direct counterpart of `rep_start_1`). -/
theorem rep_cand_L1toL2 (U : Tup E2 (0 + 4)) (hi : List E2) :
    RepT (dD 1) (candC (kapD 1) (lowTc U) hi) (mid1PQ_17.L.cand hi U) := by
  intro u
  show Lvm6.Whir.msgPolyF 13 (Lvm6.Subfield32.Deployed.keyE 9 4 12 rfl U) + highF 13 4 hi = _
  have hk : Lvm6.Subfield32.Deployed.keyE 9 4 12 rfl U = fun v => candC 13 (lowTc U) hi u (bitsToNat v) := by
    funext w
    have hlt : bitsToNat w < 2 ^ 13 := bitsToNat_lt w
    have hsplit := bitsToNat_split (fun i : Fin (0 + 4 + 9) => w (Fin.cast (by norm_num : 0 + 4 + 9 = 13) i))
    rw [bitsToNat_cast (by norm_num : 0 + 4 + 9 = 13) w] at hsplit
    have hlane : Lvm6.X.laneOf (0 + 4) (bitsToNat w) =
        fun j => w (finCongr (rfl : 0 + 4 + 9 = 12 + 1) (finSumFinEquiv (Sum.inl j))) := by
      funext j
      rw [Lvm6.X.laneOf, finSumFinEquiv_apply_left, finCongr_apply]
      exact testBit_bitsToNat w (Fin.cast (rfl : 0 + 4 + 9 = 12 + 1) (Fin.castAdd 9 j))
    have hlow : bitsToNat w / 2 ^ (0 + 4) =
        bitsToNat fun j : Fin 9 => w (finCongr (rfl : 0 + 4 + 9 = 12 + 1) (finSumFinEquiv (Sum.inr j))) := by
      rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (bitsToNat_lt _), zero_add]
      rfl
    have hlow_lt : bitsToNat w / 2 ^ (0 + 4) < 512 := by
      rw [hlow]; exact bitsToNat_lt _
    simp only [candC, hlt, ↓reduceIte, lowTc, hlow_lt, hlane]
    exact congrArg (Lvm6.Subfield32.Deployed.lowMsgF 9 _) (funext fun j => by rw [hlow, testBit_bitsToNat])
  rw [hk]
  exact msg_high_rep (κ := 13) (ℓ := 4) (by norm_num) (by norm_num) (candC 13 (lowTc U) hi u) hi fun s hs => by
    simp only [candC, show ¬ 2 ^ 13 + s < 2 ^ 13 by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem wB1_bounds : regs ≤ wB6 1 ∧ wB6 1 + 2 * 2 ^ (18 + 4) ≤ bDep := by decide
private theorem layD_above_bDep : bDep ≤ layD.mA ∧ bDep ≤ layD.mX ∧ bDep ≤ layD.mY := by decide
private theorem ch1_bounds : ∀ k < 4, regs ≤ FDep.ch 1 k ∧ FDep.ch 1 k + 4 ≤ bDep := by decide
private theorem ch0_bounds : ∀ k < 5, regs ≤ FDep.ch 0 k ∧ FDep.ch 0 k + 4 ≤ bDep := by decide
private theorem hi0_bounds : regs ≤ FDep.hi 0 ∧ FDep.hi 0 + 2 * rndD 0 ≤ bDep := by decide
private theorem hi1_bounds : regs ≤ FDep.hi 1 ∧ FDep.hi 1 + 2 * rndD 1 ≤ bDep := by decide
private theorem glue1_nums :
    FDep.hi 1 + 2 * rndD 1 + 1 < 2 ^ 64 ∧
    colBD 1 + 2 * strD 1 ≤ 2 ^ 31 ∧
    FDep.hi 1 + 2 * rndD 1 + 1 ≤ colBD 1 := by decide
private theorem mid1PQ_d_eq : mid1PQ_17.L.d = dD 1 := rfl
private theorem mid1PQ_dom_eq : mid1PQ_17.L.dom = domE 18 (by decide) := rfl

/-- From `RepAt_B32` at `LvD FDep 2`, `glueIR` at level 1 reads `lowTc U` on `y < 512` and gives `LvRun` at level 1. -/
theorem glueRun_b32 (I : Array RecursionFast.Word) (s₀ s : St) (hA : Agree s₀ s bDep) (hI : Inv s.M)
    (hsz : 2 ^ 31 ≤ s.M.size)
    {U2 : Tup E2 (0 + 4)} (hR2 : RepAt_B32 s.M (LvD FDep 2) 514 32 U2)
    {hv : List E2} (hhi : SclOK s₀.M (FDep.hi 1) 4 hv)
    {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ 18) (0 + 4)}
    (hW : HoldsW s₀.M (wB6 1) 18 (0 + 4) Q) (hch : ChOK s₀.M (FDep.ch 1) 4 rs) :
    LvRun I 1 (LvD FDep 1) s 18 mid1PQ_17.L.d (tbD 1) (tSD 1) 0 4 (ncD 1) (2 * 2 ^ 4) bDep
      mid1PQ_17.L.dom rs Q (candC (kapD 1) (lowTc U2) hv) := by
  have hF := cellsOK
  have hlow := lowMsgF_of_repAt_B32 (by norm_num) (by norm_num) (by norm_num) hR2
  have hsrc : ∀ (u : Fin (0 + 4) → Bool) (i' : Fin 2) (y : ℕ), y < 2 ^ kapD 2 →
      rdK s.M (colBD 2 + strD 2 * (2 * bitsToNat u + i') + y) = basisE2.coord i' (lowTc U2 u y) := by
    intro u i' y hy
    have hy512 : y < 512 := hy
    have hc := hlow u (fun k : Fin 9 => y.testBit k) i'
    have hbn : Lvm6.Subfield32.Whir.bitsToNat (fun k : Fin 9 => y.testBit k) = y := by
      have e : Lvm6.Subfield32.Whir.bitsToNat (fun k : Fin 9 => y.testBit k) =
          LeanVM.Protocol.Whir.bitsToNat (fun k : Fin 9 => y.testBit k) := rfl
      rw [e]
      exact bitsToNat_testBit hy512
    rw [hbn] at hc
    simp only [lowTc, hy512, ↓reduceIte]
    exact hc
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := glueLay (i := 1) (by norm_num)
  have hw0 : wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : bDep = 331350016 := rfl
  have e30 : (2 : ℕ) ^ 31 = 2147483648 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hcw : wB6 0 ≤ colBD 1 := by decide +kernel
  have hhi' : SclOK s.M (FDep.hi 1) 4 hv := SclOK.agree hhi hA hi1_bounds.1 hi1_bounds.2
  obtain ⟨gn1, gn2, gn3⟩ := glue1_nums
  obtain ⟨a1, a2, a3, a4⟩ := glueIR_cols I s hI (κ' := kapD 2) (ℓ' := rndD 2) (ℓ := rndD 1)
    (colB' := colBD 2) (str' := strD 2) (hA := FDep.hi 1) (colB := colBD 1) (str := strD 1)
    g1 g2 hi1_bounds.1 g3 g4 g5 g6 gn1 (by omega) g8 (Or.inr gn3) (Tc := lowTc U2) (hi := hv)
    hsrc hhi'
  have hcols : ColsRep (dD 1) (fun q x => rdK (semXIR I (glueIR (kapD 2) (rndD 2) (rndD 1) (colBD 2) (strD 2)
      (FDep.hi 1) (colBD 1) (strD 1)) s).M (colBD 1 + strD 1 * q + x)) (candC (kapD 1) (lowTc U2) hv) := by
    intro u i' x hx
    have hx' : x < 2 ^ (rndD 2 + kapD 2) + rndD 1 := by
      norm_num [dD, kapD, rndD] at hx ⊢; omega
    rw [g0]
    exact a1 u i' x hx'
  have hW_frame : HoldsW s.M (wB6 1) 18 (0 + 4) Q :=
    hW.of_frame fun x hx1 hx2 => hA x (Nat.le_trans wB1_bounds.1 hx1) (Nat.lt_of_lt_of_le hx2 wB1_bounds.2)
  have hch' : ChOK s.M (FDep.ch 1) 4 rs := ChOK.agree hch hA (fun k hk => ch1_bounds k hk)
  rw [mid1PQ_d_eq, mid1PQ_dom_eq]
  exact lvRunD I FDep hF (i := 1) (by norm_num) (by norm_num) (LvD FDep 1) rfl rfl (by decide) s _ hsz _ rfl rfl
    a3 a4 hcols a2 hW_frame hch'

/-- **Level-1 `mid_step` for `mid1PQ_17`**: no OOD, `TailBackPQ` discharges start agreement & claim directly. -/
theorem mid_step_pq (I : Array RecursionFast.Word) (s : St)
    (w : WtE.Wt (0 + 4)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (hw : mid1PQ_17.WOK w)
    (rs : List (Rnd E2)) (o : TailOutPQ E2 159 mid1PQ_17.L.t (2 ^ 18))
    (hG : GoodRs mid1PQ_17.L.dom (fun t => (mid1PQ_17.par t).A) mid1PQ_17.L.d 4 mid1PQ_17.t₀ rs
      (mid1PQ_17.word (cs.take (mid1PQ_17.i + 1))) (WtE.den w) σ)
    (D : Polynomial E2) (P : Tup E2 (0 + 4))
    (hPB : PinBounds (V2 bFmt).N.dc (V2 bFmt).N.r₀ D P)
    (htb : TailBackPQ mid1PQ_17.L (foldsQ mid1PQ_17.L.dom 4 rs (mid1PQ_17.word (cs.take (mid1PQ_17.i + 1))))
      (WtE.den (wFolds WtE 4 rs w)) (foldsC 4 rs σ)
      (aOut (fun t => (mid1PQ_17.par t).A) (47749 - 4) mid1PQ_17.t₀ 4) o.hi ((V2 bFmt).N.rd D P) o.ps o.lam o.c)
    (hcl : Lvm6.Subfield32.Deployed.WtEB32.den (mid1PQ_17.wGlue (wFolds WtE 4 rs w) o) ((V2 bFmt).N.rd D P) =
      gluedC0 (foldsC 4 rs σ) o.lam o.c)
    (hM : ∃ tb tS nc Tc, RepT mid1PQ_17.L.d Tc (mid1PQ_17.L.cand o.hi ((V2 bFmt).N.rd D P)) ∧
      LvRun I 1 (LvD FDep 1) s 18 mid1PQ_17.L.d tb tS 0 4 nc (2 * 2 ^ 4) bDep mid1PQ_17.L.dom rs
        (mid1PQ_17.word (cs.take (mid1PQ_17.i + 1))) Tc) :
    ∃ U₁ : Tup E2 (0 + 4), DegLE mid1PQ_17.L.d U₁ ∧
      47749 - 4 ≤ (agree mid1PQ_17.L.dom U₁ (mid1PQ_17.word (cs.take (mid1PQ_17.i + 1)))).card ∧
      WtE.den w U₁ = σ ∧ RepAt (semXIR I (levelX 1 (LvD FDep 1)) s).M (LvD FDep 1) mid1PQ_17.L.d (2 * 2 ^ 4) U₁ ∧
      Inv (semXIR I (levelX 1 (LvD FDep 1)) s).M ∧ (semXIR I (levelX 1 (LvD FDep 1)) s).o = s.o ∧
      ∀ x, regs ≤ x → x < bDep → rd (semXIR I (levelX 1 (LvD FDep 1)) s).M x = rd s.M x := by
  have hok := mid1PQ_17_ok bFmt
  rw [hok.den_wGlue w hw rs o] at hcl
  obtain ⟨hW, hA⟩ := htb hcl
  have hdegU : DegLE mid1PQ_17.L.d' ((V2 bFmt).N.rd D P) := fun r => ((V2 bFmt).N.rd_deg D P hPB r).trans hok.hd'
  have hWc : WtE.den (wFolds WtE 4 rs w) (mid1PQ_17.L.cand o.hi ((V2 bFmt).N.rd D P)) = foldsC 4 rs σ := by
    rw [TailIface.cand, map_add, hok.hWH w hw rs o.hi, add_zero]
    exact hW
  rw [den_wFolds] at hWc
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  exact levelX_run I 1 (LvD FDep 1) s (fun _ => rfl) H hG hok.hchain hok.ha
    (fun t h1 h2 => h3_of_round (hok.hpar t h1 h2).1 (by show 1 ≤ 2 ^ 13 - 1 + 4; norm_num) H.hd)
    hR (mid1PQ_17.L.cand_deg ((V2 bFmt).N.rd D P) o.hi hdegU) hA hWc

/-! ## Level 1 (`tailPQ`) run predicate & `FrontPQ2` -/

/-- Level 1 (`mid1PQ_17`) run decomposition on a log. -/
def RunMidPQ (l : List Ev) (rs : List (Rnd E2)) (o : TailOutPQ E2 159 mid1PQ_17.L.t (2 ^ 18)) (l' : List Ev) : Prop :=
  ∃ l₁ l₃, l = l₁ ++ (l₃ ++ l') ∧ (roundsP chalE2 mid1PQ_17.g 4).after l₁ = some (.ret rs) ∧
    (tailPQ mid1PQ_17.L chalE2 159 (V2 bFmt).N.na mid1PQ_17.ht mid1PQ_17.wd mid1PQ_17.i
      mid1PQ_17.gs mid1PQ_17.gQ (V2 bFmt).N.smpOK (mid1PQ_17.vals rs)).after l₃ = some (.ret o)

/-- **The filled heap facts for EV10**: `RowsD` + L0/L1 challenges & high parts + `BldIn` for L2. -/
def FrontPQ2 (M : Mem) (h : List Ev) : Prop :=
  RowsD M h ∧
  ∀ rs0 o0 l1 rs1 o1 l2,
    RunMidE mid0 (h.drop 4127) rs0 o0 l1 →
    RunMidPQ l1 rs1 o1 l2 →
    ChF M 0 rs0 ∧ ChF M 1 rs1 ∧ HiF M 0 o0.hi ∧ HiF M 1 o1.hi ∧
      BldIn (V2 bFmt) M (commits h) o1.s o1.v l2

/-- **The EV10 3-level chain (`bld` -> `x2PD` -> `levelX 1` -> `levelX 0`)**. -/
theorem chainPQ2 (I : Array RecursionFast.Word) (s₀ : St) (inv0 : Inv s₀.M) (hsz : 2 ^ 31 ≤ s₀.M.size)
    (cl : StackClaim6) (hma : cl.Multiaffine 22) (h : List Ev)
    (hs : OpenSemPQ (ladPQ2_17 bFmt) (w₀ cl) cl.2 (374305 - 5) (commits h) (h.drop 4127))
    (hF : FrontPQ2 s₀.M h) :
    let sB := semXIR I bld s₀
    let s2 := semXIR I x2PD sB
    let s1 := semXIR I (levelX 1 (LvD FDep 1)) s2
    let sL0 := semXIR I (levelX 0 (LvD FDep 0)) s1
    ∃ U : Tup E2 (0 + 5), DegLE (2 ^ 17 - 1 + 5) U ∧
      374305 - 5 ≤ (agree (domE 20 (by norm_num)) U (wordE true 0 (0 + 5) 20 (commits h))).card ∧
      WtE.den (w₀ cl) U = cl.2 ∧ RepAt sL0.M (LvD FDep 0) (2 ^ 17 - 1 + 5) 64 U ∧
      Inv sL0.M ∧ sL0.o = s₀.o := by
  dsimp only
  obtain ⟨k0, k1, -⟩ := ladPQ2_17_ok_final
  have hw0 : mid0.WOK (w₀ cl) := ⟨rfl, MA_w₀ cl hma⟩
  -- Unpack OpenSemPQ for L0 (`mid0`), L1 (`mid1PQ_17`), L2 (`V2 bFmt`)
  obtain ⟨rs0, a0, b0, e0, hr0, hG0, o0, c0, l1, f0, ho0, htf0, hs1⟩ := hs
  obtain ⟨rs1, a1, b1, e1, hr1, hG1, o1, c1, l2, f1, ho1, htf1, hfin⟩ := hs1
  have hrm0 : RunMidE mid0 (h.drop 4127) rs0 o0 l1 := ⟨a0, c0, by rw [e0, f0], hr0, ho0⟩
  have hrm1 : RunMidPQ l1 rs1 o1 l2 := ⟨a1, c1, by rw [e1, f1], hr1, ho1⟩
  obtain ⟨hRows, hSeg⟩ := hF
  obtain ⟨hCh0, hCh1, hHi0, hHi1, hBldIn⟩ := hSeg rs0 o0 l1 rs1 o1 l2 hrm0 hrm1
  have hw1 : mid1PQ_17.WOK (mid0.wGlue (wFolds WtE 5 rs0 (w₀ cl)) o0) := k0.hglue _ hw0 rs0 o0
  have hw2 : (V2 bFmt).WOK (mid1PQ_17.wGlue (wFolds WtE 4 rs1 (mid0.wGlue (wFolds WtE 5 rs0 (w₀ cl)) o0)) o1) :=
    k1.hglue _ hw1 rs1 o1
  -- Step 1: Run `bld` (`HPQ2VS.bld_sem`)
  obtain ⟨hSys, hInvB, hOutB, hFrB⟩ := bld_sem I s₀ (commits h) o1.s o1.v l2 inv0 hsz hBldIn
  set sB := semXIR I bld s₀
  have hAgB : Agree s₀ sB bDep := fun x hx1 hx2 => by
    have ⟨h1, h2, h3⟩ := layD_above_bDep
    exact hFrB x hx1 hx2 (by omega) (by omega) (by omega)
  have hszB : 2 ^ 31 ≤ sB.M.size := by rw [size_sem]; exact hsz
  -- Extract `RunFinPQ`, `S`, `D`, `P` from `hfin` + `hSys`
  obtain ⟨hsmp, htb1⟩ := htf1
  obtain ⟨b, l2_1, l2_2, e2a, hinner, -, hclF, γv, l2_3, l2_4, e2b, hgrp, hgam, rv, l2_5, l2_6, e2c, hkrd, hrok, hcard⟩ := hfin
  have hRunFin : RunFinPQ (V2 bFmt) _ _ o1.s o1.v l2 b γv rv :=
    ⟨l2_1, l2_3, l2_5, l2_6, by rw [e2a, e2b, e2c], hinner, hgrp, hkrd⟩
  obtain ⟨S, hSub, hScard, hIn2⟩ := hSys _ _ b γv rv hRunFin hcard
  obtain ⟨D, P, hnm, hclf, -, hnz, hmul⟩ := hgam hsmp rv hrok S hSub hScard
  obtain ⟨hD, hPB⟩ := (V2 bFmt).N.nm_bd _ _ _ _ _ hnm
  have hcl2 : Lvm6.Subfield32.Deployed.WtEB32.den
      (mid1PQ_17.wGlue (wFolds WtE 4 rs1 (mid0.wGlue (wFolds WtE 5 rs0 (w₀ cl)) o0)) o1)
      ((V2 bFmt).N.rd D P) = gluedC0 (foldsC 4 rs1 (gluedC (foldsC 5 rs0 cl.2) o0.y o0.lam o0.c)) o1.lam o1.c :=
    hclF hw2 D P hnm hclf
  -- Step 2: Run `x2PD` (`HPQ2BLD.Int.x2StepF_D`)
  obtain ⟨hRep2, hInv2, hOut2, hFr2⟩ := x2StepF_D I 32 sB _ S _ hIn2 hInvB hScard hnz D P hD hPB hmul
  set s2 := semXIR I x2PD sB
  have hAg2 : Agree s₀ s2 bDep := hAgB.step hFr2
  have hsz2 : 2 ^ 31 ≤ s2.M.size := by rw [size_sem]; exact hszB
  -- Extract L0 and L1 committed words from `RowsD`
  obtain ⟨hlenC, hC⟩ := hRows
  obtain ⟨a1, -, a3, a4⟩ := hC 0 (by norm_num)
  obtain ⟨b1', -, -, b4⟩ := hC 1 (by norm_num)
  have hW1 : HoldsW s₀.M (wB6 1) 18 (0 + 4) (mid1PQ_17.word ((commits h).take (mid1PQ_17.i + 1))) :=
    holdsW_rows (i := 1) (h := 18) (by omega) b1' rfl rfl b4
  -- Step 3: Run `levelX 1 (LvD FDep 1)` (`mid_step_pq` + `glueRun_b32`)
  have hLv1 := glueRun_b32 I s₀ s2 hAg2 hInv2 hsz2 hRep2 hHi1 hW1 hCh1
  have hRepStart1 : RepT mid1PQ_17.L.d (candC (kapD 1) (lowTc ((V2 bFmt).N.rd D P)) o1.hi)
      (mid1PQ_17.L.cand o1.hi ((V2 bFmt).N.rd D P)) :=
    rep_cand_L1toL2 ((V2 bFmt).N.rd D P) o1.hi
  obtain ⟨U1, hU1, hA1, hW1c, hR1, hInv1, hOut1, hFr1⟩ :=
    mid_step_pq I s2 (mid0.wGlue (wFolds WtE 5 rs0 (w₀ cl)) o0)
      (gluedC (foldsC 5 rs0 cl.2) o0.y o0.lam o0.c) (commits h) hw1 rs1 o1 hG1 D P hPB (htb1 D P hnm) hcl2
      ⟨tbD 1, tSD 1, ncD 1, candC (kapD 1) (lowTc ((V2 bFmt).N.rd D P)) o1.hi, hRepStart1, hLv1⟩
  set s1 := semXIR I (levelX 1 (LvD FDep 1)) s2
  have hAg1 : Agree s₀ s1 bDep := hAg2.step hFr1
  have hsz1 : 2 ^ 31 ≤ s1.M.size := by rw [size_sem]; exact hsz2
  -- Step 4: Run `levelX 0 (LvD FDep 0)` (reusing `Lvm6XIndChain.mid_step`)
  obtain ⟨Tc1, hTc1R, hTc1C⟩ := hR1
  have hF0 := cellsOK
  have hhi0' : SclOK s1.M (FDep.hi 0) (rndD 0) o0.hi :=
    SclOK.agree hHi0 hAg1 hi0_bounds.1 hi0_bounds.2
  obtain ⟨g1, g2, g3, g4⟩ := glueD I FDep hF0 (i := 0) (by norm_num) s1 hInv1 hsz1 hTc1C hhi0'
  obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := rows0_bridge (by omega) a1 a3 a4
  have hwB0 : wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : bDep = 331350016 := rfl
  have e20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have hch0' : ChOK s1.M (FDep.ch 0) (rndD 0) rs0 :=
    ChOK.agree hCh0 hAg1 (fun k hk => ch0_bounds k hk)
  have hLv0 := lvRunD_0 I FDep hF0 (LvD FDep 0) rfl s1 _ hsz1 _ rfl rfl g3 g4 g1 g2
    ⟨row, c, hc1, hcr, hweq, fun p hp t ht => by
      rw [← hrow p hp t ht]; simp only [rdK]; rw [hAg1 _ (by omega) (by omega)]⟩
    hch0'
  have htf0' : TailFacts mid0.L (foldsQ mid0.L.dom 5 rs0 (mid0.word ((commits h).take (mid0.i + 1))))
      ((Lad.mid mid1 (.fin finD)).word ((commits h).take (mid0.i + 2)))
      (WtE.den (wFolds WtE 5 rs0 (w₀ cl))) (foldsC 5 rs0 cl.2)
      (aOut (fun t => (mid0.par t).A) (374305 - 5) mid0.t₀ 5) mid0.A' o0 := htf0
  obtain ⟨U0, hU0, hA0, hW0c, hR0, hInv0, hOut0, -⟩ :=
    mid_step I 0 (LvD FDep 0) s1 mid0 (.mid mid1 (.fin finD)) ladD_ok.1 (fun _ => rfl)
      (by show 1 ≤ 2 ^ (16 + 1) - 1 + 5; norm_num) (w₀ cl) cl.2 (commits h) hw0 rs0 o0 hG0 htf0'
      U1 hU1 hA1 hW1c ⟨tbD 0, tSD 0, ncD 0, candC (kapD 0) Tc1 o0.hi, rep_start_0 hTc1R o0.hi, hLv0⟩
  have ew : mid0.word ((commits h).take (mid0.i + 1)) = wordE true 0 (0 + 5) 20 (commits h) :=
    ladD_word_take (commits h)
  rw [ew] at hA0
  exact ⟨U0, hU0, hA0, hW0c, hR0, hInv0, hOut0.trans (hOut1.trans (hOut2.trans hOutB))⟩

structure DescendedEV (s : St) (h : List Ev) : Prop where
  inv : Inv s.M
  empty : s.o = #[]
  witness : HeapHolds s.M (Lvm6.X.pick6 (Whir.I6 P17) h)
  room : mem6 ≤ s.M.size

/-- **Complete EV10 descent from filled heap to `DescendedEV`**. -/
theorem descend_from_filledEV {SGood TGood : Hdr → Stack → Prop}
    {x : List UInt8} {h : List Ev}
    (good : Lvm6.ExtAll Whir.I6 SGood TGood P17 x h ∧ Lvm6.RG Whir.I6 GWDcPQ2 P17 h)
    (I : Array RecursionFast.Word) (filled : St) (invF : Inv filled.M) (outF : filled.o = #[])
    (hFront : FrontPQ2 filled.M h)
    (n0 : ∀ (cl : StackClaim6) (n : ℕ) (b : Bool), (whirPPQ2 cl).after (h.drop n) = some (.ret b) → n = 4127)
    (hsz : 2 ^ 31 ≤ filled.M.size) :
    DescendedEV (semXIR I descentBody2 filled) h := by
  obtain ⟨hx, hr⟩ := good
  obtain ⟨cl, ma, gw, tie⟩ := Lvm6.RG.mem_cands hr
  obtain ⟨n, -, h1, hs⟩ := gw openKey_P17
  have first := n0 cl n true h1
  rw [first] at hs
  obtain ⟨U, hU, hA, hW, hRep, hI, hO⟩ := chainPQ2 I filled invF hsz cl ma h hs hFront
  have hszL0 : 2 ^ 31 ≤ (semXIR I (levelX 0 (LvD FDep 0))
      (semXIR I (levelX 1 (LvD FDep 1)) (semXIR I x2PD (semXIR I bld filled)))).M.size := by
    simp only [size_sem]; exact hsz
  obtain ⟨y1, y2, y3⟩ := finOut FDep I _ U hRep hI (hO.trans outF) hszL0
  have program : semXIR I descentBody2 filled =
      semXIR I finX (semXIR I (levelX 0 (LvD FDep 0))
        (semXIR I (levelX 1 (LvD FDep 1)) (semXIR I x2PD (semXIR I bld filled)))) := by
    simp only [descentBody2, semXIR_seq]
  have witness : Lvm6.X.pick6 (Whir.I6 P17) h = decD U :=
    Lvm6.X.pick6_eq_decD hx.1 tie ⟨hU, hA, hW⟩
  have room : mem6 ≤ (semXIR I descentBody2 filled).M.size := by
    rw [size_sem]; exact hsz
  rw [program]
  exact ⟨y1, y2, witness.symm ▸ y3, by rw [← program]; exact room⟩

end EVDescent

#print axioms EVDescent.sizeIR_descentBody2
#print axioms EVDescent.cost_descentBody2
#print axioms EVDescent.descend_from_filledEV
