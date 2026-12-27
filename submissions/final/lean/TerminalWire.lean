import InnerNodeCircuit
import SparsePack001
import Batteries.Tactic.OpenPrivate

namespace Packed674.Unified.Terminal
open Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm.Bits Lvm.BitsTab Lvm.Wots Lvm.KSponge
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Ty (TInst6 WiringRelE NoE3 wiringRelE_iff)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal ENNReal
open private Lvm6.Inner4Ary.Node.layEnd_repR2D8 from InnerNodeCircuit
open private Lvm6.Inner4Ary.Node.layEnd_repGD8 from InnerNodeCircuit
open private Lvm6.Inner4Ary.Node.zeroItems2 from InnerNodeCircuit
open private Lvm6.Inner4Ary.Node.wireItems2 from InnerNodeCircuit
open private Lvm6.Inner4Ary.Node.accItems2 from InnerNodeCircuit
open private Lvm6.Inner4Ary.Node.typedItems2 from InnerNodeCircuit
open private Lvm6.Inner4Ary.Node.zero6_2_har from InnerNodeCircuit
open private Lvm6.Inner4Ary.Node.hs_wGEG from InnerNodeCircuit
open private Lvm6.Inner4Ary.Node.sum_pwCopy0_eq_tab7 from InnerNodeCircuit
open private Lvm6.Inner4Ary.Node.sum_pwCopy1_eq_tab7 from InnerNodeCircuit

/-- The unified header always contains one accumulated child and one leaf. -/
theorem wire_sound {c : Ctx} {M : Mem} (lyL lyP : Lay) (xHdr : Hdr4)
    (tx : C2) (rxV : List E2) (v : List C2) (hv : v.length = 3)
    (a : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (htx : ev2 M tx = rxV.getD xVars 0)
    (hH  : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (17 + l)) = digWordK xHdr.h l)
    (hCp : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (13 + l)) = digWordK xHdr.c' l)
    (hVk : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (9 + l)) = digWordK xHdr.vk l)
    (hAcc : ∀ j < 90, M.k (sbC + Lvm6.Q.hdrW (25 + j)) = (accWordsOf4 xHdr).getD j 0) :
    HsA c M (wire (Lvm6.Node.Dep.tiOf lyL) (Lvm6.Node.Dep.tiOf lyP) tx v a gate) fun o =>
      o.ry.length = 22 ∧ o.vPure.length = 4 ∧ o.vLeaf.length = 4 ∧
      Runs M (layItems Lvm6.Inner4Ary.Node.wireItems2 a)
        (wire2Inner4Prog true (virtFn4At lyL lyP true xHdr) rxV (v.map (ev2 M)))
        (fun r => o.ry.map (ev2 M) = r.2.1.1 ∧ o.vPure.map (ev2 M) = r.2.2.1 ∧
          o.vLeaf.map (ev2 M) = r.2.2.2.1 ∧ o.rv.map (ev2 M) = r.2.2.2.2) := by
  obtain ⟨A, B, C, rfl⟩ : ∃ A B C, v = [A, B, C] := by match v, hv with | [A, B, C], _ => exact ⟨A, B, C, rfl⟩
  unfold wire
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz => ?_
  have hz2 : ev2 M z = 0 := Lvm6.QD.ev2_of_zero hz
  have hzr : (z.re.val M).c₀ = 0 := congrArg FE2.re hz
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 _)) fun o ho => ?_
  have ho2 : ev2 M o = 1 := by simp [ev2, ho]
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun γ2 hγ2 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun t1 ht1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun st hst => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_and (Lvm6.QK.sc2_runs (c := c) Lvm6.Ty.gWire (by norm_num) 22 (a + 10) st)
    (Lvm.Q2.hs_sc2 22 (a + 10) st))) fun rf hrf2 => ?_
  obtain ⟨hrf, hlen, -⟩ := hrf2
  have hrl : rf.1.length = 22 := by rw [hlen, List.length_map, Lvm.Q2.sc2Ans_length]
  have hryLen : (rf.1.take 21).length = 21 := by simp [hrl]
  have htyLen : ((rf.1.take 21).take 7).length = 7 := by simp [hryLen]
  set vPure := (List.range 4).map fun i => ld2 (a + 318 + 2 * i)
  set vLeaf := (List.range 4).map fun i => ld2 (a + 326 + 2 * i)
  set rv    := (List.range 4).map fun i => ld2 (a + 334 + 2 * i)
  refine hsA_bind (hsA_of_hs (Lvm6.Inner4Ary.Node.hs_wGEG hz hγ2 vPure (by simp [vPure]))) fun wP hwP => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.Inner4Ary.Node.hs_wGEG hz hγ2 vLeaf (by simp [vLeaf]))) fun wL hwL => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun ntx hntx => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun nty hnty => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun fac0 hfac0 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun fac1 hfac1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun wg0 hwg0 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun wg hwg => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Sum z _)) fun srv hsrv => ?_
  refine hsA_bind (hsA_of_hs (hs_g2EqTab hz [o] _)) fun tab7 htab7 => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_g2Sel hz ho _ 0)) fun eMid heMid => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Dot z _)) fun pd0Base hpd0Base => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Dot z _)) fun pd0Acc hpd0Acc => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun pd0Raw hpd0Raw => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun pd0 hpd0 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Dot z _)) fun pd1Raw hpd1Raw => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun pd1 hpd1 => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_g2Sel hz ho _ _)) fun selPubL hselPubL => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_g2Sel hz ho _ _)) fun selPubP hselPubP => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_onesSum6 hz ho _ _)) fun onesL honesL => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_onesSum6 hz ho _ _)) fun onesP honesP => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun virt0 hvirt0 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun virt1 hvirt1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun v0w hv0w => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun virt hvirt => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun zt hzt => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun m hm => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun d hd => ?_
  refine hsA_bind (hsA_g2Assert d gate hg) fun _ h0 => hsA_pure ?_
  set ryV := (rf.1.map (ev2 M)).take 21
  set tyV := (rf.1.map (ev2 M)).getD 21 0
  have hryVLen : ryV.length = 21 := by simp [ryV, hrl]
  have htab7V : ∀ k < 128, ev2 M (tab7.getD k z) = eqAtF (ryV.take 7) k := fun k hk => by
    have hkt := Lvm6.QK.eqTab_ev2 ho _ htab7
    rw [Lvm6.QC.ev2_getD hz2, hkt, Lvm6.eqKernelF_getD, List.length_map, htyLen, List.map_take, List.map_take]
    simp only [show k < 2 ^ 7 by omega, ↓reduceIte]; rfl
  have hkCell : ∀ w, ev2 M (Lvm.Q2.kC2 (kc w) z.re) = Lvm6.Mb.kG (M.k w) := fun w => by
    change FE2.toE2 ⟨((kc w).val M).c₀, (z.re.val M).c₀⟩ = _
    rw [hzr]; rfl
  have hpd0BaseV : ev2 M pd0Base =
      eqAtF (ryV.take 7) 1 * 1 +
      (∑ l ∈ Finset.range 4, eqAtF (ryV.take 7) (7 + l) * Lvm6.Mb.kG (digWordK xHdr.c' l)) +
      (∑ l ∈ Finset.range 4, eqAtF (ryV.take 7) (11 + l) * Lvm6.Mb.kG (digWordK xHdr.vk l)) := by
    rw [ev2, hpd0Base, hz, zero_add, Lvm6.QK.ev2_sum]
    simp only [List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append,
      Lvm6.QK.lsum_range', Function.comp_apply, FE2.fe2_mul_eq]
    rw [show FE2.toE2 ((tab7.getD 1 z).val M) = ev2 M (tab7.getD 1 z) from rfl, htab7V 1 (by decide),
      show FE2.toE2 (o.val M) = ev2 M o from rfl, ho2]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl4 := Finset.mem_range.mp hl
      rw [show FE2.toE2 ((tab7.getD (7 + l) z).val M) = ev2 M (tab7.getD (7 + l) z) from rfl,
        htab7V (7 + l) (by omega), show FE2.toE2 _ = ev2 M (Lvm.Q2.kC2 (kc (sbC + Lvm6.Q.hdrW (13 + l))) z.re) from rfl,
        hkCell, hCp l hl4]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl4 := Finset.mem_range.mp hl
      rw [show FE2.toE2 ((tab7.getD (11 + l) z).val M) = ev2 M (tab7.getD (11 + l) z) from rfl,
        htab7V (11 + l) (by omega), show FE2.toE2 _ = ev2 M (Lvm.Q2.kC2 (kc (sbC + Lvm6.Q.hdrW (9 + l))) z.re) from rfl,
        hkCell, hVk l hl4]
  have hpd0AccV : ev2 M pd0Acc =
      ∑ j ∈ Finset.range 90, eqAtF (ryV.take 7) (15 + j) * Lvm6.Mb.kG ((accWordsOf4 xHdr).getD j 0) := by
    rw [ev2, hpd0Acc, hz, zero_add, Lvm6.QK.ev2_sum]
    simp only [List.map_map, Lvm6.QK.lsum_range', Function.comp_apply, FE2.fe2_mul_eq]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj90 := Finset.mem_range.mp hj
    rw [show FE2.toE2 ((tab7.getD (15 + j) z).val M) = ev2 M (tab7.getD (15 + j) z) from rfl,
      htab7V (15 + j) (by omega), show FE2.toE2 _ = ev2 M (Lvm.Q2.kC2 (kc (sbC + Lvm6.Q.hdrW (25 + j))) z.re) from rfl,
      hkCell, hAcc j hj90]
  have hpd1RawV : ev2 M pd1Raw =
      eqAtF (ryV.take 7) 1 * 1 +
      (∑ l ∈ Finset.range 4, eqAtF (ryV.take 7) (7 + l) * Lvm6.Mb.kG (digWordK xHdr.h l)) +
      (∑ l ∈ Finset.range 4, eqAtF (ryV.take 7) (11 + l) * Lvm6.Mb.kG (digWordK xHdr.vk l)) := by
    rw [ev2, hpd1Raw, hz, zero_add, Lvm6.QK.ev2_sum]
    simp only [List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append,
      Lvm6.QK.lsum_range', Function.comp_apply, FE2.fe2_mul_eq]
    rw [show FE2.toE2 ((tab7.getD 1 z).val M) = ev2 M (tab7.getD 1 z) from rfl, htab7V 1 (by decide),
      show FE2.toE2 (o.val M) = ev2 M o from rfl, ho2]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl4 := Finset.mem_range.mp hl
      rw [show FE2.toE2 ((tab7.getD (7 + l) z).val M) = ev2 M (tab7.getD (7 + l) z) from rfl,
        htab7V (7 + l) (by omega), show FE2.toE2 _ = ev2 M (Lvm.Q2.kC2 (kc (sbC + Lvm6.Q.hdrW (17 + l))) z.re) from rfl,
        hkCell, hH l hl4]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl4 := Finset.mem_range.mp hl
      rw [show FE2.toE2 ((tab7.getD (11 + l) z).val M) = ev2 M (tab7.getD (11 + l) z) from rfl,
        htab7V (11 + l) (by omega), show FE2.toE2 _ = ev2 M (Lvm.Q2.kC2 (kc (sbC + Lvm6.Q.hdrW (9 + l))) z.re) from rfl,
        hkCell, hVk l hl4]
  have hpbL1 : Lvm6.QD.pubBase (Lvm6.Node.Dep.tiOf lyL) = Lvm6.QD.pubBase (tiLeaf4At 1 lyL) := by unfold Lvm6.QD.pubBase; rfl
  have hpbP  : Lvm6.QD.pubBase (Lvm6.Node.Dep.tiOf lyP) = Lvm6.QD.pubBase (tiPure4Of lyL lyP) := by unfold Lvm6.QD.pubBase; rfl
  have honesL1Eq : Lvm6.QD.onesOf (Lvm6.Node.Dep.tiOf lyL) = Lvm6.QD.onesOf (tiLeaf4At 1 lyL) := by unfold Lvm6.QD.onesOf; rfl
  have honesPEq  : Lvm6.QD.onesOf (Lvm6.Node.Dep.tiOf lyP) = Lvm6.QD.onesOf (tiPure4Of lyL lyP) := by unfold Lvm6.QD.onesOf; rfl
  have hvirt' : ev2 M virt = virtFn4At lyL lyP true xHdr (rf.1.map (ev2 M)) := by
    have hpd0V : ∀ pb, ev2 M pd0 = ∑ j ∈ Finset.range (2 ^ 10), eqAtF (ryV.take 10) j *
        Lvm6.Mb.kG (pwCopy0 true xHdr.c' xHdr.vk (accWordsOf4 xHdr) pb (pb + j)) := fun pb => by
      rw [Lvm6.Inner4Ary.Node.sum_pwCopy0_eq_tab7 true xHdr.c' xHdr.vk (accWordsOf4 xHdr) pb ryV hryVLen,
        ev2_mul hpd0, hz2, add_zero, heMid, List.map_take, List.map_drop, List.map_take,
        ev2_add hpd0Raw, hpd0BaseV,hpd0AccV]
      simp only [↓reduceIte]; ring
    have hpd1V : ∀ pb, ev2 M pd1 = ∑ j ∈ Finset.range (2 ^ 10), eqAtF (ryV.take 10) j *
        Lvm6.Mb.kG (pwCopy1 xHdr.h xHdr.vk pb (pb + j)) := fun pb => by
      rw [Lvm6.Inner4Ary.Node.sum_pwCopy1_eq_tab7 xHdr.h xHdr.vk pb ryV hryVLen,
        ev2_mul hpd1, hz2, add_zero, heMid, List.map_take, List.map_drop, List.map_take, hpd1RawV]
    unfold virtFn4At virtClosedE
    rw [ev2_mul hvirt, ev2_mul hv0w, hz2, add_zero, ev2_add hnty, ho2, Lvm6.QC.ev2_getD hz2,
      ev2_mul hvirt1, ev2_mul hvirt0,
      hselPubL, hselPubP, honesL, honesP, List.map_drop, List.map_take]
    simp only [↓reduceIte]
    rw [hpbP, honesPEq, hpd0V (Lvm6.QD.pubBase (tiPure4Of lyL lyP)),
      hpbL1, honesL1Eq, hpd1V (Lvm6.QD.pubBase (tiLeaf4At 1 lyL))]
    ring
  have hwg' : ev2 M wg = wg2Inner4 true (rxV.getD xVars 0) tyV (ev2 M (ld2 (a + 1)))
      (vPure.map (ev2 M)) (vLeaf.map (ev2 M)) := by
    unfold wg2Inner4 Lvm6.Q2.fac0 Lvm6.Q2.fac1
    rw [ev2_mul hwg, ev2_mul hwg0, hz2, add_zero, ev2_mul hfac0, ev2_mul hfac1, hz2, add_zero,
      ev2_add hntx, ev2_add hnty, ho2, htx, Lvm6.QC.ev2_getD hz2,
      hwP, hwL]
    simp only [↓reduceIte]; ring
  have hst' : ev2 M st = Lvm6.Ty.wBatchE (ev2 M (ld2 (a + 1))) ([A, B, C].map (ev2 M)) := by
    rw [ev2_mul hst, ev2_mul ht1, ev2_mul hγ2, hz2]
    simp only [Lvm6.Ty.wBatchE, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    ring
  have hfin : ev2 M rf.2 = wg2Inner4 true (rxV.getD xVars 0) tyV (ev2 M (ld2 (a + 1)))
      (vPure.map (ev2 M)) (vLeaf.map (ev2 M)) * ((rv.map (ev2 M)).sum + virtFn4At lyL lyP true xHdr (rf.1.map (ev2 M))) := by
    rw [Lvm6.QD.ev2_eq_of_add (hd.symm.trans h0), ev2_mul hm, hz2, add_zero, ev2_add hzt, hvirt', hwg']
    congr 1; congr 1
    simp only [ev2, hsrv, hz, zero_add, Lvm6.QD.toE2_sum, List.map_map]; rfl
  have hl : layItems Lvm6.Inner4Ary.Node.wireItems2 a = layItems [.G 2] a ++
      (layItems (Lvm6.rep 22 (Lvm6.rnd 2 2)) (a + 10) ++
        (layItems [.E 4] (a + 318) ++ (layItems [.E 4] (a + 326) ++ (layItems [.E 4] (a + 334) ++ [])))) := by
    rw [Lvm6.Inner4Ary.Node.wireItems2, layItems_append, layItems_append, layEnd_append, Lvm6.Inner4Ary.Node.layEnd_repR2D8]
    simp only [layItems, layEnd, List.append_nil, List.cons_append, List.nil_append]
  refine ⟨hrl, by simp [vPure], by simp [vLeaf], ?_⟩
  unfold wire2Inner4Prog
  refine Lvm6.QK.runs_bind' hl (l₁ := [_, _]) (Lvm6.QK.runs_e2Sample M (by norm_num) a) fun g hg' => ?_
  subst hg'
  rw [← hst']
  refine Lvm6.QK.runs_bind' rfl hrf fun res hres => ?_
  refine Lvm6.QK.runs_bind' rfl (Lvm6.QK.runs_e2Reads M 4 (a + 318)) fun vP hvP => ?_
  refine Lvm6.QK.runs_bind' rfl (Lvm6.QK.runs_e2Reads M 4 (a + 326)) fun vL hvL => ?_
  refine Lvm6.QK.runs_bind' (l₂ := []) rfl (Lvm6.QK.runs_e2Reads M 4 (a + 334)) fun rvs hrvs => ?_
  refine Lvm6.QK.runs_bind' (l₁ := []) (l₂ := []) rfl (Lvm6.QK.runs_require ?_) fun _ _ =>
    Lvm6.QK.runs_pure ⟨hres.1.symm, ?_, ?_, ?_⟩
  · have hvP' : vP = vPure.map (ev2 M) := by rw [hvP, Lvm6.QK.scal, List.map_map]; rfl
    have hvL' : vL = vLeaf.map (ev2 M) := by rw [hvL, Lvm6.QK.scal, List.map_map]; rfl
    have hrvs' : rvs = rv.map (ev2 M) := by rw [hrvs, Lvm6.QK.scal, List.map_map]; rfl
    rw [hres.1, hres.2, hvP', hvL', hrvs']
    exact hfin
  · rw [hvP, Lvm6.QK.scal, List.map_map]; rfl
  · rw [hvL, Lvm6.QK.scal, List.map_map]; rfl
  · rw [hrvs, Lvm6.QK.scal, List.map_map]; rfl



def typedAt (tiL tiP : Lvm6.Ty.TInst6) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (a : ℕ) (gate : Cell) : BM TyOut2C := do
  let zo ← zero6_2 a gate
  let wo ← wire tiL tiP (zo.rx.getD 20 (ld2 a)) zo.abc (aW2 a) gate
  qacc6_both ain yIn (zo.rx.take 20 ++ wo.ry.take 21) wo.vPure wo.vLeaf own ownY (aA2 a) gate
  pure { wo with rx := zo.rx }

theorem typed_eq (a : Nat) (gate : Cell) :
    typed a gate = typedAt (tiOf layLeaf4) (tiOf layPure4) accIn accValue ownC44 ownYC44 a gate := rfl

theorem typedAt_sound {c : Ctx} {M : Mem} (lyL lyP : Lay) (xHdr : Hdr4)
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (hain : ain.length = phiVarsBoth) (hown : own.length = phiVarsBoth)
    (a : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (hH  : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (17 + l)) = digWordK xHdr.h l)
    (hCp : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (13 + l)) = digWordK xHdr.c' l)
    (hVk : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (9 + l)) = digWordK xHdr.vk l)
    (hAcc : ∀ j < 90, M.k (sbC + Lvm6.Q.hdrW (25 + j)) = (accWordsOf4 xHdr).getD j 0) :
    HsA c M (typedAt (Lvm6.Node.Dep.tiOf lyL) (Lvm6.Node.Dep.tiOf lyP) ain yIn own ownY a gate) fun o =>
      phiBothE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
        (own.map (ev2 M)) = ev2 M ownY →
      Runs M (layItems Lvm6.Inner4Ary.Node.typedItems2 a)
        (ty2Inner4Prog3 (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
          true (virtFn4At lyL lyP true xHdr) (ain.map (ev2 M)) (ev2 M yIn))
        (fun out => o.rx.map (ev2 M) = out.rx ∧ o.ry.map (ev2 M) = out.ry ∧
          o.vPure.map (ev2 M) = out.vPure ∧ o.vLeaf.map (ev2 M) = out.vLeaf ∧
          o.rv.map (ev2 M) = out.rv) := by
  unfold typedAt
  have hlay : layItems Lvm6.Inner4Ary.Node.typedItems2 a = layItems Lvm6.Inner4Ary.Node.zeroItems2 a ++
      (layItems Lvm6.Inner4Ary.Node.wireItems2 (aW2 a) ++ layItems Lvm6.Inner4Ary.Node.accItems2 (aA2 a)) := by
    have h1 : layEnd Lvm6.Inner4Ary.Node.zeroItems2 a = aW2 a := by
      simp only [Lvm6.Inner4Ary.Node.zeroItems2, layEnd_append, Lvm6.Inner4Ary.Node.layEnd_repGD8, Lvm6.Inner4Ary.Node.layEnd_repR2D8, layEnd, aW2]
    have h2 : layEnd Lvm6.Inner4Ary.Node.wireItems2 (aW2 a) = aA2 a := by
      simp only [Lvm6.Inner4Ary.Node.wireItems2, layEnd_append, Lvm6.Inner4Ary.Node.layEnd_repR2D8, layEnd, aA2]
    rw [Lvm6.Inner4Ary.Node.typedItems2, layItems_append, layItems_append, layEnd_append, h1, h2, List.append_assoc]
  refine hsA_bind (Lvm6.Inner4Ary.Node.zero6_2_har a gate hg) fun zo ⟨hzRx, hzAbc, hZeroRuns⟩ => ?_
  have htxMap : ∀ r : List E2 × List E2, zo.rx.map (ev2 M) = r.1 →
      ev2 M (zo.rx.getD 20 (ld2 a)) = r.1.getD 20 0 := fun r hr => by
    rw [← hr, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp [hzRx]), List.getElem_map]
  refine hsA_bind (Lvm6.QK.hsA_forall (R := fun r : List E2 × List E2 =>
      zo.rx.map (ev2 M) = r.1 ∧ zo.abc.map (ev2 M) = r.2) fun r ⟨hr1, _⟩ =>
      wire_sound lyL lyP xHdr (zo.rx.getD 20 (ld2 a)) r.1 zo.abc hzAbc (aW2 a) gate hg
        (htxMap r hr1) hH hCp hVk hAcc) fun wo hWoAll => ?_
  have hWoLens : wo.ry.length = 22 ∧ wo.vPure.length = 4 ∧ wo.vLeaf.length = 4 := by
    obtain ⟨h1, h2, h3, _⟩ := hWoAll (zo.rx.map (ev2 M), zo.abc.map (ev2 M)) ⟨rfl, rfl⟩
    exact ⟨h1, h2, h3⟩
  refine hsA_bind (qacc6_both_har (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
      ain yIn (zo.rx.take 20 ++ wo.ry.take 21) wo.vPure wo.vLeaf own ownY hain
      (by simp [hzRx, hWoLens.1]) hWoLens.2.1 hWoLens.2.2 hown (aA2 a) gate hg) fun _ hAccRuns => hsA_pure fun hPhi => ?_
  rw [hlay]
  unfold ty2Inner4Prog3
  refine Lvm6.QK.runs_bind hZeroRuns fun zOut hzOut => ?_
  have hWo := (hWoAll zOut hzOut).2.2.2
  rw [hzOut.2] at hWo
  refine Lvm6.QK.runs_bind hWo fun wOut hwOut => ?_
  have hrxyEq : (zo.rx.take 20 ++ wo.ry.take 21).map (ev2 M) = zOut.1.take 20 ++ wOut.2.1.1.take 21 := by
    rw [List.map_append, List.map_take, List.map_take, hzOut.1, hwOut.1]
  have hAcc' := hAccRuns hPhi
  rw [hrxyEq, hwOut.2.1, hwOut.2.2.1] at hAcc'
  refine Lvm6.QK.runs_bind' (List.append_nil _).symm hAcc' fun _ _ => Lvm6.QK.runs_pure ?_
  exact ⟨hzOut.1, hwOut.1, hwOut.2.1, hwOut.2.2.1, hwOut.2.2.2⟩

end Packed674.Unified.Terminal
