import ExtractChild76Front
import Cantor
import SparsePack011
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000
namespace Packed674.ExtractChild76
open Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Whir4Ext
open LeanVM.Parameters LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal
open private Lvm6.Inner4Ary.XSpec.roundsPT_run4 from Lvm6Inner4XSpec
open _root_.Trial.Ladder (initial lastStd)
open Packed674.Unified.Machine (History)
private theorem tailP2_4ary_hi_and_cap {M : MidLvS E2 WtE (2 ^ 22) 7 (2 ^ 20) 6}
    (hnh : M.L.nh = 7) (hko : M.L.ko = 14) (hkq : M.L.kq = 6) (_ht : M.L.t = 31)
    (hht : M.ht = 20) (hwd : M.wd = 128) (_hi : M.i = 0)
    {rs : List (Rnd E2)} {l : List Ev} {o : TailOut2 E2 M.L.ko M.L.t (2 ^ 22)}
    (h : (tailP2_4ary M.L chalE2T M.ht M.wd M.i M.TQ M.TLam (M.vals rs)).after l = some (.ret o)) :
    l.length = 52 ∧
    (∃ w, l[8]? = some (.commit 20 128 w)) ∧
    ∀ k < 7, ∃ x, l[k]? = some (.read x) ∧ o.hi.getD k 0 = e2OfE x := by
  unfold tailP2_4ary at h
  obtain ⟨hiV, l1, l2, rfl, ha1, hA⟩ := after_bind_ret h
  obtain ⟨_, l3, l4, rfl, ha3, hB⟩ := after_bind_ret hA
  obtain ⟨_, l5, l6, rfl, ha5, hC⟩ := after_bind_ret hB
  obtain ⟨zv, l7, l8, rfl, ha7, hD⟩ := after_bind_ret hC
  obtain ⟨y, l9, l10, rfl, ha9, hE⟩ := after_bind_ret hD
  obtain ⟨y', l11, l12, rfl, ha11, hF⟩ := after_bind_ret hE
  obtain ⟨qv, l13, l14, rfl, ha13, hG⟩ := after_bind_ret hF
  obtain ⟨lv, l15, l16, rfl, ha15, hH⟩ := after_bind_ret hG
  obtain ⟨rows, l17, l18, rfl, ha17, hI⟩ := after_bind_ret hH
  obtain ⟨rfl, hret⟩ := after_ret_eq hI
  have ho : o.hi = hiV := congrArg TailOut2.hi (VerifierProgram.ret.inj hret)
  obtain ⟨hl1, hhi⟩ := readFs_run 7 (hnh ▸ ha1)
  have hl3 : l3.length = 1 := by
    change (VerifierProgram.sampleChallenge >>= fun _ => VerifierProgram.ret ()).after l3 = some (.ret _) at ha3
    obtain ⟨_, ls, lr, rfl, hs, hr⟩ := after_bind_ret ha3
    obtain ⟨rfl, _⟩ := after_ret_eq hr
    unfold VerifierProgram.sampleChallenge at hs
    cases ls with
    | nil => simp [VerifierProgram.after] at hs
    | cons e r =>
      cases e <;> simp [VerifierProgram.after] at hs
      obtain ⟨rfl, _⟩ := after_ret_eq hs; rfl
  have h5 : ∃ w, l5 = [.commit 20 128 w] := by
    rw [hht, hwd] at ha5
    unfold VerifierProgram.readCommitment at ha5
    cases l5 with
    | nil => simp [VerifierProgram.after] at ha5
    | cons e r =>
      cases e <;> simp [VerifierProgram.after] at ha5
      rename_i ht' wd' w
      obtain ⟨⟨rfl, rfl⟩, ha5'⟩ := ha5
      obtain ⟨rfl, _⟩ := after_ret_eq ha5'
      exact ⟨w, rfl⟩
  obtain ⟨w, rfl⟩ := h5
  have hl7 : l7.length = 30 := by
    rw [hko, draws4E2_eq_drawN] at ha7
    obtain ⟨cs, l7', hcs, rfl, ha7'⟩ := drawN_run 30 l7 ha7
    obtain ⟨rfl, _⟩ := after_ret_eq ha7'
    simp [hcs]
  obtain ⟨_, rfl, -⟩ := readF_run ha9
  obtain ⟨_, rfl, -⟩ := readF_run ha11
  obtain ⟨_, _, cs13, rfl, hcs13, -⟩ := grpT_run (hkq ▸ ha13)
  obtain ⟨_, _, cs15, rfl, hcs15, -⟩ := grpT_run ha15
  have hl17 : l17.length = 1 := by
    unfold VerifierProgram.queryOpenings at ha17
    cases l17 with
    | nil => simp [VerifierProgram.after] at ha17
    | cons e r =>
      cases e <;> simp [VerifierProgram.after] at ha17
      obtain ⟨rfl, _⟩ := after_ret_eq ha17; rfl
  refine ⟨by simp [hl1, hl3, hl7, hcs13, hcs15, hl17], ⟨w, ?_⟩, fun k hk => ?_⟩
  · rw [List.getElem?_append_right (by omega), hl1, show 8 - 7 = 1 by decide,
      List.getElem?_append_right (by omega), hl3, show 1 - 1 = 0 by decide,
      List.getElem?_append_left (by simp)]; rfl
  · obtain ⟨x, hxk, hxv⟩ := hhi k hk
    exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact hxk, by rw [ho]; exact hxv⟩
theorem opening_segment {M : MidLvS E2 WtE (2 ^ 22) 7 (2 ^ 20) 6}
    {w : WtE.Wt (0 + 7)} {σ : E2} {h : List Ev} {N₀ : ℕ}
    (hnh : M.L.nh = 7) (hko : M.L.ko = 14) (hkq : M.L.kq = 6) (ht : M.L.t = 31)
    (hht : M.ht = 20) (hwd : M.wd = 128) (hi : M.i = 0)
    (hO : OpenSem4 M lastStd w σ (373500 - 7) (commits h) (h.drop N₀)) :
    ∃ (rs0 : List (Rnd E2)) (o0 : TailOut2 E2 M.L.ko M.L.t (2 ^ 22))
      (rs1 : List (Rnd E2)) (sc : List E2) (w1 : LeanVM.Protocol.Compile.Word),
      (h[N₀ + 57]? = some (.commit 20 128 w1)) ∧
      GoodRs M.L.dom (fun t => (M.par t).A) M.L.d 7 M.t₀ rs0 (M.word ((commits h).take (M.i + 1)))
        (WtE.den w) σ ∧
      TailFacts2 M.L
        (foldsQ M.L.dom 7 rs0 (M.word ((commits h).take (M.i + 1))))
        (lastStd.word ((commits h).take (M.i + 2)))
        (WtE.den (wFolds WtE 7 rs0 w)) (foldsC 7 rs0 σ)
        (aOut (fun t => (M.par t).A) (373500 - 7) M.t₀ 7) M.A' o0 ∧
      GoodRs lastStd.Fv.dom (fun t => (lastStd.par t).A) lastStd.Fv.d 6 lastStd.t₀ rs1
        (lastStd.word ((commits h).take (lastStd.i + 1)))
        (WtE.den (M.wGlue (wFolds WtE 7 rs0 w) o0))
        (gluedCSum (foldsC 7 rs0 σ) o0.y o0.y' o0.lam o0.cSum) ∧
      aOut (fun t => (lastStd.par t).A) M.A' lastStd.t₀ 6 ≤
        (LeanVM.Protocol.Whir.AffineCombiner.agree lastStd.Fv.dom (lastStd.Fv.fpoly sc)
          (foldsQ lastStd.Fv.dom 6 rs1 (lastStd.word ((commits h).take (lastStd.i + 1))))).card ∧
      (lastStd.WOK (M.wGlue (wFolds WtE 7 rs0 w) o0) →
        WtE.den (wFolds WtE 6 rs1 (M.wGlue (wFolds WtE 7 rs0 w) o0))
          (lastStd.Fv.fpoly sc) =
        foldsC 6 rs1 (gluedCSum (foldsC 7 rs0 σ) o0.y o0.y' o0.lam o0.cSum)) ∧
      (∀ k < 7, ∃ c c' : E, h[N₀ + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 7 * k + 6]? = some (.sample c') ∧
        (rs0.getD k default).α = e2OfE c ∧ (rs0.getD k default).β = e2OfE c') ∧
      (∀ k < 7, ∃ x : E, h[N₀ + 49 + k]? = some (.read x) ∧ o0.hi.getD k 0 = e2OfE x) ∧
      (∀ k < 6, ∃ c c' : E, h[N₀ + 101 + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 101 + 7 * k + 6]? = some (.sample c') ∧
        (rs1.getD k default).α = e2OfE c ∧ (rs1.getD k default).β = e2OfE c') ∧
      (∀ k < 518, ∃ x : E, h[N₀ + 101 + 42 + k]? = some (.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨rs0, l1, l2, e1, ha1, hG0, o0, l3, l4, e2, ha3, htf0, hfin⟩ := hO
  obtain ⟨rs1, l5, l6, e5, ha5, hG1, sc, l7, l8, e7, ha7, hA1, hC1⟩ := hfin
  obtain ⟨hl1, hrs0⟩ := Lvm6.Inner4Ary.XSpec.roundsPT_run4 7 ha1
  obtain ⟨hl3, ⟨w1, hcap1⟩, hhi0⟩ := tailP2_4ary_hi_and_cap hnh hko hkq ht hht hwd hi ha3
  obtain ⟨hl5, hrs1⟩ := Lvm6.Inner4Ary.XSpec.roundsPT_run4 6 ha5
  have hnf : lastStd.Fv.nf = 518 := rfl
  obtain ⟨_, hsc1⟩ := readFs_run 518 (hnf ▸ ha7)
  have hg : ∀ j, h[N₀ + j]? = (l1 ++ (l3 ++ (l5 ++ (l7 ++ l8))))[j]? := fun j => by
    rw [← e7, ← e5, ← e2, ← e1, List.getElem?_drop]
  refine ⟨rs0, o0, rs1, sc, w1, ?_, hG0, htf0, hG1, hA1, hC1, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hg 57, List.getElem?_append_right (by omega), hl1, show 57 - 49 = 8 by decide,
      List.getElem?_append_left (by omega)]
    exact hcap1
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hrs0 k hk
    exact ⟨c, c', by rw [show N₀ + 7 * k + 5 = N₀ + (7 * k + 5) by omega, hg, List.getElem?_append_left (by omega)]; exact b1,
      by rw [show N₀ + 7 * k + 6 = N₀ + (7 * k + 6) by omega, hg, List.getElem?_append_left (by omega)]; exact b2, b3, b4⟩
  · obtain ⟨x, b1, b2⟩ := hhi0 k hk
    exact ⟨x, by rw [show N₀ + 49 + k = N₀ + (49 + k) by omega, hg, List.getElem?_append_right (by omega), hl1,
      show 49 + k - 49 = k by omega, List.getElem?_append_left (by omega)]; exact b1, b2⟩
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hrs1 k hk
    exact ⟨c, c',
      by rw [show N₀ + 101 + 7 * k + 5 = N₀ + (101 + 7 * k + 5) by omega, hg,
          List.getElem?_append_right (by omega), hl1, show 101 + 7 * k + 5 - 49 = 52 + 7 * k + 5 by omega,
          List.getElem?_append_right (by omega), hl3, show 52 + 7 * k + 5 - 52 = 7 * k + 5 by omega,
          List.getElem?_append_left (by omega)]; exact b1,
      by rw [show N₀ + 101 + 7 * k + 6 = N₀ + (101 + 7 * k + 6) by omega, hg,
          List.getElem?_append_right (by omega), hl1, show 101 + 7 * k + 6 - 49 = 52 + 7 * k + 6 by omega,
          List.getElem?_append_right (by omega), hl3, show 52 + 7 * k + 6 - 52 = 7 * k + 6 by omega,
          List.getElem?_append_left (by omega)]; exact b2, b3, b4⟩
  · obtain ⟨x, b1, b2⟩ := hsc1 k hk
    exact ⟨x,
      by rw [show N₀ + 101 + 42 + k = N₀ + (101 + 42 + k) by omega, hg,
          List.getElem?_append_right (by omega), hl1, show 101 + 42 + k - 49 = 52 + 42 + k by omega,
          List.getElem?_append_right (by omega), hl3, show 52 + 42 + k - 52 = 42 + k by omega,
          List.getElem?_append_right (by omega), hl5, show 42 + k - 42 = k by omega,
          List.getElem?_append_left (by omega)]; exact b1, b2⟩
theorem history_rows {π : Proof} {L : Log} {ns : NS4} {h : List Ev}
    (hcaps' : ns.caps = [(952,22,6,776),(68904,20,6,1024)])
    (hf : List.Forall₂ (NV4MatchesSrc4 query π L) ns.acc.reverse sources)
    (hhist : History π L ns h) :
    List.Forall₂ (EvSrc4 query π L) sources h ∧
    commits h = [(22,97,word4Of L (π.extract 952 3000) 22 776),
                 (20,128,word4Of L (π.extract 68904 70952) 20 1024)] := by
    obtain ⟨he,hComLen,hCapEq⟩ := hhist
    refine ⟨evSrc4_of_matches he hf, ?_⟩
    have hcl2 : (commits h).length = 2 := by rw [hComLen, hcaps']; rfl
    obtain ⟨co0, ht0, lv0, lb0, h0a, h0b⟩ := hCapEq 0 (by rw [hcaps']; decide)
    obtain ⟨co1, ht1, lv1, lb1, h1a, h1b⟩ := hCapEq 1 (by rw [hcaps']; decide)
    rw [hcaps'] at h0a h1a; simp at h0a h1a
    rcases h0a with ⟨rfl, rfl, rfl, rfl⟩; rcases h1a with ⟨rfl, rfl, rfl, rfl⟩
    cases hcm : commits h with
    | nil => simp [hcm] at hcl2
    | cons x0 rest =>
      cases rest with
      | nil => simp [hcm] at hcl2
      | cons x1 rest2 =>
        cases rest2 with
        | cons _ _ => simp [hcm] at hcl2
        | nil =>
          rw [hcm] at h0b h1b; simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0b h1b
          rw [h0b, h1b]
theorem load_opening {c : Digest} {π : Proof} {L : Log} {h : List Ev} {w : WtE.Wt (0 + 7)} {σ : E2}
    (hs : π.size = proofSize)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L)
    (hfor : List.Forall₂ (EvSrc4 query π L) sources h)
    (ho : ∃ N, OpenSem4 initial lastStd w σ (373500 - 7) (commits h) (h.drop N))
    (s₀ : St) (hM₀ : Inv s₀.M) (hO₀ : s₀.o = #[]) (hsz₀ : logBase + L.length + L.length ≤ s₀.M.size) :
    let sf := semXIR (extractorInput c π L).toArray front s₀
    ∃ (rs0 : List (Rnd E2)) (o0 : TailOut2 E2 14 31 (2 ^ 22))
      (rs1 : List (Rnd E2)) (sc : List E2),
      GoodRs initial.L.dom (fun t => (initial.par t).A) initial.L.d 7 initial.t₀ rs0 (initial.word ((commits h).take (initial.i + 1)))
        (WtE.den w) σ ∧
      TailFacts2 initial.L
        (foldsQ initial.L.dom 7 rs0 (initial.word ((commits h).take (initial.i + 1))))
        (lastStd.word ((commits h).take (initial.i + 2)))
        (WtE.den (wFolds WtE 7 rs0 w)) (foldsC 7 rs0 σ)
        (aOut (fun t => (initial.par t).A) (373500 - 7) initial.t₀ 7) initial.A' o0 ∧
      GoodRs lastStd.Fv.dom (fun t => (lastStd.par t).A) lastStd.Fv.d 6 lastStd.t₀ rs1
        (lastStd.word ((commits h).take (lastStd.i + 1)))
        (WtE.den (initial.wGlue (wFolds WtE 7 rs0 w) o0))
        (gluedCSum (foldsC 7 rs0 σ) o0.y o0.y' o0.lam o0.cSum) ∧
      aOut (fun t => (lastStd.par t).A) initial.A' lastStd.t₀ 6 ≤
        (LeanVM.Protocol.Whir.AffineCombiner.agree lastStd.Fv.dom (lastStd.Fv.fpoly sc)
          (foldsQ lastStd.Fv.dom 6 rs1 (lastStd.word ((commits h).take (lastStd.i + 1))))).card ∧
      (lastStd.WOK (initial.wGlue (wFolds WtE 7 rs0 w) o0) →
        WtE.den (wFolds WtE 6 rs1 (initial.wGlue (wFolds WtE 7 rs0 w) o0))
          (lastStd.Fv.fpoly sc) =
        foldsC 6 rs1 (gluedCSum (foldsC 7 rs0 σ) o0.y o0.y' o0.lam o0.cSum)) ∧
    Inv sf.M ∧ sf.o = #[] ∧ sf.M.size = s₀.M.size ∧
    (∀ p < 2 ^ 22, ∀ t < 97, rdK sf.M (rows + 97 * p + t) = (word4Of L (π.extract 952 3000) 22 776 p).getD t 0) ∧
    (∀ p < 2 ^ 20, ∀ t < 128, rdK sf.M (wB4 1 + 128 * p + t) = (word4Of L (π.extract 68904 70952) 20 1024 p).getD t 0) ∧
    (∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β) ∧
    (∀ k < 7, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0) ∧
    (∀ k < 6, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β) ∧
    (∀ k < 518, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) := by
  obtain ⟨N₀,hop⟩ := ho
  obtain ⟨rs0,o0,rs1,sc,w1,hcap,g0,t0,g1,a1,c1,r0,hi,r1,fs⟩ :=
    opening_segment (M := initial) rfl rfl rfl rfl rfl rfl rfl hop
  refine ⟨rs0,o0,rs1,sc,g0,t0,g1,a1,c1,?_⟩
  exact
    front_sem (rs0 := rs0) (o0 := o0) (rs1 := rs1) (sc := sc) hs hq ht nh hfor hcap r0 hi r1 fs s₀ hM₀ hO₀ hsz₀
end Packed674.ExtractChild76
