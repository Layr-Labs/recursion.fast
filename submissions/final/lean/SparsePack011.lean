import UnifiedAlignment
import UnifiedDescent
import UnifiedExpand
import SparsePack006
import UnifiedWitness

section ScopeUnifiedSegment
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000

namespace Packed674.Unified.Machine
open Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Whir4Ext
open LeanVM.Parameters LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

open private Lvm6.Inner4Ary.XSpec.roundsPT_run4 from Lvm6Inner4XSpec

/-- After eight folds the first tail has eight high coefficients and a commitment at index nine. -/
private theorem tailP2_4ary_hi_and_cap {M : MidLvS E2 WtE (2 ^ 22) 8 (2 ^ 20) 5}
    (hnh : M.L.nh = 8) (hko : M.L.ko = 13) (hkq : M.L.kq = 5) (_ht : M.L.t = 27)
    (hht : M.ht = 20) (hwd : M.wd = 64) (_hi : M.i = 0)
    {rs : List (Rnd E2)} {l : List Ev} {o : TailOut2 E2 M.L.ko M.L.t (2 ^ 22)}
    (h : (tailP2_4ary M.L chalE2T M.ht M.wd M.i M.TQ M.TLam (M.vals rs)).after l = some (.ret o)) :
    l.length = 50 ∧
    (∃ w, l[9]? = some (.commit 20 64 w)) ∧
    ∀ k < 8, ∃ x, l[k]? = some (.read x) ∧ o.hi.getD k 0 = e2OfE x := by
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
  obtain ⟨hl1, hhi⟩ := readFs_run 8 (hnh ▸ ha1)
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
  have h5 : ∃ w, l5 = [.commit 20 64 w] := by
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
  have hl7 : l7.length = 28 := by
    rw [hko, draws4E2_eq_drawN] at ha7
    obtain ⟨cs, l7', hcs, rfl, ha7'⟩ := drawN_run 28 l7 ha7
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
  · rw [List.getElem?_append_right (by omega), hl1, show 9 - 8 = 1 by decide,
      List.getElem?_append_right (by omega), hl3, show 1 - 1 = 0 by decide,
      List.getElem?_append_left (by simp)]; rfl
  · obtain ⟨x, hxk, hxv⟩ := hhi k hk
    exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact hxk, by rw [ho]; exact hxv⟩

theorem opening_segment {M : MidLvS E2 WtE (2 ^ 22) 8 (2 ^ 20) 5}
    {cl : StackClaim6} {h : List Ev} {N₀ : ℕ}
    (hnh : M.L.nh = 8) (hko : M.L.ko = 13) (hkq : M.L.kq = 5) (ht : M.L.t = 27)
    (hht : M.ht = 20) (hwd : M.wd = 64) (hi : M.i = 0)
    (hO : OpenSem4 M finLeaf4Std (Packed674.Unified.w₀4 cl) cl.2 (265000 - 8) (commits h) (h.drop N₀)) :
    ∃ (rs0 : List (Rnd E2)) (o0 : TailOut2 E2 M.L.ko M.L.t (2 ^ 22))
      (rs1 : List (Rnd E2)) (sc : List E2) (w1 : LeanVM.Protocol.Compile.Word),
      (h[N₀ + 65]? = some (.commit 20 64 w1)) ∧
      GoodRs M.L.dom (fun t => (M.par t).A) M.L.d 8 M.t₀ rs0 (M.word ((commits h).take (M.i + 1)))
        (WtE.den (Packed674.Unified.w₀4 cl)) cl.2 ∧
      TailFacts2 M.L
        (foldsQ M.L.dom 8 rs0 (M.word ((commits h).take (M.i + 1))))
        (finLeaf4Std.word ((commits h).take (M.i + 2)))
        (WtE.den (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl))) (foldsC 8 rs0 cl.2)
        (aOut (fun t => (M.par t).A) (265000 - 8) M.t₀ 8) M.A' o0 ∧
      GoodRs finLeaf4Std.Fv.dom (fun t => (finLeaf4Std.par t).A) finLeaf4Std.Fv.d 5 finLeaf4Std.t₀ rs1
        (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1)))
        (WtE.den (M.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0))
        (gluedCSum (foldsC 8 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum) ∧
      aOut (fun t => (finLeaf4Std.par t).A) M.A' finLeaf4Std.t₀ 5 ≤
        (LeanVM.Protocol.Whir.AffineCombiner.agree finLeaf4Std.Fv.dom (finLeaf4Std.Fv.fpoly sc)
          (foldsQ finLeaf4Std.Fv.dom 5 rs1 (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1))))).card ∧
      (finLeaf4Std.WOK (M.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0) →
        WtE.den (wFolds WtE 5 rs1 (M.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0))
          (finLeaf4Std.Fv.fpoly sc) =
        foldsC 5 rs1 (gluedCSum (foldsC 8 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum)) ∧
      (∀ k < 8, ∃ c c' : E, h[N₀ + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 7 * k + 6]? = some (.sample c') ∧
        (rs0.getD k default).α = e2OfE c ∧ (rs0.getD k default).β = e2OfE c') ∧
      (∀ k < 8, ∃ x : E, h[N₀ + 56 + k]? = some (.read x) ∧ o0.hi.getD k 0 = e2OfE x) ∧
      (∀ k < 5, ∃ c c' : E, h[N₀ + 106 + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 106 + 7 * k + 6]? = some (.sample c') ∧
        (rs1.getD k default).α = e2OfE c ∧ (rs1.getD k default).β = e2OfE c') ∧
      (∀ k < 517, ∃ x : E, h[N₀ + 106 + 35 + k]? = some (.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨rs0, l1, l2, e1, ha1, hG0, o0, l3, l4, e2, ha3, htf0, hfin⟩ := hO
  obtain ⟨rs1, l5, l6, e5, ha5, hG1, sc, l7, l8, e7, ha7, hA1, hC1⟩ := hfin
  obtain ⟨hl1, hrs0⟩ := Lvm6.Inner4Ary.XSpec.roundsPT_run4 8 ha1
  obtain ⟨hl3, ⟨w1, hcap1⟩, hhi0⟩ := tailP2_4ary_hi_and_cap hnh hko hkq ht hht hwd hi ha3
  obtain ⟨hl5, hrs1⟩ := Lvm6.Inner4Ary.XSpec.roundsPT_run4 5 ha5
  have hnf : finLeaf4Std.Fv.nf = 517 := rfl
  obtain ⟨_, hsc1⟩ := readFs_run 517 (hnf ▸ ha7)
  have hg : ∀ j, h[N₀ + j]? = (l1 ++ (l3 ++ (l5 ++ (l7 ++ l8))))[j]? := fun j => by
    rw [← e7, ← e5, ← e2, ← e1, List.getElem?_drop]
  refine ⟨rs0, o0, rs1, sc, w1, ?_, hG0, htf0, hG1, hA1, hC1, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hg 65, List.getElem?_append_right (by omega), hl1, show 65 - 56 = 9 by decide,
      List.getElem?_append_left (by omega)]
    exact hcap1
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hrs0 k hk
    exact ⟨c, c', by rw [show N₀ + 7 * k + 5 = N₀ + (7 * k + 5) by omega, hg, List.getElem?_append_left (by omega)]; exact b1,
      by rw [show N₀ + 7 * k + 6 = N₀ + (7 * k + 6) by omega, hg, List.getElem?_append_left (by omega)]; exact b2, b3, b4⟩
  · obtain ⟨x, b1, b2⟩ := hhi0 k hk
    exact ⟨x, by rw [show N₀ + 56 + k = N₀ + (56 + k) by omega, hg, List.getElem?_append_right (by omega), hl1,
      show 56 + k - 56 = k by omega, List.getElem?_append_left (by omega)]; exact b1, b2⟩
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hrs1 k hk
    exact ⟨c, c',
      by rw [show N₀ + 106 + 7 * k + 5 = N₀ + (106 + 7 * k + 5) by omega, hg,
          List.getElem?_append_right (by omega), hl1, show 106 + 7 * k + 5 - 56 = 50 + 7 * k + 5 by omega,
          List.getElem?_append_right (by omega), hl3, show 50 + 7 * k + 5 - 50 = 7 * k + 5 by omega,
          List.getElem?_append_left (by omega)]; exact b1,
      by rw [show N₀ + 106 + 7 * k + 6 = N₀ + (106 + 7 * k + 6) by omega, hg,
          List.getElem?_append_right (by omega), hl1, show 106 + 7 * k + 6 - 56 = 50 + 7 * k + 6 by omega,
          List.getElem?_append_right (by omega), hl3, show 50 + 7 * k + 6 - 50 = 7 * k + 6 by omega,
          List.getElem?_append_left (by omega)]; exact b2, b3, b4⟩
  · obtain ⟨x, b1, b2⟩ := hsc1 k hk
    exact ⟨x,
      by rw [show N₀ + 106 + 35 + k = N₀ + (106 + 35 + k) by omega, hg,
          List.getElem?_append_right (by omega), hl1, show 106 + 35 + k - 56 = 50 + 35 + k by omega,
          List.getElem?_append_right (by omega), hl3, show 50 + 35 + k - 50 = 35 + k by omega,
          List.getElem?_append_right (by omega), hl5, show 35 + k - 35 = k by omega,
          List.getElem?_append_left (by omega)]; exact b1, b2⟩


/-- The correspondence the Fiat–Shamir reduction must supply for the
    very same final state returned by the log walk. -/
def History (π : Proof) (L : Log) (ns : NS4) (h : List Ev) : Prop :=
  List.Forall₂ (EvMatchesNV4 π) h ns.acc.reverse ∧
  (commits h).length = ns.caps.length ∧
  ∀ idx < ns.caps.length, ∃ co ht lv lb,
    ns.caps[idx]? = some (co, ht, lv, lb) ∧
    (commits h)[idx]? = some (ht, lb / 8, word4Of L (π.extract co (co + 2048)) ht lb)

theorem history_rows {π : Proof} {L : Log} {ns : NS4} {h : List Ev}
    (hcaps' : ns.caps = [(952,22,6,1552),(68992,20,6,512)])
    (hf : List.Forall₂ (NV4MatchesSrc4 query π L) ns.acc.reverse sources)
    (hhist : History π L ns h) :
    List.Forall₂ (EvSrc4 query π L) sources h ∧
    commits h = [(22,194,word4Of L (π.extract 952 3000) 22 1552),
                 (20,64,word4Of L (π.extract 68992 71040) 20 512)] := by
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

theorem load_opening {c : Digest} {π : Proof} {L : Log} {h : List Ev} {cl : StackClaim6}
    (hs : π.size = proofSize)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L)
    (hfor : List.Forall₂ (EvSrc4 query π L) sources h)
    (ho : OpeningEvidence cl h)
    (s₀ : St) (hM₀ : Inv s₀.M) (hO₀ : s₀.o = #[]) (hsz₀ : logBase + L.length + L.length ≤ s₀.M.size) :
    let sf := semXIR (extractorInput c π L).toArray front s₀
    ∃ (rs0 : List (Rnd E2)) (o0 : TailOut2 E2 13 27 (2 ^ 22))
      (rs1 : List (Rnd E2)) (sc : List E2),
      GoodRs initial.L.dom (fun t => (initial.par t).A) initial.L.d 8 initial.t₀ rs0 (initial.word ((commits h).take (initial.i + 1)))
        (WtE.den (Packed674.Unified.w₀4 cl)) cl.2 ∧
      TailFacts2 initial.L
        (foldsQ initial.L.dom 8 rs0 (initial.word ((commits h).take (initial.i + 1))))
        (finLeaf4Std.word ((commits h).take (initial.i + 2)))
        (WtE.den (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl))) (foldsC 8 rs0 cl.2)
        (aOut (fun t => (initial.par t).A) (265000 - 8) initial.t₀ 8) initial.A' o0 ∧
      GoodRs finLeaf4Std.Fv.dom (fun t => (finLeaf4Std.par t).A) finLeaf4Std.Fv.d 5 finLeaf4Std.t₀ rs1
        (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1)))
        (WtE.den (initial.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0))
        (gluedCSum (foldsC 8 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum) ∧
      aOut (fun t => (finLeaf4Std.par t).A) initial.A' finLeaf4Std.t₀ 5 ≤
        (LeanVM.Protocol.Whir.AffineCombiner.agree finLeaf4Std.Fv.dom (finLeaf4Std.Fv.fpoly sc)
          (foldsQ finLeaf4Std.Fv.dom 5 rs1 (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1))))).card ∧
      (finLeaf4Std.WOK (initial.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0) →
        WtE.den (wFolds WtE 5 rs1 (initial.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0))
          (finLeaf4Std.Fv.fpoly sc) =
        foldsC 5 rs1 (gluedCSum (foldsC 8 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum)) ∧
    Inv sf.M ∧ sf.o = #[] ∧ sf.M.size = s₀.M.size ∧
    (∀ p < 2 ^ 22, ∀ t < 194, rdK sf.M (rows + 194 * p + t) = (word4Of L (π.extract 952 3000) 22 1552 p).getD t 0) ∧
    (∀ p < 2 ^ 20, ∀ t < 64, rdK sf.M (wB4 1 + 64 * p + t) = (word4Of L (π.extract 68992 71040) 20 512 p).getD t 0) ∧
    (∀ k < 8, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β) ∧
    (∀ k < 8, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0) ∧
    (∀ k < 5, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β) ∧
    (∀ k < 517, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) := by
  obtain ⟨N₀,_,_,hop⟩ := ho
  obtain ⟨rs0,o0,rs1,sc,w1,hcap,g0,t0,g1,a1,c1,r0,hi,r1,fs⟩ :=
    opening_segment (M := initial) rfl rfl rfl rfl rfl rfl rfl hop
  refine ⟨rs0,o0,rs1,sc,g0,t0,g1,a1,c1,?_⟩
  exact
    front_sem (rs0 := rs0) (o0 := o0) (rs1 := rs1) (sc := sc) hs hq ht nh hfor hcap r0 hi r1 fs s₀ hM₀ hO₀ hsz₀

end Packed674.Unified.Machine
end ScopeUnifiedSegment

section ScopeUnifiedLevels
namespace Packed674.Unified.Machine
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
open Lvm6.Inner4Ary.XDesc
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

private theorem num4_1 :
    ((last.gs).map GroupX.nr).sum = 5 ∧ 64 ≤ nc4 1 5 ∧ 1 ≤ 516 ∧
    (∀ k ≤ 5, regs ≤ buffer1 k ∧ buffer1 k + bsz 20 0 5 k ≤ 2 ^ 36 ∧ wB4 0 ≤ buffer1 k) ∧
    (∀ k ≤ 5, ∀ k' ≤ 5, k ≠ k' → buffer1 k + bsz 20 0 5 k ≤ buffer1 k' ∨ buffer1 k' + bsz 20 0 5 k' ≤ buffer1 k) ∧
    (∀ k ≤ 5, 1 ≤ k → cutoff ≤ buffer1 k ∧ buffer1 k + bsz 20 0 5 k ≤ columns1) ∧
    (∀ k ≤ 5, (tables1 + 10 ≤ buffer1 k ∨ buffer1 k + bsz 20 0 5 k ≤ tables1) ∧
      ((tables1 + 16) + 10 ≤ buffer1 k ∨ buffer1 k + bsz 20 0 5 k ≤ (tables1 + 16))) ∧
    cutoff ≤ tables1 ∧ tables1 + 10 ≤ (tables1 + 16) ∧ (tables1 + 16) + 11 < scratch1 ∧ cutoff ≤ scratch1 ∧
    fdEnd (scratch1) 20 ≤ columns1 ∧ columns1 + str4 1 * 64 ≤ 2 ^ 36 ∧ buffer1 0 = wB4 1 := by
  decide +kernel

private theorem num4_0 :
    ((first.gs).map GroupX.nr).sum = 8 ∧ 512 ≤ nc4 0 8 ∧ 1 ≤ 16391 ∧
    (∀ k ≤ 8, regs ≤ buffer k ∧ buffer k + bsz 22 0 8 k ≤ 2 ^ 36 ∧
      columns1 + str4 1 * 64 ≤ buffer k ∧ buffer k + bsz 22 0 8 k ≤ columns) ∧
    (∀ k ≤ 8, ∀ k' ≤ 8, k ≠ k' → buffer k + bsz 22 0 8 k ≤ buffer k' ∨ buffer k' + bsz 22 0 8 k' ≤ buffer k) ∧
    (∀ k ≤ 8, (tables + 16 ≤ buffer k ∨ buffer k + bsz 22 0 8 k ≤ tables) ∧
      ((tables + 16) + 16 ≤ buffer k ∨ buffer k + bsz 22 0 8 k ≤ (tables + 16))) ∧
    tables + 16 ≤ (tables + 16) ∧ (tables + 16) + 17 < scratch ∧ fdEnd (scratch) 22 ≤ columns ∧
    columns + str4 0 * 512 ≤ 2 ^ 36 ∧ rows + 194 * 2 ^ 22 ≤ cutoff := by
  decide +kernel

private theorem groups0 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ (8) 0 (tables) ((tables + 16)) (buffer) (8))
    (hL : ∀ r < 8, (sbList M₀ (ht4 0 + 1) (ht4 0) (16391) ((tables + 16)) r
      (colsL M₀ (ht4 0 + 1) (ht4 0) (16391) (tables) ((tables + 16)) C₀ r)).length = 16391 + 3) :
    GrpsOK M₀ (ht4 0 + 1) (ht4 0) (scratch) (columns) (str4 0) (16391) (tables) ((tables + 16)) C₀ (nc4 0) sz (first.gs) 0 := by
  have hbf : ∀ k ≤ 8, buffer k < 2 ^ 64 := fun k hk ↦ by
    interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 8 → (sbList M₀ (ht4 0 + 1) (ht4 0) (16391) ((tables + 16)) (r + j)
      (colsL M₀ (ht4 0 + 1) (ht4 0) (16391) (tables) ((tables + 16)) C₀ (r + j))).length = 16391 + 3 :=
    fun r j h ↦ hL (r + j) h
  · simp only [first, GrpsOK]
    refine ⟨?_, ?_, trivial⟩
    · refine grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ by simp only [group] at hj; interval_cases j <;> decide +kernel)
        (fun j hj ↦ hL' 0 j (by simp only [group] at hj ⊢; omega))
    · refine grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ by simp only [group] at hj; interval_cases j <;> decide +kernel)
        (fun j hj ↦ hL' (0 + 4) j (by simp only [group] at hj ⊢; omega))

private theorem groups1 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ (5) 0 (tables1) ((tables1 + 16)) (buffer1) (5))
    (hL : ∀ r < 5, (sbList M₀ (ht4 1 + 1) (ht4 1) (516) ((tables1 + 16)) r
      (colsL M₀ (ht4 1 + 1) (ht4 1) (516) (tables1) ((tables1 + 16)) C₀ r)).length = 516 + 3) :
    GrpsOK M₀ (ht4 1 + 1) (ht4 1) (scratch1) (columns1) (str4 1) (516) (tables1) ((tables1 + 16)) C₀ (nc4 1) sz (last.gs) 0 := by
  have hbf : ∀ k ≤ 5, buffer1 k < 2 ^ 64 := fun k hk ↦ by
    interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 5 → (sbList M₀ (ht4 1 + 1) (ht4 1) (516) ((tables1 + 16)) (r + j)
      (colsL M₀ (ht4 1 + 1) (ht4 1) (516) (tables1) ((tables1 + 16)) C₀ (r + j))).length = 516 + 3 :=
    fun r j h ↦ hL (r + j) h
  · simp only [last, GrpsOK]
    refine ⟨grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
      (fun j hj ↦ by simp only [lastGroup] at hj; interval_cases j <;> decide +kernel)
      (fun j hj ↦ hL' 0 j (by simp only [lastGroup] at hj ⊢; omega)), trivial⟩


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

private theorem dec4_of_rep {Tc : CT E2 (0 + 8)} {U : Tup E2 (0 + 8)} (hR : RepT (16391) Tc U) (x : ℕ) :
    Packed674.Unified.dec4 U x = (Tc (fun i ↦ x.testBit (14 + i)) (bitsToNat fun i : Fin 14 ↦ x.testBit i)).re := by
  have hR' : ∀ u, U u = ∑ j : Fin (2 ^ 14 - 1 + 8 + 1), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) := hR
  set u : Fin (0 + 8) → Bool := fun i ↦ x.testBit (14 + i)
  have hs : ∑ j ∈ Finset.range (2 ^ 14 + 8), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) =
      ∑ j ∈ Finset.range (2 ^ 14 + 8), Polynomial.C (Tc u j) * Lvm6.Whir.novelF j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [novM_eq_novelF (F := E2) (lt_of_lt_of_le (Finset.mem_range.1 hj) (by norm_num))]
  simp only [Packed674.Unified.dec4]
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2)) (2 ^ 14 - 1 + 8 + 1),
    show 2 ^ 14 - 1 + 8 + 1 = 2 ^ 14 + 8 by norm_num, hs, lowMsgF_sum_novelF (by norm_num) (by norm_num)]

private theorem fdep4_bounds (i k : ℕ) (hi : i < 2) (hk : k < 8) :
    (∀ o < 4, regs ≤ FDep4.ch i k + o ∧ FDep4.ch i k + o < cutoff ∧ FDep4.ch i k + o < columns1) ∧
    FDep4.ch i k + 4 < 2 ^ 64 ∧ FDep4.ch i k + 4 ≤ wB4 0 ∧ FDep4.ch i k + 4 ≤ cutoff := by
  interval_cases i <;> interval_cases k <;> decide +kernel

private theorem fdep4_hi_bounds (k : ℕ) (hk : k < 8) :
    regs ≤ FDep4.hi 0 + 2 * k ∧ FDep4.hi 0 + 2 * k < cutoff ∧
    regs ≤ FDep4.hi 0 + 2 * k + 1 ∧ FDep4.hi 0 + 2 * k + 1 < cutoff := by
  interval_cases k <;> decide +kernel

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

private theorem mid4_par_facts :
    (∀ s, initial.t₀ ≤ s → s + 1 < initial.t₀ + 8 →
      (initial.par s).A ≤ (initial.par (s + 1)).A - 1) ∧
    (0 < 8 → 265000 - 8 ≤ (initial.par initial.t₀).A - 1) ∧
    (∀ t, initial.t₀ ≤ t → t < initial.t₀ + 8 →
      initial.L.d + 3 ≤ (initial.par t).A) := by
  · refine ⟨fun s h1 h2 => ?_, by decide +kernel, fun t h1 h2 => ?_⟩
    · change 1 ≤ s at h1; change s + 1 < 9 at h2; have hs : s < 8 := by omega
      interval_cases s <;> decide +kernel
    · change 1 ≤ t at h1; change t < 9 at h2
      interval_cases t <;> decide +kernel
theorem descent_sem {I : Array Word} {L : Log} {h : List Ev}
    {cap0 cap1 : ByteArray} {cl : StackClaim6}
    {rs0 : List (Rnd E2)} {o0 : TailOut2 E2 13 27 (2 ^ 22)} {rs1 : List (Rnd E2)} {sc : List E2}
    (hcm : commits h = [(22, 194, word4Of L cap0 22 1552),
                        (20, 64, word4Of L cap1 20 512)])
    (hma : cl.Multiaffine 22)
    (hG0 : GoodRs initial.L.dom (fun t => (initial.par t).A) initial.L.d 8
      initial.t₀ rs0 (initial.word ((commits h).take 1)) (WtE.den (Packed674.Unified.w₀4 cl)) cl.2)
    (htf0 : TailFacts2 initial.L
      (foldsQ initial.L.dom 8 rs0 (initial.word ((commits h).take 1)))
      (finLeaf4Std.word ((commits h).take 2))
      (WtE.den (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl))) (foldsC 8 rs0 cl.2)
      (aOut (fun t => (initial.par t).A) (265000 - 8) initial.t₀ 8)
      initial.A' o0)
    (hG1 : GoodRs finLeaf4Std.Fv.dom (fun t => (finLeaf4Std.par t).A) finLeaf4Std.Fv.d 5 finLeaf4Std.t₀ rs1
      (finLeaf4Std.word ((commits h).take 2))
      (WtE.den (initial.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0))
      (gluedCSum (foldsC 8 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum))
    (hA1 : aOut (fun t => (finLeaf4Std.par t).A) initial.A' finLeaf4Std.t₀ 5 ≤
      (agree finLeaf4Std.Fv.dom (finLeaf4Std.Fv.fpoly sc)
        (foldsQ finLeaf4Std.Fv.dom 5 rs1 (finLeaf4Std.word ((commits h).take 2)))).card)
    (hC1 : finLeaf4Std.WOK (initial.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0) →
      WtE.den (wFolds WtE 5 rs1 (initial.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0))
        (finLeaf4Std.Fv.fpoly sc) =
      foldsC 5 rs1 (gluedCSum (foldsC 8 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum))
    (sf : St) (hMf : Inv sf.M) (hOf : sf.o = #[]) (hszf : 2 ^ 36 ≤ sf.M.size)
    (hr0 : ∀ p < 2 ^ 22, ∀ t < (194),
      rdK sf.M (rows + (194) * p + t) =
        (word4Of L cap0 22 1552 p).getD t 0)
    (hr1 : ∀ p < 2 ^ 20, ∀ t < 64,
      rdK sf.M (wB4 1 + 64 * p + t) = (word4Of L cap1 20 512 p).getD t 0)
    (hch0 : ∀ k < 8, Lvm6.X.rdE2 sf.M (FDep4.ch 0 k) = (rs0.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 0 k + 2) = (rs0.getD k default).β)
    (hhi0 : ∀ k < 8, Lvm6.X.rdE2 sf.M (FDep4.hi 0 + 2 * k) = o0.hi.getD k 0)
    (hch1 : ∀ k < 5, Lvm6.X.rdE2 sf.M (FDep4.ch 1 k) = (rs1.getD k default).α ∧
      Lvm6.X.rdE2 sf.M (FDep4.ch 1 k + 2) = (rs1.getD k default).β)
    (hsc1 : ∀ k < 517, Lvm6.X.rdE2 sf.M (FDep4.s + 2 * k) = sc.getD k 0) :
    let sl0 := semXIR I descent sf
    ∃ U0 : Tup E2 (0 + 8),
      DegLE (2 ^ 14 - 1 + 8) U0 ∧
      265000 - 8 ≤ (agree (domE 22 (by norm_num)) U0
        (word4K Packed674.Unified.lane 0 (0 + 8) 22 (commits h))).card ∧
      WtE.den (Packed674.Unified.w₀4 cl) U0 = cl.2 ∧
      Inv sl0.M ∧ sl0.o = #[] ∧ sl0.M.size = sf.M.size ∧
      ∀ m < 256, ∀ r < stride4,
        rd sl0.M (columns + str4 0 * (2 * m) + r) = (Packed674.Unified.dec4 U0 (m * stride4 + r)).toBitVec := by
  intro sl0
  have hw0 : initial.WOK (Packed674.Unified.w₀4 cl) := ⟨rfl, Packed674.Unified.MA_w₀4 cl hma⟩
  have hw1 : finLeaf4Std.WOK (initial.wGlue (wFolds WtE 8 rs0 (Packed674.Unified.w₀4 cl)) o0) :=
    hglue_E2Std_2L (by norm_num) (Packed674.Unified.w₀4 cl) hw0 rs0 o0
  obtain ⟨n1_1, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14⟩ := num4_1
  obtain ⟨n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11⟩ := num4_0
  -- Level 1 (`fin_step4`)
  have hW1 : HoldsW sf.M (wB4 1) 20 (0 + 5) (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1))) := by
    rw [hcm]; exact holdsW_rows4_1 hr1 _
  have hsc0 : SclOK sf.M FDep4.s (2 ^ 9 + 5) sc := fun k hk => hsc1 k (lt_of_lt_of_le hk (by decide))
  obtain ⟨st1, st2, st3, st4⟩ := startIR_cols I sf hMf (κ := 9) (ℓ := 5) (sA := FDep4.s) (colB := columns1)
    (str := str4 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : columns1 + 2 * str4 1 ≤ 2 ^ 36) hszf) (Or.inr (by decide)) hsc0
  generalize hs1a_eq : semXIR I (startIR 9 5 FDep4.s (columns1) (str4 1)) sf = s1a at st1 st2 st3 st4
  have hsz1a : 2 ^ 36 ≤ s1a.M.size := by rw [← hs1a_eq, size_sem]; exact hszf
  have hW1a : HoldsW s1a.M (buffer1 0) 20 (0 + 5) (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1))) := by
    rw [n1_14]; exact hW1.of_frame fun x hx1 hx2 => st2 x (le_trans (by decide : regs ≤ wB4 1) hx1)
      (Or.inl (lt_of_lt_of_le hx2 (by decide : wB4 1 + 2 * (2 ^ 20 * 2 ^ (0 + 5)) ≤ columns1)))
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
    (le_trans (by decide : tables1 + 10 ≤ 2 ^ 36) hsz1a) (le_trans (by decide : (tables1 + 16) + 10 ≤ 2 ^ 36) hsz1a)
    n1_7 hW1a hch1a
  have hLv1 : LvRun4 I 20 (last) sf (516) (tables1) ((tables1 + 16)) 0 5 (nc4 1) 64 cutoff
      (domE 20 (by norm_num)) rs1 (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1))) (fun _ x ↦ sc.getD x 0) := by
    have hchEq1 : (fun k => FDep4.ch 1 k + 0) = FDep4.ch 1 := funext fun _ => Nat.add_zero _
    have htr1 : semXIR I (last).tr sf =
        semXIR I (trIR 20 0 5 (buffer1) (FDep4.ch 1) (tables1) ((tables1 + 16))) s1a := by
      change semXIR I (trF 9 5 FDep4.s (columns1) (str4 1) 20 (buffer1) (FDep4.ch 1) (tables1) ((tables1 + 16))) sf = _
      rw [trF, semXIR_seq, hs1a_eq]
    rw [hchEq1, ← htr1] at t1a t1b t1c t1d t1f
    refine lvRun4_post I 20 (last) sf s1a (by decide)
      (Out := fun x => (∀ k, 1 ≤ k → k ≤ 5 → x < buffer1 k ∨ buffer1 k + bsz 20 0 5 k ≤ x) ∧
        (x < tables1 ∨ tables1 + 10 ≤ x) ∧ (x < (tables1 + 16) ∨ (tables1 + 16) + 10 ≤ x))
      st4 (fun u i' x hx => st1 u i' x (lt_of_lt_of_le hx (by decide)))
      (fun x hx hlo => st2 x hx (Or.inl (lt_of_lt_of_le hlo (by decide : cutoff ≤ columns1))))
      t1a t1b t1c t1d (fun x hx ho => t1f x hx ho.1 ho.2.1 ho.2.2)
      (fun x hx1 _ => ⟨fun k hk1 hk2 => Or.inr (le_trans (n1_6 k hk2 hk1).2 hx1),
        Or.inr (le_trans (by decide : tables1 + 10 ≤ columns1) hx1),
        Or.inr (le_trans (by decide : (tables1 + 16) + 10 ≤ columns1) hx1)⟩) (by decide)
      (fun x hx => ⟨fun k hk1 hk2 => Or.inl (lt_of_lt_of_le hx (n1_6 k hk2 hk1).1),
        Or.inl (lt_of_lt_of_le hx n1_8), Or.inl (lt_of_lt_of_le hx (by decide : cutoff ≤ (tables1 + 16)))⟩)
      (fun k hk => lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (n1_4 k hk).2.1) (by norm_num))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) n1_12 (by decide) (by decide) (by decide) n1_11
      (fun hL => groups1 _ (by rw [show (semXIR I (last).tr sf).M.size = sf.M.size from size_sem ..]; exact hszf) t1b hL)
      n1_1 n1_2
  obtain ⟨U1, hU1, hA1', hW1', ⟨Tc1, hRc1, hCc1⟩, hI1, hO1, hF1⟩ :=
    fin_step4 I (last) sf finLeaf4Std fin4_par_facts.1 fin4_par_facts.2.1 fin4_par_facts.2.2
      (fun _ => rfl) _ _ (commits h) hw1 rs1 sc hG1 hA1 hC1
      ⟨tables1, (tables1 + 16), nc4 1, _, rep_fpoly (κ := 9) (ℓ := 5) (by norm_num) (by norm_num) sc, hLv1⟩
  generalize hsl1_eq : semXIR I (levelX4 20 (last)) sf = sl1 at hCc1 hI1 hO1 hF1
  have hszL1 : 2 ^ 36 ≤ sl1.M.size := by rw [← hsl1_eq, size_sem]; exact hszf
  -- Level 0 (`mid_step4`): `glueIR 9 5 8 ; expand ; trIR 22 0 8`
  have hhi0' : SclOK sl1.M (FDep4.hi 0) 8 o0.hi := fun k hk => by
    have hb := fdep4_hi_bounds k hk
    rw [rdE2_of_frame (hF1 _ hb.1 hb.2.1) (hF1 _ hb.2.2.1 hb.2.2.2)]; exact hhi0 k hk
  obtain ⟨g1, g2, g3, g4⟩ := glueIR_cols I sl1 hI1 (κ' := 9) (ℓ' := 5) (ℓ := 8) (colB' := columns1) (str' := str4 1)
    (hA := FDep4.hi 0) (colB := columns) (str := str4 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : columns + 2 * str4 0 ≤ 2 ^ 36) hszL1)
    (Or.inr (by decide)) (Or.inr (by decide))
    (fun u i' x hx => hCc1 u i' (lt_of_lt_of_le (Nat.add_lt_add_left i'.isLt _) (by have := bitsToNat_lt u; exact Nat.add_le_of_le_sub (by decide) (by have h := Nat.mul_le_mul_left 2 (Nat.le_sub_one_of_lt this); exact le_trans h (by decide)))) x (lt_of_lt_of_le hx (by decide))) hhi0'
  generalize hs0a_eq : semXIR I (glueIR 9 5 8 (columns1) (str4 1) (FDep4.hi 0) (columns) (str4 0)) sl1 = s0a at g1 g2 g3 g4
  have hsz0a : 2 ^ 36 ≤ s0a.M.size := by rw [← hs0a_eq, size_sem]; exact hszL1

  have read : ∀ p < 2 ^ 22, ∀ t < 194, rdK s0a.M (rows + 194 * p + t) =
      (word4Of L cap0 22 1552 p).getD t 0 := by
    intro p hp t ht
    have low : regs ≤ rows + 194 * p + t :=
      le_trans (by decide : regs ≤ rows) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have high : rows + 194 * p + t < cutoff := by
      clear * - hp ht
      change 700000000 + 194 * p + t < 1630000000
      omega
    unfold rdK
    rw [g2 _ low (Or.inl (lt_of_lt_of_le high (by decide : cutoff ≤ columns))), hF1 _ low high]
    exact hr0 p hp t ht
  have hW0_and_exp := expand_sem I s0a g3 hsz0a (word4Of L cap0 22 1552) read
    (20, 64, word4Of L cap1 20 512)
  rw [← hcm] at hW0_and_exp
  obtain ⟨eb1, eb2, eb3, hW0b, eb5⟩ := hW0_and_exp
  generalize hs0b_eq : semXIR I expand s0a = s0b at eb1 eb2 eb3 hW0b eb5
  have hsz0b : 2 ^ 36 ≤ s0b.M.size := by rw [eb3]; exact hsz0a
  have hch0b : ∀ k < 8, Lvm6.X.rdE2 s0b.M (FDep4.ch 0 k) = ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      Lvm6.X.rdE2 s0b.M (FDep4.ch 0 k + 2) = ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk => by
    have hb := (fdep4_bounds 0 k (by decide) hk).1
    have hmap : ((rs0.map fun r ↦ (r.α, r.β)).getD k (0, 0)) = ((rs0.getD k default).α, (rs0.getD k default).β) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rs0[k]? <;> rfl
    have hcell : ∀ y, regs ≤ y → y < cutoff → rd s0b.M y = rd sf.M y := fun y hy1 hy2 => by
      rw [eb5 y hy1 (Or.inl (lt_of_lt_of_le hy2 (by decide : cutoff ≤ buffer 0))),
        g2 y hy1 (Or.inl (lt_of_lt_of_le hy2 (by decide : cutoff ≤ columns))), hF1 y hy1 hy2]
    have e0 := hcell _ (hb 0 (by decide)).1 (hb 0 (by decide)).2.1
    have e1 := hcell _ (hb 1 (by decide)).1 (hb 1 (by decide)).2.1
    have e2 := hcell _ (hb 2 (by decide)).1 (hb 2 (by decide)).2.1
    have e3 := hcell _ (hb 3 (by decide)).1 (hb 3 (by decide)).2.1
    rw [Nat.add_zero] at e0
    have h21 : FDep4.ch 0 k + 2 + 1 = FDep4.ch 0 k + 3 := rfl
    rw [hmap, rdE2_of_frame e0 e1, rdE2_of_frame e2 (h21 ▸ e3)]
    exact hch0 k hk
  obtain ⟨t0a, t0b, t0c, t0d, t0e, t0f⟩ := trIR_sem I (h := 22) (by decide) (m := 0) (j := 8)
    (rs0.map fun r ↦ (r.α, r.β)) (initial.word ((commits h).take (initial.i + 1))) s0b eb1 (by norm_num)
    (fun k hk => ⟨(n0_4 k hk).1, lt_of_le_of_lt (n0_4 k hk).2.1 (by norm_num), (n0_4 k hk).2.1.trans hsz0b⟩)
    (fun k hk => ⟨(fdep4_bounds 0 k (by decide) hk).1 0 (by decide) |>.1, (fdep4_bounds 0 k (by decide) hk).2.1⟩) n0_5
    (fun k hk k' _ hk' => Or.inl (le_trans (fdep4_bounds 0 k (by decide) hk).2.2.2
      (le_trans (by decide : cutoff ≤ columns1 + str4 1 * 64) (n0_4 k' hk').2.2.1)))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide : tables + 16 ≤ 2 ^ 36) hsz0b) (le_trans (by decide : (tables + 16) + 16 ≤ 2 ^ 36) hsz0b)
    n0_6 hW0b hch0b
  have hLv0 : LvRun4 I 22 (first) sl1 (16391) (tables) ((tables + 16)) 0 8 (nc4 0) 512 0
      (domE 22 (by norm_num)) rs0 (initial.word ((commits h).take (initial.i + 1))) (candC 14 Tc1 o0.hi) := by
    have hchEq0 : (fun k => FDep4.ch 0 k + 0) = FDep4.ch 0 := funext fun _ => Nat.add_zero _
    have htr0 : semXIR I (first).tr sl1 =
        semXIR I (trIR 22 0 8 (buffer) (FDep4.ch 0) (tables) ((tables + 16))) s0b := by
      change semXIR I (.seq (glueIR 9 5 8 (columns1) (str4 1) (FDep4.hi 0) (columns) (str4 0))
        (.seq expand (trIR 22 0 8 (buffer) (FDep4.ch 0) (tables) ((tables + 16))))) sl1 = _
      rw [semXIR_seq, hs0a_eq, semXIR_seq, hs0b_eq]
    rw [hchEq0, ← htr0] at t0a t0b t0c t0d t0f
    refine lvRun4_post I 22 (first) sl1 s0a (by decide)
      (Out := fun x => (∀ k ≤ 8, x < buffer k ∨ buffer k + bsz 22 0 8 k ≤ x) ∧
        (x < tables ∨ tables + 16 ≤ x) ∧ (x < (tables + 16) ∨ (tables + 16) + 16 ≤ x))
      g4 (fun u i' x hx => g1 u i' x (lt_of_lt_of_le hx (by decide)))
      (fun _ _ h0 => absurd h0 (Nat.not_lt_zero _))
      t0a t0b t0c (t0d.trans eb2) (fun x hx ho => (t0f x hx (fun k _ hk => ho.1 k hk) ho.2.1 ho.2.2).trans (eb5 x hx (ho.1 0 (Nat.zero_le 8))))
      (fun x hx1 _ => ⟨fun k hk => Or.inr (le_trans (n0_4 k hk).2.2.2 hx1),
        Or.inr (le_trans (by decide : tables + 16 ≤ columns) hx1),
        Or.inr (le_trans (by decide : (tables + 16) + 16 ≤ columns) hx1)⟩) (by decide)
      (fun _ h0 => absurd h0 (Nat.not_lt_zero _))
      (fun k hk => lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (n0_4 k hk).2.1) (by norm_num))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) n0_9 (by decide) (by decide) (by decide) (Nat.zero_le _)
      (fun hL => groups0 _ (by rw [show (semXIR I (first).tr sl1).M.size = sl1.M.size from size_sem ..]; exact hszL1) t0b hL)
      n0_1 n0_2
  have hrep0 : RepT (initial.L.d) (candC 14 Tc1 o0.hi) (initial.L.cand o0.hi U1) :=
    rep_cand (ko := 13) (ℓ := 8) (h := 22) (κ' := 9) (ℓ' := 5) (h' := 20) (kq := 5) (t := 27) (c := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hRc1 o0.hi
  obtain ⟨U0, hU0, hA0, hW0, ⟨Tc0, hRc0, hCc0⟩, hI0, hO0, -⟩ :=
    mid_step4 I (first) sl1 initial (.fin finLeaf4Std)
      (mid4_par_facts).1 (mid4_par_facts).2.1 (mid4_par_facts).2.2
      rfl rfl rfl (fun w hw rs hi => hWH_E (by norm_num) w hw rs hi)
      (fun w hw rs o => den_wGlueE2Std_2L 13 8 22 9 5 20 5 27 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (wFolds WtE 8 rs w) (by rw [wFolds_fst]; exact hw.1) o)
      (fun _ => rfl) (Packed674.Unified.w₀4 cl) cl.2 (commits h) hw0 rs0 o0 hG0 htf0 U1 hU1 hA1' hW1'
      ⟨tables, (tables + 16), nc4 0, candC 14 Tc1 o0.hi, hrep0, hLv0⟩
  have hsl0Eq : sl0 = semXIR I (levelX4 22 (first)) sl1 := by
    simp only [sl0, descent, semXIR_seq, hsl1_eq]
  rw [hsl0Eq]
  have hword0 : initial.word ((commits h).take (initial.i + 1)) =
      word4K Packed674.Unified.lane 0 (0 + 8) 22 (commits h) := by
    funext u p
    simp only [initial, mid4KStd, word4K, List.getElem?_take, show 0 < 0 + 1 by decide, ↓reduceIte]
  rw [hword0] at hA0
  refine ⟨U0, hU0, hA0, hW0, hI0, hO0.trans (hO1.trans hOf), (size_sem ..).trans (by rw [← hsl1_eq, size_sem]), ?_⟩
  intro m hm r hr
  let u : Fin (0 + 8) → Bool := fun k ↦ m.testBit k
  have hu : bitsToNat u = m := bitsToNat_testBit (κ := 0 + 8) (by clear * - hm; norm_num; omega)
  have e1 : (fun k : Fin (0 + 8) ↦ (m * stride4 + r).testBit (14 + k)) = u := funext fun k ↦ by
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
  have hStrLe : stride4 ≤ initial.L.d + 1 := by decide
  have hc := hCc0 u 0 (by rw [hu]; clear * - hm; omega) r (lt_of_lt_of_le hr hStrLe)
  dsimp only [first] at hc
  rw [hu, Fin.val_zero, Nat.add_zero, coord0_E2] at hc
  rw [dec4_of_rep hRc0, e1, e2]
  have hbf : wK (rd (semXIR I (levelX4 22 (first)) sl1).M (columns + str4 0 * (2 * m) + r)) = (Tc0 u r).re := hc
  rw [← hbf, wK, BF64.toBitVec_ofBitVec]


end Packed674.Unified.Machine
end ScopeUnifiedLevels

section ScopeUnifiedDecode
namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Out
  Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront Lvm6.Inner4Ary.XDesc
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- Each column stores the real coordinate of one 14-bit slice. -/
def Stores (s : St) (q : Stack) : Prop :=
  ∀ m < 256, ∀ r < stride4, rd s.M (source m + r) = (q (m * stride4 + r)).toBitVec

/-- Conditional on the Fiat–Shamir history and the interactive recovery event,
    the actual machine memory contains the unique recovered stack. -/
theorem decode_stack {c : Digest} {π : Proof} {L : Log} {h : List Ev} {ns : NS4}
    {x y : Hdr4}
    (hs : π.size = proofSize)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L)
    (caps : ns.caps = [(952,22,6,1552),(68992,20,6,512)])
    (events : List.Forall₂ (NV4MatchesSrc4 query π L) ns.acc.reverse sources)
    (hist : History π L ns h)
    (good : recovered x y h) (evidence : descentEvidence h)
    (s : St) (inv : Inv s.M) (empty : s.o = #[])
    (hsz : logBase + L.length + L.length ≤ s.M.size) (space : 2^36 ≤ s.M.size) :
    let I := (extractorInput c π L).toArray
    let t := semXIR I descent (semXIR I front s)
    Inv t.M ∧ t.o = #[] ∧ t.M.size = s.M.size ∧ ∃ q, jointOK x y q ∧ Stores t q := by
  intro I t
  obtain ⟨hf, cm⟩ := history_rows caps events hist
  obtain ⟨pin,cl,ma,tie,ev⟩ := evidence
  obtain ⟨rs0,o0,rs1,sc,g0,tf,g1,a1,c1,mi,mo,ms,r0,r1,ch0,hi,ch1,scalar⟩ :=
    load_opening hs hq ht nh hf ev s inv empty hsz
  obtain ⟨U,deg,agreeU,weight,ti,to',ts,stored⟩ :=
    descent_sem (I := I) (rs0 := rs0) (o0 := o0) (rs1 := rs1) (sc := sc)
      cm ma g0 tf g1 a1 c1 _ mi mo (ms.symm ▸ space) r0 r1 ch0 hi ch1 scalar
  have close : dec4 U ∈ ball4 h :=
    ⟨U,(mem_tupleList _ _ _ _ _).mpr ⟨deg,agreeU⟩,rfl⟩
  have cand := tie _ close (hhold4 cl (commits h) U deg agreeU weight)
  obtain ⟨q,hq',ok⟩ := good
  have eq : q = dec4 U := pin.2 hq' cand
  exact ⟨ti,to',ts.trans ms,dec4 U,eq ▸ ok,stored⟩

end Packed674.Unified.Machine
end ScopeUnifiedDecode

section ScopeUnifiedProjections
namespace Packed674.Unified.Machine
open Lvm6.Inner4Ary.XDesc
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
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

open private Lvm6.Inner4Ary.XDesc.finIR4_sem from Lvm6Inner4XDesc
open private Lvm6.Inner4Ary.XDesc.child4_fits_plan from Lvm6Inner4XDesc
open private Lvm6.Inner4Ary.XDesc.planPure4_ok_fits from Lvm6Inner4XDesc
open private Lvm6.Inner4Ary.XDesc.planLeaf4_ok_fits from Lvm6Inner4XDesc

theorem leaf_sem (I : Array Word) (s0 : St) (q : Stack) (om1 : Inv s0.M)
    (hO0 : s0.o = #[]) (hszL0 : 2 ^ 36 ≤ s0.M.size) (hCols : Stores s0 q) :
    decodeWit (semXIR I leaf s0).o.toList = some (.leaf (blocksOfAt 17 (region 21 true q))) := by
    rw [leaf, semXIR_seq]
    have hsrc : ∀ m < 64, regs ≤ source (128 + m) ∧ source (128 + m) + stride4 < 2 ^ 64 ∧
        (source (128 + m) + stride4 ≤ colB6 ∨ colB6 + 64 * stride4 ≤ source (128 + m)) :=
      fun m hm => by simp only [regs, source, columns, stride4, colB6]; omega
    obtain ⟨fi1, -, fi3, fi4⟩ := Lvm6.Inner4Ary.XDesc.finIR4_sem I (fun m ↦ source (128 + m)) hsrc 64 le_rfl _ om1
      ((by decide : colB6 + 64 * stride4 ≤ 2 ^ 36).trans hszL0)
    set sfin := semXIR I (finIR4 (fun m => source (128 + m)) 64) s0
    obtain ⟨lo1, -, -⟩ := leafOutIR_sem I sfin fi3 (n := 2 ^ 17) (colB := colB6) (S := 2 ^ 18)
      (by simp [regs, colB6]) (by simp [colB6])
    have hOfin : sfin.o.toList = [] := by rw [show sfin.o = #[] from fi4.trans hO0]
    have hcols : xs6 (2 ^ 17) (fun m r => rd sfin.M (colB6 + m * 2 ^ 18 + r)) = blocksOfAt 17 (region 21 true q) := by
      rw [← xs6_colsOf 17 (region 21 true q)]
      unfold xs6
      refine List.map_congr_left fun i hi => ?_
      have hi' : i < 2 ^ 17 := List.mem_range.mp hi
      have hcell : ∀ s < 4, rd sfin.M (colB6 + s * 2 ^ 18 + (2 ^ 17 + i)) = colsOf 17 (region 21 true q) s (2 ^ 17 + i) := by
        intro s hs4
        set xw := 2 ^ 17 + i + 2 ^ 18 * s
        set m := xw / 16384
        set r := xw % 16384
        have hm64 : m < 64 := by omega
        have hr14 : r < stride4 := Nat.mod_lt _ (by decide)
        have haddr : colB6 + s * 2 ^ 18 + (2 ^ 17 + i) = colB6 + m * stride4 + r := by simp only [stride4]; omega
        rw [haddr, show sfin = semXIR I (finIR4 (fun m => source (128 + m)) 64) s0 from rfl,
          fi1 m hm64 r hr14, hCols (128 + m) (by omega) r hr14]
        have hxw : (128 + m) * stride4 + r = 2 ^ 21 + xw := by simp only [stride4]; omega
        rw [hxw]; rfl
      refine congrArg digW ?_
      unfold blkW; dsimp only
      rw [hcell 0 (by decide), hcell 1 (by decide), hcell 2 (by decide), hcell 3 (by decide)]
    rw [lo1, hOfin, List.nil_append, hcols]
    exact decodeWit_witWords _ (by simp [Wit.Fits, length_blocksOfAt])

private theorem pair_sem (I : Array Word) (m0 : ℕ) (hm0 : m0 + 1 < 128) (s : St) (hM : Inv s.M)
    (hsz : tB6 + 2 * stride4 ≤ s.M.size) :
    let s' := semXIR I (pair m0) s
    Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
      (∀ r < stride4, rd s'.M (tB6 + r) = rd s.M (columns + 2 ^ 22 * (2 * m0) + r)) ∧
      (∀ r < stride4, rd s'.M (tB6 + stride4 + r) = rd s.M (columns + 2 ^ 22 * (2 * (m0 + 1)) + r)) ∧
      ∀ x, regs ≤ x → (x < tB6 ∨ tB6 + 2 * stride4 ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  simp only [s', pair, source, semXIR_seq]
  simp only [tB6, stride4] at hsz
  obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s hM (n := stride4) (src := columns + 2 ^ 22 * (2 * m0)) (str := 1)
    (dst := tB6)
    (by decide)
    (by simp only [columns, stride4]; omega)
    (by norm_num)
    (by decide)
    (by decide)
    (by simp only [tB6, stride4]; omega)
    (fun i hi => Or.inr (by simp only [tB6, columns, stride4] at hi ⊢; omega))
    (fun i _ => by simp only [regs, columns]; omega)
  have o1 := sem_o I (mcpIR stride4 (columns + 2 ^ 22 * (2 * m0)) 1 tB6) s (hasOut_mcpIR _ _ _ _)
  have z1 := size_sem I (mcpIR stride4 (columns + 2 ^ 22 * (2 * m0)) 1 tB6) s
  generalize semXIR I (mcpIR stride4 (columns + 2 ^ 22 * (2 * m0)) 1 tB6) s = s1 at c1 c2 c3 o1 z1
  have hsz1 : 70057984 + 2 * 16384 ≤ s1.M.size := by rw [z1]; exact hsz
  obtain ⟨d1, d2, d3⟩ := mcpIR_sem I s1 c3 (n := stride4) (src := columns + 2 ^ 22 * (2 * (m0 + 1))) (str := 1)
    (dst := tB6 + stride4)
    (by decide)
    (by simp only [columns, stride4]; omega)
    (by norm_num)
    (by decide)
    (by decide)
    (by simp only [tB6, stride4]; omega)
    (fun i hi => Or.inr (by simp only [tB6, columns, stride4] at hi ⊢; omega))
    (fun i _ => by simp only [regs, columns]; omega)
  have o2 := sem_o I (mcpIR stride4 (columns + 2 ^ 22 * (2 * (m0 + 1))) 1 (tB6 + stride4)) s1 (hasOut_mcpIR _ _ _ _)
  have z2 := size_sem I (mcpIR stride4 (columns + 2 ^ 22 * (2 * (m0 + 1))) 1 (tB6 + stride4)) s1
  refine ⟨d3, o2.trans o1, z2.trans z1, fun r hr => ?_, fun r hr => ?_, fun x hx hxo => ?_⟩
  · rw [d2 _ (by simp only [regs, tB6]; omega) (Or.inl (by simp only [stride4] at hr ⊢; omega)), c1 r hr, Nat.one_mul]
  · rw [d1 r hr, Nat.one_mul, c2 _ (by simp only [regs, columns]; omega) (Or.inr (by simp only [tB6, columns, stride4]; omega))]
  · rw [d2 x hx (by simp only [tB6, stride4] at hxo ⊢; omega), c2 x hx (by simp only [tB6, stride4] at hxo ⊢; omega)]


theorem node_sem (I : Array Word) (c' h : Digest)
    (hCpTape : (List.range 4).map (fun j => I.getD (18 + j) 0) = packBytes c'.toList)
    (hHTape : (List.range 4).map (fun j => I.getD (22 + j) 0) = packBytes h.toList)
    (q : Stack) (s0 : St) (om1 : Inv s0.M) (hO0 : s0.o = #[])
    (hsz_s0 : 2 ^ 36 ≤ s0.M.size) (hCols : ∀ m < 256, ∀ r < stride4, rd s0.M (columns + 2 ^ 22 * (2 * m) + r) = (q (m * stride4 + r)).toBitVec) :
    let P0 := planPure4_t7
    let p0 : Signed := ⟨reassemble4 P0 (decode6 P0 (wsOfQ4 0 q)), decode6 P0 (wsOfQ4 0 q), sigOfQ4 0 q⟩
    let p1 : Signed := ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 (wsOfQ4 1 q)), decode6 planLeaf4_t8 (wsOfQ4 1 q), sigOfQ4 1 q⟩
    decodeWit (semXIR I node s0).o.toList = some (.node c' h p0 p1) := by
  intro P0 p0 p1
  have hO_s0 : s0.o.toList = [] := by rw [hO0]
  simp only [node, semXIR_seq]
  obtain ⟨e1, f1⟩ := emit6IR_sem I s0 om1 (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) om1
  have z1 := size_sem I (emit6IR (toWord 1)) s0
  have g1 : ∀ y, regs ≤ y → rd (semXIR I (emit6IR (toWord 1)) s0).M y = rd s0.M y :=
    fun y hy => f1 y (by simp only [oW6, regs] at hy ⊢; omega)
  generalize semXIR I (emit6IR (toWord 1)) s0 = q1 at e1 i1 z1 g1 ⊢
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I q1 i1 (a := 18) (n := 4) (by norm_num)
  have z2 := size_sem I (tcp6IR 18 4) q1
  have g2 : ∀ y, regs ≤ y → rd (semXIR I (tcp6IR 18 4) q1).M y = rd q1.M y :=
    fun y hy => f2 y (by simp only [oW6, regs] at hy ⊢; omega) (by simp only [oP6, regs] at hy ⊢; omega)
      (by simp only [oN6, regs] at hy ⊢; omega) (by simp only [oC6, regs] at hy ⊢; omega)
      (by simp only [cTmp, regs] at hy ⊢; omega)
  generalize semXIR I (tcp6IR 18 4) q1 = q2 at e2 i2 z2 g2 ⊢
  obtain ⟨e3, f3, i3, -⟩ := tcp6IR_sem I q2 i2 (a := 22) (n := 4) (by norm_num)
  have z3 := size_sem I (tcp6IR 22 4) q2
  have g3 : ∀ y, regs ≤ y → rd (semXIR I (tcp6IR 22 4) q2).M y = rd q2.M y :=
    fun y hy => f3 y (by simp only [oW6, regs] at hy ⊢; omega) (by simp only [oP6, regs] at hy ⊢; omega)
      (by simp only [oN6, regs] at hy ⊢; omega) (by simp only [oC6, regs] at hy ⊢; omega)
      (by simp only [cTmp, regs] at hy ⊢; omega)
  generalize semXIR I (tcp6IR 22 4) q2 = q3 at e3 i3 z3 g3 ⊢
  have G3 : ∀ y, regs ≤ y → rd q3.M y = rd s0.M y := fun y hy => (g3 y hy).trans ((g2 y hy).trans (g1 y hy))
  have hsz3 : tB6 + 2 * stride4 ≤ q3.M.size := by rw [z3, z2, z1]; exact le_trans (by decide) hsz_s0
  obtain ⟨c4i, c4o, c4z, c4a, c4b, c4fr⟩ := pair_sem I 20 (by decide) q3 i3 hsz3
  generalize semXIR I (pair 20) q3 = q4 at c4i c4o c4z c4a c4b c4fr ⊢
  have hrw0 : ∀ j < 2 ^ 15, rd q4.M (tB6 + j) = (q (2 ^ 15 * 10 + j)).toBitVec := fun j hj => by
    by_cases hj14 : j < stride4
    · rw [c4a j hj14, G3 _ (by simp only [regs, columns]; omega),
        hCols 20 (by decide) j hj14]; rfl
    · rw [show tB6 + j = tB6 + stride4 + (j - stride4) by simp only [stride4] at hj14 ⊢; omega,
        c4b (j - stride4) (by simp only [stride4] at hj hj14 ⊢; omega),
        G3 _ (by simp only [regs, columns]; omega),
        hCols 21 (by decide) (j - stride4) (by simp only [stride4] at hj hj14 ⊢; omega)]
      rw [show 21 * stride4 + (j - stride4) = 2 ^ 15 * 10 + j by simp only [stride4] at hj14 ⊢; omega]
  have hsig0 : sigOf (rd q4.M) sBInner4_4 = sigOfQ4 0 q := by
    refine sigOf_eq_sigAt4 (v := fun a => FK.ofBF64 (q (174 * 2 ^ 11 + (a - sigI4.sg))))
      (W := rd q4.M) (a := sigI4.sg) (b := sBInner4_4) fun t ht' => ?_
    rw [Nat.add_sub_cancel_left, show sBInner4_4 + t = tB6 + (14 * 2 ^ 11 + t) by simp only [sBInner4_4, tB6]; omega,
      hrw0 (14 * 2 ^ 11 + t) (by omega), show 2 ^ 15 * 10 + (14 * 2 ^ 11 + t) = 174 * 2 ^ 11 + t by omega]
    rfl
  have hch0 :
      let q5 := semXIR I (child4OutIR pure4OutSpec tB6 sBInner4_4) q4
      q5.o.toList = q4.o.toList ++ RecursionFast.signedWords p0 ∧
      (∀ y, regs ≤ y → rd q5.M y = rd q4.M y) ∧ Inv q5.M ∧ q5.M.size = q4.M.size := by
      obtain ⟨e5, g5, i5⟩ := child4OutIR_sem I plan4OutOk_pure4 q4 c4i (tB := tB6) (sB := sBInner4_4)
        (by decide) (by decide) (by decide) (by decide)
      have htr : readTrace6 (blkLens pure4OutSpec.trBlks) (fun u => rd q4.M (tB6 + u)) =
          decode6 planPure4_t7 (wsOfQ4 0 q) := by
        let W : ℕ → Word := fun j => (q (2 ^ 15 * 10 + j)).toBitVec
        have hws : wsOfQ4 0 q = (List.range (2 ^ 15)).map W := rfl
        rw [hws, decode6_pure4_eq W]
        refine readTrace6_congr _ fun j hj => ?_
        have hTot : 6 + lanesOf (blkLens pure4OutSpec.trBlks) = 19758 := (plan4OutFacts_of_ok plan4OutOk_pure4).hTot
        exact hrw0 j (by omega)
      refine ⟨?_, g5, i5, size_sem ..⟩
      rw [e5, htr, hsig0]
  obtain ⟨e5, g5, i5, z5⟩ := hch0
  generalize semXIR I (child4OutIR pure4OutSpec tB6 sBInner4_4) q4 = q5 at e5 g5 i5 z5 ⊢
  have hsz5 : tB6 + 2 * stride4 ≤ q5.M.size := by rw [z5, c4z]; exact hsz3
  obtain ⟨c6i, c6o, c6z, c6a, c6b, -⟩ := pair_sem I 22 (by decide) q5 i5 hsz5
  generalize semXIR I (pair 22) q5 = q6 at c6i c6o c6z c6a c6b ⊢
  obtain ⟨e7, -, -⟩ := child4OutIR_sem I plan4OutOk_leaf4 q6 c6i (tB := tB6) (sB := sBInner4_4)
    (by decide) (by decide) (by decide) (by decide)
  have hP1eq :
      let tr := readTrace6 (blkLens leaf4OutSpec.trBlks) (fun u => rd q6.M (tB6 + u))
      (⟨reassemble4 planLeaf4_t8 tr, tr, sigOf (rd q6.M) sBInner4_4⟩ : Signed) = p1 := by
    have G5 : ∀ y, columns ≤ y → rd q5.M y = rd s0.M y := fun y hy => by
      have hrg : regs ≤ y := by simp only [regs, columns] at hy ⊢; omega
      rw [g5 y hrg, c4fr y hrg (Or.inr (by simp only [columns, tB6, stride4] at hy ⊢; omega)), G3 y hrg]
    have hrw : ∀ j < 2 ^ 15, rd q6.M (tB6 + j) = (q (2 ^ 15 * 11 + j)).toBitVec := fun j hj => by
      by_cases hj14 : j < stride4
      · rw [c6a j hj14, G5 _ (by simp only [columns]; omega), hCols 22 (by decide) j hj14]; rfl
      · rw [show tB6 + j = tB6 + stride4 + (j - stride4) by simp only [stride4] at hj14 ⊢; omega,
          c6b (j - stride4) (by simp only [stride4] at hj hj14 ⊢; omega),
          G5 _ (by simp only [columns]; omega),
          hCols 23 (by decide) (j - stride4) (by simp only [stride4] at hj hj14 ⊢; omega)]
        rw [show 23 * stride4 + (j - stride4) = 2 ^ 15 * 11 + j by simp only [stride4] at hj14 ⊢; omega]
    have htr : readTrace6 (blkLens leaf4OutSpec.trBlks) (fun u => rd q6.M (tB6 + u)) =
        decode6 planLeaf4_t8 (wsOfQ4 1 q) := by
      let W : ℕ → Word := fun j => (q (2 ^ 15 * 11 + j)).toBitVec
      have hws : wsOfQ4 1 q = (List.range (2 ^ 15)).map W := rfl
      rw [hws, decode6_leaf4_eq W]
      refine readTrace6_congr _ fun j hj => ?_
      have hTot : 6 + lanesOf (blkLens leaf4OutSpec.trBlks) = 27024 := (plan4OutFacts_of_ok plan4OutOk_leaf4).hTot
      exact hrw j (by omega)
    have hsig : sigOf (rd q6.M) sBInner4_4 = sigOfQ4 1 q := by
      refine sigOf_eq_sigAt4 (v := fun a => FK.ofBF64 (q (190 * 2 ^ 11 + (a - sigI4.sg))))
        (W := rd q6.M) (a := sigI4.sg) (b := sBInner4_4) fun t ht' => ?_
      rw [Nat.add_sub_cancel_left, show sBInner4_4 + t = tB6 + (14 * 2 ^ 11 + t) by simp only [sBInner4_4, tB6]; omega,
        hrw (14 * 2 ^ 11 + t) (by omega), show 2 ^ 15 * 11 + (14 * 2 ^ 11 + t) = 190 * 2 ^ 11 + t by omega]
      rfl
    dsimp only [p1]; rw [htr, hsig]
  have hout : (semXIR I (child4OutIR leaf4OutSpec tB6 sBInner4_4) q6).o.toList = witWords (.node c' h p0 p1) := by
    rw [e7, hP1eq, c6o, e5, c4o, e3, e2, e1, hO_s0, hCpTape, hHTape]
    simp only [witWords, List.append_assoc, List.cons_append, List.nil_append]
  rw [hout]
  have hfits0 : p0.Fits := by
    exact Lvm6.Inner4Ary.XDesc.child4_fits_plan Lvm6.Inner4Ary.XDesc.planPure4_ok_fits.1 Lvm6.Inner4Ary.XDesc.planPure4_ok_fits.2 _ _ _
  exact decodeWit_witWords _ ⟨hfits0, Lvm6.Inner4Ary.XDesc.child4_fits_plan Lvm6.Inner4Ary.XDesc.planLeaf4_ok_fits.1 Lvm6.Inner4Ary.XDesc.planLeaf4_ok_fits.2 _ _ _⟩

end Packed674.Unified.Machine
end ScopeUnifiedProjections
