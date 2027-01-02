import Child76Arithmetic
import ExtractChild76Num
set_option autoImplicit false
namespace Packed674.ExtractChild76
open Lvm6
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal
open Lvm6.Inner4Ary.Whir4Ext (ε4 ε4_lt_one)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Packed674.Unified (batch L0_4)
open Trial.Entry.Child76.Refine (weight MA_weight openingHigh finishHigh)
open Trial.Ladder (initial lastStd)
open Lvm6.Inner4Ary.Whir4Ext (grpEpsE_le_ε4 sepInvSpec readScalarInvSpec OpenSem4 lad4SpecUStd)
open private Trial.Ladder.initial_ok_120 Trial.Ladder.lastStd_ok_120 from Cantor
def OpeningEvidence (cl : StackClaim6) (h : List Ev) : Prop :=
  ∃ N₀, (commits (h.take N₀)).length = 1 ∧
    (openingHigh cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSem4 initial lastStd (weight cl) cl.2
      (373500 - 7) (commits h) (h.drop N₀)
noncomputable def opening_evidence (cl : StackClaim6) :
    Spec (openingHigh cl) (fun h => (commits h).length = 1)
      (fun b h => b = true → OpeningEvidence cl h) ε4 0 0 := by
  refine Spec.atLen fun N => ?_
  have hR : ∀ h₀ l b, ((commits h₀).length = initial.i + 1 ∧ h₀.length = N) →
      (openingHigh cl).Reach h₀ l → (openingHigh cl).after l = some (.ret b) →
      (openingHigh cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun h₀ l b hp _ ha => by
      refine ⟨by rw [← hp.2]; simpa using ha, ?_⟩
      have hi : initial.i + 1 = 1 := rfl
      rw [← hp.2]; simpa [hi] using hp.1
  exact ((lad4SpecUStd initial lastStd (373500 - 7) Trial.Ladder.initial_ok_120 Trial.Ladder.lastStd_ok_120 rfl
      (weight cl) cl.2 N).traceAnd
    (fun b h => (openingHigh cl).after (h.drop N) = some (.ret b) ∧ (commits (h.take N)).length = 1) hR).mono
    (fun _ hp => hp) (fun b h hp hb => ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl
noncomputable def batch_evidence (gBatch : ℕ) (hg : gBatch ≤ 64)
    (sl : List SliceClaim) (st : List StackClaim6)
    (hsl : sl.length = 2) (hlen : ∀ c ∈ sl, c.pt.length = 22) (hma : ∀ c ∈ st, c.Multiaffine 22)
    (hadm : L0_4 * (st.length + 3) * 2 ^ 11 ≤ epsIBNum4_120 * 2 ^ gBatch) :
    Spec (Packed674.Unified.batch gBatch sl st)
      (fun h => (commits h).length = 1)
      (fun out h => (commits h).length = 1 ∧ out.Multiaffine 22 ∧
        ∀ q ∈ ball4 h, out.Holds 22 q → (∀ c ∈ sl, c.Holds 22 q) ∧ ∀ c ∈ st, c.Holds 22 q) ε4 0 0 := by
  classical
  let e : ℝ≥0∞ := grpEpsE L0_4 (st.length + 3) gBatch
  have he4 : e ≤ ε4 := grpEpsE_le_ε4 hadm
  have he1 : e < 1 := he4.trans_lt ε4_lt_one
  have hmle : ∀ o, (claimOf6 sl st o).Multiaffine 22 := fun o =>
    (Lvm6.multiaffine_iff_mle 22 _).mpr
      (claimOf6_mle 22 sl st o hlen hsl fun c hc => (Lvm6.multiaffine_iff_mle 22 c).mp (hma c hc))
  let Inv : List Ev → Prop := fun h => (commits h).length = 1
  have hInv_sample : ∀ h c, Inv h → Inv (h ++ [Ev.sample c]) := fun h c hl => by
    change (commits (h ++ [Ev.sample c])).length = 1; rw [commits_append_sample]; exact hl
  have hInv_read : ∀ h x, Inv h → Inv (h ++ [Ev.read x]) := fun h x hl => by
    change (commits (h ++ [Ev.read x])).length = 1; rw [commits_append_read]; exact hl
  have hreq : ∀ P : Prop, ∀ [Decidable P], NoMoves (VerifierProgram.require P) := by
    intro P _; unfold VerifierProgram.require; split; exact NoMoves.ret (); exact NoMoves.fail
  have hnm : NoMoves (ringBody gBatch sl st) :=
    (noMoves_sampleN 33).bind fun _ => (hreq _).bind fun _ => NoMoves.ret _
  let Tie : List Ev → StackClaim6 → Prop := fun h out =>
    ∀ q ∈ ball4 h, out.Holds 22 q → (∀ c ∈ sl, c.Holds 22 q) ∧ ∀ c ∈ st, c.Holds 22 q
  have hesc : ∀ h₀, Inv h₀ → VerifierProgram.escRet
      (fun out h => (commits h).length = 1 ∧ out.Multiaffine 22 ∧ Tie h out) h₀ [] (ringBody gBatch sl st) ≤ e := by
    intro h₀ hl
    have hl' : (commits h₀).length = 1 := hl
    have hne : commits h₀ ≠ [] := by intro h0; rw [h0] at hl'; simp at hl'
    obtain ⟨hfin, hcard⟩ := ball4_card h₀
    have hstab : ∀ (p : VerifierProgram StackClaim6) (l : List Ev), commits l = [] →
        VerifierProgram.escRet (fun out h => (commits h).length = 1 ∧ out.Multiaffine 22 ∧ Tie h out) h₀ l p =
          VerifierProgram.escRet (fun out _ => out.Multiaffine 22 ∧ Tie h₀ out) h₀ l p := by
      intro p
      induction p with
      | ret out =>
        intro l hcl
        simp only [VerifierProgram.escRet, VerifierProgram.retExp]
        have hcm : (commits (h₀ ++ l)).length = 1 := by rw [commits_app, hcl, List.append_nil]; exact hl
        have hba : ball4 (h₀ ++ l) = ball4 h₀ := ball4_append hne l
        have hiff : ((commits (h₀ ++ l)).length = 1 ∧ out.Multiaffine 22 ∧ Tie (h₀ ++ l) out) ↔
            (out.Multiaffine 22 ∧ Tie h₀ out) := by simp [hcm, Tie, hba]
        by_cases h1 : out.Multiaffine 22 ∧ Tie h₀ out
        · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]
        · rw [ite_eq_right (fun hx => h1 (hiff.mp hx)), ite_eq_right h1]
      | fail => intros; simp [VerifierProgram.escRet, VerifierProgram.retExp]
      | read _ _ => intros; simp [VerifierProgram.escRet, VerifierProgram.retExp]
      | grind _ _ _ => intros; simp [VerifierProgram.escRet, VerifierProgram.retExp]
      | commit _ _ _ _ => intros; simp [VerifierProgram.escRet, VerifierProgram.retExp]
      | sample k ih =>
        intro l hcl
        simp only [VerifierProgram.escRet, VerifierProgram.retExp]
        congr 1; refine Finset.sum_congr rfl fun c _ => ih c _ (by rw [commits_append_sample, hcl])
      | query i ps k ih =>
        intro l hcl
        simp only [VerifierProgram.escRet, VerifierProgram.retExp]
        split
        · exact ih _ _ (by rw [commits_append_query, hcl])
        · rfl
    rw [hstab _ [] rfl]
    unfold VerifierProgram.escRet
    rw [show ringBody gBatch sl st = (VerifierProgram.sampleChallenges 33).bind
        (fun cs => (VerifierProgram.require (powOK gBatch (cs.headD 0))).bind fun _ =>
          VerifierProgram.ret (claimOf6 sl st (ringOut6 cs))) from rfl, retExp_bind]
    let G : List E → ℝ≥0∞ := fun l => if powOK gBatch (l.headD 0) then
      (if Tie h₀ (claimOf6 sl st (ringOut6 l)) then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) => VerifierProgram.retExp (fun o (_ : List Ev) =>
        @ite _ (o.Multiaffine 22 ∧ Tie h₀ o) (Classical.propDecidable _) (0 : ℝ≥0∞) 1) h []
        ((VerifierProgram.require (powOK gBatch (l.headD 0))).bind fun _ =>
          VerifierProgram.ret (claimOf6 sl st (ringOut6 l)))) = fun l _ => G l := by
      funext l h
      simp only [G, VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp]
    beta_reduce
    rw [hin, retExp_sampleN]
    let badBall := hfin.toFinset.filter fun q => ¬ ((∀ c ∈ sl, c.Holds 22 q) ∧ ∀ c ∈ st, c.Holds 22 q)
    have hcover : ∀ f : Fin 33 → E, G (List.ofFn f) ≤ ∑ q ∈ badBall,
        (if powOK gBatch (f 0) ∧ (claimOf6 sl st (outL (outOf33 f))).Holds 22 q then 1 else 0 : ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G, hhead, ringOut6_ofFn]
      split_ifs with hp ht
      · exact zero_le
      · simp only [Tie, not_forall] at ht
        obtain ⟨q, hq, hA, hnot⟩ := ht
        refine le_trans ?_ (Finset.single_le_sum (f := fun q => (if powOK gBatch (f 0) ∧
          (claimOf6 sl st (outL (outOf33 f))).Holds 22 q then 1 else 0 : ℝ≥0∞))
          (fun _ _ => zero_le) (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.2 hq, hnot⟩))
        rw [ite_eq_left ⟨hp, hA⟩]
      · exact zero_le
    have hone : ∀ q ∈ badBall, (univ.filter fun f : Fin 33 → E => powOK gBatch (f 0) ∧
        (claimOf6 sl st (outL (outOf33 f))).Holds 22 q).card ≤
          2 ^ (64 - gBatch) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) := fun q hq =>
      (card_powOK_outOf33_le hg (fun y => (claimOf6 sl st (outL y)).Holds 22 q)).trans
        (Nat.mul_le_mul_left _ (card_bad6_le 22 sl st hsl.le hlen q (Finset.mem_filter.mp hq).2))
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, G (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, ∑ q ∈ badBall,
            (if powOK gBatch (f 0) ∧ (claimOf6 sl st (outL (outOf33 f))).Holds 22 q then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ q ∈ badBall,
            ((univ.filter fun f : Fin 33 → E => powOK gBatch (f 0) ∧
              (claimOf6 sl st (outL (outOf33 f))).Holds 22 q).card : ℝ≥0∞) := by
          rw [Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_boole]
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ _q ∈ badBall,
            ((2 ^ (64 - gBatch) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) : ℕ) : ℝ≥0∞) := by
          gcongr with q hq; exact_mod_cast hone q hq
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ((L0_4 : ℝ≥0∞) *
            ((2 ^ (64 - gBatch) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) : ℕ) : ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; gcongr
          have hsub : badBall.card ≤ hfin.toFinset.card := Finset.card_filter_le _ _
          rw [← Set.ncard_eq_toFinset_card _ hfin] at hsub
          exact_mod_cast hsub.trans hcard
      _ = e := escape_arith33 L0_4 (st.length + 3) gBatch hg
  unfold Packed674.Unified.batch
  exact (sepInvSpec Inv hInv_sample).bind' fun _ =>
    (readScalarInvSpec Inv hInv_read he4).bind' fun _ =>
      (Spec.ofNoMove (T := 0) hnm.noMove he1 hesc).mono (fun _ h => h) (fun _ _ h => h) le_rfl (by simp) le_rfl
noncomputable def opening_spec (cl : StackClaim6) (hcl : cl.Multiaffine 22) :
    Spec (openingHigh cl)
      (fun h => (commits h).length = 1 ∧ Doomed (ball4) (fun q => cl.Holds 22 q) h)
      (fun b _ => b = false) ε4 0 0 := by
  have hw : initial.WOK (weight cl) := ⟨rfl, MA_weight cl hcl⟩
  refine (Trial.Ladder.openingSpec (weight cl) hw cl.2).mono
    (fun h ⟨hl, hd⟩ => ⟨hl, ?_⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  intro U hU hag _ hden
  have hmem : dec4 U ∈ ball4 h :=
    ⟨U, (mem_tupleList _ _ _ _ U).mpr ⟨hU, hag⟩, rfl⟩
  exact hd (dec4 U) hmem (hhold4 cl (commits h) U hU hag hden)
noncomputable def finish_spec (sl : List SliceClaim) (st : List StackClaim6)
    (hsl : sl.length = 2) (hlen : ∀ c ∈ sl, c.pt.length = 22)
    (hma : ∀ c ∈ st, c.Multiaffine 22) (n : st.length ≤ 128) :
    Spec (finishHigh sl st)
      (fun h => (commits h).length = 1 ∧ Doomed ball4
        (fun q => (∀ c ∈ sl, c.Holds 22 q) ∧ ∀ c ∈ st, c.Holds 22 q) h)
      (fun b _ => b = false) ε4 0 0 := by
  have hadm : L0_4 * (st.length + 3) * 2 ^ 11 ≤ epsIBNum4_120 * 2 ^ 17 := by
    unfold L0_4 epsIBNum4_120
    omega
  refine (((batch_evidence 17 (by decide) sl st hsl hlen hma hadm).mono
    (fun _ h => h.1) (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
    (fun _ h => Doomed ball4 (fun q => (∀ c ∈ sl, c.Holds 22 q) ∧ ∀ c ∈ st, c.Holds 22 q) h)
    (fun h l _ ⟨hl,hd⟩ _ _ => by
      have ne : commits h ≠ [] := by intro he; rw [he] at hl; simp at hl
      unfold Doomed
      rw [ball4_append ne]
      exact hd)).bind' fun cl => ?_
  by_cases hcl : cl.Multiaffine 22
  · exact (opening_spec cl hcl).mono (fun _ ⟨⟨hl,_,tie⟩,hd⟩ => ⟨hl,fun q hq h => hd q hq (tie q hq h)⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ hp => hcl hp.1.2.1) (fun _ _ h => h) le_rfl le_rfl le_rfl
end Packed674.ExtractChild76
