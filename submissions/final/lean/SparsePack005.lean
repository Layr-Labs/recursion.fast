import UnifiedOpening
import SparsePack002

section ScopeUnifiedBatch
set_option autoImplicit false
namespace Packed674.Unified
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

open Lvm6.Inner4Ary.Whir4Ext (grpEpsE_le_ε4 sepInvSpec readScalarInvSpec)

/-- Two slice reductions, one batch scalar and one opening. -/
def batch (gBatch : ℕ) (sl : List SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  e2Sep >>= fun _ =>
  VerifierProgram.readScalar >>= fun _ =>
  ringBody gBatch sl st

noncomputable def batch_spec (gBatch : ℕ) (hg : gBatch ≤ 64)
    (sl : List SliceClaim) (st : List StackClaim6)
    (hsl : sl.length = 2) (hlen : ∀ c ∈ sl, c.pt.length = 22) (hma : ∀ c ∈ st, c.Multiaffine 22)
    (hadm : L0_4 * (st.length + 3) * 2 ^ 11 ≤ epsIBNum4_120 * 2 ^ gBatch) :
    Spec (batch gBatch sl st)
      (fun h => (commits h).length = 1 ∧
        Doomed (ball4) (fun q => (∀ c ∈ sl, c.Holds 22 q) ∧ ∀ c ∈ st, c.Holds 22 q) h)
      (fun out h => (commits h).length = 1 ∧ out.Multiaffine 22 ∧
        Doomed (ball4) (fun q => out.Holds 22 q) h) ε4 0 0 := by
  classical
  let e : ℝ≥0∞ := grpEpsE L0_4 (st.length + 3) gBatch
  have he4 : e ≤ ε4 := grpEpsE_le_ε4 hadm
  have he1 : e < 1 := he4.trans_lt ε4_lt_one
  have hmle : ∀ o, (claimOf6 sl st o).Multiaffine 22 := fun o =>
    (Lvm6.multiaffine_iff_mle 22 _).mpr
      (claimOf6_mle 22 sl st o hlen hsl fun c hc => (Lvm6.multiaffine_iff_mle 22 c).mp (hma c hc))
  let Inv : List Ev → Prop := fun h =>
    (commits h).length = 1 ∧ Doomed (ball4) (fun q => (∀ c ∈ sl, c.Holds 22 q) ∧ ∀ c ∈ st, c.Holds 22 q) h
  have hInv_sample : ∀ h c, Inv h → Inv (h ++ [Ev.sample c]) := fun h c ⟨hl, hd⟩ => by
    have hne : commits h ≠ [] := by intro h0; rw [h0] at hl; simp at hl
    refine ⟨by rw [commits_append_sample]; exact hl, ?_⟩
    intro q hq
    rw [ball4_append hne] at hq
    exact hd q hq
  have hInv_read : ∀ h x, Inv h → Inv (h ++ [Ev.read x]) := fun h x ⟨hl, hd⟩ => by
    have hne : commits h ≠ [] := by intro h0; rw [h0] at hl; simp at hl
    refine ⟨by rw [commits_append_read]; exact hl, ?_⟩
    intro q hq
    rw [ball4_append hne] at hq
    exact hd q hq
  have hreq : ∀ P : Prop, ∀ [Decidable P], NoMoves (VerifierProgram.require P) := by
    intro P _; unfold VerifierProgram.require; split; exact NoMoves.ret (); exact NoMoves.fail
  have hnm : NoMoves (ringBody gBatch sl st) :=
    (noMoves_sampleN 33).bind fun _ => (hreq _).bind fun _ => NoMoves.ret _
  have hesc : ∀ h₀, Inv h₀ → VerifierProgram.escRet
      (fun out h => (commits h).length = 1 ∧ out.Multiaffine 22 ∧
        Doomed (ball4) (fun q => out.Holds 22 q) h) h₀ [] (ringBody gBatch sl st) ≤ e := by
    intro h₀ ⟨hl, hpre⟩
    have hne : commits h₀ ≠ [] := by intro h0; rw [h0] at hl; simp at hl
    obtain ⟨hfin, hcard⟩ := ball4_card h₀
    have hstab : ∀ (p : VerifierProgram StackClaim6) (l : List Ev), commits l = [] →
        VerifierProgram.escRet (fun out h => (commits h).length = 1 ∧ out.Multiaffine 22 ∧
            Doomed (ball4) (fun q => out.Holds 22 q) h) h₀ l p =
          VerifierProgram.escRet (fun out _ => out.Multiaffine 22 ∧
            Doomed (ball4) (fun q => out.Holds 22 q) h₀) h₀ l p := by
      intro p
      induction p with
      | ret out =>
        intro l hcl
        simp only [VerifierProgram.escRet, VerifierProgram.retExp]
        have hcm : (commits (h₀ ++ l)).length = 1 := by rw [commits_app, hcl, List.append_nil]; exact hl
        have hba : ball4 (h₀ ++ l) = ball4 h₀ := ball4_append hne l
        have hiff : ((commits (h₀ ++ l)).length = 1 ∧ out.Multiaffine 22 ∧
            Doomed (ball4) (fun q => out.Holds 22 q) (h₀ ++ l)) ↔
            (out.Multiaffine 22 ∧ Doomed (ball4) (fun q => out.Holds 22 q) h₀) := by
          simp [hcm, Doomed, hba]
        by_cases h1 : out.Multiaffine 22 ∧ Doomed (ball4) (fun q => out.Holds 22 q) h₀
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
      (if Doomed (ball4) (fun q => (claimOf6 sl st (ringOut6 l)).Holds 22 q) h₀ then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) => VerifierProgram.retExp (fun o (_ : List Ev) =>
        @ite _ (o.Multiaffine 22 ∧ Doomed (ball4) (fun q => o.Holds 22 q) h₀)
          (Classical.propDecidable _) (0 : ℝ≥0∞) 1) h []
        ((VerifierProgram.require (powOK gBatch (l.headD 0))).bind fun _ =>
          VerifierProgram.ret (claimOf6 sl st (ringOut6 l)))) = fun l _ => G l := by
      funext l h
      simp only [G, VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp]
    beta_reduce
    rw [hin, retExp_sampleN]
    have hcover : ∀ f : Fin 33 → E, G (List.ofFn f) ≤ ∑ q ∈ hfin.toFinset,
        (if powOK gBatch (f 0) ∧ (claimOf6 sl st (outL (outOf33 f))).Holds 22 q then 1 else 0 : ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G, hhead, ringOut6_ofFn]
      split_ifs with hp hd
      · exact zero_le
      · simp only [Doomed, not_forall, not_not, exists_prop] at hd
        obtain ⟨q, hq, hA⟩ := hd
        refine le_trans ?_ (Finset.single_le_sum (f := fun q => (if powOK gBatch (f 0) ∧
          (claimOf6 sl st (outL (outOf33 f))).Holds 22 q then 1 else 0 : ℝ≥0∞))
          (fun _ _ => zero_le) (hfin.mem_toFinset.2 hq))
        rw [ite_eq_left ⟨hp, hA⟩]
      · exact zero_le
    have hone : ∀ q ∈ ball4 h₀, (univ.filter fun f : Fin 33 → E => powOK gBatch (f 0) ∧
        (claimOf6 sl st (outL (outOf33 f))).Holds 22 q).card ≤
          2 ^ (64 - gBatch) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) := fun q hq =>
      (card_powOK_outOf33_le hg (fun y => (claimOf6 sl st (outL y)).Holds 22 q)).trans
        (Nat.mul_le_mul_left _ (card_bad6_le 22 sl st hsl.le hlen q (hpre q hq)))
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, G (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ f : Fin 33 → E, ∑ q ∈ hfin.toFinset,
            (if powOK gBatch (f 0) ∧ (claimOf6 sl st (outL (outOf33 f))).Holds 22 q then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ q ∈ hfin.toFinset,
            ((univ.filter fun f : Fin 33 → E => powOK gBatch (f 0) ∧
              (claimOf6 sl st (outL (outOf33 f))).Holds 22 q).card : ℝ≥0∞) := by
          rw [Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_boole]
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ∑ _q ∈ hfin.toFinset,
            ((2 ^ (64 - gBatch) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) : ℕ) : ℝ≥0∞) := by
          gcongr with q hq; exact_mod_cast hone q (hfin.mem_toFinset.1 hq)
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 33 * ((L0_4 : ℝ≥0∞) *
            ((2 ^ (64 - gBatch) * (2 ^ 64) ^ 32 * ((st.length + 3) * (2 ^ 128) ^ 32) : ℕ) : ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; gcongr
          rw [← Set.ncard_eq_toFinset_card _ hfin]; exact_mod_cast hcard
      _ = e := escape_arith33 L0_4 (st.length + 3) gBatch hg
  unfold batch
  exact (sepInvSpec Inv hInv_sample).bind' fun _ =>
    (readScalarInvSpec Inv hInv_read he4).bind' fun _ =>
      (Spec.ofNoMove (T := 0) hnm.noMove he1 hesc).mono (fun _ h => h) (fun _ _ h => h) le_rfl (by simp) le_rfl

noncomputable def finish (sl : List SliceClaim) (st : List StackClaim6) : VerifierProgram Bool :=
  batch 17 sl st >>= opening

noncomputable def finish_spec (sl : List SliceClaim) (st : List StackClaim6)
    (hsl : sl.length = 2) (hlen : ∀ c ∈ sl, c.pt.length = 22)
    (hma : ∀ c ∈ st, c.Multiaffine 22) (n : st.length ≤ 128) :
    Spec (finish sl st)
      (fun h => (commits h).length = 1 ∧ Doomed ball4
        (fun q => (∀ c ∈ sl, c.Holds 22 q) ∧ ∀ c ∈ st, c.Holds 22 q) h)
      (fun b _ => b = false) ε4 0 0 := by
  have hadm : L0_4 * (st.length + 3) * 2 ^ 11 ≤ epsIBNum4_120 * 2 ^ 17 := by
    unfold L0_4 epsIBNum4_120
    omega
  refine (batch_spec 17 (by decide) sl st hsl hlen hma hadm).bind' fun cl => ?_
  by_cases hcl : cl.Multiaffine 22
  · exact (opening_spec cl hcl).mono (fun h hp => ⟨hp.1, hp.2.2⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ hp => hcl hp.2.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

end Packed674.Unified
end ScopeUnifiedBatch

section ScopeUnifiedProgram
open LeanVM.Protocol.Compile hiding Proof Bytes Word
namespace Packed674.Unified
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Lvm6.Inner4Ary.Whir4Ext (tree4Leaf sponge4Pure typed4Pure z2Of4)
set_option autoImplicit false

abbrev Reduction := SliceClaim × List StackClaim6

def slices (t s : Reduction) := [extendSlice true t.1, extendSlice false s.1]

def claims (c0 : List StackClaim6) (t s : Reduction) (ty : List StackClaim6) :=
  c0 ++ t.2.map (extendClaim 21 true) ++ (s.2 ++ ty).map (extendClaim 21 false)

/-- The high half contains the fresh data tree. The low half verifies
    the two signed children supplied in the checkpoint. -/
noncomputable def reductions (x y : Hdr4) (c0 : List StackClaim6) : VerifierProgram Bool :=
  tree4Leaf y >>= fun t =>
  sponge4Pure true x >>= fun s =>
  typed4Pure true x >>= fun ty =>
  finish (slices t s) (claims c0 t s ty)

noncomputable def program (x y : Hdr4) : VerifierProgram Bool :=
  commit4 194 >>= reductions x y

end Packed674.Unified
end ScopeUnifiedProgram
