import G3RReplay
import G3RTreeBridge

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000

namespace Lvm6.V.T24N

open RecursionFast Lvm Lvm.Replay LeanVM.Parameters Lvm6.Ty
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V.T24
open Lvm6.Node.T24 (placement24 tiOfLM24 staticOkT24_sound placeRingOf)
open Lvm6.Ring LeanVM.Protocol.Verifier

/-- The four claim-level facts that the fast opening consumes, in their existing `RetAll` form. -/
structure MAOK24 (inst : Inst24) : Prop where
  commit : ∀ sh, RetAll (fun c : StackClaim6 ↦ c.Multiaffine sh.M) (commit6 sh)
  tree : ∀ sh x, RetAll (fun t : TreeOut ↦ ∀ c ∈ t.claims, c.Multiaffine sh.M) (treeProgS24 sh x)
  sponge : ∀ sh, RetAll (fun t : TreeOut ↦ ∀ c ∈ t.claims, c.Multiaffine sh.M) (spongePhase24 sh)
  typed : ∀ sh x, RetAll (fun ty : List StackClaim6 ↦ ∀ c ∈ ty, c.Multiaffine sh.M)
    (typedPhase24 sh (inst x).1 (inst x).2.1 (inst x).2.2)
  ring : ∀ sh sl st, (∀ c ∈ st, c.Multiaffine sh.M) →
    RetAll (fun c : StackClaim6 ↦ c.Multiaffine sh.M) (ringPhase24 sh sl st)

theorem treeProgS24_ma (sh : Lvm6.Shape) (x : Hdr) :
    RetAll (fun t : TreeOut ↦ ∀ c ∈ t.claims, c.Multiaffine sh.M) (treeProgS24 sh x) := by
  unfold treeProgS24
  split
  · refine RetAll.bind (RetAll.of_forall (fun out ↦ ?_) _)
    exact eqClaims_multiaffine sh.M (treeCols24 (sh.logN + 1) x.h out.v)
  · trivial

theorem spongePhase24_ma (sh : Lvm6.Shape) :
    RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine sh.M) (spongePhase24 sh) := by
  unfold spongePhase24
  split
  · unfold SP.spongeBodyP
    refine RetAll.bind (RetAll.of_forall (fun o ↦ ?_) _)
    refine RetAll.bind (RetAll.of_forall (fun lk ↦ ?_) _)
    show ∀ c ∈ (SP.spSP placement24 o lk).claims, c.Multiaffine sh.M
    intro c hc
    simp only [SP.spSP, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
    · exact eqClaim_multiaffine _ _ _
    · exact eqClaim_multiaffine _ _ _
    all_goals
      refine IsMA.multiaffine ?_
      dsimp only [SP.cYP, SP.cInP, SP.cMP, SP.cXP]
      exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  · trivial

theorem typedPhase24_ma (sh : Lvm6.Shape) (Ti : TInst6) (pw : ℕ → FK) (acc : List E2 × E2) :
    RetAll (fun out : List StackClaim6 ↦ ∀ c ∈ out, c.Multiaffine sh.M) (typedPhase24 sh Ti pw acc) := by
  unfold typedPhase24
  split
  · refine RetAll.bind (RetAll.mono (fun out hout ↦ ?_) (typedProgE_ma Ti L6 pw acc))
    show ∀ c ∈ out.1.map (recClaimG 18 T24.recOff24) ++ out.2, c.Multiaffine sh.M
    intro c hc
    simp only [List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩ | hc
    · exact (isMA_above ⟨18, T24.recOff24⟩ (hout.1 c' hc') sh.M).multiaffine
    · exact (hout.2 c hc sh.M).multiaffine
  · trivial

theorem claimOf24_mle (M : ℕ) (sl : List SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) (hlen : ∀ c ∈ sl, c.pt.length = M)
    (h2 : sl.length = 2) (hst : ∀ c ∈ st, Claim.Mle M c) : Claim.Mle M (claimOf24 sl st o) := by
  have h0 : sl.getD 0 ⟨[], 0⟩ ∈ sl := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have h1 : sl.getD 1 ⟨[], 0⟩ ∈ sl := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  refine mle_batch M _ _ fun c hc ↦ ?_
  simp only [placeRingOf, List.append_assoc, List.cons_append, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | rfl | hc | rfl | hc
  · exact hst c (List.mem_of_mem_take hc)
  · exact ringOf_mle M _ (hlen _ h0) _ _
  · exact hst c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
  · exact ringOf_mle M _ (hlen _ h1) _ _
  · exact hst c (List.mem_of_mem_drop hc)

theorem ringPhase24_ma (sh : Lvm6.Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hst : ∀ c ∈ st, c.Multiaffine sh.M) :
    RetAll (fun c : StackClaim6 ↦ c.Multiaffine sh.M) (ringPhase24 sh sl st) := by
  have hm : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc ↦ (multiaffine_iff_mle sh.M c).mp (hst c hc)
  unfold ringPhase24
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · rename_i hok
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ ↦ ?_) _
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ ↦ ?_) _
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun cs ↦ ?_) _
    refine RetAll.bind ?_
    split
    · exact (multiaffine_iff_mle sh.M _).mpr (claimOf24_mle sh.M sl st _ hok.2.2.1 hok.2.2.2 hm)
    · trivial
  · trivial

theorem maok24 (inst : Inst24) : MAOK24 inst where
  commit := commit6_ma
  tree := treeProgS24_ma
  sponge := spongePhase24_ma
  typed := fun sh x ↦ typedPhase24_ma sh (inst x).1 (inst x).2.1 (inst x).2.2
  ring := ringPhase24_ma

theorem tw_treePh24 (sh : Lvm6.Shape) (x : Hdr) : TwinF PhF.dec (treeProgS24 sh x) (fTreePh24 sh x) := by
  have h := tw_bind (f := pure) (fg := fun t => VF.pure (treePhF t)) (tw_treeProgS24 sh x)
    (fun t => tw_pure (treePhF_dec t))
  intro π tr
  have h' := h π tr
  rwa [show (treeProgS24 sh x >>= pure) = treeProgS24 sh x from VerifierProgram.bind_ret _] at h'

theorem tw_rest24N (inst : Inst24) (P : PT) (sh : Lvm6.Shape) (hM : sh.M = P17.M) (x : Hdr)
    (hok : (inst x).1.Ok) (hlay : QD.TyLayOk (inst x).1) (hpt : PhiOk P.eval (inst x).1.Q (inst x).1.lay)
    (hreg : regsOkB (inst x).1 = true) (hMA : MAOK24 inst)
    (c0 : FClaim) (h0 : c0.dec.Multiaffine sh.M) :
    TwinF id (rest6 (phases24 inst) sh x c0.dec) (fRest24N inst P sh x c0) := by
  unfold rest6 fRest24N phases24
  refine tw_bindRA (tw_treePh24 sh x) (hMA.tree sh x) fun t ht ↦ ?_
  refine tw_bindRA (tw_spongePhase24N sh) (hMA.sponge sh) fun s hs ↦ ?_
  refine tw_bindRA (tw_typedPhase24 sh _ _ _ hok hlay hreg hpt) (hMA.typed sh x) fun ty hty ↦ ?_
  rw [stacked_dec]
  unfold batchJ
  refine (congrArg (fun p => TwinF id p _) (VerifierProgram.bind_assoc _ _ _)).mpr ?_
  refine tw_guard _ _ ?_ ?_
  · rw [decide_eq_true_iff, List.length_map]; exact Iff.rfl
  have hst : ∀ c ∈ (c0 :: (t.2 ++ (s.2 ++ ty))).map FClaim.dec, c.Multiaffine sh.M := by
    intro c hc
    simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc | hc
    · exact h0
    · exact ht c hc
    · exact hs c hc
    · exact hty c hc
  refine tw_bindRA (tw_ringPhase24 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty))))
    (hMA.ring sh _ _ hst) fun cl hcl ↦ ?_
  rw [hM] at hcl
  exact tw_whirPw cl.f cl.v (Whir.MA_w₀ cl.dec hcl)

/-- The fast decision returns the logical replay verdict and consumes the same transcript. -/
theorem F24N_eq_replay (inst : Inst24) (P : PT) (sh : Lvm6.Shape) (hM : sh.M = P17.M)
    (hok : ∀ x, (inst x).1.Ok) (hlay : ∀ x, QD.TyLayOk (inst x).1)
    (hpt : ∀ x, PhiOk P.eval (inst x).1.Q (inst x).1.lay)
    (hreg : ∀ x, regsOkB (inst x).1 = true) (hMA : MAOK24 inst) (vk : Digest)
    (π : ByteArray) (acc : List NV) :
    F24N inst P sh π acc = replay (prog6 (phases24 inst) sh vk (hdrBytes sh π)) (acc.map (NV.val π)).reverse := by
  let x := hdrView sh (hdrBytes sh π)
  have htwin : TwinF id (prog6 (phases24 inst) sh vk (hdrBytes sh π))
      (VF.bind (fCommit6 sh) fun c0 ↦ fRest24N inst P sh x c0) :=
    tw_bindRA (tw_commit6 sh) (hMA.commit sh) fun c0 hc ↦
      tw_rest24N inst P sh hM x (hok x) (hlay x) (hpt x) (hreg x) hMA c0 hc
  unfold F24N
  rw [replay_eq, ← List.map_reverse]
  have h := htwin π acc.reverse
  revert h
  generalize (VF.bind (fCommit6 sh) fun c0 ↦ fRest24N inst P sh (hdrView sh (hdrBytes sh π)) c0) π acc.reverse = u
  generalize replayP (prog6 (phases24 inst) sh vk (hdrBytes sh π)) (acc.reverse.map (NV.val π)) = w
  intro h
  cases h with
  | none => rfl
  | some h =>
    obtain ⟨hb, hrest⟩ := h
    rename_i b a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    simp only [id] at hb hrest
    subst hb hrest
    cases b2 <;> rfl

/-- The executable verifier refines the logical scheme at the actual T24 schedule. -/
theorem nativeRefines24 (Ti : TInst6) (P : PT) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (hpt : PhiOk P.eval Ti.Q Ti.lay) (hreg : regsOkB Ti = true) (hMA : MAOK24 (instN Ti))
    (vk c : Digest) (π : RecursionFast.Proof) (L : Log)
    (h : (VSc24N Ti P vk c π).runLog L = some true) :
    ((schemeP shV24 vk (prog6 (phases24 (instN Ti)) P17T24 vk)).V c π).runLog L = some true := by
  have hF (bytes acc) : F24N (instN Ti) P P17T24 bytes acc =
      (fun x tr ↦ replay (prog6 (phases24 (instN Ti)) P17T24 vk x) tr.reverse)
        ((bl bytes).take (hdrLen shV24)) (acc.map (NV.val bytes)) := by
    rw [F24N_eq_replay (instN Ti) P P17T24 rfl (fun _ ↦ hok) (fun _ ↦ hlay) (fun _ ↦ hpt) (fun _ ↦ hreg) hMA vk,
      hdrBytes_eq]
    rfl
  unfold VSc24N at h
  rw [VS6_refines shV24 vk (fun x tr ↦ replay (prog6 (phases24 (instN Ti)) P17T24 vk x) tr.reverse) _ hF] at h
  exact replay_refines shV24 vk _ L c π h

/-- End-to-end executable replay of the deployed step guard, including the existing opening. -/
theorem nativeRefines24_of_guard (lay : Lvm.Typed.Lay) (pm : Lvm.Loop.Program × List Lvm.M3.Tab) (P : PT)
    (hg : staticOkT24 (tiOfLM24 lay pm) P = true) (vk c : Digest) (π : RecursionFast.Proof) (L : Log)
    (h : (VSc24N (tiOfLM24 lay pm) P vk c π).runLog L = some true) :
    ((schemeP shV24 vk (prog6 (phases24 (instN (tiOfLM24 lay pm))) P17T24 vk)).V c π).runLog L = some true := by
  have hg' := staticOkT24_sound lay pm P hg
  exact nativeRefines24 _ P ⟨hg'.layout, hg'.one⟩ hg'.tyLay (phiChk_ok hg'.layout hg'.phi)
    hg'.regs (maok24 _) vk c π L h

end Lvm6.V.T24N
