-- Wave 1A fast twin proof: `fProg6HB` / `FBH` equals `prog6H` / `F6H`, plus `contRows6H` bounds & nodup.
import Lvm6HeadH
import Lvm6VM2KH

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **The Wave 1A phases at a typed instance map**: `phases6H` with `Whir.whirP`. -/
noncomputable def phasesVH (inst : Hdr → Ty.TyInst6) : Phases :=
  phases6H inst (fun _ cl => Whir.whirP cl)

theorem batchOnly6L_ma (sh : Lvm6.Shape) (sl : List SliceClaim) (cs : List StackClaim6)
    (hcs : ∀ c ∈ cs, c.Multiaffine sh.M) :
    RetAll (fun cl : StackClaim6 => cl.Multiaffine sh.M) (batchOnly6L sh sl cs) := by
  unfold batchOnly6L
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · refine RetAll.bind (RetAll.of_forall (fun _ => ?_) _)
    refine RetAll.bind (RetAll.of_forall (fun lam => ?_) _)
    exact Lvm6.AsmFrob6.batch_multiaffine sh.M lam cs hcs
  · trivial

theorem tw_rest6HB (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk ev (inst x).Ti.Q (inst x).Ti.lay)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (x : Hdr) (c0 : FClaim) (h0 : c0.dec.Multiaffine sh.M) :
    TwinF id (rest6 (phasesVH inst) sh x c0.dec) (fRest6HB inst ev sh x c0) := by
  unfold rest6 batchJ stackedOf phasesVH phases6H treePhaseH1 fRest6HB
  dsimp only
  split_ifs with hs
  · have hrw :
        ((Lvm6.RideH1.rideBodyH1 (inst x).Ti (inst x).pw (inst x).acc SP.contRows6H x.h >>= fun out =>
            pure (⟨⟨[], 0⟩, out.1 :: out.2⟩ : TreeOut)) >>= fun t =>
          pure (⟨⟨[], 0⟩, []⟩ : TreeOut) >>= fun s =>
          pure ([] : List StackClaim6) >>= fun ty =>
          (VerifierProgram.require ([t.slices, s.slices].length + (c0.dec :: (t.claims ++ (s.claims ++ ty))).length ≤ sh.J₀) >>=
            fun _ => batchOnly6L sh [t.slices, s.slices] (c0.dec :: (t.claims ++ (s.claims ++ ty)))) >>=
            fun cl => Whir.whirP cl) =
        (Lvm6.RideH1.rideBodyH1 (inst x).Ti (inst x).pw (inst x).acc SP.contRows6H x.h >>= fun out =>
          VerifierProgram.require (2 + (c0.dec :: out.1 :: out.2).length ≤ sh.J₀) >>= fun _ =>
          Lvm6.AsmFrob6.batchOnly6S sh out.1 (c0.dec :: out.2) >>= fun cl => Whir.whirP cl) := by
      simp only [bind_assoc, pure_bind, List.append_nil, List.length_cons, List.length_nil]
      refine congrArg (Bind.bind _) (funext fun out => ?_)
      refine congrArg (Bind.bind _) (funext fun _ => ?_)
      rw [batchOnly6L_eq_S]
    rw [hrw]
    have htw := Lvm6.RideH1.tw_rideBodyH1 (inst x).Ti (inst x).ok (hlay x) (inst x).pw (hpt x)
      ((inst x).acc.1.map FE2.ofE2) (FE2.ofE2 (inst x).acc.2) SP.contRows6H x.h
    rw [map_toE2_ofE2, FE2.toE2_ofE2] at htw
    have hma := Lvm6.RideH1.rideBodyH1_ma 22 (inst x).Ti (inst x).pw (inst x).acc SP.contRows6H x.h
    refine tw_bindRA htw hma fun r hr => ?_
    refine tw_guard _ _ (by simp) ?_
    have hbatch_tw := Lvm6.V.Frob6.tw_batchOnly6B sh r.1 (c0 :: r.2)
    have hbatch_ma : RetAll (fun cl : StackClaim6 => cl.Multiaffine sh.M)
        (Lvm6.AsmFrob6.batchOnly6S sh r.1.dec ((c0 :: r.2).map FClaim.dec)) := by
      simp only [List.map_cons]
      rw [← batchOnly6L_eq_S sh [] c0.dec r.1.dec (r.2.map FClaim.dec)]
      apply batchOnly6L_ma
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · exact h0
      · rw [hs.1]; exact hr.1
      · rw [hs.1]; exact hr.2 c hc
    refine tw_bindRA (by simpa using hbatch_tw) (by simpa using hbatch_ma) fun cl hcl => ?_
    rw [hM] at hcl
    rw [fWhirB_eq, fWhirH_eq]
    exact tw_whirPw cl.f cl.v (Whir.MA_w₀ cl.dec hcl)
  · intro π tr
    change Option.Rel _ none (replayP VerifierProgram.fail (List.map (NV.val π) tr))
    rw [replayP_fail]
    exact Option.Rel.none

theorem tw_prog6HB (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk ev (inst x).Ti.Q (inst x).Ti.lay)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (x : List UInt8) :
    TwinF id (prog6 (phasesVH inst) sh vk x) (fProg6HB inst ev sh (hdrView sh x)) := by
  unfold prog6 fProg6HB
  rw [fCommit6B_eq]
  exact tw_bindRA (tw_commit6 sh) (commit6_ma sh) fun c0 h0 => tw_rest6HB inst ev hlay hpt sh hM _ c0 h0

/-- **`FBH` is `F6H`** at `Whir.whirP` under `tyLay` and `PhiOk`. -/
theorem FBH_F6H (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (hlay : ∀ x, QD.TyLayOk (inst x).Ti)
    (hpt : ∀ x, PhiOk ev (inst x).Ti.Q (inst x).Ti.lay)
    (sh : Lvm6.Shape) (hM : sh.M = P17.M) (vk : Digest) (π : ByteArray) (acc : List NV) :
    FBH inst ev sh π acc = F6H inst (fun _ cl => Whir.whirP cl) sh vk π acc := by
  unfold FBH F6H prog6H
  rw [replay_eq, ← List.map_reverse, show V.hdrLen (toVH sh) = V.hdrLen (toV sh) from rfl, ← hdrBytes_eq]
  have h := tw_prog6HB inst ev hlay hpt sh hM vk (hdrBytes sh π) π acc.reverse
  unfold phasesVH at h
  revert h
  generalize fProg6HB inst ev sh (hdrView sh (hdrBytes sh π)) π acc.reverse = u
  generalize replayP (prog6 (phases6H inst fun _ cl => Whir.whirP cl) sh vk (hdrBytes sh π)) (acc.reverse.map (NV.val π)) = w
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

end Lvm6.V

namespace Lvm6.SP

/-- The Wave 1A continuation rows lie in `[1, 2^12)` (`Bh = 2,027`). -/
theorem contRows6H_bounds : ∀ i ∈ contRows6H, 1 ≤ i ∧ i < 2 ^ 12 := by
  intro i hi
  simp only [contRows6H, List.mem_append, List.mem_map, List.mem_range] at hi
  rcases hi with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;> omega

/-- The Wave 1A continuation rows are distinct (`Bh = 2,027`). -/
theorem contRows6H_nodup : contRows6H.Nodup := by
  have h1 : ((List.range (2027 - 1)).map (· + 1)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  have h2 : ((List.range 31).map (3471 + 1 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  have h3 : ((List.range 31).map (3936 + 1 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  unfold contRows6H
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro a ha b hb
    simp only [List.mem_map, List.mem_range] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    obtain ⟨y, hy, rfl⟩ := hb
    rcases ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> omega

end Lvm6.SP
