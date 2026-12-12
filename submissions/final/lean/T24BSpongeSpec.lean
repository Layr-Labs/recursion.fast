/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the shape-B sponge
  body at T24, its doom transfer, schedule, multiaffinity and fast twin.

  PR #78's sponge body `SPB.spongeBodyB` runs the two-half link over `contRowsB = rowsH 13 contRows6` (the parent
  child's `B = 4020` transcript blocks). A T24 child has `B = 4159` (`T24N.bT24`), so the final step links over
  `T24B.contRowsB24 = rowsH 13 (contRowsOf 4159)`. Everything else in the body (caller and core at `h = 14`, the
  placement `spSB`, the claims) is the parent's; the parent's link lemmas are generic in the row list.

  * `contRowsB24_bounds`, `contRowsB24_nodup`.
  * `spongeBodyB24`, **`bodySpecB24`**: from doom of `SGoodB24 ∧ R` to doom of "the claims hold ∧ R" (lead 0,
    `εS`), PR #78's `bodySpecB` with the T24 rows (`ksLinkSpecE2H` at `contRowsB24`).
  * `spongeBodyB24_follows` (against the unchanged `spongePartB P17B`), `spongeBodyB24_noCommit`.
  * `spongeBodyB24_ma` (`MAOKB.sponge` at T24).
  * **`tw_spongeBodyB24 : TwinF PhF.dec SPB.spongeBodyB24 T24B.fSpongeBodyBB24`**: R11's fast sponge body (the
    one `VSBcompact24` runs) is the spec's twin.

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24BSponge
import Lvm6VTwBMA
import Lvm6VTwBFast

set_option autoImplicit false

namespace Lvm6.SPB

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V Lvm6.K Lvm6.SP Lvm6.KsH
open Lvm.ASM (εS)
open Finset

theorem contRowsOf24_bounds : ∀ i ∈ V.T24N.contRowsOf V.T24N.bT24, 1 ≤ i ∧ i < 2 ^ 13 := by
  intro i hi
  simp only [V.T24N.contRowsOf, V.T24N.bT24, List.mem_append, List.mem_map, List.mem_range] at hi
  rcases hi with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;> omega

theorem contRowsOf24_nodup : (V.T24N.contRowsOf V.T24N.bT24).Nodup := by
  have e : SP.contRowsP Node.T24.placement24 = V.T24N.contRowsOf V.T24N.bT24 := rfl
  exact e ▸ SP.contRows24_nodup

theorem contRowsB24_bounds : ∀ i ∈ V.T24B.contRowsB24, 1 ≤ i ∧ i < 2 ^ 14 := by
  intro i hi
  simp only [V.T24B.contRowsB24, rowsH, List.mem_append, List.mem_map] at hi
  rcases hi with h | ⟨r, hr, rfl⟩
  · have := contRowsOf24_bounds i h; omega
  · have := contRowsOf24_bounds r hr; omega

theorem contRowsB24_nodup : V.T24B.contRowsB24.Nodup := by
  unfold V.T24B.contRowsB24 rowsH
  refine List.nodup_append.2 ⟨contRowsOf24_nodup, contRowsOf24_nodup.map fun a b h ↦ by simpa using h, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at hb
  obtain ⟨r, hr, rfl⟩ := hb
  have h1 := contRowsOf24_bounds a ha
  have h2 := contRowsOf24_bounds r hr
  omega

/-- The two-half sponge link on the stack over the T24 rows (the third conjunct of `NodeB.R11F.SGoodB24`). -/
def LinkRelB24 (q : Stack) : Prop :=
  Lvm.KG.SpongeLink 14 V.T24B.contRowsB24 (spOfB q) (fun i l ↦ yOfB q l i) (msgH 13 10 (mOfB q) (xOfB q))

/-- **The shape-B sponge body at T24**: PR #78's `spongeBodyB` with the T24 child's link rows. -/
def spongeBodyB24 : VerifierProgram TreeOut :=
  KB.spCaller6Multi 14 >>= fun o ↦ ksLinkProgE2H 13 10 V.T24B.contRowsB24 >>= fun lk ↦ pure (spSB o lk)

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The shape-B sponge body at T24** (PR #78's `bodySpecB` at `contRowsB24`). -/
noncomputable def bodySpecB24 (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec spongeBodyB24 (Doomed C (fun q ↦ NodeB.R11F.SGoodB24 (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ out.Holds 23 (stk q) ∧ R q) hist) εS 0 0 :=
  ((KB.spongeSpecMulti 14 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOfB (stk q))
      (fun q ↦ yOfB (stk q)) (fun q ↦ LinkRelB24 (stk q) ∧ R q) 0 zero_le).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : KB.SpongeShapeB 14 o then
    ((ksLinkSpecE2H hst hcard 13 10 (by norm_num) V.T24B.contRowsB24 contRowsB24_nodup contRowsB24_bounds
        (fun q ↦ spOfB (stk q)) (fun q x l ↦ yOfB (stk q) l x) (fun q ↦ mOfB (stk q))
        (fun q ↦ xOfB (stk q)) (fun q ↦ KB.SpongeClaimsB 14 25 (spOfB (stk q)) (yOfB (stk q)) o ∧ R q)
        (T := 0) zero_le).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lk ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ out.Holds 23 (stk q) ∧ R q) hist)
        (spSB o lk)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claims_of_holdsB hs hd.1 hH).1, (claims_of_holdsB hs hd.1 hH).2, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The T24 sponge body follows the parent's `spongePartB P17B`** (the rows do not change the schedule). -/
theorem spongeBodyB24_follows (L : List V.Lev) : Follows spongeBodyB24 (opsOf L (spongePartB P17B)) := by
  rw [spongePart_P17B, opsOf_append, ← List.append_nil (opsOf L (QK.linkItems 14))]
  exact Follows.bind' (KB.spCaller6Multi_follows L 14 (by norm_num)) fun _ ↦
    Follows.bind' (ksLinkH_follows L 13 10 V.T24B.contRowsB24) fun _ ↦ rfl

/-- **The T24 sponge body commits nothing.** -/
theorem spongeBodyB24_noCommit : Stmt.noCommit spongeBodyB24 := by
  refine QK.nc_of_follows (spongeBodyB24_follows []) ?_
  rw [spongePart_P17B]
  refine QK.ops_nocap [] _ (QK.allS_append ?_ ?_)
  · rw [KB.spItemsB_eq]
    exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
      (QK.allS_append (by simp [QK.AllS, QK.simpleB])
        (QK.allS_append (KB.allS_headB 14)
          (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _) (by simp [QK.AllS, QK.simpleB]))))
  · rw [QK.linkItems_eq]
    exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
      (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _) (by simp [QK.AllS, QK.simpleB]))

end Lvm6.SPB

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring Lvm6.Mb

/-- **The T24 sponge body's claims are multiaffine** (`MAOKB.sponge` at T24; PR #78's `spongeBodyB_ma`). -/
theorem spongeBodyB24_ma :
    RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine P17B.M) SPB.spongeBodyB24 := by
  unfold SPB.spongeBodyB24
  refine RetAll.bind (RetAll.of_forall (fun o ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun lk ↦ ?_) _)
  show ∀ c ∈ (SPB.spSB o lk).claims, c.Multiaffine P17B.M
  intro c hc
  simp only [SPB.spSB, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
  · exact eqClaim_multiaffine _ _ _
  · exact eqClaim_multiaffine _ _ _
  all_goals
    refine IsMA.multiaffine ?_
    dsimp only [SPB.cYB, SPB.cInB, SPB.cMB, SPB.cXB]
    exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

end Lvm6

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset

/-- **R11's fast T24 sponge body is the spec's twin** (PR #78's `tw_spongeBodyB` and `fSpongeBodyBB_eq`). -/
theorem tw_spongeBodyB24 : TwinF PhF.dec SPB.spongeBodyB24 T24B.fSpongeBodyBB24 := by
  have e : T24B.fSpongeBodyBB24 = VF.bind (fSpCaller6Multi 14) fun o =>
      VF.bind (fLinkHalfB 13 10 T24B.contRowsB24) fun lk => VF.pure (spSBF o lk) := by
    simp only [T24B.fSpongeBodyBB24, fSpCaller6MultiB_eq, fLinkHalfBB_eq, spSBFB_eq]
  rw [e]
  unfold SPB.spongeBodyB24
  exact tw_bind (tw_spCaller6Multi 14) fun o => tw_bind (tw_linkHalfB 13 10 T24B.contRowsB24) fun lk =>
    tw_pure (spSBF_dec o lk)

end Lvm6.V
