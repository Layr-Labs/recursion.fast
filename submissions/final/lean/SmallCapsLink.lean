import SmallCapsMap
import Lvm6QltF

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.Q Multiproof.Plan

noncomputable def semanticTrace (ws : List Word) : Trace :=
  toCanonical planP17.length toSigned (decode6 signedPlan ws)

noncomputable def physicalTrace (ws : List Word) : Trace := decode6 signedPlan ws

/-- `kfix_hdrOf6`: `hdrOf6` unfolded, for a variable trace (so that the kernel never unfolds a concrete
trace while matching the definition). -/
theorem kfix_hdrOf6 (tr : Trace) : Lvm6.Q.hdrOf6 tr = (bl (tr.getD 1 dflt).1).drop 32 := rfl

theorem signedHeader (ws : List Word) :
    Lvm6.Q.hdrOf6 (semanticTrace ws) = Lvm6.Q.hdrOf6 (physicalTrace ws) := by
  have h : toSigned 1 = 1 := by
    apply toSigned_outside
    intro o ho
    rw [opensConcrete] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide +kernel
  have hraw : 1 < planP17.length := by rw [rawCount]; decide
  have hs : 1 < (physicalTrace ws).length := by
    unfold physicalTrace
    rw [decode6_length, signedCount]
    decide
  have hc : 1 < (semanticTrace ws).length := by simpa [semanticTrace] using hraw
  have get (tr : Trace) (hi : 1 < tr.length) :
      tr.getD 1 dflt = tr.getD 1 default := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [kfix_hdrOf6, kfix_hdrOf6]
  rw [get _ hc, get _ hs]
  unfold semanticTrace
  rw [toCanonical_at _ _ _ hraw, h]
  rfl

theorem signedChildHeader (vk c : Digest) (ws : List Word) :
    ChildHdr6 vk c (semanticTrace ws) ↔ ChildHdr6 vk c (physicalTrace ws) := by
  unfold ChildHdr6
  rw [signedHeader]


theorem nodeParentEarlier :
    ∀ i < signedPlan.length, ∀ pd sh ht lvl cap,
      (signedPlan.getD i default).k = .node pd sh ht lvl cap → parentEntry opensTabP17 i < i := by
  intro i hi pd sh ht lvl cap e
  obtain ⟨k, o, row, slot, h₀, h₁, h₂, h₃, h₄, ek, el, ep⟩ :=
    signedSites i hi (by rw [e]; rfl)
  have slotPos : slot ≠ 0 := by
    rintro rfl
    rw [ek, openingKind, if_pos rfl] at e
    cases e
  exact (ep slotPos).1

theorem signedStreamSound {lay : Layout6} {ws : List Word} {ctx : Ctx} {M : Mem}
    (hQ : QOk6 signedPlan opensTabP17 lay) (hin : QIn6 signedPlan opensTabP17 lay ws M)
    (hProj : ProjectedLinks signedPlan lay opensTabP17 M)
    (hws : 2 ^ lay.m ≤ ws.length) {N : Nat} (hinj : GInj N)
    (hN : ctx.cells .K ≤ N) (hNs : lay.sb + 2 ^ lay.m ≤ N) {pt : Ptr}
    (h : SegsHold ctx M pt (linkProgram signedPlan opensTabP17 lay pt).2)
    (hA : SegsAssert M pt (linkProgram signedPlan opensTabP17 lay pt).2) :
    let c := Lvm.QSig.digAt M.k lay.cp
    (wordsBytes ws).take (hashedLen6 signedPlan) = tagTrace :: traceBytes (physicalTrace ws) ∧
    LinkOk6 planP17 c (semanticTrace ws) ∧
    PadOkB (wordsBytes ws) (hashedLen6 signedPlan) := by
  obtain ⟨lane, pad⟩ := linkProgram_lanes signedStream (by rw [signedCount]; decide) signedSites
    hQ hin hProj hws hinj hN hNs h hA
  have linked := linkOkMapped_of_laneLinkMapped signedStream lane nodeParentEarlier
  exact ⟨stream_of_laneLinkMapped signedStream (by rw [signedCount]; decide) lane,
    canonical_linked signedScheduleMap linked, pad⟩

end Multiproof.SmallCaps
