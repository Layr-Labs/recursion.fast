-- New for H6 (shape B, helper L1d): the per-copy facts of a good shape-B stack on copy `t`'s P17 view: the empty
-- mini-bus instance (`m3_nil`), `ReaddOk` from the pointer relation `PtrB` (`readdView`), the view of the candidate's
-- stack, and the child readers (`childB q (14 + t) = childOf6 trOfS σOfS (viewB t q)`).
import Lvm6PhBTabRead
import Lvm6NodeFinal
import Lvm6CertRead
import Lvm6XBOut

/-!
# Per-copy facts on the view

* `m3_nil`: `M3Holds` of the instance with no tables (so `{Ti with mbT := []}` carries a copy's wiring relation as a
  `TGoodE`).
* **`readdView`**: under the guards (`staticOk6 base6`, `capInB`), copy `t`'s wiring relation on `viewB t q` and the
  pointer relation `PtrB` of the B stack's pair give `ReaddOk` of copy `t`'s memory.
* `view_sOfB`: `viewB t (sOfB (toPairB q)) = viewB t q`.
* **`childB_view`**: `childB q (14 + t) = childOf6 trOfS σOfS (viewB t q)`.
-/

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast Lvm Lvm.M3 LeanVM.Protocol LeanVM.Parameters Lvm6.Node.Mb Lvm6.Ty Lvm6.PhBTab
open Lvm6.Node.Dep (mbPar6 progR)
open Lvm6.Node.Asm (comCell_main6 stream_cell6)
open Lvm6.QD (pwOf)
open Lvm.Typed (ReaddOk memOf)
open Lvm6.Node (memTi)

attribute [local irreducible] seedBlocks6 capTaus6 capRegs6

/-- **No tables, no constraint.** -/
theorem m3_nil (L : Lay) (h : ∀ t ∈ ([] : List Tab), t.τ ≤ L.μ) (q : Column (inst L [] h).μ) :
    M3Holds (inst L [] h) () q := by
  refine ⟨fun j => j.elim0, ?_, fun j => j.elim0, ?_, ?_⟩
  · simp [M3Instance.Balanced, M3Instance.tuples, M3Instance.flushTuples, M3Instance.boundaryTuples]
  · simp [M3Instance.PublicLinesHold]
  · simp [M3Instance.aux]

theorem m3_nil' (L : Lay) (ts : List Tab) (hts : ts = []) (h : ∀ t ∈ ts, t.τ ≤ L.μ) (q : Column (inst L ts h).μ) :
    M3Holds (inst L ts h) () q := by
  subst hts; exact m3_nil L h q

/-- A typed instance without mini-bus tables. -/
def noMb (Ti : TInst6) : TInst6 := { Ti with mbT := [] }

theorem noMb_τ (Ti : TInst6) (L : Lay) : ∀ t ∈ (noMb Ti).mbT, t.τ ≤ L.μ := fun _ h ↦ by simp [noMb] at h

/-- **A wiring relation is a `TGoodE` of the table-free instance.** -/
theorem tgoodE_noMb (Ti : TInst6) (pw : ℕ → FK) (p : Column L6.nuMain × Column L6.nuRec)
    (hW : WiringRelE Ti.Q Ti.lay (Ti.zOf L6 pw p.1 p.2)) : TGoodE (noMb Ti) L6 (noMb_τ Ti L6) pw p :=
  ⟨hW, m3_nil' L6 (noMb Ti).mbT rfl _ _⟩

theorem nonReadd_noMb (Ti : TInst6) (pw : ℕ → FK) (p : Column L6.nuMain × Column L6.nuRec)
    (hwf : Ti.Q.wf = true) (htw : Ti.Q.twinsOk = true) (hE3 : NoE3 Ti.Q Ti.lay) (hok : Ti.Ok)
    (hW : WiringRelE Ti.Q Ti.lay (Ti.zOf L6 pw p.1 p.2)) :
    Lvm6.Node.Asm.NonReaddHolds Ti.Q (memOf Ti.lay (Ti.zOf L6 pw p.1 p.2)) :=
  Lvm6.Node.Asm.nonReadd_of_tgoodE (noMb Ti) L6 (noMb_τ _ _) pw p hwf htw hE3 hok (tgoodE_noMb Ti pw p hW)

/-- **`ReaddOk` of copy `t`'s memory** from its wiring relation and the pointer relation `PtrB`. -/
theorem readdView (hB : V.staticOk6 V.base6 = true) (hG : capInB = true) {t : ℕ} (ht : t < 2) (pw : ℕ → FK)
    (q : Stack) (hW : WiringRelE V.base6.Ti.Q V.base6.Ti.lay
      (V.base6.Ti.zOf L6 pw (toPair (viewB t q)).1 (toPair (viewB t q)).2))
    (hM : PtrB (toPairB q)) :
    ReaddOk V.base6.Ti.Q (memTi V.base6.Ti L6 pw (toPair (viewB t q))) := by
  have hS := V.staticOk6_ok hB
  have hok : V.base6.Ti.Ok := ⟨hS.lay, hS.one⟩
  have hA := hS.asm
  refine Lvm6.Node.Asm.readdOk_of_chk6 V.base6.Ti L6 pw (toPair (viewB t q)).1 (toPair (viewB t q)).2 P6 wa6 wv6
    base6_mbT hA.readd (hbus_view hG ht q hM) ?_
    (nonReadd_noMb V.base6.Ti pw (toPair (viewB t q)) hS.node.grd.wf hS.node.grd.twinsOk hS.node.grd.noE3 hok hW)
  intro i hi x' hx'
  have hs : seedBlocks6[i] < 2 ^ 14 := mbStatic6.seedLt _ (List.getElem_mem hi)
  have hj : 2 ^ mbBlk6 * seedBlocks6[i] + x' < 2 ^ 18 := by simp only [mbBlk6] at hx' ⊢; omega
  have e1 : P6.sb + 2 ^ mbBlk6 * seedBlocks6[i] + 1 * x' =
      Lvm6.Node.Dep.sbC + (2 ^ mbBlk6 * seedBlocks6[i] + x') := by
    show Lvm6.Node.Dep.sbC + _ + _ = _; omega
  refine ⟨by rw [e1]; have := hA.streamIn; omega, ?_⟩
  have hsc := stream_cell6 hB pw (viewB t q) hj
  rw [← e1] at hsc
  have hcm := comCell_main6 (viewB t q) (n := QD.streamIdx (2 ^ mbBlk6 * seedBlocks6[i]) + x')
    (by simp only [QD.streamIdx, QD.recSlot, mbBlk6] at hj ⊢; omega)
  have e2 : QD.streamIdx (2 ^ mbBlk6 * seedBlocks6[i] + x') = QD.streamIdx (2 ^ mbBlk6 * seedBlocks6[i]) + x' := by
    simp only [QD.streamIdx]; omega
  unfold Lvm6.Node.Asm.stW at hsc
  rw [e2, ← hcm] at hsc
  exact hsc

/-! ## The view of the candidate's stack -/

theorem vB_lt {t w i : ℕ} (ht : t < 2) (h : vB t w = some i) : i < 2 ^ 23 := by
  have := relW_lt (y := w) ht
  rw [h, Option.getD_some] at this
  exact this

theorem elim_congr {o : Option ℕ} {f g : ℕ → K} (h : ∀ i, o = some i → f i = g i) : o.elim 0 f = o.elim 0 g := by
  cases o with
  | none => rfl
  | some i => exact h i rfl

theorem view_sOfB {t : ℕ} (ht : t < 2) (q : Stack) : viewB t (PhB.sOfB (toPairB q)) = viewB t q := by
  funext w
  refine (viewB_eq_vB _ _ _).trans ((elim_congr fun i hv ↦ ?_).trans (viewB_eq_vB _ _ _).symm)
  show (colOf 23 q).values.getD i 0 = q i
  exact colOf_getD q (vB_lt ht hv)

/-! ## The children -/

/-- **Child `t` of a shape-B stack is the P17 child of copy `t`'s view** (l34: the trace from the copy's slot, `σ`
from word 32768 of its half of lane 39). -/
theorem childB_view {t : ℕ} (ht : t < 2) (q : Stack) :
    XB.childB q (SPB.streamSlotB t) = Lvm6.Node.childOf6 Lvm6.Node.Asm.trOfS Lvm6.Node.Asm.σOfS (viewB t q) := by
  rw [← Lvm6.Cert.child6_eq, XB.childB, Lvm6.X.child6]
  have hw : ∀ u < 69632, Lvm6.X.stW q (SPB.streamSlotB t * Lvm6.X.stride6 + u) =
      Lvm6.X.stW (viewB t q) (33 * Lvm6.X.stride6 + u) := by
    intro u hu
    have e1 : 33 * Lvm6.X.stride6 + u = 33 * 2 ^ 18 + u := by simp only [Lvm6.X.stride6]; norm_num
    have e2 : SPB.streamSlotB t * Lvm6.X.stride6 + u = u + 2 ^ 18 * SPB.streamSlotB t := by
      simp only [Lvm6.X.stride6]; ring
    simp only [Lvm6.X.stW]
    rw [e1, e2, viewB_of_vB q (vB_rec_lo t hu)]
  have hs : ∀ j < 597, Lvm6.X.stW q (XB.sigB (SPB.streamSlotB t) + j) =
      Lvm6.X.stW (viewB t q) (33 * Lvm6.X.stride6 + 2 ^ 17 + j) := by
    intro j hj
    have e1 : 33 * Lvm6.X.stride6 + 2 ^ 17 + j = 33 * 2 ^ 18 + (2 ^ 17 + j) := by
      simp only [Lvm6.X.stride6]; norm_num; omega
    have e3 : XB.sigB (SPB.streamSlotB t) = 157 * 2 ^ 15 + 2 ^ 16 * t := by
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> rfl
    have e2 : XB.sigB (SPB.streamSlotB t) + j = stB t (2 ^ 17 + j) := by
      rw [e3, stB, if_neg (by omega)]; omega
    simp only [Lvm6.X.stW]
    rw [e1, e2, viewB_of_vB q (vB_rec t (Or.inr ⟨by omega, by omega⟩))]
  refine Lvm6.X.leftOf6_congr (fun u hu ↦ hw u ?_) hs
  have := Lvm6.X.lanesD; omega

end Lvm6.NodeB
