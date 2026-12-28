-- New for M-c7f (C7 stage 2, final assembly item B2): N4-tail's `tail_ring`/`htail_of_cc` over the ride's output
-- tuple `r = (tree output, sponge/link slices, typed stacked claims)` (stage 2's `dec_of_split` form) instead of
-- stage 1's four phase outputs.
import Lvm6NodeTailO

/-!
# `htail` over the ride's outputs (M-c7f)

Stage 2's `dec_of_split` asks its tail per ride output `r : K.TreeOut × Lvm6.TreeOut × List StackClaim6` with
`t := K.toS 18 h r.1`, `s := r.2.1`, `ty := r.2.2`. These are stage 1's `J0_P`, `tail_ring`, `htail_of_cc` with
`s`, `ty` taken as they are (the bound on `|s.claims| + |ty|` and the slice points' lengths are hypotheses).
-/

set_option autoImplicit false

namespace Lvm6.Node

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QK
open LeanVM.Parameters

/-- **The `J₀` bound at `P17`** for a ride output with `|s.claims| + |ty| ≤ 49`. -/
theorem J0_PR (c0 : StackClaim6) (h : Digest) (ot : K.TreeOut) (s : Lvm6.TreeOut) (ty : List StackClaim6)
    (hty : s.claims.length + ty.length ≤ 49) :
    [(K.toS 18 h ot).slices, s.slices].length + (stackedOf c0 (K.toS 18 h ot) s ty).length ≤ P17.J₀ := by
  have e1 : (K.toS 18 h ot).claims.length = 12 := by
    simp only [K.toS, List.length_map]
    exact treeCols_length 18 h ot
  simp only [stackedOf, List.length_cons, List.length_append, List.length_nil, e1, J0_eq]
  omega

/-- **CC-5′ returns on V1's ring values** for slices `t`, `s` and typed claims `ty` (stage 1's `tail_ring`). -/
theorem tail_ringR {M : Mem} {o : QC.RingPhC} {svT svS vs : List C2} {a : ℕ}
    (hR : ∀ (sl : List SliceClaim) (st : List StackClaim6), ringOK P17 sl → st.length + 2 ≤ P17.J₀ →
      QC.RunsO M (QC.layRing6 P17.gRing a) (ringPhase6 P17 sl st) fun out ↦
        sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
          st.map (·.2) = vs.map (ev2 M) → QC.RingPhRep sl st M o out)
    (hp : QC.PowLayO M (QC.layRing6 P17.gRing a)) {vr : List V.Val} (hn : NoRows vr)
    (he : QC.OEvMatch M (QC.layRing6 P17.gRing a) (vr.map toEv))
    (c0 : StackClaim6) (t s : Lvm6.TreeOut) (ty : List StackClaim6)
    (hJ : [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17.J₀)
    (hpt : t.slices.pt.length = 22) (hps : s.slices.pt.length = 22)
    (h1 : [List.ofFn t.slices.s, List.ofFn s.slices.s] = [svT.map (ev2 M), svS.map (ev2 M)])
    (h2 : (stackedOf c0 t s ty).map (·.2) = vs.map (ev2 M)) :
    [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17.J₀ ∧
      ∃ cl, afterV (ringPhase6 P17 [t.slices, s.slices] (stackedOf c0 t s ty)) vr = some (.ret cl) ∧
        QC.RingPhRep [t.slices, s.slices] (stackedOf c0 t s ty) M o cl := by
  have hok : ringOK P17 [t.slices, s.slices] := by
    refine ringOK_P rfl fun c hc ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hpt
    · exact hps
  have hJ2 : (stackedOf c0 t s ty).length + 2 ≤ P17.J₀ := by
    rw [List.length_cons, List.length_cons, List.length_nil] at hJ
    omega
  exact ⟨hJ, ring_afterV (hR _ _ hok hJ2) hp hn he h1 h2⟩

/-- **`htail` from CC's runs over the ride's outputs** (stage 1's `htail_of_cc` with `r` for `ot os lk oy`). -/
theorem htail_of_ccR {M : Mem} {h : Digest} {c0 : StackClaim6}
    {Pr : K.TreeOut × Lvm6.TreeOut × List StackClaim6 → Prop} {o : QC.RingPhC} {svT svS vs : List C2} {aR : ℕ}
    (hR : ∀ (sl : List SliceClaim) (st : List StackClaim6), ringOK P17 sl → st.length + 2 ≤ P17.J₀ →
      QC.RunsO M (QC.layRing6 P17.gRing aR) (ringPhase6 P17 sl st) fun out ↦
        sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
          st.map (·.2) = vs.map (ev2 M) → QC.RingPhRep sl st M o out)
    (hpR : QC.PowLayO M (QC.layRing6 P17.gRing aR)) {vr : List V.Val} (hnR : NoRows vr)
    (heR : QC.OEvMatch M (QC.layRing6 P17.gRing aR) (vr.map toEv))
    {layW : List QC.OEv} (hpW : QC.PowLayO M layW) {vo : List V.Val} (heW : QC.OEvMatch M layW (vo.map toEv))
    (hqW : RowsF FDep [] vo)
    (hsh : ∀ r, Pr r → (K.toS 18 h r.1).slices.pt.length = 22 ∧ r.2.1.slices.pt.length = 22 ∧
      r.2.1.claims.length + r.2.2.length ≤ 49)
    (hval : ∀ r, Pr r →
      [List.ofFn (K.toS 18 h r.1).slices.s, List.ofFn r.2.1.slices.s] = [svT.map (ev2 M), svS.map (ev2 M)] ∧
        (stackedOf c0 (K.toS 18 h r.1) r.2.1 r.2.2).map (·.2) = vs.map (ev2 M))
    (hW : ∀ r, Pr r → ∀ cl,
      QC.RingPhRep [(K.toS 18 h r.1).slices, r.2.1.slices] (stackedOf c0 (K.toS 18 h r.1) r.2.1 r.2.2) M o cl →
      QC.RunsO M layW (Whir.whirP cl) fun b ↦ b = true) :
    ∀ r, Pr r →
      let t := K.toS 18 h r.1; let s := r.2.1; let ty := r.2.2
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17.J₀ ∧
      ∃ cl, afterV (ringPhase6 P17 [t.slices, s.slices] (stackedOf c0 t s ty)) vr = some (.ret cl) ∧
        afterV (Whir.whirP cl) vo = some (.ret true) := by
  intro r hr
  obtain ⟨hpt, hps, hty⟩ := hsh r hr
  obtain ⟨h1, h2⟩ := hval r hr
  obtain ⟨hJ, cl, hcl, hrep⟩ := tail_ringR hR hpR hnR heR c0 (K.toS 18 h r.1) r.2.1 r.2.2
    (J0_PR c0 h r.1 r.2.1 r.2.2 hty) hpt hps h1 h2
  exact ⟨hJ, cl, hcl, whir_afterV (hW r hr cl hrep) hpW heW hqW⟩

end Lvm6.Node
