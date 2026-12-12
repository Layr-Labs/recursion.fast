import G3C24TailSlots
import G3R24CCRuns
import G3R24Values

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace Lvm6.Node.T24

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split24
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.V.T24 (treeColsOut24 treeCols24 shV24)
open Lvm6.V.T24N

def nodeHdr24 (π : ByteArray) : Hdr := hdrView P17T24 ((Lvm.Replay.bl π).take (V.hdrLen shV24))

def LanesOf24 (I : Dep.Inp) : Prop := I.aRing = inpD24.aRing ∧ ∀ j, I.aL j = inpD24.aL j

theorem lanesOf_real24 (o : NodeOut24) (lay : Lvm.Typed.Lay) (z one : C2) (tv : List C2)
    (mo : List (List (C2 × LeanVM.Protocol.Verifier.Placement × List C2)) × List C2) :
    LanesOf24 (inpReal24 o lay z one tv mo) :=
  ⟨rfl, fun _ => rfl⟩

theorem ringLane24 : inpD24.aRing = Split24.aRing := by
  exact Split24.checkedOffsets24.1.1

theorem whir_of_ring24 {M : Mem} {sl : List SliceClaim} {st : List StackClaim6} {rp : QC.RingPhC} {cl : StackClaim6}
    (hrep : RingPhRep24 sl st M rp cl) (Pre : Mem → Prop) (hPre : Pre M)
    (rc0 rc1 rc2 rc3 : List QC.RndC) (oc0 oc1 oc2 oc3 : QC.TailOutC) (wss0 wss1 wss2 wss3 : List (List C2))
    (hr0 : rc0.length = 6) (hr1 : rc1.length = 4) (hr2 : rc2.length = 4) (hr3 : rc3.length = 4)
    (lay0 lay1 lay2 lay3 layF : List QC.OEv)
    (h0 : QC.RunsO M lay0 (Whir.levelP Whir.chalE2 Whir.mid0.L Whir.mid0.g Whir.mid0.gO Whir.mid0.gQ Whir.mid0.ht
      Whir.mid0.wd Whir.mid0.i 6 Whir.mid0.vals) fun out ↦ QC.LevelRep M (rc0, oc0) out ∧ QC.WsRep M oc0.ps wss0 19)
    (h1 : QC.RunsO M lay1 (Whir.levelP Whir.chalE2 Whir.mid1.L Whir.mid1.g Whir.mid1.gO Whir.mid1.gQ Whir.mid1.ht
      Whir.mid1.wd Whir.mid1.i 4 Whir.mid1.vals) fun out ↦ QC.LevelRep M (rc1, oc1) out ∧ QC.WsRep M oc1.ps wss1 15)
    (h2 : QC.RunsO M lay2 (Whir.levelP Whir.chalE2 Whir.mid2.L Whir.mid2.g Whir.mid2.gO Whir.mid2.gQ Whir.mid2.ht
      Whir.mid2.wd Whir.mid2.i 4 Whir.mid2.vals) fun out ↦ QC.LevelRep M (rc2, oc2) out ∧ QC.WsRep M oc2.ps wss2 11)
    (h3 : QC.RunsO M lay3 (Whir.levelP Whir.chalE2 Whir.mid3.L Whir.mid3.g Whir.mid3.gO Whir.mid3.gQ Whir.mid3.ht
      Whir.mid3.wd Whir.mid3.i 4 Whir.mid3.vals) fun out ↦ QC.LevelRep M (rc3, oc3) out ∧ QC.WsRep M oc3.ps wss3 7)
    (s1 s2 s3 s4 : C2)
    (g0 : GlueStep (ko := 17) (t := 117) (n := 2 ^ 20) M rp.val s1 rc0 oc0)
    (g1 : GlueStep (ko := 13) (t := 56) (n := 2 ^ 18) M s1 s2 rc1 oc1)
    (g2 : GlueStep (ko := 9) (t := 28) (n := 2 ^ 18) M s2 s3 rc2 oc2)
    (g3 : GlueStep (ko := 5) (t := 28) (n := 2 ^ 15) M s3 s4 rc3 oc3)
    (hF : ∀ (rs0 rs1 rs2 rs3 : List (Whir.Rnd E2)) (o0 : Whir.TailOut E2 17 117 (2 ^ 20))
        (o1 : Whir.TailOut E2 13 56 (2 ^ 18)) (o2 : Whir.TailOut E2 9 28 (2 ^ 18))
        (o3 : Whir.TailOut E2 5 28 (2 ^ 15)), rs0.length = 6 → rs1.length = 4 → rs2.length = 4 →
        rs3.length = 4 → ∀ σ : E2,
        QC.RunsO M layF
          (Whir.ladP Whir.chalE2 (.fin Whir.finD) (QC.wFin (ev2 M rp.lam)
            (csOf24 M rp sl st)
            rs0 rs1 rs2 rs3 o0 o1 o2 o3) σ)
          fun out ↦ (Pre M ∧ QC.LevRep M rc0 rc1 rc2 rc3 rs0 rs1 rs2 rs3 oc0 oc1 oc2 oc3 o0 o1 o2 o3 wss0 wss1
            wss2 wss3) → ev2 M s4 = σ → out = true) :
    QC.RunsO M (lay0 ++ (lay1 ++ (lay2 ++ (lay3 ++ layF)))) (Whir.whirP cl) fun b ↦ b = true := by
  obtain ⟨rfl, hv⟩ := hrep
  change ev2 M rp.val = (Ring.batch (ev2 M rp.lam) (csOf24 M rp sl st)).2 at hv
  exact whir_runsO _ _ Pre hPre rc0 rc1 rc2 rc3 oc0 oc1 oc2 oc3 wss0 wss1 wss2 wss3 hr0 hr1 hr2 hr3
    lay0 lay1 lay2 lay3 layF h0 h1 h2 h3 rp.val s1 s2 s3 s4 hv g0 g1 g2 g3 hF


section Replay

variable {ws : List Word} (hw : hashedLen6 P6T24 ≤ 8 * ws.length) {M : Mem}
  (hM : ∀ j < ws.length, M.k j = Lvm.QLink.laneK ws j) (hpow : PowLanes6 P6T24 ws)

set_option hygiene false in
local notation "πW" => reassemble6 P6T24 (decode6 P6T24 ws)

include hw hM hpow in
theorem htail_fin24 {I : Dep.Inp} (hI : LanesOf24 I) {c : Ctx} {pc : Ptr}
    (hcc : Dep.OkAt c M (ccGI24 I Dep.ccbC Dep.gateC) pc) (hg : Dep.gateC.val M = 1)
    {Pt : R9T24.TreeOut24 → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    (hsh : ∀ ot os, Pt ot → Ps os → ot.en.pt.length = 18 + 6 ∧ os.2.2.2.pt.length = 13 + 6)
    (hty : ∀ oy, Py oy → (Lvm6.Ty.claimsOnStackAt 14 oy).length ≤ 7)
    (hval : ∀ c0, afterV (commit6 P17T24) (segC ws) = some (.ret c0) → ∀ ot os lk oy, Pt ot → Ps os → Pl lk →
      Py oy →
      [List.ofFn (treeColsOut24 18 (nodeHdr24 πW).h ot).slices.s, List.ofFn (SP.spSP placement24 os lk).slices.s] =
          [I.svT.map (ev2 M), I.svS.map (ev2 M)] ∧
        (stackedOf c0 (treeColsOut24 18 (nodeHdr24 πW).h ot) (SP.spSP placement24 os lk) (Lvm6.Ty.claimsOnStackAt 14 oy)).map (·.2) =
          I.vs.map (ev2 M))
    (hcl : ∀ c0, afterV (commit6 P17T24) (segC ws) = some (.ret c0) → ∀ ot os lk oy, Pt ot → Ps os → Pl lk →
      Py oy → ∀ rp : QC.RingPhC,
      ClaimsAt24 I M rp [(treeColsOut24 18 (nodeHdr24 πW).h ot).slices, (SP.spSP placement24 os lk).slices]
        (stackedOf c0 (treeColsOut24 18 (nodeHdr24 πW).h ot) (SP.spSP placement24 os lk) (Lvm6.Ty.claimsOnStackAt 14 oy))) :
    ∀ c0, afterV (commit6 P17T24) (segC ws) = some (.ret c0) →
      ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      let t := treeColsOut24 18 (nodeHdr24 πW).h ot; let s := SP.spSP placement24 os lk; let ty := Lvm6.Ty.claimsOnStackAt 14 oy
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17T24.J₀ ∧
      ∃ cl, afterV (ringPhase24 P17T24 [t.slices, s.slices] (stackedOf c0 t s ty)) (segR ws) = some (.ret cl) ∧
        afterV (Whir.whirP cl) (segO ws) = some (.ret true) := by
  intro c0 hc0 ot os lk oy hot hos hlk hoy
  obtain ⟨rp, l0, l1, l2, l3, s1, s2, s3, s4, hR, h0, n0, h1, n1, h2, n2, h3, n3, g1, g2, g3, g4, hF⟩ :=
    ccG_tail24 I Dep.ccbC Dep.gateC hg pc hcc.1 hcc.2
  obtain ⟨pR, nR, eR⟩ := ring_slots hw hM hpow
  obtain ⟨pW, eW⟩ := open_slots hw hM hpow
  have hring : I.aRing = aRing := hI.1.trans ringLane24
  rw [← hring] at pR eR
  rw [layO_eq, ← hI.2 0, ← hI.2 1, ← hI.2 2, ← hI.2 3, ← hI.2 4] at pW eW
  let t := treeColsOut24 18 (nodeHdr24 πW).h ot
  let s := SP.spSP placement24 os lk
  let ty := Ty.claimsOnStackAt 14 oy
  let st := stackedOf c0 t s ty
  have hJ : [t.slices, s.slices].length + st.length ≤ P17T24.J₀ := by
    have ht : t.claims.length = 12 := by simp [t, treeColsOut24, treeCols24]
    have hs : s.claims.length = 30 := by simp [s, SP.spSP]
    have hy : ty.length ≤ 7 := hty oy hoy
    simp only [st, stackedOf, List.length_cons, List.length_append, List.length_nil, ht, hs]
    change 2 + (12 + (30 + ty.length) + 1) ≤ 1024
    omega
  have hJ' : st.length + 2 ≤ P17T24.J₀ := by simpa [Nat.add_comm] using hJ
  obtain ⟨hpt, hps⟩ := hsh ot os hot hos
  have hok : ringOK P17T24 [t.slices, s.slices] := by
    change ringOK P17 [t.slices, s.slices]
    refine ringOK_P rfl fun c hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hpt
    · simp only [s, SP.spSP, List.length_append, bitsF_length, hps]
      rfl
  obtain ⟨cl, hr, hout⟩ := afterV_of_runsO (hR _ _ hok hJ') pR nR eR
  obtain ⟨hv1, hv2⟩ := hval c0 hc0 ot os lk oy hot hos hlk hoy
  have hrep := hout hv1 hv2
  have hC := hcl c0 hc0 ot os lk oy hot hos hlk hoy rp
  refine ⟨hJ, cl, hr, ?_⟩
  refine whir_afterV ?_ pW eW (rowsF_segO ws)
  exact whir_of_ring24 hrep (· = M) rfl l0.1 l1.1 l2.1 l3.1 l0.2.1 l1.2.1 l2.2.1 l3.2.1 l0.2.2 l1.2.2 l2.2.2 l3.2.2
    n0 n1 n2 n3 _ _ _ _ _ h0 h1 h2 h3 s1 s2 s3 s4 g1 g2 g3 g4
    (hF _ (· = M) (ev2 M rp.lam) hC.1 (fun _ h ↦ h ▸ rfl) hC.2)


end Replay

#print axioms whir_of_ring24
#print axioms htail_fin24

end Lvm6.Node.T24
