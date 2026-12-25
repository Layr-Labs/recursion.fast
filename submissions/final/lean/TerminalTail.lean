import TerminalSuffix

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
attribute [local irreducible] plan openings shape schedule openCursor row0 row1 address
   openingProgram

theorem suffix_after {c : Ctx} {M : Mem} {p : Ptr} {vs : List V.Val}
    {cl : StackClaim6} (ma : cl.Multiaffine 22) (g : gateC.val M = 1)
    {σc : C2} (hv : ev2 M σc = cl.2)
    {w0 : List RndC → List C2 → Cell → BM C2}
    (hw : WAt (ℓ := 8) (fun M' => M' = M) (Unified.w₀4 cl) w0)
    (ok : Ok c M (suffixProgram σc w0) p)
    (ev : Events M plan openings shape.levels (wsOf M) openCursor 0 shape.openPart2 vs) :
    afterV (Unified.opening cl) vs = some (.ret true) := by
  obtain ⟨t0,h0,per0,sz0,pd0,pp0,len0,more0,t1,h1,per1,sz1,pd1,pp1,len1,more1,
    ht,lb,d0,d1,ar,ah,ao,ay,ap,ap',al,br,bs,bp,bp',bf⟩ := suffix_geometry
  have hm : ∀ i < (wsOf M).length, M.k i = laneK (wsOf M) i := fun i hi => by
    simpa only [sbC,zero_add] using (laneK_wsOf M (j := i) (by rw [wsOf_length] at hi; exact hi)).symm
  have size : hashedLen6 plan ≤ 8 * (wsOf M).length := by rw [wsOf_length,Emit.geometry.2.1]; decide
  have an0 := ev2_ansAt_of_pos Emit.geometry.2.2.1 size hm (b0 := 4) pd0 pp0 len0
    (fun j hj h => more0 ⟨j,h⟩ hj) ap'
  have an1 := ev2_ansAt_of_pos Emit.geometry.2.2.1 size hm (b0 := 0) pd1 pp1 len1
    (fun j hj h => more1 ⟨j,h⟩ hj) bp'
  rw [suffix_schedule] at ev
  obtain ⟨v0r,_,rfl,r0,e⟩ := consume firstRounds (by decide) ev
  obtain ⟨v0h,_,rfl,h0b,e⟩ := consume [.E 8,.B] (by decide) e
  rw [Events] at e
  obtain ⟨vc,_,rfl,cap,e⟩ := e
  obtain ⟨v0o,_,rfl,o0,e⟩ := consume [.D 28,.E 2] (by decide) e
  rw [Events] at e
  obtain ⟨v0p,_,rfl,pos0,e⟩ := e
  obtain ⟨v0l,_,rfl,l0,e⟩ := consume [.G 16] (by decide) e
  rw [Events] at e
  obtain ⟨v0,_,rfl,rows0,e⟩ := e
  obtain ⟨v1r,_,rfl,r1,e⟩ := consume lastRounds (by decide) e
  obtain ⟨v1s,_,rfl,s1,e⟩ := consume [.E 517,.B] (by decide) e
  rw [Events] at e
  obtain ⟨v1p,_,rfl,pos1,e⟩ := e
  rw [Events] at e
  obtain ⟨v1,_,rfl,rows1,e⟩ := e
  obtain ⟨v1f,_,rfl,f1,e⟩ := consume lastSum (by decide) e
  rw [Events] at e
  change vc = [.cap (shape.levels.getD 1 default).ht ((shape.levels.getD 1 default).leafB / 8)] at cap
  rw [ht,lb] at cap
  change Plain M (Lvm6.rep 8 [.E 4,.G 16,.D 1]) (laneW4 plan openCursor) _ at r0
  change Plain M [.E 8,.B] (laneW4 plan hiCursor) _ at h0b
  change Plain M [.D 28,.E 2] (laneW4 plan oodCursor) _ at o0
  change Plain M [.G 16] (laneW4 plan lamCursor) _ at l0
  change Plain M (Lvm6.rep 5 [.E 4,.G 16,.D 1]) (laneW4 plan lastCursor) _ at r1
  change Plain M [.E 517,.B] (laneW4 plan scCursor) _ at s1
  change Plain M (Lvm6.rep 9 (Lvm6.rnd 2 2)) (laneW4 plan sumCursor) _ at f1
  change Event M plan openings shape.levels (wsOf M) pos0Cursor 0 (.pos 0 21) v0p at pos0
  change Event M plan openings shape.levels (wsOf M) pos1Cursor 1 (.pos 1 20) v1p at pos1
  change Event M plan openings shape.levels (wsOf M) row0Cursor 0 (.open4 0) v0 at rows0
  change Event M plan openings shape.levels (wsOf M) row1Cursor 1 (.open4 1) v1 at rows1
  rw [Event,ap,d0] at pos0
  rw [Event,bp,d1] at pos1
  rw [Event] at rows0 rows1
  rw [ar] at r0
  rw [ah] at h0b
  rw [ao] at o0
  rw [al] at l0
  rw [br] at r1
  rw [bs] at s1
  rw [bf] at f1
  have run := opening_after Emit.geometry.2.2.1 size hm ccbC gateC g
    (address 0) (address 24) _ (address 27) (address 28) (address 29) (address 30)
    (address 32) (address 47) _ (address 49) (address 51)
    row0 row1 t0 h0 per0 sz0 pd0 t1 h1 per1 sz1 pd1 cl ma σc hv w0 (fun M' => M' = M) rfl hw p ok
    r0.pow r0.scalar r0.events h0b.pow h0b.scalar h0b.events rfl o0.pow o0.scalar o0.events ay
    pos0.2.2 pos0.2.1 pos0.1 an0 l0.pow l0.scalar l0.events
    r1.pow r1.scalar r1.events s1.pow s1.scalar s1.events rfl pos1.2.2 pos1.2.1 pos1.1 an1
    f1.pow f1.scalar f1.events
  rw [cap,rows0,rows1,e,List.append_nil]
  unfold Unified.opening
  dsimp only at run
  simp only [List.append_assoc,row0,row1] at run ⊢
  exact run

end Packed674.Unified.Terminal
