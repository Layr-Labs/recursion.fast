import Child76Suffix
import Child76After
import Child76Events
import Child76Stack
section
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
theorem positions_eq {M : Mem} {ds : Array Nat} {o : Open4Q}
    (matchPos : Auth.DrawsMatch M o ds)
    (bound : ∀ j < o.t, o.pd0 + j / o.per < plan.length)
    (fit : ∀ j < o.t, j % o.per * o.h + o.h ≤ 128) :
    (positions o ds).toList = (List.range o.t).map fun j =>
       posL6 plan (wsOf M) (o.pd0+j/o.per) (j%o.per*o.h) o.h := by
  apply List.ext_getElem (by simp [positions])
  intro i hi hj
  have lt : i < o.t := by simpa using hj
  have e := matchPos i lt
  rw [getElem!_pos _ _ (by simpa using hi)] at e
  rw [Array.getElem_toList,List.getElem_map,List.getElem_range,e]
  exact (Lvm6.Q.posL6_eq plan (wsOf M) _ _ _ _ fun n _ hn =>
    (testBit_drawN4 Auth.geometry.1 (Auth.size M) (bound i lt) (lt_of_lt_of_le hn (fit i lt))).symm).symm
theorem row0_eq : row0 = Auth.first := by rw [row0,Auth.schedule]; rfl
theorem row1_eq : row1 = Auth.second := by rw [row1,Auth.schedule]; rfl
theorem trace_positions {M : Mem} {a b : Array Nat} (tr : Child76.Trace M a b) :
    (positions Auth.first a).toList = ((List.range row0.t).map fun j =>
       posL6 plan (wsOf M) (row0.pd0+j/row0.per) (j%row0.per*row0.h) row0.h) ∧
    (positions Auth.second b).toList = ((List.range row1.t).map fun j =>
       posL6 plan (wsOf M) (row1.pd0+j/row1.per) (j%row1.per*row1.h) row1.h) := by
  rw [row0_eq,row1_eq]
  have fit : 1455 ≤ plan.length := by decide +kernel
  exact ⟨positions_eq tr.first (by simp only [Auth.first]; intros; omega)
    (by simp only [Auth.first]; intros; omega),
    positions_eq tr.second (by simp only [Auth.second]; intros; omega)
      (by simp only [Auth.second]; intros; omega)⟩
end Trial.Entry.Child76.Refine
end
section
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
attribute [local irreducible] plan Auth.openings shape76 active openCursor row0 row1 address
   openingProgram
theorem suffix_after {c : Ctx} {M : Mem} {p : Ptr} {vs : List V.Val}
    {a b : Array Nat} (tr : Child76.Trace M a b) (patch : Patched M a b)
    {cl : StackClaim6} (ma : cl.Multiaffine 22) (g : gateC.val M = 1)
    {σc : C2} (hv : ev2 M σc = cl.2)
    {w0 : List RndC → List C2 → Cell → BM C2}
    (hw : WAt (ℓ := 7) (fun M' => M' = M) (weight cl) w0)
    (ok : Ok c M (suffixProgram (positions Auth.first a) (positions Auth.second b) σc w0) p)
    (ev : Events M plan Auth.openings shape76.levels (wsOf M) openCursor 0 shape76.openPart2 vs) :
    afterV (openingHigh cl) vs = some (.ret true) := by
  obtain ⟨t0,h0,per0,sz0,pd0,pp0,len0,more0,t1,h1,per1,sz1,pd1,pp1,len1,more1,
    ht,lb,d0,d1,ar,ah,ao,ay,ap,ap',al,br,bs,bp,bp',bf⟩ := suffix_geometry
  have hm : ∀ i < (wsOf M).length, M.k i = laneK (wsOf M) i := fun i hi => by
    simpa only [sbC,zero_add] using (laneK_wsOf M (j := i) (by rw [wsOf_length] at hi; exact hi)).symm
  have size : hashedLen6 plan ≤ 8 * (wsOf M).length := by rw [wsOf_length,Auth.geometry.2.1]; decide
  have an0 := ev2_ansAt_of_pos Auth.geometry.1 size hm (b0 := 4) pd0 pp0 len0
    (fun j hj h => more0 ⟨j,h⟩ hj) ap'
  have an1 := ev2_ansAt_of_pos Auth.geometry.1 size hm (b0 := 0) pd1 pp1 len1
    (fun j hj h => more1 ⟨j,h⟩ hj) bp'
  rw [suffix_schedule] at ev
  obtain ⟨v0r,_,rfl,r0,e⟩ := consume firstRounds (by decide) ev
  obtain ⟨v0h,_,rfl,h0b,e⟩ := consume [.E 7,.B] (by decide) e
  rw [Events] at e
  obtain ⟨vc,_,rfl,cap,e⟩ := e
  obtain ⟨v0o,_,rfl,o0,e⟩ := consume [.D 30,.E 2] (by decide) e
  rw [Events] at e
  obtain ⟨v0p,_,rfl,pos0,e⟩ := e
  obtain ⟨v0l,_,rfl,l0,e⟩ := consume [.G 16] (by decide) e
  rw [Events] at e
  obtain ⟨v0,_,rfl,rows0,e⟩ := e
  obtain ⟨v1r,_,rfl,r1,e⟩ := consume lastRounds (by decide) e
  obtain ⟨v1s,_,rfl,s1,e⟩ := consume [.E 518,.B] (by decide) e
  rw [Events] at e
  obtain ⟨v1p,_,rfl,pos1,e⟩ := e
  rw [Events] at e
  obtain ⟨v1,_,rfl,rows1,e⟩ := e
  obtain ⟨v1f,_,rfl,f1,e⟩ := consume lastSum (by decide) e
  rw [Events] at e
  change vc = [.cap (shape76.levels.getD 1 default).ht ((shape76.levels.getD 1 default).leafB / 8)] at cap
  rw [ht,lb] at cap
  change Plain M (Lvm6.rep 7 [.E 4,.G 16,.D 1]) (laneW4 plan openCursor) _ at r0
  change Plain M [.E 7,.B] (laneW4 plan hiCursor) _ at h0b
  change Plain M [.D 30,.E 2] (laneW4 plan oodCursor) _ at o0
  change Plain M [.G 16] (laneW4 plan lamCursor) _ at l0
  change Plain M (Lvm6.rep 6 [.E 4,.G 16,.D 1]) (laneW4 plan lastCursor) _ at r1
  change Plain M [.E 518,.B] (laneW4 plan scCursor) _ at s1
  change Plain M (Lvm6.rep 9 (Lvm6.rnd 2 2)) (laneW4 plan sumCursor) _ at f1
  change Event M plan Auth.openings shape76.levels (wsOf M) pos0Cursor 0 (.pos 0 20) v0p at pos0
  change Event M plan Auth.openings shape76.levels (wsOf M) pos1Cursor 1 (.pos 1 20) v1p at pos1
  change Event M plan Auth.openings shape76.levels (wsOf M) row0Cursor 0 (.open4 0) v0 at rows0
  change Event M plan Auth.openings shape76.levels (wsOf M) row1Cursor 1 (.open4 1) v1 at rows1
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
  have run := opening_after Auth.geometry.1 size hm (positions Auth.first a) (positions Auth.second b) gateC g
    (address 0) (address 21) _ (address 24) (address 25) (address 26) (address 27)
    (address 29) (address 47) _ (address 49) (address 51)
    row0 row1 t0 h0 per0 sz0 pd0 t1 h1 per1 sz1 pd1 (trace_positions tr).1 (trace_positions tr).2 patch cl ma σc hv w0 (fun M' => M' = M) rfl hw p ok
    r0.pow r0.scalar r0.events h0b.pow h0b.scalar h0b.events rfl o0.pow o0.scalar o0.events ay
    pos0.2.2 pos0.2.1 pos0.1 an0 l0.pow l0.scalar l0.events
    r1.pow r1.scalar r1.events s1.pow s1.scalar s1.events rfl pos1.2.2 pos1.2.1 pos1.1 an1
    f1.pow f1.scalar f1.events
  rw [cap,rows0,rows1,e,List.append_nil]
  unfold openingHigh
  dsimp only at run
  simp only [List.append_assoc,row0,row1] at run ⊢
  exact run
theorem opening_sound {M : Mem} {ctx : Ctx} {a b : Array Nat}
    (tr : Child76.Trace M a b) (patch : Patched M a b) (g : gateC.val M = 1)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true) : OpeningHigh M a b ctx := by
  intro vs seg t o p r z one rp cl ok hz hone mode rep ring
  rw [suffix_eq] at ok
  exact suffix_after tr patch (batch_ma rep _ ring) g ring.2
    (weight_ok _ rep gs ks mode hz hone ring) ok seg.opens
theorem arithmetic_sound {ly : Lay} {u : Nat → FK} {a b : Array Nat}
    (ha : a.size = 7) (hb : b.size = 4) (flag : (memOf ly u).k (pbC+1) = 1)
    (phi : Own (memOf ly u)) (patch : Patched (memOf ly u) a b)
    (sat : Satisfied76 a b ly u) (gs : guardInner4All = true) (ks : ksRegAffInner4B = true) :
    Arithmetic76 (memOf ly u) (head76 (memOf ly u)) := by
  have g : gateC.val (memOf ly u) = 1 := by
    change FE.ofK ((memOf ly u).k (pbC+1)) = 1
    rw [flag]; rfl
  exact arithmetic_of_opening flag phi sat gs (opening_sound (sat.trace flag ha hb) patch g gs ks)
end Trial.Entry.Child76.Refine
end
section
namespace Trial.Entry.Child76
open RecursionFast LeanVM.Parameters Lvm Lvm.T Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.QLink
open Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4
open Packed674 Packed674.Unified Packed674.Unified.Terminal Packed674.Columns14.Internal
open Lvm6.Inner4Ary.Ty2 Lvm6.Tower32 Lvm.E2V
open Capture.Sponge
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 8192
attribute [local irreducible] packet stackPacket guardInner4All ksRegAffInner4B
theorem rel_stack_of_cells {a b : Array Nat} {ly : Lay} {u : Nat → FK} {vk c : Digest}
    (plan : Option Public.Checked) (S : Submission)
    (hv : S.V = Vwith (Public.program plan)) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (ha : a.size = 7) (hb : b.size = 4) (guard : guarded a b ly = true)
    (one : u ly.one = 1) (wire : Ty.WiringRelE (DynamicMatrix.Child.child a b) ly u)
    (flag : (memOf ly u).k (pbC+1) = 1)
    (z : Idx → E2) (s : valid z) (ok : aliases ly = true)
    (read : readsScalar z u) (key : digAt (memOf ly u).k sigI4.vk = vk)
    (dig : ∀ l < 4, Capture.stack z (cell l 2487) = (digWordK c l).toBF64)
    (phi : Refine.Own (memOf ly u)) (patch : Refine.Patched (memOf ly u) a b) :
    Rel (accV (Public.program plan) vk) c (stackWitness (Bridge.unpack z)) := by
  have sat := guarded_sound guard one wire
  exact rel_stack plan S hv hq gs ks ha hb guard one wire flag z s ok read key dig
    (Refine.arithmetic_sound ha hb flag phi patch sat gs ks)
end Trial.Entry.Child76
end
