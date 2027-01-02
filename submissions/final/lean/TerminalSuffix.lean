import TerminalOpening
import UnifiedCertificate
import SparsePack013
import TerminalTreeWeight
import UnifiedInstance
section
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
open Cost (geo iopen)
def address (k : ℕ) := geo.laneAt (iopen+k)
def row0 := openings.getD 0 default
def row1 := openings.getD 1 default
def firstRounds := rep4 8 [.E 4,.G 16,.D 1]
def lastRounds := rep4 5 [.E 4,.G 16,.D 1]
def lastSum := rep4 9 (rnd4 2 2)
def hiCursor := (walkPlan4Sim shape.levels openCursor firstRounds).2
def cap1Cursor := (walkPlan4Sim shape.levels hiCursor [.E 8,.B]).2
def oodCursor := (stepPlan4 shape.levels cap1Cursor (.cap4 1)).2
def pos0Cursor := (walkPlan4Sim shape.levels oodCursor [.D 28,.E 2]).2
def lamCursor := (stepPlan4 shape.levels pos0Cursor (.pos 0 21)).2
def row0Cursor := (walkPlan4Sim shape.levels lamCursor [.G 16]).2
def lastCursor := (stepPlan4 shape.levels row0Cursor (.open4 0)).2
def scCursor := (walkPlan4Sim shape.levels lastCursor lastRounds).2
def pos1Cursor := (walkPlan4Sim shape.levels scCursor [.E 517,.B]).2
def row1Cursor := (stepPlan4 shape.levels pos1Cursor (.pos 1 20)).2
def sumCursor := (stepPlan4 shape.levels row1Cursor (.open4 1)).2
theorem suffix_schedule : shape.openPart2 =
    firstRounds ++ ([.E 8,.B] ++ (.cap4 1 :: ([.D 28,.E 2] ++ (.pos 0 21 ::
    ([.G 16] ++ (.open4 0 :: (lastRounds ++ ([.E 517,.B] ++ (.pos 1 20 ::
    .open4 1 :: (lastSum ++ [])))))))))) := by decide +kernel
set_option maxHeartbeats 3200000 in
theorem suffix_geometry :
    row0.t = 27 ∧ row0.h = 22 ∧ row0.per = 5 ∧ row0.row = 1552 ∧ row0.pd0 + 6 ≤ plan.length ∧
    1 ≤ row0.pd0 ∧ (plan.getD row0.pd0 default).len = 72 ∧
    (∀ i : Fin 6, 1 ≤ i.val → (plan.getD (row0.pd0+i.val) default).len = 32) ∧
    row1.t = 20 ∧ row1.h = 20 ∧ row1.per = 6 ∧ row1.row = 512 ∧ row1.pd0 + 4 ≤ plan.length ∧
    1 ≤ row1.pd0 ∧ (plan.getD row1.pd0 default).len = 40 ∧
    (∀ i : Fin 4, 1 ≤ i.val → (plan.getD (row1.pd0+i.val) default).len = 32) ∧
    (shape.levels.getD 1 default).ht = 20 ∧ (shape.levels.getD 1 default).leafB / 8 = 64 ∧
    (shape.levels.getD 0 default).draws - 1 = 5 ∧ (shape.levels.getD 1 default).draws - 1 = 3 ∧
    laneW4 plan openCursor = address 0 ∧ laneW4 plan hiCursor = address 24 ∧
    laneW4 plan oodCursor = address 27 ∧ address 28 = address 27 + 9 * 28 ∧
    laneW4 plan pos0Cursor = address 29 ∧ address 29 = eLane6 plan row0.pd0 + 5 + 4 ∧
    laneW4 plan lamCursor = address 30 ∧ laneW4 plan lastCursor = address 32 ∧
    laneW4 plan scCursor = address 47 ∧ laneW4 plan pos1Cursor = address 49 ∧
    address 49 = eLane6 plan row1.pd0 + 5 + 0 ∧ laneW4 plan sumCursor = address 51 := by
  decide +kernel
def suffixProgram (σc : C2) (w0 : List RndC → List C2 → Cell → BM C2) :=
  openingProgram ccbC gateC σc w0 (address 0) (address 24) (address 27) (address 28)
    (address 29) (address 30) (address 32) (address 47) (address 49) (address 51)
    row0 row1 (eLane6 plan row0.i0) (eLane6 plan row1.i0)
end Packed674.Unified.Terminal
end
section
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
end
section
section ScopeTerminalAcceptance
namespace Packed674.Unified.Terminal
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Subfield32.Fast
open Lvm6.Subfield32.Snd Packed674.Machine LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
def FrontBound (vk c : Digest) (front : ByteArray) :=
  ok₂ vk c (hdrBytesB front) = true
theorem bind_final {front : ByteArray} {vk c : Digest} {h : Header}
    (ok : FrontBound vk c front)
    (link : Links h (hdrView P17B (hdrBytesB front))) :
    h.vk = vk ∧ c = nodeStmt h.A h.B := by
  have hdr : ok₂ vk c (hdrBytesB front) = true := ok
  obtain ⟨_,hc,hvk,_⟩ := hdrB_of_ok hdr
  have len : (hdrView P17B (hdrBytesB front)).n.toNat = 2^17 :=
    (hdrView_of_checks P17B vk c _ (Bool.and_eq_true_iff.mp hdr).2).1.n_eq
  exact ⟨link.key.trans hvk, by rw [link.previous, link.fresh, hc, len]⟩
end Packed674.Unified.Terminal
namespace Packed674.Unified.Terminal.Placement
open RecursionFast LeanVM.Parameters Lvm Lvm.QSig Lvm6 Lvm6.X Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
variable (q : Stack) (pub : Nat → K)
attribute [local irreducible] decoded Emit.packet parse replay decision
end Packed674.Unified.Terminal.Placement
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.Typed
open Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Asm Placement
open Lvm6.V Lvm6.Subfield32.Fast Lvm6.Subfield32.Snd Packed674.Machine
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 30000
attribute [local irreducible] Emit.packet Emit.plan Emit.openings shape schedule decision
  reassemble4 walk4 replay parse validHeader circuit program beforeOpening
theorem cells_one {ly : Lay} (ok : aliases ly = true) (q : Stack) (pub : Nat → K) :
    restoredWords q pub ly.one = 1 := by
  have a : Placement.aligned ly = true := (Bool.and_eq_true_iff.mp ok).2
  have h : ly.one = oneY := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).2
  rw [h,restored_public _ _ _ (by decide)]
  rfl
theorem packet_replay {M : Mem} {q : Stack} {pub : Nat → K}
    (c : Cells M q pub) (f : HeaderFacts M sigI4) (tr : TraceFacts (wsOf M))
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (arith : Arithmetic M (localHeader M (Emit.packet q).π)) :
    (replay decision (localHeader M (Emit.packet q).π)).runSeq (Emit.packet q).tr = some true := by
  have wire : (localHeader M (Emit.packet q).π).wire = reassemble4 plan (decode6 plan (wsOf M)) := by
    rw [c.trace_eq]
    unfold localHeader Emit.packet
    rfl
  rw [← c.trace_eq]
  obtain ⟨first,drop,sch⟩ := schedule_alignment
  exact replay_start Emit.geometry.2.2.1 tr.chain first drop sch (packet_parse c f).2 wire
    (walk_of_arithmetic gs ks tr wire arith)
noncomputable def memory (ly : Lay) (q : Stack) (x : Lvm6.Hdr) := memOf ly (restoredWords q (publicWords x))
theorem checked {front : ByteArray} {vk c : Digest} {ly : Lay} {q : Stack}
    (bound : FrontBound vk c front)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (base : guard ly = true) (aliasesOK : aliases ly = true) (s : Sponge q)
    (good : Lvm6.Ty.WiringRelE program ly (restoredWords q (publicWords (hdrView P17B (hdrBytesB front)))))
    (arith : let M := memory ly q (hdrView P17B (hdrBytesB front))
             Satisfied ly (restoredWords q (publicWords (hdrView P17B (hdrBytesB front)))) →
             HeaderFacts M sigI4 → TraceFacts (wsOf M) → Arithmetic M (localHeader M (Emit.packet q).π)) :
    ∃ h, Emit.Checked vk c q h := by
  let x := hdrView P17B (hdrBytesB front)
  have cells := aliases_sound aliasesOK q (publicWords x)
  have sat := guard_sound base (cells_one aliasesOK q _) good
  obtain ⟨tr,f,sig⟩ := sat.authenticate s cells cells.flag
  obtain ⟨key,stmt⟩ := bind_final bound (packet_links cells f)
  have run := packet_replay cells f tr gs ks (arith sat f tr)
  have eq : digAt (memory ly q x).k sigI4.vk = vk := f.key.symm.trans key
  exact ⟨_,Emit.checked_of_replay key stmt (packet_parse cells f).1
    (by rw [← eq]; exact sig) run⟩
end Packed674.Unified.Terminal
end ScopeTerminalAcceptance
section ScopeTerminalSound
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
open Placement Lvm6.V Lvm6.Subfield32.Fast Lvm6.Subfield32.Snd Packed674.Machine
variable {M : Mem} {t : TreeOutC} {o : PureOutE} {r : Results} {rp : RingPhC}
  {ctx : Ctx} {z one : C2} {cl : StackClaim6}
def initialWeight (t : TreeOutC) (o : PureOutE) (z one : C2) (rp : RingPhC)
    (rc : List RndC) (τ : List C2) (g : Cell) :=
  pointWeight t o z one rp (τ ++ rc.map (·.α)) g
theorem suffix_eq (t : TreeOutC) (o : PureOutE) (z one : C2) (rp : RingPhC) :
    Cost.afterBatch t o layLeaf4 layPure4 ccbC gateC z one rp =
      suffixProgram rp.val (initialWeight t o z one rp) := by
  rfl
attribute [local irreducible] Emit.packet Emit.plan Emit.openings shape schedule decision
  reassemble4 walk4 replay parse validHeader circuit program beforeOpening Cost.afterBatch
  layLeaf4 layPure4 pointWeight suffixProgram
theorem weight_ok (y : Hdr4) (rep : Matches M t o r)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (mode : ev2 M o.isB2 = 1) (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (ring : RingPhRep (slices (r.high y) r.low) (r.stackClaims M y) M rp cl) :
    WAt (ℓ := 8) (fun M' => M' = M) (Unified.w₀4 cl) (initialWeight t o z one rp) := by
  intro c M' h rc rs hr hl τ hτ gate hg
  subst M'
  have n : τ.length = 14 := hτ
  have hxlen : (τ ++ rc.map (·.α)).length = 22 := by
    rw [List.length_append,List.length_map,List.Forall₂.length_eq hr,hl,n]
  refine hsA_mono (point_weight y rep gs ks mode hz hone ring hxlen hg) fun w hw => ?_
  have hα : (rs.map (·.α)).length = 8 := by rw [List.length_map,hl]
  have hma : Lvm6.Whir.MA ((rs.map (·.α)).length + 14) (Unified.w₀4 cl).2 := by
    rw [hα]; exact Unified.MA_w₀4 _ (batch_ma rep y ring)
  rw [wFolds_snd 8 rs _ hl,foldsT_MA _ _ 14 hma]
  have hpad : Lvm6.Whir.padN 22 (rs.map (·.α) ++ τ.map (ev2 M)) = rs.map (·.α) ++ τ.map (ev2 M) := by
    have e : (rs.map (·.α) ++ τ.map (ev2 M)).length = 22 := by
      rw [List.length_append,hα,List.length_map,n]
    exact List.ext_getElem (by simp [Lvm6.Whir.padN,e]) fun i _ h2 => by
      simp only [Lvm6.Whir.padN,List.getElem_ofFn]; rw [List.getD_eq_getElem _ _ h2]
  unfold Unified.w₀4
  dsimp only
  rw [hpad,List.drop_left' hα,List.take_left' hα,hw,List.map_append,rndsRep_alpha hr]
theorem opening_sound (q : Stack) (g : gateC.val M = 1)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true) : OpeningReplay M q ctx := by
  intro vs seg t o p r z one rp cl ok hz hone mode rep ring
  rw [suffix_eq] at ok
  exact suffix_after (batch_ma rep _ ring) g ring.2
    (weight_ok _ rep gs ks mode hz hone ring) ok seg.opens
theorem arithmetic {ly : Lay} {u : Nat → FK} {q : Stack} {x : Lvm6.Hdr}
    (c : Cells (memOf ly u) q (publicWords x)) (n : x.accIn.1.length = 44)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (ok : Grid.matrix x) (sat : Satisfied ly u) :
    Arithmetic (memOf ly u) (localHeader (memOf ly u) (Emit.packet q).π) := by
  have g : gateC.val (memOf ly u) = 1 := by
    change FE.ofK ((memOf ly u).k (pbC+1)) = 1
    rw [c.flag]; rfl
  exact arithmetic_of_opening c n ok sat (opening_sound q g gs ks)
theorem grid_checked {front : ByteArray} {vk c : Digest} {ly : Lay} {q : Stack}
    (bound : FrontBound vk c front)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (base : guard ly = true) (aliasesOK : aliases ly = true)
    (good : Grid.Compact.good Packed674.Compact.columns ly (hdrView P17B (hdrBytesB front)) q) :
    ∃ h, Emit.Checked vk c q h := by
  apply checked bound gs ks base aliasesOK good.2.1 good.2.2
  intro M sat _ _
  have n : (hdrView P17B (hdrBytesB front)).accIn.1.length = 44 := by
    simp only [hdrView,List.length_map,List.length_range]; rfl
  exact arithmetic (aliases_sound aliasesOK _ _) n gs ks good.1 sat
end Packed674.Unified.Terminal
end ScopeTerminalSound
section ScopeTerminalWiring
namespace Packed674.Unified.Terminal
open RecursionFast Lvm6 Packed674.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
theorem wiring (vk : Digest) : Emit.Wiring vk Binding.extra := by
  intro L π c a u flag accepted paid e paths
  have eligible := paid.eligible e (paid.holds e paths)
  obtain ⟨_,base,aliasesOK,_⟩ := live_sound accepted.live_ok
  simp only [V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨gs,ks⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := flag
  obtain ⟨f,_,_,_,_,he,_,ok,_⟩ := accepted.start
  have eq := Option.some.inj (he.symm.trans paid.valid.expanded)
  subst f
  exact grid_checked (expanded_header paid.valid.expanded ok) gs ks base aliasesOK eligible
end Packed674.Unified.Terminal
end ScopeTerminalWiring
end
