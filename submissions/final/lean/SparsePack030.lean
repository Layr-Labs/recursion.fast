import SparsePack029
import SparsePack013
import TerminalWeight
import TerminalTail
import UnifiedInstance

section ScopeTerminalAcceptance
namespace Packed674.Unified.Terminal
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Subfield32.Fast
open Lvm6.Subfield32.Snd Packed674.Machine LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

theorem bind_final {a : Packet} {π : Proof} {vk c : Digest} {L : Log} {h : Header}
    (accepted : Packed674.Front.Accepted L vk c π) (valid : a.Valid L π)
    (link : Links h (hdrView P17B (hdrBytesB a.front))) :
    h.vk = vk ∧ c = nodeStmt h.A h.B := by
  obtain ⟨f,_,_,_,_,he,_,ok,_⟩ := accepted.start
  have eq := Option.some.inj (he.symm.trans valid.expanded)
  subst f
  have hdr := expanded_header valid.expanded ok
  obtain ⟨_,hc,hvk,_⟩ := hdrB_of_ok hdr
  have len : (hdrView P17B (hdrBytesB a.front)).n.toNat = 2^17 :=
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

open Lvm6.V Lvm6.Subfield32.Fast Lvm6.Subfield32.Snd Packed674.Machine in
theorem checked {a : Packet} {π : Proof} {vk c : Digest} {L : Log} {h : Header}
    (accepted : Packed674.Front.Accepted L vk c π) (valid : a.Valid L π)
    (link : Links h (hdrView P17B (hdrBytesB a.front)))
    (read : parse (decoded (view q pub)).π = some h)
    (signed : SigOk h.vk (traceDigest (decoded (view q pub)).tr) (decoded (view q pub)).σ = true)
    (run : (replay decision h).runSeq (decoded (view q pub)).tr = some true) :
    Emit.Checked vk c q h := by
  obtain ⟨key,stmt⟩ := bind_final accepted valid link
  rw [decoded_eq] at read signed run
  rw [key] at signed
  exact Emit.checked_of_replay key stmt read signed run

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
    words q pub ly.one = 1 := by
  have a : Placement.aligned ly = true := (Bool.and_eq_true_iff.mp ok).2
  have h : ly.one = oneY := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).2
  rw [h]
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

def memory (ly : Lay) (q : Stack) (x : Lvm6.Hdr) := memOf ly (words q (publicWords x))

/-- The arithmetic implication is the only semantic premise left over the
    typed program. Both acceptance checks use this exact signed packet. -/
theorem checked {a : Packet} {π : Proof} {vk c : Digest} {L : Log} {ly : Lay} {q : Stack}
    (accepted : Packed674.Front.Accepted L vk c π) (valid : a.Valid L π)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (base : guard ly = true) (aliasesOK : aliases ly = true) (s : Sponge q)
    (good : Lvm6.Ty.WiringRelE program ly (words q (publicWords (hdrView P17B (hdrBytesB a.front)))))
    (arith : let M := memory ly q (hdrView P17B (hdrBytesB a.front))
             Satisfied ly (words q (publicWords (hdrView P17B (hdrBytesB a.front)))) →
             HeaderFacts M sigI4 → TraceFacts (wsOf M) → Arithmetic M (localHeader M (Emit.packet q).π)) :
    ∃ h, Emit.Checked vk c q h := by
  let x := hdrView P17B (hdrBytesB a.front)
  have cells := aliases_sound aliasesOK q (publicWords x)
  have sat := guard_sound base (cells_one aliasesOK q _) good
  obtain ⟨tr,f,sig⟩ := sat.authenticate s cells cells.flag
  obtain ⟨key,stmt⟩ := bind_final accepted valid (packet_links cells f)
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

/-- Terminal circuit satisfaction yields the signed, exactly replayed
    intermediate proof for both members of the authenticated pair. -/
theorem grid_checked {a : Packet} {π : Proof} {vk c : Digest} {L : Log} {ly : Lay} {q : Stack}
    (accepted : Packed674.Front.Accepted L vk c π) (valid : a.Valid L π)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (base : guard ly = true) (aliasesOK : aliases ly = true)
    (good : Grid.good ly (hdrView P17B (hdrBytesB a.front)) q) :
    ∃ h, Emit.Checked vk c q h := by
  apply checked accepted valid gs ks base aliasesOK good.2.1 good.2.2
  intro M sat _ _
  have n : (hdrView P17B (hdrBytesB a.front)).accIn.1.length = 44 := by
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

/-- The paid opening recovers the stack consumed by the machine extractor.
    Grid satisfaction authenticates one signed proof for both child statements. -/
theorem wiring (vk : Digest) : Emit.Wiring vk Binding.extra := by
  intro L π c a u flag accepted paid e paths
  have eligible := paid.eligible e (paid.holds e paths)
  obtain ⟨_,base,aliasesOK,_⟩ := live_sound accepted.live_ok
  simp only [V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨gs,ks⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := flag
  obtain ⟨h,ok⟩ := grid_checked accepted paid.valid gs ks base aliasesOK eligible
  exact ⟨h,ok.key,ok.statement,ok.read,ok.signed,ok.replayed⟩

end Packed674.Unified.Terminal
end ScopeTerminalWiring
