import TerminalStorage
import TerminalHeader
import UnifiedInstance
import SparsePack003
import UnifiedSignature
import SparsePack008

section ScopeTerminalView
namespace Packed674.Unified.Terminal.Placement
open RecursionFast LeanVM.Parameters Lvm Lvm.QSig Lvm6 Lvm6.X Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

variable (q : Stack) (pub : Nat → K)

theorem stream_view {i : Nat} (hi : i < 34875) :
    (K.lane (view q pub (trY+i))).toBitVec = Emit.lane q i := by
  unfold view
  rw [ite_eq_right (by omega), ite_eq_left (by unfold sigY; omega), Nat.add_sub_cancel_left,
    stream, ite_eq_left hi]
  rfl

theorem signature_view :
    (Emit.packet q).σ = sigAt' (fun y => ⟨K.lane (view q pub y)⟩) sigY := by
  unfold Emit.packet
  apply sigOf_eq_sigAt4
  intro i hi
  unfold view
  rw [ite_eq_right (by unfold sigY; omega), ite_eq_right (by omega), ite_eq_left (by unfold pubY; omega),
    Nat.add_sub_cancel_left, signature, ite_eq_left hi]
  unfold Emit.lane stW sigBase streamBase
  rw [Nat.add_assoc]
  rfl

theorem trace_view :
    Q.decode6 Emit.plan ((List.range 34875).map (fun i => (K.lane (view q pub (trY+i))).toBitVec)) =
      (Emit.packet q).tr := by
  have eq := List.map_congr_left (l := List.range 34875) fun i hi =>
    stream_view q pub (List.mem_range.mp hi)
  rw [eq]
  have f := plan4OutFacts_of_ok Emit.geometry.2.2.2
  exact decode6_readTrace4 (Emit.lane q) f.hPlens (fun l hl => (f.hLens8 l hl).1) (le_of_eq f.hTot)

/-- The arithmetic verifier and the outer extractor read exactly the same
    proof, including both the ordered authentication trace and its signature. -/
def decoded (words : Nat → K) : Signed :=
  let tr := Q.decode6 Emit.plan ((List.range 34875).map (fun i => (K.lane (words (trY+i))).toBitVec))
  ⟨Link4.reassemble4 Emit.plan tr, tr, sigAt' (fun y => ⟨K.lane (words y)⟩) sigY⟩

theorem decoded_eq : decoded (view q pub) = Emit.packet q :=
  congrArg₂ (fun tr sig => (⟨Link4.reassemble4 Emit.plan tr, tr, sig⟩ : Signed))
    (trace_view q pub) (signature_view q pub).symm

theorem public_view {i : Nat} (hi : i < 1024) : view q pub (pubY+i) = pub i := by
  unfold view
  rw [ite_eq_right (by unfold pubY sigY; omega), ite_eq_right (by unfold pubY; omega),
    ite_eq_right (by omega), ite_eq_left (by unfold xsY; omega), Nat.add_sub_cancel_left]

private theorem window_at {r : Nat} (hr : r < 449) (l : Nat) (f : Nat → Nat → K) :
    window (512*l + 60 + r) f = f r l := by
  unfold window
  rw [ite_eq_left (by omega), show (512*l+60+r) % 512 - 60 = r by omega,
    show (512*l+60+r) / 512 = l by omega]

theorem x_view {r l : Nat} (hr : r < 449) (hl : l < 17) :
    view q pub (xsY + (512*l+60+r)) = msg q (2052+r) l := by
  unfold view
  rw [ite_eq_right (by unfold xsY pubY sigY; omega),
    ite_eq_right (by unfold xsY pubY; omega),
    ite_eq_right (by unfold xsY; omega),
    ite_eq_right (by omega),
    ite_eq_left (by unfold ysY; omega)]
  rw [Nat.add_sub_cancel_left, window_at hr]

theorem y_view {r l : Nat} (hr : r < 449) (hl : l < 4) :
    view q pub (ysY + (512*l+60+r)) = unpackStack32 q (yAddr (2052+r) l) := by
  unfold view
  rw [ite_eq_right (by unfold ysY xsY pubY sigY; omega),
    ite_eq_right (by unfold ysY xsY pubY; omega),
    ite_eq_right (by unfold ysY xsY; omega),
    ite_eq_right (by unfold ysY; omega),
    ite_eq_right (by omega),
    ite_eq_left (by unfold mdY; omega)]
  rw [Nat.add_sub_cancel_left, window_at hr]

theorem digest_view {l : Nat} (hl : l < 4) :
    view q pub (mdY+l) = unpackStack32 q (yAddr 2051 l) := by
  unfold view
  rw [ite_eq_right (by unfold mdY ysY xsY pubY sigY; omega),
    ite_eq_right (by unfold mdY ysY xsY pubY; omega),
    ite_eq_right (by unfold mdY ysY xsY; omega),
    ite_eq_right (by unfold mdY ysY; omega),
    ite_eq_right (by unfold mdY; omega),
    ite_eq_right (by omega),
    ite_eq_left (by unfold oneY; omega)]
  rw [Nat.add_sub_cancel_left]

end Packed674.Unified.Terminal.Placement
end ScopeTerminalView

section ScopeTerminalCells
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Typed
open Lvm6 Lvm6.Tower32 Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Placement
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

structure Cells (M : Mem) (q : Stack) (pub : Nat → K) : Prop where
  x : ∀ r < 449, ∀ l < 17,
    M.k (sigI4.xs + 17 * r + l) = FK.ofBF64 (msg q (2052+r) l)
  y : ∀ r < 449, ∀ l < 4,
    M.k (sigI4.ys + 4 * r + l) = FK.ofBF64 (unpackStack32 q (yAddr (2052+r) l))
  md : ∀ l < 4, M.k (sigI4.md+l) = FK.ofBF64 (unpackStack32 q (yAddr 2051 l))
  stream : ∀ i < 65536, M.k (sbC+i) = FK.ofBF64 (Placement.stream q i)
  sigma : ∀ i < 597, M.k (sigI4.sg+i) = words q pub (sigY+i)
  input : ∀ i < 1024, M.k (pbC+i) = FK.ofBF64 (pub i)

theorem laneCheck_sound {ly : Lay} {c w n stride : Nat} (h : laneCheck ly c w n stride = true)
    (wide : 1 < n) (z : Nat → FK) {r l : Nat} (hr : r < stride) (hl : l < n) :
    (memOf ly z).k (c+n*r+l) = z (w+stride*l+r) := by
  simp only [laneCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hB,hC⟩,hd⟩ := h
  have hm := Nat.mul_le_mul_left n hr
  rw [Nat.mul_succ] at hm
  have hj : n*r+l < n*stride := by omega
  have hcst : ly.cst? (c + (n*r+l)) = none := by
    simp only [Lay.cst?, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, not_and, not_lt]
    intro a ha h1
    have := hC _ ha
    omega
  have hown : ly.owner? .K (c + (n*r+l)) = none := by
    simp only [Lay.owner?, List.find?_eq_none, List.mem_range, decide_eq_true_eq, not_and, not_lt]
    intro b hb h1
    have hm' : ly.blocks.getD b default ∈ ly.blocks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      exact List.getElem_mem hb
    have := hB _ hm'
    simp only [BLay.st, BLay.tw] at h1 ⊢
    omega
  have hdr : ly.dreg? .K (c + (n*r+l)) = some (lanes c w n stride) :=
    (firstCover_find c (n*stride) _ _ hd _ hj).1
  rw [Nat.add_assoc]
  change (ly.cst? _).getD (z (ly.wordK _)) = _
  rw [hcst, Option.getD_none, Lay.wordK, hown]
  simp only [Lay.wordD, hdr, DReg.word, lanes, ite_eq_right (by omega : ¬ n ≤ 1), Nat.add_sub_cancel_left]
  simp only [
    Nat.add_comm (n*r), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_left _ _ (by omega : n > 0), Nat.div_eq_of_lt hl, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl,
    Option.map_some, Option.getD_some]

private theorem cell {ly : Lay} {c w n : Nat} (h : cellsAtRB ly c w n = true) (z : Nat → FK)
    {i : Nat} (hi : i < n) : (memOf ly z).k (c+i) = z (w+i) := by
  obtain ⟨nc,addr⟩ := cellsAtRB_sound h i hi
  change (ly.cst? _).getD (z (ly.wordK _)) = _
  rw [nc,Option.getD_none,addr]

theorem aliases_sound {ly : Lay} (ok : aliases ly = true) (q : Stack) (pub : Nat → K) :
    Cells (memOf ly (words q pub)) q pub := by
  simp only [aliases,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨tr,sg⟩,pb⟩,x⟩,y⟩,md⟩,_⟩ := ok
  refine ⟨?_,?_,?_,?_,fun i hi => cell sg _ hi,?_⟩
  · intro r hr l hl
    have eq : sigI4.xs + 17*r+l = xsC + 17*(60+r)+l := by
      simp only [sigI4,sigI,ksRowOff4]; omega
    rw [eq,laneCheck_sound x (by decide) _ (by omega) hl,words,
      show xsY+512*l+(60+r) = xsY+(512*l+60+r) by omega,x_view q pub hr hl]
  · intro r hr l hl
    have eq : sigI4.ys + 4*r+l = ysC + 4*(60+r)+l := by
      simp only [sigI4,sigI,ksRowOff4]; omega
    rw [eq,laneCheck_sound y (by decide) _ (by omega) hl,words,
      show ysY+512*l+(60+r) = ysY+(512*l+60+r) by omega,y_view q pub hr hl]
  · intro l hl
    have h := laneCheck_sound md (by decide) (words q pub) (by decide : 0 < 1) hl
    simpa only [sigI4,sigI,mul_zero,Nat.add_zero,one_mul,words,digest_view q pub hl] using h
  · intro i hi
    rw [cell tr _ hi,words,Placement.view,ite_eq_right (by omega),ite_eq_left (by unfold sigY; omega),
      Nat.add_sub_cancel_left]
  · intro i hi
    rw [cell pb _ hi,words,public_view q pub hi]

end Packed674.Unified.Terminal
end ScopeTerminalCells

section ScopeUnifiedDigest
namespace Packed674.Unified.Terminal.Placement
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.KG
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Emit (plan)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

variable {q : Stack} {M : Mem} {pub : Nat → K}

theorem message_byte (c : Cells M q pub) {p : Nat} (hp : p < 279072) :
    msgBytes (msg q) (p/136) (p%136) = (wordsBytes (wsOf M)).getD p 0 := by
  have hb : p % 136 % 8 < 8 := Nat.mod_lt _ (by decide)
  have e : p = 8 * (17 * (p / 136) + p % 136 / 8) + p % 136 % 8 := by omega
  have hc := (laneK_wsOf M (j := 17*(p/136)+p%136/8) (by omega)).trans (c.stream _ (by omega))
  have hl : lw (wsOf M) (17*(p/136)+p%136/8) = (stream q (17*(p/136)+p%136/8)).toBitVec.toNat := by
    rw [← laneK_val, hc]
    rfl
  conv_rhs => rw [e]
  rw [byte_of_lane _ _ _ hb, toUInt8_mod, hl]
  simp only [msgBytes, msg, ite_eq_left (show p/136 < 2052 by omega)]
  exact Lvm6.QK.W.byteW_lane6 _ hb

theorem trace_digest (s : Sponge q) (c : Cells M q pub) (facts : TraceFacts (wsOf M)) :
    Lvm.KSponge.stDigest (st q 2051) = traceDigest (decode6 plan (wsOf M)) := by
  have hin : ∀ i, 0 < i → i < Lvm.KSponge.nBlk 279000 → cont i = true := by
    intro i hi hu
    change i < 2052 at hu
    simp [cont, show 1 ≤ i by omega, hu]
  refine traceDigest_of_KS 12 (column q) _ _ _ (spongeRel s) 279000 (by decide) hin ?_ _ ?_
  · intro p h1 h2
    change p < 279072 at h2
    rw [show p / RecursionFast.Keccak.rate = p / 136 from rfl,
        show p % RecursionFast.Keccak.rate = p % 136 from rfl, message_byte c h2]
    exact facts.pad p h1 h2
  · rw [← facts.encoded]
    have hsz : 279000 ≤ (wordsBytes (wsOf M)).length := by
      rw [wordsBytes_length, wsOf_length]
      decide
    refine List.ext_getElem (by rw [Lvm.KSponge.streamOf_length, List.length_take]; omega) fun p h1 h2 ↦ ?_
    have hp : p < 279000 := by rw [Lvm.KSponge.streamOf_length] at h1; exact h1
    simp only [Lvm.KSponge.streamOf, List.getElem_ofFn, List.getElem_take]
    rw [show p / RecursionFast.Keccak.rate = p / 136 from rfl,
      show p % RecursionFast.Keccak.rate = p % 136 from rfl, message_byte c (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem signature_inputs (s : Sponge q) (c : Cells M q pub) (facts : TraceFacts (wsOf M)) :
    SigKSin sigI4 M.k ∧ digAt M.k sigI4.md = traceDigest (decode6 plan (wsOf M)) := by
  have h : SignatureCells q M.k := ⟨c.x,c.y,c.md⟩
  exact ⟨sig_inputs s h, (md_eq h).trans (trace_digest s c facts)⟩

end Packed674.Unified.Terminal.Placement
end ScopeUnifiedDigest

section ScopeTerminalPacket
namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.KG
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm.X (lanesOf)
open Lvm6.X Lvm6.Inner4Ary.Out Lvm6.Tower32 Placement
open Emit (plan)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 30000

variable {q : Stack} {M : Mem} {pub : Nat → K}

theorem Cells.lane_eq (c : Cells M q pub) (i : Nat) (hi : i < 34875) :
    (M.k (sbC+i)).val.toBitVec = Emit.lane q i := by
  rw [c.stream i (by omega), Placement.stream, ite_eq_left hi]
  rfl

theorem Cells.trace_eq (c : Cells M q pub) :
    decode6 plan (wsOf M) = (Emit.packet q).tr := by
  have f := plan4OutFacts_of_ok Emit.geometry.2.2.2
  have n : 6 + lanesOf (blkLens Emit.spec.trBlks) = 34875 := f.hTot
  unfold wsOf
  rw [decode6_readTrace4 _ f.hPlens (fun l hl => (f.hLens8 l hl).1) (by omega)]
  exact readTrace6_congr _ fun i hi => c.lane_eq i (by omega)

theorem Cells.sig_eq (c : Cells M q pub) :
    (Emit.packet q).σ = sigAt' M.k sigI4.sg := by
  unfold Emit.packet
  apply sigOf_eq_sigAt4
  intro i hi
  rw [c.sigma i hi]
  unfold words Placement.view
  rw [ite_eq_right (by unfold sigY; omega), ite_eq_right (by omega), ite_eq_left (by unfold pubY; omega),
    Nat.add_sub_cancel_left, signature, ite_eq_left hi]
  unfold Emit.lane stW sigBase streamBase
  rw [Nat.add_assoc]
  rfl

open Lvm.Typed Lvm.Loop.Build Lvm6.Inner4Ary.Asm

attribute [local irreducible] reduce Cost.directLinks Cost.opening signedHeader

private theorem parts {α β γ : Type} {c : Ctx} {p : Ptr}
    (r : BM (α × β)) (ln : BM Unit) (sg : BM γ) (op : α → β → BM Unit)
    (u : BM (α × β × γ)) (hu : u = (do
      let (t,o) ← r
      ln
      let so ← sg
      pure (t,o,so)))
    (h : Ok c M (do let (t,o,_) ← u; op t o) p) :
    Ok c M r p ∧ (∃ d, Ok c M ln d) ∧ (∃ a, Ok c M sg a ∧ (u p).1.2.2 = (sg a).1) ∧
    ∃ b, Ok c M (op (r p).1.1 (r p).1.2) b := by
  subst u
  obtain ⟨hb,ho,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨hr,hd,e₀⟩ := Lvm.QSig.ok_bind' hb
  generalize (r p).1 = z at hd e₀ ⊢
  cases z
  obtain ⟨hl,hh,e₁⟩ := Lvm.QSig.ok_bind' hd
  obtain ⟨hs,_,e₂⟩ := Lvm.QSig.ok_bind' hh
  have eq := e₀.trans (e₁.trans e₂)
  rw [pure_apply_eq] at eq
  rw [eq] at ho ⊢
  exact ⟨hr,⟨_,hl⟩,⟨_,hs,rfl⟩,⟨_,ho⟩⟩

theorem circuit_parts {c : Ctx} {p : Ptr} (h : Ok c M circuit p) :
    Ok c M reduce p ∧ (∃ d, Ok c M Cost.directLinks d) ∧
    (∃ u, Ok c M (signedHeader sigI4) u ∧
      (beforeOpening p).1.2.2 = (signedHeader sigI4 u).1) ∧
    ∃ r, Ok c M (Cost.opening (reduce p).1.1 (reduce p).1.2 layLeaf4 layPure4 ccbC gateC) r := by
  exact parts reduce Cost.directLinks (signedHeader sigI4)
    (fun t o => Cost.opening t o layLeaf4 layPure4 ccbC gateC) beforeOpening rfl h

attribute [local irreducible] Emit.packet Emit.plan beforeOpening sigSpecsW

/-- The arithmetic circuit authenticates the same trace and signature
    emitted twice by the outer extractor. -/
theorem Satisfied.authenticate {ly : Lay} {z : Nat → FK} (sat : Satisfied ly z)
    (s : Sponge q) (c : Cells (memOf ly z) q pub) (flag : (memOf ly z).k (pbC+1) = 1) :
    TraceFacts (wsOf (memOf ly z)) ∧ HeaderFacts (memOf ly z) sigI4 ∧
    SigOk (digAt (memOf ly z).k sigI4.vk) (traceDigest (Emit.packet q).tr) (Emit.packet q).σ = true := by
  obtain ⟨_,⟨_,hl⟩,⟨_,hs,eq⟩,_⟩ := circuit_parts sat.main
  have tr := trace_facts sat.aux flag sat.rows hl
  obtain ⟨ks,md⟩ := signature_inputs s c tr
  have bits := bitsOuts4 sat.aux.bits sat.rows
  have facts : HeaderFacts (memOf ly z) sigI4 := by
    refine signedHeader_sound hs flag ks rfl rfl (bits _ ?_) ?_
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    · intro S h
      rw [← eq] at h
      exact bits S (List.mem_append_left _ (List.mem_append_left _ h))
  refine ⟨tr,facts,?_⟩
  rw [c.sig_eq,← c.trace_eq,← md]
  exact facts.signed

end Packed674.Unified.Terminal
end ScopeTerminalPacket
