import JointDispatch
import UnifiedFast
import UnifiedNodeOut

section ScopeUnifiedDispatch
namespace Packed674.Unified
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm6 Lvm6.X Lvm6.Inner4Ary
open Packed674.Machine RecursionFast.WitnessSending
open scoped NNReal
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def tag (π : Proof) : Bool := π.data.getD 7 0 == 50

def dispatch : SProg := fun vk c π =>
  if tag π then Packed674.Unified.verifier vk c π else JointInner.dispatch vk c π

theorem previous_tag {vk c : Digest} {π : Proof} {tr : Trace}
    (ok : (JointInner.dispatch vk c π).runSeq tr = some true) : tag π = false := by
  unfold JointInner.dispatch at ok
  split_ifs at ok with h
  · simp only [JointInner.tag, beq_iff_eq] at h
    simp [tag, h]
  · rcases sparse_tags ok with h | h <;> simp [tag, h]

private theorem dispatch_eq {vk c : Digest} {π : Proof} {tr : Trace}
    (ok : (JointInner.dispatch vk c π).runSeq tr = some true) :
    dispatch vk c π = JointInner.dispatch vk c π := by
  simp [dispatch, previous_tag ok]

theorem preserve {vk c : Digest} {s : Signed} (accepted : accV JointInner.dispatch vk c s = true) :
    accV dispatch vk c s = true :=
  preserve_signed dispatch_eq accepted

theorem lift_rel {vk c : Digest} {w : Wit} (h : Rel (accV JointInner.dispatch vk) c w) :
    Rel (accV dispatch vk) c w :=
  preserve_relation dispatch_eq h

theorem inner_accepts (S : Submission) (hv : S.V = Vwith dispatch)
    (hq : S.qV = qVlvm) (vk c : Digest) (p : Signed)
    (h : Lvm6.Inner4Ary.Node.VInner4Acc vk c p = true) : S.acc vk c p = true := by
  rw [acc_eq dispatch S hv hq]
  exact preserve (JointInner.preserve (accV_sparse_of_VInner4Acc vk c p h))

theorem routes (S : Submission) (hv : S.V = Vwith dispatch) (π : Proof)
    (h : Header) (read : parse π = some h) (c : Digest) :
    S.V h.vk c π = Packed674.Unified.verifier h.vk c π := by
  unfold parse at read
  split_ifs at read with bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at bad
  have byte (i : ℕ) (hi : i < 8) : π.data.getD i 0 = "SUniWH02".toUTF8.get! i := by
    rw [← bad.2, extract_getBang_lt hi (by omega)]
  have hs : isS π = true := by rw [isS, byte 0 (by decide)]; decide
  have ht : tag π = true := by rw [tag, byte 7 (by decide)]; decide
  rw [hv, V_S dispatch _ _ _ hs, dispatch, ite_eq_left ht]

theorem single_replay (S : Submission) (hv : S.V = Vwith dispatch)
    (h : Header) (J : Signed) (read : parse J.π = some h) :
    Rel (S.acc h.vk) (nodeStmt h.A h.B) (.node h.A h.B J J) ↔
      J.π.size < 2^64 ∧ J.tr.length ≤ S.qV ∧ (∀ e ∈ J.tr, e.1.size ≤ queryCap) ∧
      SigOk h.vk (traceDigest J.tr) J.σ = true ∧ (replay decision h).runSeq J.tr = some true :=
  outer S _ h J read (routes S hv J.π h read)

end Packed674.Unified
end ScopeUnifiedDispatch

section ScopeUnifiedBinding
namespace Packed674.Unified.Emit
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm.Replay Lvm.QLink
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

private theorem initial : ∃ rest, blkLens spec.trBlks = 984 :: rest := by
  refine ⟨(blkLens spec.trBlks).tail, ?_⟩
  exact of_decide_eq_true (by decide +kernel)

private theorem header (m : Mem) (tB sB : Nat) :
    ∃ rest, bl (child m tB sB).π =
      wordsBytes (wsAt (rd m) (tB+11) 119) ++ rest := by
  have hp := plan4OutFacts_of_ok geometry.2.2.2
  have h1 : plan.getD 1 default = ⟨.fs 0 0,32+952⟩ := by decide +kernel
  let W := fun i => rd m (tB+i)
  obtain ⟨r,hr⟩ := bl_reassemble4_hdr (readTrace6 (blkLens spec.trBlks) W)
    plan hp.hP2 hp.hP0 ⟨952,h1⟩
  refine ⟨r, hr.trans ?_⟩
  obtain ⟨rest,eq⟩ := initial
  rw [eq]
  change (wordsBytes (wsAt W 7 123)).drop (8*4) ++ r = _
  rw [Lvm.X.wordsBytes_drop,wsAt_drop]
  have same : wsAt W (7+4) (123-4) = wsAt (rd m) (tB+11) 119 := by
    unfold wsAt
    apply List.map_congr_left
    intro i _
    simp [W,Nat.add_assoc]
  rw [same]

private theorem at_word (π : Proof) (m : Mem) (base k : Nat) (r : List UInt8)
    (bytes : bl π = wordsBytes (wsAt (rd m) base 119) ++ r) (hk : k+4 ≤ 119) :
    readDigestAt π (8*k) = digW (wsAt (rd m) (base+k) 4) := by
  have eq : ((bl π).drop (8*k)).take (8*4) =
      (digW (wsAt (rd m) (base+k) 4)).toList := by
    rw [bytes, List.drop_append_of_le_length (by
      simp [wordsBytes_length,wsAt]; omega), Lvm.X.wordsBytes_drop,wsAt_drop,
      List.take_append_of_le_length (by simp [wordsBytes_length,wsAt]; omega),
      Lvm.X.wordsBytes_take,wsAt_take _ _ _ _ (by omega),digW_toList (by simp [wsAt])]
  apply Vector.ext
  intro i hi
  have e := congrArg (fun l : List UInt8 => l.getD i 0) eq
  rw [getD_take' _ (by omega),Lvm6.X.getD_drop'] at e
  simpa [readDigestAt,Lvm.Replay.bl,Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD,hi] using e

/-- Both output digests come from the very header reconstructed from the
    trace. They cannot be supplied independently by the terminal prover. -/
theorem binding (m : Mem) (tB sB : Nat) (h : Header)
    (read : parse (child m tB sB).π = some h) :
    witness m tB sB = .node h.A h.B (child m tB sB) (child m tB sB) := by
  obtain ⟨r,hr⟩ := header m tB sB
  have a := at_word _ _ _ 1 r hr (by decide)
  have b := at_word _ _ _ 5 r hr (by decide)
  unfold parse at read
  split_ifs at read
  cases Option.some.inj read
  unfold witness
  simp only [Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] at a b
  rw [a,b]

end Packed674.Unified.Emit
end ScopeUnifiedBinding
