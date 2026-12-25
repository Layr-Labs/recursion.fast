import SparsePack025
import UnifiedFast
import UnifiedNodeOut
import UnifiedResources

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

-- Header lemmas from PackedInner, needed here for the disjoint dispatch.
private theorem extract_getBang_lt {π : ByteArray} {n i : ℕ} (hi : i < n) (hn : n ≤ π.size) :
    (π.extract 0 n).get! i = π.data.getD i 0 := by
  have h1 : (π.extract 0 n).size = n := by simp [ByteArray.size_extract, hn]
  have h2 : i < (π.extract 0 n).data.size := by change i < (π.extract 0 n).size; omega
  have h3 : i < π.data.size := by change i < π.size; omega
  show (π.extract 0 n).data.getD i 0 = π.data.getD i 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h3, Option.getD_some]
  simp
private theorem vInner4_runSeq_accept_hdr {F : ByteArray → List NV4 → Bool} {vk c : Digest}
    {π : Proof} {tr : Trace} (h : (VInner4Fast F vk c π).runSeq tr = some true) :
    modeHdrLen4 π ≤ π.size ∧
      hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true := by
  have hretF : (OProg.ret false).runSeq tr ≠ some true := by
    cases tr <;> simp [OProg.runSeq]
  unfold VInner4Fast at h; dsimp only at h
  by_cases h16 : π.size < 16
  · rw [ite_eq_left h16] at h; exact absurd h hretF
  · simp only [ite_eq_right h16] at h
    have hml : (if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44) = modeHdrLen4 π := rfl
    rw [hml] at h
    by_cases hsz : π.size < modeHdrLen4 π
    · rw [ite_eq_left hsz] at h; exact absurd h hretF
    · rw [ite_eq_right hsz] at h
      cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π))
      · rw [hhdr] at h; simp only [Bool.not_false, ↓reduceIte] at h; exact absurd h hretF
      · exact ⟨Nat.le_of_not_lt hsz, rfl⟩


theorem legacy_tag {vk c : Digest} {π : Proof} {tr : Trace}
    (ok : (sparseV vk c π).runSeq tr = some true) : tag π = false := by
  cases hb : Cert.isB π
  · rw [sparse_unchanged vk c π hb, CombinedWire.VScFinal_notB vk c π hb] at ok
    obtain ⟨sz,h⟩ := vInner4_runSeq_accept_hdr ok
    unfold hdrOkWith4 at h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have eight : 8 ≤ modeHdrLen4 π := by unfold modeHdrLen4 hdrLen4; split_ifs <;> decide
    have byte := h.1.1 7 (by decide)
    rw [extract_getBang_lt (by omega) sz] at byte
    simp [tag, byte, magicInner4]
  · simp only [Cert.isB, beq_iff_eq] at hb
    simp [tag, hb]

theorem previous_tag {vk c : Digest} {π : Proof} {tr : Trace}
    (ok : (JointInner.dispatch vk c π).runSeq tr = some true) : tag π = false := by
  unfold JointInner.dispatch at ok
  split_ifs at ok with h
  · simp only [JointInner.tag, beq_iff_eq] at h
    simp [tag, h]
  · exact legacy_tag ok

theorem preserve {vk c : Digest} {s : Signed} (accepted : accV JointInner.dispatch vk c s = true) :
    accV dispatch vk c s = true := by
  unfold accV accWith at accepted ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted ⊢
  refine ⟨accepted.1, ?_⟩
  have ok := accepted.2
  cases hs : isS s.π
  · have eq : Vwith JointInner.dispatch vk c s.π = .ret true := by
      rw [V_W JointInner.dispatch vk c s.π hs] at ok ⊢
      cases ht : s.tr <;> simp only [ht, OProg.runSeq, Option.some.injEq, reduceCtorEq] at ok
      · exact congrArg OProg.ret ok
    obtain ⟨w,_,enc,rel⟩ := V_W_sound JointInner.dispatch vk c s.π hs eq
    have lifted : Rel (accV dispatch vk) c w := by
      cases w with
      | leaf xs => exact rel
      | node a b l r => exact ⟨rel.1, preserve rel.2.1, preserve rel.2.2⟩
    rw [← enc, V_encode dispatch lifted, ← eq]
    exact ok
  · rw [V_S JointInner.dispatch vk c s.π hs] at ok
    rw [V_S dispatch vk c s.π hs, dispatch, ite_eq_right (by simp [previous_tag ok])]
    exact ok
termination_by s.π.size
decreasing_by
  · rw [← enc]; exact (size_child_lt _ _ _ _).1
  · rw [← enc]; exact (size_child_lt _ _ _ _).2

theorem lift_rel {vk c : Digest} {w : Wit} (h : Rel (accV JointInner.dispatch vk) c w) :
    Rel (accV dispatch vk) c w := by
  cases w with
  | leaf xs => exact h
  | node a b l r => exact ⟨h.1, preserve h.2.1, preserve h.2.2⟩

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

/-- This bridge consumes the private ordered replay only. The hypotheses
    about the terminal stack must be supplied by the terminal circuit. -/
theorem witness_rel (S : Submission) (hv : S.V = Vwith dispatch)
    (m : Mem) (tB sB : Nat) (h : Header) (F : Digest)
    (statement : F = nodeStmt h.A h.B)
    (read : parse (child m tB sB).π = some h)
    (sz : (child m tB sB).π.size < 2^64)
    (n : (child m tB sB).tr.length ≤ S.qV)
    (cap : ∀ e ∈ (child m tB sB).tr, e.1.size ≤ queryCap)
    (sig : SigOk h.vk (traceDigest (child m tB sB).tr) (child m tB sB).σ = true)
    (run : (replay decision h).runSeq (child m tB sB).tr = some true) :
    RecursionFast.Rel (S.acc h.vk) F (witness m tB sB) := by
  rw [statement,binding m tB sB h read]
  exact (single_replay S hv h _ read).mpr ⟨sz,n,cap,sig,run⟩

end Packed674.Unified.Emit
end ScopeUnifiedBinding
