import RecursionFast.Library.WitnessSending
import RecursionFast.Library.Completeness
-- WP-14 (ASM). Adapted from rf-k/submissions/flock-recursive/lean/FRVerifierC4.lean@8bff272b
-- (`V4with`, `accWith4`, `acc_eq4`, `V4_W`, `V4_W_sound`, `V4_encode`, `complete4`, `V4_queries_le`)
-- and FRVIRSpecCore.lean@8bff272b (`encode_byte0`): two kinds (`S`, `W`) instead of five.


namespace Lvm.T
open RecursionFast
open RecursionFast.WitnessSending (encode decode decode_encode decodeF encodeF decodeF_eq encodeF_eq
  size_child_lt)
def qVlvm:ℕ:=16384
def sByte:UInt8:=0x53
def isS (π:Proof):Bool:=π.data.getD 0 0 == sByte
theorem encode_byte0 (w:Wit):(encode w).data[0]? = some 0∨(encode w).data[0]? = some 1:=by
  cases w <;> simp [encode,witWords,wordsBytes,wordBytes,enc64,toWord]
theorem isS_encode (w:Wit):isS (encode w)=false:=by
  unfold isS
  rw [Array.getD_eq_getD_getElem?]
  rcases encode_byte0 w with h | h <;> rw [h] <;> decide
theorem encode_first_byte (w:Wit) :
    ((encode w).data.getD 0 0=0∨(encode w).data.getD 0 0=1)∧(encode w).data.getD 0 0≠sByte:=by
  rw [Array.getD_eq_getD_getElem?]
  rcases encode_byte0 w with h | h <;> rw [h] <;> decide
def accWith (vk:Digest) (p:Signed) (v:Unit→OProg Bool):Bool :=
  decide (p.π.size < 2 ^ 64) && decide (p.tr.length≤qVlvm) &&
    decide (∀ e∈p.tr,e.1.size≤queryCap) && SigOkF vk (traceDigestF p.tr) p.σ &&
    decide ((v ()).runSeq p.tr=some true)
abbrev SProg:=Digest→Digest→Proof→OProg Bool
def Vwith (VS:SProg) (vk c:Digest) (π:Proof):OProg Bool :=
  if isS π then VS vk c π else
    match decodeF π with
    | some (.leaf xs) =>
      .ret (decide (encodeF (.leaf xs)=π) && decide (xs.length≤leafCap) &&
        decide (c=leafStmtF (dataRootF xs) xs.length))
    | some (.node c₁ c₂ p₁ p₂) =>
      if _h:encodeF (.node c₁ c₂ p₁ p₂)=π then
        .ret (decide (c=nodeStmtF c₁ c₂) && accWith vk p₁ (fun _ => Vwith VS vk c₁ p₁.π) &&
          accWith vk p₂ (fun _ => Vwith VS vk c₂ p₂.π))
      else .ret false
    | none => .ret false
termination_by π.size
decreasing_by
  · rw [← _h,encodeF_eq]; exact (size_child_lt _ _ _ _).1
  · rw [← _h,encodeF_eq]; exact (size_child_lt _ _ _ _).2
def accV (VS:SProg) (vk c:Digest) (p:Signed):Bool :=
  accWith vk p fun _ => Vwith VS vk c p.π
theorem acc_eq (VS:SProg) (S:Submission) (hV:S.V=Vwith VS) (hq:S.qV=qVlvm) :
    S.acc=accV VS:=by
  funext vk c p
  rw [Submission.acc,accV,accWith,hV,hq,SigOkF_eq,traceDigestF_eq]
section Branches
variable (VS:SProg) (vk c:Digest) (π:Proof)
theorem V_S (h:isS π=true):Vwith VS vk c π=VS vk c π:=by
  rw [Vwith,if_pos h]
theorem V_W (h:isS π=false):Vwith VS vk c π = .ret (
    match decode π with
    | some (.leaf xs) =>
      decide (encode (.leaf xs)=π) && decide (xs.length≤leafCap) && decide (c=leafStmt (dataRoot xs) xs.length)
    | some (.node c₁ c₂ p₁ p₂) =>
      if encode (.node c₁ c₂ p₁ p₂)=π then
        decide (c=nodeStmt c₁ c₂) && accV VS vk c₁ p₁ && accV VS vk c₂ p₂
      else false
    | none => false):=by
  rw [Vwith,if_neg (by simp [h])]
  simp only [decodeF_eq,encodeF_eq,leafStmtF_eq,dataRootF_eq,nodeStmtF_eq,accV]
  split <;> (try split) <;> simp_all
theorem V_W_sound (h:isS π=false) (hacc:Vwith VS vk c π = .ret true) :
    ∃ w,decode π=some w∧encode w=π∧Rel (accV VS vk) c w:=by
  rw [V_W VS vk c π h,OProg.ret.injEq] at hacc
  split at hacc
  next xs hd =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hacc
    exact ⟨.leaf xs,hd,hacc.1.1,hacc.1.2,hacc.2⟩
  next c₁ c₂ p₁ p₂ hd =>
    split at hacc
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at hacc
      exact ⟨.node c₁ c₂ p₁ p₂,hd,‹_›,hacc.1.1,hacc.1.2,hacc.2⟩
    · cases hacc
  · cases hacc
theorem V_W_runLog (h:isS π=false) {L:Log} (hacc:(Vwith VS vk c π).runLog L=some true) :
    ∃ w,decode π=some w∧Rel (accV VS vk) c w:=by
  rw [V_W VS vk c π h] at hacc
  obtain ⟨w,hw,-,hR⟩:=V_W_sound VS vk c π h (by
    rw [V_W VS vk c π h]; simpa [OProg.runLog] using hacc)
  exact ⟨w,hw,hR⟩
end Branches
theorem V_queries_le (VS:SProg) (H:ByteArray→Digest)
    (hS : ∀ vk c π,isS π=true→((VS vk c π).queries H).length≤qVlvm) (vk c:Digest)
    (π:Proof):((Vwith VS vk c π).queries H).length≤qVlvm:=by
  cases h:isS π
  · rw [V_W VS vk c π h]; exact Nat.zero_le _
  · rw [V_S VS vk c π h]; exact hS vk c π h
theorem fits_of_accWith {vk:Digest} {p:Signed} {v:Unit→OProg Bool}
    (h:accWith vk p v=true):p.Fits:=by
  simp only [accWith,Bool.and_eq_true,decide_eq_true_eq,SigOkF_eq,SigOk] at h
  obtain ⟨⟨⟨⟨hπ,htr⟩,hq⟩,⟨⟨hi,ho⟩,hp⟩,-⟩,-⟩:=h
  exact ⟨hπ,htr.trans_lt (by decide),fun e he => (hq e he).trans_lt (by decide),
    hi.trans (by decide),ho,hp⟩
theorem fits_of_rel {VS:SProg} {vk c:Digest} {w:Wit} (h:Rel (accV VS vk) c w):w.Fits:=by
  cases w with
  | leaf xs => exact h.1.trans_lt (by decide)
  | node c₁ c₂ p₁ p₂ => exact ⟨fits_of_accWith h.2.1,fits_of_accWith h.2.2⟩
theorem V_encode (VS:SProg) {vk c:Digest} {w:Wit} (hR:Rel (accV VS vk) c w) :
    Vwith VS vk c (encode w) = .ret true:=by
  rw [V_W VS vk c _ (isS_encode w),decode_encode w (fits_of_rel hR)]
  cases w with
  | leaf xs => simp [hR.1,hR.2]
  | node c₁ c₂ p₁ p₂ => simp [hR.1,hR.2.1,hR.2.2]
theorem complete (VS:SProg) (S:Submission) (hV:S.V=Vwith VS) (hq:S.qV=qVlvm)
    (hP:S.P=fun _ _ w => .ret (encodeF w)) (vk:Digest) :
    CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) 0:=by
  refine complete_withError_zero fun H c w hR => ?_
  rw [acc_eq VS S hV hq] at hR
  rw [hP,hV]
  show (Vwith VS vk c (encodeF w)).run H=true
  rw [encodeF_eq,V_encode VS hR]; rfl
theorem ctrl_W_leaf (VS:SProg) (vk:Digest) :
    Vwith VS vk (leafStmt (dataRoot []) 0) (encode (.leaf [])) = .ret true :=
  V_encode VS (c:=leafStmt (dataRoot []) 0) (w := .leaf []) ⟨Nat.zero_le _,rfl⟩
theorem ctrl_S (VS:SProg) (vk c:Digest):Vwith VS vk c ⟨#[0x53]⟩=VS vk c ⟨#[0x53]⟩ :=
  V_S VS vk c _ rfl
end Lvm.T
