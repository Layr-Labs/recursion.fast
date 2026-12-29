import LvmKeccakCandidate
import LvmKSpongeDigests
import LvmKSpongeBits
import LvmKSpongePerm
-- New for lvm (WP-8): the sponge table `KS` and the contract digests it proves (BLUEPRINT §4.2, §11 A2, A6).
-- The sponge layer is K2-LS (`LvmKSponge*`, copied from flock-recursive `FRKeccak{Sponge,Digests,Bits}`).




set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Lvm.KSponge
variable (hk:ℕ) (ks:ℕ→K) (Y msg:ℕ→ℕ→K) (cont:ℕ→Bool)
structure SpongeRel:Prop where
  out : ∀ i < 2 ^ hk,∀ l < 25,Y i l=laneWord (keccakF1600 (inState hk ks 0 i)) l
  link : ∀ i < 2 ^ hk,∀ l < 25,
    ks (i + 2 ^ hk * l)=(if cont i then Y (i - 1) l else 0) + (if l < 17 then msg i l else 0)
  cont0:cont 0=false
theorem lane_ofLane (w:UInt64):K.lane (K.ofLane w)=w:=rfl
def yState (i:ℕ):RecursionFast.Keccak.State:=Vector.ofFn fun l:Fin 25 ↦ K.lane (Y i l)
def msgBytes (i q:ℕ):UInt8:=(K.lane (msg i (q / 8)) >>> (8 * (q % 8)).toUInt64).toUInt8
def prevState (i:ℕ):RecursionFast.Keccak.State:=if cont i then yState Y (i - 1) else zeroSt
theorem msgBytes_bit (i q:ℕ) {t:ℕ} (ht:t < 8) :
    (msgBytes msg i q).toBitVec.getLsbD t=(msg i (q / 8)).toBitVec.getLsbD (8 * (q % 8) + t):=by
  have hn:q % 8 < 8:=Nat.mod_lt _ (by decide)
  simp only [msgBytes,K.lane]
  generalize q % 8=n at hn ⊢
  generalize (msg i (q / 8)).toBitVec=v
  simp only [UInt64.toBitVec_toUInt8,BitVec.getLsbD_setWidth,UInt64.toBitVec_shiftRight]
  interval_cases n <;> simp [ht]
theorem row_perm (H:SpongeRel hk ks Y msg cont) {i:ℕ} (hi:i < 2 ^ hk) :
    BlockPerm (xorMsg (prevState Y cont i) (msgBytes msg i)) (yState Y i):=by
  have hin:inState hk ks 0 i=xorMsg (prevState Y cont i) (msgBytes msg i):=by
    refine state_ext fun k hk' ↦ ?_
    rw [xorMsg_bit _ _ hk']
    have hl:k / 64 < 25:=by (clear * - hk'; omega)
    simp only [stBit,hk',dite_true,inState,Vector.getElem_ofFn,K.lane,Nat.mul_zero,
      Nat.zero_add]
    rw [H.link i hi _ hl,LvmKeccakWords_toBitVec_add,BitVec.getLsbD_xor]
    congr 1
    · unfold prevState
      split
      · simp [yState,K.lane]
      · simp [zeroSt]
    · rw [msgBytes_bit _ _ _ (Nat.mod_lt _ (by decide)),
        show k / 8 / 8=k / 64 by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - k; omega)),show 8 * (k / 8 % 8) + k % 8=k % 64 by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - k; omega))]
      by_cases h17:k / 64 < 17
      · rw [if_pos h17,decide_eq_true (show k < 1088 by (clear * - hk' h17; omega)),Bool.true_and]
      · rw [if_neg h17,decide_eq_false (show ¬ k < 1088 by (clear * - hk' hl h17; omega)),Bool.false_and,
          BF64.toBitVec_zero,BitVec.getLsbD_zero]
  have hout:yState Y i=keccakF1600 (inState hk ks 0 i):=by
    refine Vector.ext fun l hl ↦ ?_
    simp only [yState,Vector.getElem_ofFn]
    rw [H.out i hi l hl,laneWord,lane_ofLane,LeanVM.Protocol.KeccakGkr.lane_eq _ hl]
  rw [BlockPerm,hout,keccakF1600_eq,hin]
where
  LvmKeccakWords_toBitVec_add (a b:K):(a + b).toBitVec=a.toBitVec ^^^ b.toBitVec:=rfl
theorem sponge_segment (H:SpongeRel hk ks Y msg cont) (a L:ℕ) (ha:a + nBlk L≤2 ^ hk)
    (hfirst:cont a=false) (hin : ∀ i,0 < i→i < nBlk L→cont (a + i)=true)
    (hpad:PadOk (fun i ↦ msgBytes msg (a + i)) L) :
    stDigest (yState Y (a + (nBlk L - 1))) =
      RecursionFast.keccakDigest (streamOf (fun i ↦ msgBytes msg (a + i)) L):=by
  refine absorb_sound L (fun i ↦ msgBytes msg (a + i)) (fun i ↦ prevState Y cont (a + i))
    (fun i ↦ yState Y (a + i)) (by simp [prevState,hfirst]) (fun i hi ↦ ?_) (fun i hi ↦ ?_) hpad
  · exact row_perm hk ks Y msg cont H (by (clear * - ha hi; omega))
  · simp only [prevState,hin (i + 1) (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - i; omega))) hi,ite_true,
      show a + (i + 1) - 1=a + i by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - a i; omega))]
theorem traceDigest_of_KS (H:SpongeRel hk ks Y msg cont) (L:ℕ) (hL:nBlk L≤2 ^ hk)
    (hin : ∀ i,0 < i→i < nBlk L→cont i=true) (hpad:PadOk (msgBytes msg) L)
    (tr:RecursionFast.Trace)
    (hstream:streamOf (msgBytes msg) L=RecursionFast.tagTrace :: RecursionFast.traceBytes tr) :
    stDigest (yState Y (nBlk L - 1))=RecursionFast.traceDigest tr:=by
  have h:=sponge_segment hk ks Y msg cont H 0 L (by (clear * - hL; omega)) H.cont0
    (fun i h1 h2 ↦ by simpa using hin i h1 h2) (by simpa using hpad)
  simp only [Nat.zero_add] at h
  rw [h,show (fun i ↦ msgBytes msg i)=msgBytes msg from rfl,hstream,RecursionFast.traceDigest]
theorem wotsLeaf_of_KS (H:SpongeRel hk ks Y msg cont) (a:ℕ) (ha:a + 32≤2 ^ hk)
    (hfirst:cont a=false) (hin : ∀ i,0 < i→i < 32→cont (a + i)=true)
    (hpad:PadOk (fun i ↦ msgBytes msg (a + i)) 4265) (j:ℕ) (ends:List RecursionFast.Digest)
    (hmsg:streamOf (fun i ↦ msgBytes msg (a + i)) 4265 =
      RecursionFast.tagWotsLeaf :: RecursionFast.enc64 j ++ ends.flatMap Vector.toList) :
    stDigest (yState Y (a + 31))=RecursionFast.wotsLeaf j ends:=by
  have h:=sponge_segment hk ks Y msg cont H a 4265 (by simpa [nBlk,RecursionFast.Keccak.rate] using ha)
    hfirst (fun i h1 h2 ↦ hin i h1 (by simpa [nBlk,RecursionFast.Keccak.rate] using h2)) hpad
  rw [show nBlk 4265 - 1=31 by simp [nBlk,RecursionFast.Keccak.rate],hmsg] at h
  exact h
theorem oneRow_perm (H:SpongeRel hk ks Y msg cont) {i:ℕ} (hi:i < 2 ^ hk)
    (hc:cont i=false):BlockPerm (xorMsg zeroSt (msgBytes msg i)) (yState Y i):=by
  have:=row_perm hk ks Y msg cont H hi
  simpa [prevState,hc] using this
theorem wotsStep_of_KS (H:SpongeRel hk ks Y msg cont) {i:ℕ} (hi:i < 2 ^ hk)
    (hc:cont i=false) (j c s:ℕ) (x:RecursionFast.Digest)
    (h0:msgBytes msg i 0=RecursionFast.tagWots)
    (hj : ∀ k < 8,msgBytes msg i (1 + k)=(j / 256 ^ k).toUInt8)
    (hci:msgBytes msg i 9=c.toUInt8) (hs:msgBytes msg i 10=s.toUInt8)
    (hx : ∀ k (hk:k < 32),msgBytes msg i (11 + k)=x[k])
    (hpad : ∀ q,43≤q→q < RecursionFast.Keccak.rate→msgBytes msg i q=padAt 43 q) :
    stDigest (yState Y i)=RecursionFast.wotsStep j c s x :=
  wotsStep_block j c s x _ _ h0 hj hci hs hx hpad (oneRow_perm hk ks Y msg cont H hi hc)
theorem sigNode_of_KS (H:SpongeRel hk ks Y msg cont) {i:ℕ} (hi:i < 2 ^ hk)
    (hc:cont i=false) (l r:RecursionFast.Digest)
    (h0:msgBytes msg i 0=RecursionFast.tagSigNode)
    (hl : ∀ k (hk:k < 32),msgBytes msg i (1 + k)=l[k])
    (hr : ∀ k (hk:k < 32),msgBytes msg i (33 + k)=r[k])
    (hpad : ∀ q,65≤q→q < RecursionFast.Keccak.rate→msgBytes msg i q=padAt 65 q) :
    stDigest (yState Y i)=RecursionFast.sigNode l r :=
  sigNode_block l r _ _ h0 hl hr hpad (oneRow_perm hk ks Y msg cont H hi hc)
end Lvm.KG
