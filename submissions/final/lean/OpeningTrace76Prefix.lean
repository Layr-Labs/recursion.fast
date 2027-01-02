import OpeningTrace76Authenticated
import Batteries.Tactic.OpenPrivate
open private Packed674.Layer.mchgHdr5Parts_toQ_append from PackedIndexKeys
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Packed674 Packed674.Wire
open Packed674.Layer (Live query_inv)
open Packed674.Columns14.Trial (sibling)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
open Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
open Layer (parent_index child_log halves)
open Lvm.FS (Bytes toQ)
def nodeTag (l : Layer) (i : Nat) : UInt8 :=
  ((if i ≥ sites l then 160 else 128) + mchgDropBits (width l i)).toUInt8
theorem node_range (l : Layer) (i : Nat) (hi : i < 2*(sites l)) :
    l.idx * 2^29 + i < 2^32 := by
  cases l <;> simp [Layer.idx,sites,Recovered.domains] at * <;> omega
theorem index_parts (l : Layer) (i : Nat) (hi : i < 2*(sites l)) (prefixBytes : ByteArray) :
    mchgHdr5Parts (prefixBytes ++ (header l) i) = some (nodeTag l i,l.idx * 2^29 + i) := by
  have eq : prefixBytes ++ (header l) i =
      toQ (prefixBytes.data.toList ++ hdr5Bytes (nodeTag l i) (l.idx * 2^29 + i)) := by
    apply ByteArray.ext
    simp [header,nodeTag,toQ]
  rw [eq]
  exact Packed674.Layer.mchgHdr5Parts_toQ_append _ _ _ (node_range l i hi)
def Competing (l : Layer) (i : Nat) (L : Log) (q : ByteArray) (a : Digest) : Prop :=
  ∃ q' b, (q',b) ∈ L ∧ q' ≠ q ∧ q'.size = q.size ∧
    mchgHdr5OfQuery q' = mchgHdr5OfQuery q ∧
    trimMchg ((width l) i) b = trimMchg ((width l) i) a
def keyMatch (l : Layer) (i : Nat) (t : Digest) (e : ByteArray × Digest) : Bool :=
  decide (e.1.size = (if i < (sites l) then 69 else payloadSize l + 5) ∧
    mchgHdr5OfQuery e.1 = hdr5Word (nodeTag l i) (l.idx * 2^29+i) ∧
    Multiproof.TruncatedMerkle.lanes (trimMchg ((width l) i) e.2) = packBytes t.toList)
def firstKey (l : Layer) (pre : Log) (i : Nat) (t : Digest) :=
  pre.find? (keyMatch l i t)
def prefixWalk (l : Layer) (pre : Log) (p : Nat) (root : Digest) : Nat → Nat → Option Digest
  | _, 0 => some root
  | shift, d+1 => do
    let t ← prefixWalk l pre p root (shift+1) d
    let e ← firstKey l pre ((leaf l) p / 2^(shift+1)) t
    return if (leaf l) p / 2^shift % 2 = 0 then xWin e.1 0 else xWin e.1 32
def prefixRow (l : Layer) (pre : Log) (root : Digest) (p : Nat) : Option ByteArray := do
  let t ← prefixWalk l pre p root 0 ((leaf l) p).log2
  let e ← firstKey l pre ((leaf l) p) t
  return expandPayload l (e.1.extract 0 (payloadSize l))
variable {l : Layer} {pre : Log} {root : Digest} {p i : Nat}
def Unambiguous (l : Layer) (pre : Log) (root : Digest) (p : Nat) : Prop :=
  ∀ shift i, (leaf l) p / 2^shift = i → 0 < i →
    ∀ q a, Linked l root pre i a → (q ++ (header l) i,a) ∈ pre →
      q.size = (if i < (sites l) then 64 else payloadSize l) →
      ¬ Competing l i pre (q ++ (header l) i) a
theorem Unambiguous.key (h : Unambiguous l pre root p)
    (shift : Nat) (hid : (leaf l) p / 2^shift = i) (pos : 0 < i) (hi : i < 2*(sites l))
    (q : ByteArray) (a : Digest) (link : Linked l root pre i a)
    (mem : (q ++ (header l) i,a) ∈ pre)
    (len : q.size = (if i < (sites l) then 64 else payloadSize l)) :
    ∃ b, firstKey l pre i (trimMchg ((width l) i) a) = some (q ++ (header l) i,b) := by
  have hdr : mchgHdr5OfQuery (q ++ header l i) = hdr5Word (nodeTag l i) (l.idx * 2^29 + i) := by
    rw [mchgHdr5OfQuery,index_parts l i hi]
  have size : (q ++ (header l) i).size = (if i < (sites l) then 69 else payloadSize l + 5) := by
    rw [ByteArray.size_append,len,show ((header l) i).size = 5 by simp [header,ByteArray.size]]
    split <;> cases l <;> decide
  unfold firstKey
  cases he : pre.find? _ with
  | none =>
    have bad := List.find?_eq_none.mp he _ mem
    simp [keyMatch,size,hdr,Multiproof.TruncatedMerkle.lanes] at bad
  | some e =>
    obtain ⟨z,b⟩ := e
    have test := List.find?_some he
    simp only [keyMatch,decide_eq_true_eq] at test
    have eq : z = q ++ (header l) i := by
      by_contra ne
      exact h shift i hid pos q a link mem len
        ⟨z,b,List.mem_of_find?_eq_some he,ne,test.1.trans size.symm,
          test.2.1.trans hdr.symm,packBytes_digest_inj test.2.2⟩
    exact ⟨b,by rw [eq]⟩
theorem Unambiguous.walk (h : Unambiguous l pre root p)
    {a : Digest} (link : Linked l root pre i a)
    (shift : Nat) (hid : (leaf l) p / 2^shift = i) (hi : i < 2*(sites l)) :
    prefixWalk l pre p root shift i.log2 = some (trimMchg ((width l) i) a) := by
  induction link generalizing shift with
  | top => rw [show (1:Nat).log2 = 0 by decide,prefixWalk,show (width l) 1 = 32 from rfl,trimMchg_32]
  | @left i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i).log2 = i.log2+1 := child_log i 0 pos (by decide)
    have eq := parent_index (p := (leaf l) p) (shift := shift) (i := i) (bit := 0) (by decide) hid
    have prev := ih (shift+1) eq (by omega)
    let x := trimMchg ((width l) (2*i)) a
    let y := trimMchg ((width l) (2*i)) b
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
    have len : q.size = (if i < (sites l) then 64 else payloadSize l) := by
      rw [ite_eq_left (by omega)]
      unfold q
      rw [ByteArray.size_append]
      change x.toArray.size + y.toArray.size = 64
      rw [x.size_toArray,y.size_toArray]
    obtain ⟨z,key⟩ := h.key _ eq pos (by omega) q d par he len
    have half := halves x y ((header l) i) ((leaf l) p / 2^shift % 2)
    have branch : (leaf l) p / 2^shift % 2 = 0 := by omega
    simp only [ite_eq_left branch] at half
    rw [dep,prefixWalk,prev]
    simp only [bind,Option.bind_some,eq,key,pure,ite_eq_left branch]
    exact congrArg some (packBytes_digest_inj half)
  | @right i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i+1).log2 = i.log2+1 := child_log i 1 pos (by decide)
    have eq := parent_index (p := (leaf l) p) (shift := shift) (i := i) (bit := 1) (by decide) hid
    have prev := ih (shift+1) eq (by omega)
    let x := trimMchg ((width l) (2*i)) a
    let y := trimMchg ((width l) (2*i)) b
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
    have len : q.size = (if i < (sites l) then 64 else payloadSize l) := by
      rw [ite_eq_left (by omega)]
      unfold q
      rw [ByteArray.size_append]
      change x.toArray.size + y.toArray.size = 64
      rw [x.size_toArray,y.size_toArray]
    obtain ⟨z,key⟩ := h.key _ eq pos (by omega) q d par he len
    have half := halves x y ((header l) i) ((leaf l) p / 2^shift % 2)
    have branch : ¬ (leaf l) p / 2^shift % 2 = 0 := by omega
    simp only [ite_eq_right branch] at half
    rw [dep,prefixWalk,prev,sibling_width l pos]
    simp only [bind,Option.bind_some,eq,key,pure,ite_eq_right branch]
    exact congrArg some (packBytes_digest_inj half)
theorem Unambiguous.row (h : Unambiguous l pre root p) {row : ByteArray}
    (op : Opened l root pre p row) : prefixRow l pre root p = some row := by
  obtain ⟨hp,sz,d,mem,link⟩ := op
  obtain ⟨lo,hi⟩ := leaf_range l p hp
  obtain ⟨z,key⟩ := h.key 0 (by simp) link.positive hi (payload l row) d link mem (by rw [ite_eq_right (not_lt.mpr lo),payload_size l sz.1])
  rw [prefixRow,h.walk link 0 (by simp) hi]
  simp only [bind,Option.bind_some,key,pure]
  rw [ByteArray.extract_append_eq_left (payload_size l sz.1).symm,sz.2]
end Trial.Entry.Opening.Trace.Auth
