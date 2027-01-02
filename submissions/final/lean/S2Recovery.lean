import S2Events
import PrivatePacket
import Batteries.Tactic.OpenPrivate

open private Lvm.Bip.dg_toList_append_mchg from BipartiteMerkle
open private Lvm.Bip.dg_drop_32_append_mchg from BipartiteMerkle

/-! ## S2Recovery: Complete 2-layer (`S2`, `Fin 2`) Merkle binding, draw coverage,
five-round transcript switching, endpoint algebraic consistency, both-layer witness
recovery (`recover_last2L`, `recover_first2L`, `Start2L.rows`), and `Recovered2L` /
`rows2L` / `finish2L`. Zero 3-layer PCS imports. -/

namespace Packed674.S2.Recovery2L
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm.Replay
open Multiproof.TruncatedMerkle
open Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.CombinedCert Lvm6.Balanced Lvm6.Balanced.Table Lvm6.Params17BS
open Lvm6.Balanced.Adaptive Lvm6.Balanced.Adaptive.DensePruning
open Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open Packed674 Packed674.Wire Packed674.BEEP Packed674.Machine Packed674.Machine.Future
open Packed674.Machine.Chain (Span piece queryAt queryAt_mem through through_history absorbed absorbed_group)
open Packed674.S2 Packed674.S2.Layer2L Packed674.S2.TrialReader2L Packed674.S2.TrialDraw2L
open Packed674.S2.Recover10 Packed674.S2.Verifier2L Packed674.S2.Replay2L
open Packed674.S2.RowFold2L Packed674.S2.Install2L Packed674.S2.Pipeline2L
open Packed674.S2.Path2L Packed674.S2.Root2L Packed674.S2.Run2L
open Packed674.S2.Terminal2L Packed674.S2.Exec2L Packed674.S2.History2L
open Packed674.S2.JointDomain2L
open Packed674.S2.JointBinding2L hiding Linked2L
open Packed674.S2.JointLedger2L Packed674.S2.JointLate2L Packed674.S2.Accepted2L
open Packed674.S2.Events2L Packed674.S2.Projection2L Packed674.S2.SharedChain2L
open Packed674.S2.JointInput2L Packed674.S2.PolyLog2L Packed674.S2.TerminalXIR2L
open PackedTable Polynomial Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option linter.constructorNameAsVariable false

/-! ### 1. 2-layer Merkle freeze, uniqueness, hits, and late-edge admission -/

def NodeRequest2L (l : Layer2L) (i : Nat) (q : ByteArray) : Prop :=
  (∃ x y, q = l.pair i x y) ∨
    ∃ row : ByteArray, row.size = l.payloadSize ∧ q = row ++ l.header i

def LateEdge2L (l : Layer2L) (root : Digest) (L : Log) (cutoff child : Nat) : Prop :=
  ∃ i a b d q, NodeRequest2L l child q ∧ (l.pair i a b, d) ∈ L.take cutoff ∧
    Linked2L l root (L.take cutoff) i d ∧
    ((child = 2 * i ∧ (q, a) ∈ L ∧ (q, a) ∉ L.take cutoff) ∨
     (child = 2 * i + 1 ∧ (q, b) ∈ L ∧ (q, b) ∉ L.take cutoff))

theorem freeze_link2L {l : Layer2L} {root : Digest} {L : Log} {cutoff p i : Nat} {d : Digest}
    (link : Linked2L l root L i d)
    (early : ∀ q, (q, root) ∈ L → (q, root) ∈ L.take cutoff)
    (clean : ∀ s j, l.leaf p / 2 ^ s = j → 0 < j → ¬ LateEdge2L l root L cutoff j)
    (shift : Nat) (hid : l.leaf p / 2 ^ shift = i) :
    Linked2L l root (L.take cutoff) i d ∧
      ∀ q, NodeRequest2L l i q → (q, d) ∈ L → (q, d) ∈ L.take cutoff := by
  induction link generalizing shift with
  | top => exact ⟨.top, fun q _ => early q⟩
  | @left i a b d he par ih =>
    have pos := linked2L_pos par
    obtain ⟨hp, hm⟩ := ih (shift + 1) (parent_index2L (bit := 0) (by decide) hid)
    have mem := hm _ (.inl ⟨a, b, rfl⟩) he
    refine ⟨.left mem hp, fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i, a, b, d, q, req, mem, hp, .inl ⟨rfl, hq, late⟩⟩
  | @right i a b d he par ih =>
    have pos := linked2L_pos par
    obtain ⟨hp, hm⟩ := ih (shift + 1) (parent_index2L (bit := 1) (by decide) hid)
    have mem := hm _ (.inl ⟨a, b, rfl⟩) he
    refine ⟨.right mem hp, fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i, a, b, d, q, req, mem, hp, .inr ⟨rfl, hq, late⟩⟩

theorem _root_.Packed674.S2.Replay2L.Opened2L.freeze {l : Layer2L} {root : Digest} {L : Log} {cutoff p : Nat} {row : ByteArray}
    (op : Opened2L l root L p row)
    (early : ∀ q, (q, root) ∈ L → (q, root) ∈ L.take cutoff)
    (clean : ∀ s j, l.leaf p / 2 ^ s = j → 0 < j → ¬ LateEdge2L l root L cutoff j) :
    Opened2L l root (L.take cutoff) p row := by
  obtain ⟨hp, hr, d, hm, hl⟩ := op
  obtain ⟨h, e⟩ := freeze_link2L hl early clean 0 (by simp)
  exact ⟨hp, hr, d, e _ (.inr ⟨_, l.payload_size hr.1, rfl⟩) hm, h⟩

def Unambiguous2L (l : Layer2L) (pre : Log) (root : Digest) (p : Nat) : Prop :=
  ∀ shift i, l.leaf p / 2 ^ shift = i → 0 < i →
    ∀ q a, Linked2L l root pre i a → (q ++ l.header i, a) ∈ pre →
      q.size = (if i < l.sites then 64 else l.payloadSize) →
      ¬ Competing2L l i pre (q ++ l.header i) a

theorem Unambiguous2L.key {l : Layer2L} {pre : Log} {root : Digest} {p i : Nat}
    (h : Unambiguous2L l pre root p) (shift : Nat) (hid : l.leaf p / 2 ^ shift = i)
    (pos : 0 < i) (hi : i < 2 * l.sites) (q : ByteArray) (a : Digest)
    (link : Linked2L l root pre i a) (mem : (q ++ l.header i, a) ∈ pre)
    (len : q.size = (if i < l.sites then 64 else l.payloadSize)) :
    ∃ b, firstKey2L l pre i (trimMchg (l.width i) a) = some (q ++ l.header i, b) := by
  have hdr := (index_keys2L l i hi q).1
  have size : (q ++ l.header i).size = (if i < l.sites then 69 else l.payloadSize + 5) := by
    rw [ByteArray.size_append, len, show (l.header i).size = 5 by simp [Layer2L.header, ByteArray.size]]
    split <;> cases l <;> decide
  unfold firstKey2L
  cases he : pre.find? _ with
  | none =>
    have bad := List.find?_eq_none.mp he _ mem
    simp [keyMatch2L, size, hdr, Multiproof.TruncatedMerkle.lanes] at bad
  | some e =>
    obtain ⟨z, b⟩ := e
    have test := List.find?_some he
    simp only [keyMatch2L, decide_eq_true_eq] at test
    have eq : z = q ++ l.header i := by
      by_contra ne
      exact h shift i hid pos q a link mem len
        ⟨z, b, List.mem_of_find?_eq_some he, ne, test.1.trans size.symm,
          test.2.1.trans hdr.symm, packBytes_digest_inj test.2.2⟩
    exact ⟨b, by rw [eq]⟩

theorem Unambiguous2L.walk {l : Layer2L} {pre : Log} {root : Digest} {p i : Nat}
    (h : Unambiguous2L l pre root p) {a : Digest} (link : Linked2L l root pre i a)
    (shift : Nat) (hid : l.leaf p / 2 ^ shift = i) (hi : i < 2 * l.sites) :
    prefixWalk2L l pre p root shift i.log2 = some (trimMchg (l.width i) a) := by
  induction link generalizing shift with
  | top =>
    rw [show (1 : Nat).log2 = 0 by decide, prefixWalk2L,
      show l.width 1 = 32 by cases l <;> decide, trimMchg_32]
  | @left i a b d he par ih =>
    have pos := linked2L_pos par
    have dep : (2 * i).log2 = i.log2 + 1 := child_log2L i 0 pos (by decide)
    have eq := parent_index2L (p := l.leaf p) (shift := shift) (i := i) (bit := 0) (by decide) hid
    have prev := ih (shift + 1) eq (by omega)
    let x := trimMchg (l.width (2 * i)) a
    let y := trimMchg (l.width (2 * i)) b
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
    have len : q.size = (if i < l.sites then 64 else l.payloadSize) := by
      rw [ite_eq_left (by omega)]
      unfold q
      rw [ByteArray.size_append]
      change x.toArray.size + y.toArray.size = 64
      rw [x.size_toArray, y.size_toArray]
    obtain ⟨z, key⟩ := h.key _ eq pos (by omega) q d par he len
    have half := Layer.halves x y (l.header i) (l.leaf p / 2 ^ shift % 2)
    have branch : l.leaf p / 2 ^ shift % 2 = 0 := by omega
    simp only [ite_eq_left branch] at half
    rw [dep, prefixWalk2L, prev]
    simp only [bind, Option.bind_some, eq, key, pure, ite_eq_left branch]
    exact congrArg some (packBytes_digest_inj half)
  | @right i a b d he par ih =>
    have pos := linked2L_pos par
    have dep : (2 * i + 1).log2 = i.log2 + 1 := child_log2L i 1 pos (by decide)
    have eq := parent_index2L (p := l.leaf p) (shift := shift) (i := i) (bit := 1) (by decide) hid
    have prev := ih (shift + 1) eq (by omega)
    let x := trimMchg (l.width (2 * i)) a
    let y := trimMchg (l.width (2 * i)) b
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
    have len : q.size = (if i < l.sites then 64 else l.payloadSize) := by
      rw [ite_eq_left (by omega)]
      unfold q
      rw [ByteArray.size_append]
      change x.toArray.size + y.toArray.size = 64
      rw [x.size_toArray, y.size_toArray]
    obtain ⟨z, key⟩ := h.key _ eq pos (by omega) q d par he len
    have half := Layer.halves x y (l.header i) (l.leaf p / 2 ^ shift % 2)
    have branch : ¬ l.leaf p / 2 ^ shift % 2 = 0 := by omega
    simp only [ite_eq_right branch] at half
    rw [dep, prefixWalk2L, prev, l.sibling_width pos]
    simp only [bind, Option.bind_some, eq, key, pure, ite_eq_right branch]
    exact congrArg some (packBytes_digest_inj half)

theorem Unambiguous2L.row {l : Layer2L} {pre : Log} {root : Digest} {p : Nat}
    (h : Unambiguous2L l pre root p) {row : ByteArray} (op : Opened2L l root pre p row) :
    prefixRow2L l pre root p = some row := by
  obtain ⟨hp, sz, d, mem, link⟩ := op
  obtain ⟨lo, hi⟩ := l.leaf_range p hp
  obtain ⟨z, key⟩ := h.key 0 (by simp) (linked2L_pos link) hi (l.payload row) d link mem
    (by rw [ite_eq_right (not_lt.mpr lo), l.payload_size sz.1])
  rw [prefixRow2L, h.walk link 0 (by simp) hi]
  simp only [bind, Option.bind_some, key, pure]
  rw [ByteArray.extract_append_eq_left (l.payload_size sz.1).symm, sz.2]

theorem node_width2L (l : Layer2L) (i : Nat) : bytes l.idx i.log2 = l.width i :=
  (TrialDraw2L.label_eq l i).symm

private theorem ofU32_bound2L (a b c d : UInt8) : ofU32LE a b c d < 2 ^ 32 := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  unfold ofU32LE; omega

private theorem parts_bound2L {q : ByteArray} {tag : UInt8} {n : Nat}
    (h : mchgHdr5Parts q = some (tag, n)) : n < 2 ^ 32 := by
  unfold mchgHdr5Parts at h
  split at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact ofU32_bound2L ..
  · cases h

theorem classify_key2L {l : Layer2L} {i : Nat} {q : ByteArray} (pos : 0 < i) (hi : i < 2 * l.sites)
    (len : Layer2L.IsMerkleSize q.size)
    (key : mchgHdr5OfQuery q = hdr5Word (trialTag2L l i) (l.idx * 2 ^ 29 + i)) :
    JointBinding2L.classify q = some (decide (q.size = 69), l.idx, i.log2, offset2L i, bytes l.idx i.log2) := by
  have sz : 5 ≤ q.size := by have := len.gt_request; omega
  obtain ⟨tag, n, h⟩ : ∃ t n, mchgHdr5Parts q = some (t, n) := by
    rw [mchgHdr5Parts, dite_eq_left sz]; exact ⟨_, _, rfl⟩
  rw [mchgHdr5OfQuery, h] at key
  have hn := parts_bound2L h
  have bn := node_range2L l i hi
  have eq := congrArg BitVec.toNat key
  simp only [hdr5Word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt bn] at eq
  have htag := tag.toNat_lt
  have htag2 := (trialTag2L l i).toNat_lt
  have same : n = l.idx * 2 ^ 29 + i := by omega
  have bi : i < 2 ^ 29 := by cases l <;> simp [Layer2L.sites] at hi <;> omega
  have dt : n / 2 ^ 29 = l.idx := by omega
  have di : n % 2 ^ 29 = i := by omega
  have ht : l.idx < 2 := by cases l <;> decide
  obtain ⟨lev, off⟩ := node_level2L l i pos hi
  unfold offset2L at *
  simp only [JointBinding2L.classify, guard, ite_eq_left len, h, bind, Option.bind_some, pure,
    dt, di, ite_eq_left (show l.idx < 2 ∧ 1 ≤ i ∧ i.log2 ≤ height l.idx ∧ i - 2 ^ i.log2 < 2 ^ i.log2 from
      ⟨ht, pos, lev, off⟩)]

theorem hit_of_earlier2L {l : Layer2L} {i : Nat} {L : Log} {q q' : ByteArray} {a b : Digest} {t s : Nat}
    (pos : 0 < i) (hi : i < 2 * l.sites) (earlier : s < t)
    (first : L[s]? = some (q', b)) (last : L[t]? = some (q, a))
    (len : Layer2L.IsMerkleSize q.size)
    (key : mchgHdr5OfQuery q = hdr5Word (trialTag2L l i) (l.idx * 2 ^ 29 + i))
    (size : q'.size = q.size) (hdr : mchgHdr5OfQuery q' = mchgHdr5OfQuery q)
    (ans : trimMchg (l.width i) b = trimMchg (l.width i) a) : Hit2L l L i := by
  have ht := List.getElem?_eq_some_iff.mp last
  refine mem_filter.mpr ⟨mem_range.mpr (node_level2L l i pos hi).2, t, ht.choose, ?_⟩
  rw [last]
  refine ⟨_, classify_key2L pos hi len key, mem_union_left _ ?_⟩
  have mem : (q', b) ∈ L.take t := List.mem_iff_getElem?.mpr
    ⟨s, by rwa [List.getElem?_take_of_lt earlier]⟩
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨(q', b), List.mem_filter.mpr ⟨mem, ?_⟩, ?_⟩
  · have c := classify_key2L pos hi (q := q') (size ▸ len) (hdr.trans key)
    simp [c]
  · rw [node_width2L]; exact ans

theorem hit_of_competing2L {l : Layer2L} {i : Nat} {L : Log} {q : ByteArray} {a : Digest}
    (pos : 0 < i) (hi : i < 2 * l.sites)
    (len : q.size = (if i < l.sites then 64 else l.payloadSize))
    (mem : (q ++ l.header i, a) ∈ L) (clash : Competing2L l i L (q ++ l.header i) a) :
    Hit2L l L i := by
  obtain ⟨z, b, other, ne, size, hdr, ans⟩ := clash
  have sz : Layer2L.IsMerkleSize (q ++ l.header i).size := by
    rw [ByteArray.size_append, len, show (l.header i).size = 5 by simp [Layer2L.header, ByteArray.size]]
    exact l.merkleSize i
  have key := (index_keys2L l i hi q).1
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp other
  rcases lt_trichotomy k j with lt | eq | gt
  · exact hit_of_earlier2L pos hi lt hk hj sz key size hdr ans
  · subst k
    exact (ne (Prod.mk.inj (Option.some.inj (hk.symm.trans hj))).1).elim
  · exact hit_of_earlier2L pos hi gt hj hk (by rw [size]; exact sz)
      (hdr.trans key) size.symm hdr.symm ans.symm

theorem unique_path2L {l : Layer2L} {L : Log} {p : Nat} (clean : ¬ FullBad L)
    (hp : p < l.sites) (miss : p ∉ exceptions2L l L) (root : Digest) :
    Unambiguous2L l L root p := by
  intro shift i eq pos q a _ mem len clash
  by_cases one : i = 1
  · rw [one] at clash mem
    obtain ⟨z, b, other, ne, _, _, same⟩ := clash
    rw [show l.width 1 = 32 by cases l <;> decide, trimMchg_32, trimMchg_32] at same
    have nd : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inr (.inl h))
    exact ne (congrArg Prod.fst (List.inj_on_of_nodup_map nd other mem same))
  have hi : i < 2 * l.sites := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.leaf_range p hp).2
  exact miss (except_hit2L hp eq (by omega) (hit_of_competing2L pos hi len mem clash))

attribute [local irreducible] canonical2L prefixWalk2L trimMchg

private theorem linked_to_jb {l : Layer2L} {root : Digest} {L : Log} {i : Nat} {d : Digest}
    (h : Linked2L l root L i d) : JointBinding2L.Linked2L l root L i d := by
  induction h with
  | top => exact .top
  | left hm _ ih => exact .left hm ih
  | right hm _ ih => exact .right hm ih

private theorem linked_of_jb {l : Layer2L} {root : Digest} {L : Log} {i : Nat} {d : Digest}
    (h : JointBinding2L.Linked2L l root L i d) : Linked2L l root L i d := by
  induction h with
  | top => exact .top
  | left hm _ ih => exact .left hm ih
  | right hm _ ih => exact .right hm ih

theorem canonical2L_eq {l : Layer2L} {L : Log} {root a : Digest} {p i shift : Nat}
    (hp : p < l.sites) (eq : l.leaf p / 2 ^ shift = i) (clear : Unambiguous2L l L root p)
    (link : Linked2L l root L i a) :
    canonical2L l L root i = some (trimMchg (l.width i) a) := by
  have hi : i < 2 * l.sites := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.leaf_range p hp).2
  have ex : ∃ d, JointBinding2L.Linked2L l root L i d := ⟨a, linked_to_jb link⟩
  unfold canonical2L
  split
  next found =>
    exact Option.some.inj ((clear.walk (linked_of_jb found.choose_spec) shift eq hi).symm.trans
      (clear.walk link shift eq hi)) ▸ rfl
  next absent => exact (absent ex).elim

theorem pair_length2L (l : Layer2L) (i : Nat) (a b : Digest) :
    (l.pair i a b).size = 69 := by
  simp [Layer2L.pair, Layer2L.header, ByteArray.size]

theorem classify_request2L {l : Layer2L} {i : Nat} {q : ByteArray} (pos : 0 < i)
    (hi : i < 2 * l.sites) (req : NodeRequest2L l i q) :
    JointBinding2L.classify q = some (decide (q.size = 69), l.idx, i.log2, offset2L i, bytes l.idx i.log2) := by
  rcases req with ⟨x, y, rfl⟩ | ⟨row, len, rfl⟩
  · exact classify_key2L pos hi (.inl (pair_length2L l i x y)) (index_keys2L l i hi _).1
  · apply classify_key2L pos hi _ (index_keys2L l i hi _).1
    right
    rw [ByteArray.size_append, len, show (l.header i).size = 5 by simp [Layer2L.header, ByteArray.size]]
    cases l <;> decide

theorem pair_child2L (l : Layer2L) (p : Nat) (a b : Digest) (bit : Nat) :
    childMchg (l.width (2 * p)) (l.pair p a b) bit =
      trimMchg (l.width (2 * p)) (if bit = 0 then a else b) := by
  let x := trimMchg (l.width (2 * p)) a
  let y := trimMchg (l.width (2 * p)) b
  have eq : Lvm.FS.qb (l.pair p a b) = x.toList ++ y.toList ++ (l.header p).data.toList := by
    simp [Lvm.FS.qb, Layer2L.pair, x, y, ByteArray.data_append]; rfl
  unfold childMchg Lvm.FS.win
  rw [eq]
  by_cases hb : bit = 0
  · rw [ite_eq_left hb, ite_eq_left hb, List.drop_zero, List.append_assoc, Lvm.Bip.dg_toList_append_mchg]
    exact trimMchg_idempotent _ _
  · rw [ite_eq_right hb, ite_eq_right hb, Lvm.Bip.dg_drop_32_append_mchg]
    exact trimMchg_idempotent _ _

theorem unique_cut2L {l : Layer2L} {L R : Log} {cutoff p : Nat}
    (le : cutoff ≤ R.length) (sub : List.IsPrefix R L) (clean : ¬ FullBad L)
    (hp : p < l.sites) (miss : p ∉ exceptions2L l R) (root : Digest) :
    Unambiguous2L l (L.take cutoff) root p := by
  obtain ⟨suffix, rfl⟩ := sub
  rw [List.take_append_of_le_length le]
  have ok := not_fullBad_of_append (not_fullBad_of_append
    (show ¬ FullBad ((R.take cutoff ++ R.drop cutoff) ++ suffix) by rwa [List.take_append_drop]))
  apply unique_path2L ok hp _ root
  intro bad
  obtain ⟨h, hh⟩ := mem_filter.mp bad
  refine miss (mem_filter.mpr ⟨h, ?_⟩)
  obtain ⟨n, hn, hn'⟩ := mem_biUnion.mp hh
  obtain ⟨j, hj, hpos⟩ := mem_biUnion.mp hn'
  refine mem_biUnion.mpr ⟨n, hn, mem_biUnion.mpr ⟨j, ?_, hpos⟩⟩
  have more := ragMchgHitNodes_subset_append l.idx (n + 1) (suffix := R.drop cutoff) hj
  rwa [List.take_append_drop] at more

theorem narrow_hit2L {l : Layer2L} {L : Log} {i : Nat} (top : ¬ ragBadTop28 L) (hi : 1 < i)
    (hit : Hit2L l L i) : l.width i < 31 := by
  have dep : 1 ≤ i.log2 := by
    have hu := ((Nat.log2_eq_iff (by omega : i ≠ 0)).mp rfl).2
    by_contra! h
    rw [show i.log2 = 0 by omega] at hu
    omega
  by_contra! wide
  have bound : bytes l.idx i.log2 ≤ 31 := by
    rw [bytes, ite_eq_right (by omega)]
    have := BitGrade2L.range l.idx (height l.idx - i.log2)
    omega
  have eq : bytes l.idx i.log2 = mchgTopBytes :=
    Nat.le_antisymm bound (by rw [node_width2L]; exact wide)
  obtain ⟨_, t, ht, hm⟩ := mem_filter.mp hit
  rw [List.getElem?_eq_getElem ht] at hm
  obtain ⟨isInt, key, seen⟩ := hm
  exact top ⟨t, ht, l.idx, i.log2, dep, eq, isInt, offset2L i, key, seen⟩

private theorem earlier_in2L {α : Type} {xs : List α} {x : α} {cutoff t : Nat} (le : cutoff ≤ t)
    (h : x ∈ xs.take cutoff) : x ∈ xs.take t := by
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp h
  have lt : j < cutoff := by rw [List.length_take] at hj; omega
  exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take] at hj ⊢; omega, by
    rw [List.getElem_take] at hget ⊢; exact hget⟩

attribute [local irreducible] Layer2L.pair JointBinding2L.classify childMchg LateEdge2L

private theorem late_generic2L {l : Layer2L} {i cutoff : Nat} {L : Log} {q q' : ByteArray} {c d : Digest}
    (pos : 0 < i) (hi : i < 2 * l.sites) (req : NodeRequest2L l i q)
    (mem : (q', d) ∈ L.take cutoff) (seen : (q, c) ∈ L) (late : (q, c) ∉ L.take cutoff)
    (key : JointBinding2L.classify q' = some (true, l.idx, i.log2 - 1, offset2L i / 2, bytes l.idx (i.log2 - 1)))
    (child : childMchg (bytes l.idx i.log2) q' (offset2L i % 2) = trimMchg (bytes l.idx i.log2) c) :
    Hit2L l L i := by
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp seen
  have early : cutoff ≤ t := Nat.le_of_not_gt fun h =>
    late (List.mem_iff_getElem?.mpr ⟨t, by rwa [List.getElem?_take_of_lt h]⟩)
  have ht' := List.getElem?_eq_some_iff.mp ht
  refine mem_filter.mpr ⟨mem_range.mpr (node_level2L l i pos hi).2, t, ht'.choose, ?_⟩
  rw [ht]
  refine ⟨_, classify_request2L pos hi req, mem_union_right _ ?_⟩
  have mem' := earlier_in2L early mem
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨(q', d), List.mem_filter.mpr ⟨mem', ?_⟩, child⟩
  simp [key]

theorem late_child2L {l : Layer2L} {i p bit cutoff : Nat} {L : Log} {q : ByteArray} {a b d : Digest}
    (pos : 0 < i) (hi : i < 2 * l.sites) (hp : 0 < p) (bit1 : bit ≤ 1)
    (eq : i = 2 * p + bit) (req : NodeRequest2L l i q)
    (mem : (l.pair p a b, d) ∈ L.take cutoff)
    (seen : (q, if bit = 0 then a else b) ∈ L)
    (late : (q, if bit = 0 then a else b) ∉ L.take cutoff) : Hit2L l L i := by
  have lvl : i.log2 = p.log2 + 1 := eq.symm ▸ child_log2L p bit hp (by omega)
  have le := ((Nat.log2_eq_iff hp.ne').mp rfl).1
  have idx : offset2L i = 2 * offset2L p + bit := by
    unfold offset2L
    rw [lvl, pow_succ]
    omega
  have side : offset2L i % 2 = bit := by omega
  have parent : offset2L i / 2 = offset2L p := by omega
  apply late_generic2L pos hi req mem seen late
  · have key := classify_request2L hp (by omega : p < 2 * l.sites)
      (q := l.pair p a b) (.inl ⟨a, b, rfl⟩)
    rw [key, pair_length2L, lvl, parent, Nat.add_sub_cancel]
    rfl
  · have w : l.width i = l.width (2 * p) := by
      rcases (by omega : bit = 0 ∨ bit = 1) with rfl | rfl
      · rw [eq, Nat.add_zero]
      · rw [eq, l.sibling_width hp]
    rw [side, node_width2L, w]
    exact pair_child2L l p a b bit

theorem hit_of_late2L {l : Layer2L} {i cutoff : Nat} {L : Log} {root : Digest}
    (pos : 0 < i) (hi : i < 2 * l.sites) (late : LateEdge2L l root L cutoff i) : Hit2L l L i := by
  unfold LateEdge2L at late
  obtain ⟨p, a, b, d, q, req, mem, link, branch⟩ := late
  rcases branch with ⟨eq, seen, miss⟩ | ⟨eq, seen, miss⟩
  · exact late_child2L (bit := 0) pos hi (linked2L_pos link) (by decide) eq req mem seen miss
  · exact late_child2L (bit := 1) pos hi (linked2L_pos link) (by decide) eq req mem seen miss

theorem late_request2L {l : Layer2L} {i p s cutoff : Nat} {L R : Log} {root : Digest}
    (le : cutoff ≤ R.length) (sub : List.IsPrefix R L) (clean : ¬ FullBad L)
    (top : ¬ ragBadTop28 L) (hp : p < l.sites) (miss : p ∉ exceptions2L l R)
    (eq : l.leaf p / 2 ^ s = i) (pos : 0 < i) (late : LateEdge2L l root L cutoff i) :
    ∃ q a, NodeRequest2L l i q ∧ (q, a) ∈ L ∧ (q, a) ∉ R ∧ l.width i < 31 ∧
      canonical2L l (L.take cutoff) root i = some (trimMchg (l.width i) a) := by
  have clear := unique_cut2L le sub clean hp miss root
  have hi : i < 2 * l.sites := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.leaf_range p hp).2
  have hit := hit_of_late2L pos hi late
  have same : R.take cutoff = L.take cutoff := by
    obtain ⟨suffix, rfl⟩ := sub
    rw [List.take_append_of_le_length le]
  unfold LateEdge2L at late
  obtain ⟨j, a, b, d, q, req, mem, link, branch⟩ := late
  have h : 1 < i := by
    have := linked2L_pos link
    rcases branch with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have narrow := narrow_hit2L top h hit
  have no : ¬ LateEdge2L l root R cutoff i := fun bad =>
    miss (except_hit2L hp eq h (hit_of_late2L pos hi bad))
  unfold LateEdge2L at no
  rw [same] at no
  rcases branch with ⟨hi', seen, ne⟩ | ⟨hi', seen, ne⟩
  · have use : Linked2L l root (L.take cutoff) i a := hi'.symm ▸ link.left mem
    exact ⟨q, a, req, seen, fun old => no ⟨j, a, b, d, q, req, mem, link, .inl ⟨hi', old, ne⟩⟩,
      narrow, canonical2L_eq hp eq clear use⟩
  · have use : Linked2L l root (L.take cutoff) i b := hi'.symm ▸ link.right mem
    exact ⟨q, b, req, seen, fun old => no ⟨j, a, b, d, q, req, mem, link, .inr ⟨hi', old, ne⟩⟩,
      narrow, canonical2L_eq hp eq clear use⟩

def _root_.Packed674.S2.Exec2L.Request2L.query (req : Request2L) : ByteArray := digestBytes req.state ++ req.nonce

def drawPrefix2L (L : Log) (req : Request2L) : Log :=
  L.takeWhile fun e => decide (e.1 ≠ req.query)

private theorem takeWhile_eq_prefix {α : Type} (p : α → Bool) (xs ys : List α) (x : α)
    (hxs : ∀ e ∈ xs, p e = true) (hx : p x = false) :
    (xs ++ x :: ys).takeWhile p = xs := by
  induction xs with
  | nil => simp [hx]
  | cons a rest ih =>
    simp only [List.cons_append, List.takeWhile, hxs a (List.mem_cons_self ..)]
    exact congrArg (a :: ·) (ih fun e he => hxs e (List.mem_cons_of_mem _ he))

theorem drawPrefix2L_eq {L pre tail : Log} {req : Request2L} {a : Digest}
    (clean : ¬ FullBad L) (eq : L = (pre ++ [(req.query, a)]) ++ tail) :
    drawPrefix2L L req = pre := by
  have nd : (L.map Prod.fst).Nodup := of_not_not fun bad => clean (.inl bad)
  rw [eq, List.append_assoc, List.map_append, List.nodup_append] at nd
  have hne : ∀ e ∈ pre, e.1 ≠ req.query := by
    intro e he hq
    exact nd.2.2 e.1 (List.mem_map.mpr ⟨e, he, rfl⟩) req.query (by simp) hq
  unfold drawPrefix2L
  rw [eq, List.append_assoc]
  exact takeWhile_eq_prefix (fun e => decide (e.1 ≠ req.query)) pre tail (req.query, a)
    (fun e he => decide_eq_true (hne e he)) (by simp)

theorem request_ne2L (l : Layer2L) (req : Request2L) (hn : req.nonce.size ≤ 8)
    {i : Nat} {q : ByteArray} (node : NodeRequest2L l i q) : q ≠ req.query := by
  have sm : req.query.size ≤ 40 := by
    rw [Request2L.query, ByteArray.size_append,
      show (digestBytes req.state).size = 32 from req.state.size_toArray]
    omega
  have len : Layer2L.IsMerkleSize q.size := by
    rcases node with ⟨x, y, rfl⟩ | ⟨row, len, rfl⟩
    · exact .inl (pair_length2L l i x y)
    · right
      rw [ByteArray.size_append, len, show (l.header i).size = 5 by simp [Layer2L.header, ByteArray.size]]
      cases l <;> decide
  intro eq
  rw [eq] at len
  exact (Nat.not_lt_of_ge sm) len.gt_request

theorem later_query2L {L t : Log} {q : ByteArray} {a d : Digest} {req : Request2L}
    (clean : ¬ FullBad L) (hist : History L req.query t)
    (mem : (req.query, d) ∈ L) (other : (q, a) ∈ L) (ne : q ≠ req.query)
    (absent : (q, a) ∉ drawPrefix2L L req) :
    ∃ pre tail, L = (pre ++ [(q, a)]) ++ tail ∧ (req.query, d) ∈ pre ∧ History pre req.query t := by
  obtain ⟨xs, ys, e⟩ := List.append_of_mem mem
  rw [← List.singleton_append, ← List.append_assoc] at e
  rw [drawPrefix2L_eq clean e] at absent
  rw [e] at other
  have inside : (q, a) ∈ ys := (List.mem_append.mp other).resolve_left fun h =>
    (List.mem_append.mp h).elim absent fun hh => ne (Prod.mk.inj (List.mem_singleton.mp hh)).1
  obtain ⟨us, vs, ey⟩ := List.append_of_mem inside
  let pre := (xs ++ [(req.query, d)]) ++ us
  have eq : L = (pre ++ [(q, a)]) ++ vs := by simp [e, ey, pre]
  have present : (req.query, d) ∈ pre := by simp [pre]
  refine ⟨pre, vs, eq, present, ?_⟩
  obtain ⟨z, hz, hget⟩ := List.mem_iff_getElem.mp present
  have hl : z < L.length := by rw [eq]; simp; omega
  have val : L[z].1 = req.query := by simp [eq, List.getElem_append_left hz, hget]
  have early := hist.earlier clean z hl val pre.length hz.le
  rwa [eq, List.append_assoc, List.take_left] at early

theorem mem_pool2L {k : Fin 2} {L t : Log} {i : Nat} {target : JointLate2L.Target} {value : Digest}
    (clean : ¬ FullBad L) (safe : ¬ JointLate2L.Bad L) (cap : L.length ≤ logCap)
    {g : ByteArray} {d : Digest} (hist : History L g t)
    (mem : (g, d) ∈ L) (pay : JointLate2L.paid (Replay2L.tree2L k) d)
    (canonical : let root := privateChargedRoot2L k t
                 target (frozenPrefix L root) root i = some value) :
    value ∈ JointLate2L.pool privateRootOf2L k target L i := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp mem
  have hc : j ∈ JointLate2L.charges (layerOf k) L := by
    have htr : layerOf k = Replay2L.tree2L k := by fin_cases k <;> rfl
    rw [htr]
    unfold JointLate2L.charges JointLate2L.indices
    refine mem_filter.mpr ⟨mem_range.mpr hj, ?_⟩
    rw [List.getElem?_eq_getElem hj, e]
    refine ⟨trivial, ?_, pay⟩
    have hlt : activeCount JointLate2L.always (L.take j) < activeCount JointLate2L.always L :=
      Packed674.Late.active_lt hj (show JointLate2L.always (L.take j) L[j].1 from trivial)
    exact lt_of_lt_of_le hlt ((card_filter_le _ _).trans ((card_range _).le.trans cap))
  rw [JointLate2L.pool, ite_eq_right safe]
  refine mem_biUnion.mpr ⟨j, hc, ?_⟩
  have he : JointLate2L.obligation privateRootOf2L k target L i j = some value := by
    rw [JointLate2L.obligation, ite_eq_left hj]
    unfold privateRootOf2L
    rw [dite_eq_left hj, e, hist.canonical clean]
    exact canonical
  simp [he]

theorem charged2L {L : Log} {q : ByteArray} {a : Digest} {k : Fin 2} {i : Nat}
    (pos : 0 < i) (hi : i < 2 * (Replay2L.tree2L k).sites)
    (node : NodeRequest2L (Replay2L.tree2L k) i q) (short : (Replay2L.tree2L k).width i < 31)
    (mem : trimMchg ((Replay2L.tree2L k).width i) a ∈
      JointLate2L.pool privateRootOf2L k (canonical2L (Replay2L.tree2L k)) L i) :
    a ∈ charge2L privateRootOf2L L q := by
  have add : 2 ^ i.log2 + offset2L i = i :=
    Nat.add_sub_of_le ((Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl).1
  have idx : (Replay2L.tree2L k).idx = k.val := by fin_cases k <;> rfl
  have htr : layerOf k = Replay2L.tree2L k := by fin_cases k <;> rfl
  have band := JointLate2L.band_mem pos hi short
  unfold charge2L
  rw [classify_request2L pos hi node, node_width2L, idx]
  simp only [dite_eq_left (show k.val < 2 ∧ (Replay2L.tree2L k).width i < 31 from ⟨k.isLt, short⟩),
    Fin.eta, add, htr, ite_eq_left band, mem_satisfying]
  exact mem

theorem privateRetro2L_of_charge {L pre tail : Log} {q : ByteArray} {a : Digest}
    (eq : L = (pre ++ [(q, a)]) ++ tail) (ne : pre ≠ [])
    (mem : a ∈ charge2L privateRootOf2L pre q) : privateRetro2L L := by
  rw [eq]
  have step : privateRetro2L (pre ++ [(q, a)]) := by
    unfold privateRetro2L retro2L
    refine ⟨pre.length, by simp, List.length_pos_of_ne_nil ne, ?_⟩
    simpa [List.take_left, List.getElem_append_right le_rfl] using mem
  unfold privateRetro2L retro2L at step ⊢
  obtain ⟨j, hj, hmem⟩ := step
  refine ⟨j, by simp at hj ⊢; omega, ?_⟩
  rw [List.take_append_of_le_length (by simp at hj; omega),
    List.getElem_append_left hj]
  exact hmem

/-! ### 2. `DrawHistory2L`, `early_draw_history2L`, `final_draw_history2L`, `Bound2L`, `bind_tree2L` -/

structure DrawHistory2L (L : Log) (v : Proof) (k : Fin 2) (req : Request2L) (t : Log) : Prop where
  hist : History L req.query t
  len : t.length = drawAt2L k
  past : ∃ s, Trail2L L v (drawPast2L k t) (drawSpan2L k) s
  prev : ∀ pre, History pre req.query t → ∃ q, History pre q (drawPast2L k t)

theorem draw_late2L (k : Fin 2) :
    seedRootAt2L k + 36 ≤ drawSpan2L k ∧ startAt2L k + 24 ≤ drawSpan2L k := by
  fin_cases k <;> decide

theorem nonce_cap2L {req : Request2L} (hn : req.nonce.size ≤ 8) : req.query.size ≤ queryCap := by
  rw [Request2L.query, ByteArray.size_append,
    show (digestBytes req.state).size = 32 from req.state.size_toArray]
  unfold queryCap; omega

theorem early_draw_history2L {L : Log} {v : Proof} {req : Request2L}
    (hn : req.nonce.size ≤ 8) (a : At2L L v (drawAt2L 0) req.state)
    (ver : (piece v (span2L 1)).data.getD 7 0 = 3) : ∃ t, DrawHistory2L L v 0 req t := by
  obtain ⟨t, h, tr⟩ := a.trail_for (by decide) ver req.nonce (nonce_cap2L hn)
  refine ⟨t, h, tr.len, ⟨req.state, ?_⟩, ?_⟩
  · rw [drawPast2L, drawSpan2L, ite_eq_right (by decide), ite_eq_right (by decide)]; exact tr
  · intro pre prev
    rw [drawPast2L, ite_eq_right (by decide)]
    exact ⟨_, prev⟩

private theorem little_after2L (a b : ByteArray) (i : Nat) (h : i + 8 ≤ b.size) :
    Layer.little (a ++ b) (a.size + i) 8 = Layer.little b i 8 := by
  let v : Vector UInt8 8 := Vector.ofFn fun j => b[i + j.val]!
  have hv (j : Nat) (hj : j < 8) : b[i + j]! = v[j] := by simp [v]
  rw [BEEP.little_vec_nat b i v hv]
  refine BEEP.little_vec_nat _ _ v ?_
  intro j hj
  rw [← hv j hj, getElem!_pos _ _ (by rw [ByteArray.size_append]; omega),
    ByteArray.getElem_append_right (by omega), getElem!_pos b _ (by omega)]
  congr 1; omega

private theorem readE_append_left (a b : ByteArray) (i : Nat) (h : i + 16 ≤ a.size) :
    readE (a ++ b) i = readE a i := by
  simp only [readE, BEEP.little_append a b i (by omega), BEEP.little_append a b (i + 8) (by omega)]

private theorem readE_append_right (a b : ByteArray) (i : Nat) (h : i + 16 ≤ b.size) :
    readE (a ++ b) (a.size + i) = readE b i := by
  simp only [readE, Nat.add_assoc, little_after2L a b i (by omega),
    little_after2L a b (i + 8) (by omega)]

private theorem foldl_bytesE_spec (f : Nat → FE2) (n : Nat) :
    let b := (List.range n).foldl (fun acc i => acc ++ bytesE (f i)) ByteArray.empty
    b.size = 16 * n ∧ ∀ i < n, readE b (16 * i) = f i := by
  induction n with
  | zero => exact ⟨rfl, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨hsz, hread⟩ := ih
    let prev := (List.range n).foldl (fun acc i => acc ++ bytesE (f i)) ByteArray.empty
    have hstep : (List.range (n + 1)).foldl (fun acc i => acc ++ bytesE (f i)) ByteArray.empty =
        prev ++ bytesE (f n) := by
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, prev]
    have hbytes : (bytesE (f n)).size = 16 := by
      unfold bytesE
      rw [ByteArray.size_append]
      change (f n).re.toBytes.toArray.size + (f n).im.toBytes.toArray.size = 16
      simp only [Vector.size_toArray]
    have hprev : prev.size = 16 * n := hsz
    rw [hstep]
    refine ⟨by rw [ByteArray.size_append, hprev, hbytes]; omega, fun i hi => ?_⟩
    by_cases hlt : i < n
    · rw [readE_append_left prev _ (16 * i) (by omega), hread i hlt]
    · have heq : i = n := by omega
      subst heq
      rw [← hprev, BEEP.read_suffix]

private def rawPoly354 (raw0 raw1 : ByteArray) : Array FE2 :=
  Array.ofFn fun i : Fin Recover10.terminalSize =>
    if i.val < omittedOffset then readE raw0 (16 * i.val)
    else if i.val < omittedOffset + omittedCount then 0
    else readE raw1 (16 * (i.val - omittedOffset - omittedCount))

private theorem rawPoly354_get! (raw0 raw1 : ByteArray) (i : Nat) (hi : i < Recover10.terminalSize) :
    (rawPoly354 raw0 raw1)[i]! =
      if i < omittedOffset then readE raw0 (16 * i)
      else if i < omittedOffset + omittedCount then 0
      else readE raw1 (16 * (i - omittedOffset - omittedCount)) := by
  have hsz : (rawPoly354 raw0 raw1).size = Recover10.terminalSize := by
    unfold rawPoly354; exact Array.size_ofFn
  rw [getElem!_pos (rawPoly354 raw0 raw1) i (hsz.symm ▸ hi)]
  unfold rawPoly354
  exact Array.getElem_ofFn _

private theorem rawPoly354_eq (raw0 raw1 : ByteArray) :
    (Array.ofFn fun i : Fin Recover10.terminalSize =>
      if i.val < omittedOffset then readE raw0 (16 * i.val)
      else if i.val < omittedOffset + omittedCount then 0
      else readE raw1 (16 * (i.val - omittedOffset - omittedCount))) =
    rawPoly354 raw0 raw1 := rfl

attribute [local irreducible] rawPoly354

private theorem terminalPoly354_eq (raw0 raw1 : ByteArray) (ss : Array Sample) (rPoly : Array FE2)
    (hraw0 : raw0.size = 1024) (hraw1 : raw1.size = 4480)
    (hchk : Recover10.checked ss (rawPoly354 raw0 raw1) = some rPoly) :
    (Array.ofFn fun i : Fin Recover10.terminalSize =>
      readE (raw0 ++ ((List.range omittedCount).foldl
        (fun b idx => b ++ bytesE rPoly[omittedOffset + idx]!) ByteArray.empty) ++ raw1) (16 * i.val)) =
    rPoly := by
  have hrsz := (Recover10.checked_sound hchk).1
  obtain ⟨hmid_sz, hmid_elem⟩ := foldl_bytesE_spec (fun idx => rPoly[omittedOffset + idx]!) omittedCount
  generalize ((List.range omittedCount).foldl
    (fun b idx => b ++ bytesE rPoly[omittedOffset + idx]!) ByteArray.empty) = mid at hmid_sz hmid_elem ⊢
  apply Array.ext
  · rw [Array.size_ofFn, hrsz]
  intro idx hi1 hi2
  rw [Array.getElem_ofFn]
  have hidx : idx < Recover10.terminalSize := by rwa [Array.size_ofFn] at hi1
  have hget : rPoly[idx]'hi2 = rPoly[idx]! := (getElem!_pos rPoly idx hi2).symm
  refine Eq.trans ?_ hget.symm
  by_cases hlt1 : idx < omittedOffset
  · have hL : readE (raw0 ++ mid ++ raw1) (16 * idx) = readE raw0 (16 * idx) := by
      rw [ByteArray.append_assoc, readE_append_left _ _ _ (by rw [hraw0]; unfold omittedOffset at hlt1; omega)]
    have hR : rPoly[idx]! = readE raw0 (16 * idx) :=
      (checked_preserve hchk idx (.inl hlt1)).trans
        ((rawPoly354_get! raw0 raw1 idx hidx).trans (ite_eq_left hlt1))
    exact hL.trans hR.symm
  · by_cases hlt2 : idx < omittedOffset + omittedCount
    · have hL : readE (raw0 ++ mid ++ raw1) (16 * idx) = readE mid (16 * (idx - omittedOffset)) := by
        rw [ByteArray.append_assoc,
          show 16 * idx = raw0.size + 16 * (idx - omittedOffset) by
            rw [hraw0]; unfold omittedOffset at *; omega,
          readE_append_right _ _ _ (by
            rw [ByteArray.size_append, hmid_sz, hraw1]; unfold omittedOffset omittedCount at *; omega),
          readE_append_left _ _ _ (by rw [hmid_sz]; unfold omittedOffset omittedCount at *; omega)]
      have hM := hmid_elem (idx - omittedOffset) (by unfold omittedOffset omittedCount at *; omega)
      rw [show omittedOffset + (idx - omittedOffset) = idx by omega] at hM
      exact hL.trans hM
    · have h1184 : (raw0 ++ mid).size = 1184 := by
        rw [ByteArray.size_append, hraw0, hmid_sz]; decide
      have hL : readE (raw0 ++ mid ++ raw1) (16 * idx) =
          readE raw1 (16 * (idx - omittedOffset - omittedCount)) := by
        rw [show 16 * idx = (raw0 ++ mid).size + 16 * (idx - omittedOffset - omittedCount) by
            rw [h1184]; unfold omittedOffset omittedCount at *; omega,
          readE_append_right _ _ _ (by rw [hraw1]; unfold Recover10.terminalSize omittedOffset omittedCount at *; omega)]
      have hR : rPoly[idx]! = readE raw1 (16 * (idx - omittedOffset - omittedCount)) :=
        (checked_preserve hchk idx (.inr (by omega))).trans
          ((rawPoly354_get! raw0 raw1 idx hidx).trans
            ((ite_eq_right hlt1).trans (ite_eq_right hlt2)))
      exact hL.trans hR.symm

theorem final_draw_history2L {L : Log} {π front v : Proof} {lambda : FE2} {s : PartialOpening2L}
    {i j c w : Cursor} {eq : Equation} {e : Last2L}
    (h : View2L π front v) (run : LastAt2L L lambda s i j c w eq e)
    (a : CursorAt2L L v π 224 11304 0 c)
    (ver : (piece v (span2L 1)).data.getD 7 0 = 3) :
    ∃ req : Request2L, req.state = e.dTag ∧ req.nonce.size = 8 ∧
      AuthAt2L L .last s.next.1 e.block.challenges e.rPoly req e.rows w ∧
      ∃ t, DrawHistory2L L v 1 req t ∧ terminalAt2L t = e.rPoly := by
  obtain ⟨_, endFold⟩ := folds_trace2L h run.fold.run (by decide) (by decide) schedule2L_fit.last a
  obtain ⟨u1, u2, htag, hraw0, hraw1⟩ := run.reads
  obtain ⟨_, _, hraw0_sz, _⟩ := take_raw2L hraw0
  obtain ⟨_, _, hraw1_sz, _⟩ := take_raw2L hraw1
  obtain ⟨hlog_mem, hlog_sz, _⟩ := taggedQuery354_log run.logged
  let fullBytes : ByteArray := e.raw0 ++ ((List.range omittedCount).foldl
    (fun b idx => b ++ bytesE e.rPoly[omittedOffset + idx]!) ByteArray.empty) ++ e.raw1
  have hst_sz : (digestBytes e.tagCur.st).size = 32 := e.tagCur.st.size_toArray
  have hfb_sz : fullBytes.size = 5664 := by
    have := hlog_sz
    change (digestBytes e.tagCur.st ++ fullBytes).size = Recover10.tagQuerySize at this
    rw [ByteArray.size_append, hst_sz] at this
    unfold Recover10.tagQuerySize Recover10.terminalSize at this
    omega
  have hcap : (digestBytes e.tagCur.st ++ fullBytes).size ≤ queryCap := by
    rw [ByteArray.size_append, hst_sz, hfb_sz]; decide
  obtain ⟨t, hist, tr⟩ := endFold.state.trail_for (by decide) ver fullBytes hcap
  obtain ⟨nonce, u, ps, z, hnonce, hdraw, hplen, hev⟩ := run.drawn
  obtain ⟨_, _, hnsz, hu_eq⟩ := take_raw2L hnonce
  have hu_st : u.st = e.dTag := by rw [hu_eq]
  rw [hu_st] at hdraw
  have hanch_tag : Anchored L e.tagCur.st := run.fold.anchored
  have hanch_dtag : Anchored L e.dTag := ⟨_, hanch_tag.extend _, hlog_mem⟩
  let req : Request2L := ⟨{ e.postRaw with st := e.tagCur.st, pending := fullBytes }, e.dTag, nonce⟩
  have hreq_auth : AuthAt2L L .last s.next.1 e.block.challenges e.rPoly req e.rows w := by
    refine ⟨hanch_tag, hlog_mem, run.rows, ⟨ps, z, hdraw, hplen, ?_⟩, ?_⟩
    · simpa only [req, hu_eq] using hev
    · obtain ⟨n, hr⟩ := run.rows
      obtain ⟨nonce', u', ps', z', hnonce', hdraw', _, hopen⟩ := rows_trace2L hr
      have hst := (trialOpenRows_state2L hopen).1
      have hu' : u'.st = e.dTag := by rw [(take_raw2L hnonce').2.2.2]
      rw [hu'] at hdraw'
      rw [hst]
      exact trialDraw_anchor2L hanch_dtag hdraw'
  let pair : ByteArray × Digest := (digestBytes e.tagCur.st ++ fullBytes, e.dTag)
  have he : History L req.query (pair :: t) := .next hist hlog_mem (nonce_cap2L (by simp [req, hnsz]))
  refine ⟨req, rfl, hnsz, hreq_auth, pair :: t, ⟨he, ?_, ⟨e.tagCur.st, tr⟩, ?_⟩, ?_⟩
  · rw [List.length_cons, tr.len]; rfl
  · intro pre prev
    exact Machine.Chain.history_tail prev (BEEP.history_nonempty hist)
  · have hhead : ((pair :: t).head?.getD default).1.extract 32 (32 + 5664) = fullBytes := by
      dsimp only [List.head?, Option.getD, pair]
      rw [ByteArray.extract_append_right_exact _ _ _ _ hst_sz.le, hst_sz,
        show 32 + 5664 - 32 = 5664 by decide, ← hfb_sz, ByteArray.extract_zero_size]
    have hterm : terminalAt2L (pair :: t) =
        Array.ofFn fun i : Fin Recover10.terminalSize => readE fullBytes (16 * i.val) := by
      unfold terminalAt2L; dsimp only; rw [hhead]
    rw [hterm]
    have hchk' : Recover10.checked e.ss (rawPoly354 e.raw0 e.raw1) = some e.rPoly := by
      rw [← rawPoly354_eq]; exact run.checked
    exact terminalPoly354_eq e.raw0 e.raw1 e.ss e.rPoly hraw0_sz hraw1_sz hchk'

theorem frozen_draw2L {L pre tail t : Log} {v : Proof} {k : Fin 2} {req : Request2L}
    {initial : Digest × Array Sample} {c w : Cursor} {j : Fin L.length}
    (clean : ¬ FullBad L) (dh : DrawHistory2L L v k req t)
    (seed : Seeded2L L k initial c w) (atSeed : At2L L v (seedRootAt2L k + 36) w.st)
    (entry : TrialRoot2L (Replay2L.tree2L k) L initial.1 j)
    (eq : L = pre ++ tail) (hist : History pre req.query t) :
    rootAt2L (drawPast2L k t) k = initial.1 ∧ frozenPrefix pre initial.1 = L.take (j.val + 1) := by
  obtain ⟨s, tr⟩ := dh.past
  obtain ⟨z, hz⟩ := dh.prev pre hist
  have hr := tr.rootAt clean (draw_late2L k).1 seed atSeed eq hz
  have hf := tr.frozen clean (draw_late2L k).1 seed atSeed eq hz entry
  rw [hr] at hf
  exact ⟨hr, hf⟩

attribute [local irreducible] charge2L JointLate2L.pool JointLate2L.Bad

theorem admit_late2L {L t : Log} {v : Proof} {k : Fin 2} {req : Request2L} {i : Nat}
    {q : ByteArray} {a d : Digest} {initial : Digest × Array Sample} {c w : Cursor} {j : Fin L.length}
    (clean : ¬ FullBad L) (safe : ¬ JointLate2L.Bad L) (cap : L.length ≤ logCap)
    (hn : req.nonce.size ≤ 8) (dh : DrawHistory2L L v k req t)
    (seed : Seeded2L L k initial c w) (atSeed : At2L L v (seedRootAt2L k + 36) w.st)
    (entry : TrialRoot2L (Replay2L.tree2L k) L initial.1 j)
    (draw : (req.query, d) ∈ L) (pay : JointLate2L.paid (Replay2L.tree2L k) d)
    (pos : 0 < i) (hi : i < 2 * (Replay2L.tree2L k).sites)
    (node : NodeRequest2L (Replay2L.tree2L k) i q) (mem : (q, a) ∈ L)
    (absent : (q, a) ∉ drawPrefix2L L req) (short : (Replay2L.tree2L k).width i < 31)
    (key : canonical2L (Replay2L.tree2L k) (L.take (j.val + 1)) initial.1 i =
      some (trimMchg ((Replay2L.tree2L k).width i) a)) : privateRetro2L L := by
  obtain ⟨pre, tail, eq, early, hist⟩ := later_query2L clean dh.hist draw mem (request_ne2L _ _ hn node) absent
  refine privateRetro2L_of_charge eq (List.ne_nil_of_mem early) (charged2L pos hi node short ?_)
  rw [List.append_assoc] at eq
  have ok : ¬ FullBad pre := not_fullBad_of_append (eq ▸ clean)
  have ss : ¬ JointLate2L.Bad pre := fun bad => safe (eq.symm ▸ JointLate2L.bad_mono bad)
  have size : pre.length ≤ logCap := by rw [eq, List.length_append] at cap; omega
  obtain ⟨hr, hf⟩ := frozen_draw2L clean dh seed atSeed entry eq hist
  apply mem_pool2L ok ss size hist early pay
  have root : privateChargedRoot2L k t = rootAt2L (drawPast2L k t) k := rfl
  dsimp only
  rwa [root, hr, hf]

theorem paid2L {L : Log} {k : Fin 2} {req : Request2L} {ps : List Nat} {last : Digest}
    (draw : (trialDraw (Replay2L.tree2L k) req.state req.nonce).runLog L = some (some (ps, last))) :
    ∃ d, (req.query, d) ∈ L ∧ JointLate2L.paid (Replay2L.tree2L k) d := by
  unfold trialDraw at draw
  split at draw
  · obtain ⟨d, mem, h⟩ := Layer.query_inv draw
    dsimp only at h
    split at h
    next pay => exact ⟨d, mem, pay⟩
    next => cases h
  · cases draw

structure Bound2L (L : Log) (k : Fin 2) (root : Digest) (req : Request2L) (pre : Log) : Prop where
  small : (exceptions2L (Replay2L.tree2L k) (drawPrefix2L L req)).card ≤
    truncHitWeight (Replay2L.tree2L k).idx (drawPrefix2L L req)
  paths : ∀ {last : Digest} {ps : List Nat},
    Anchored L req.state →
    (trialDraw (Replay2L.tree2L k) req.state req.nonce).runLog L = some (some (ps, last)) →
    ps.length = (Replay2L.tree2L k).draws →
    ∀ j : JointDomain2L.Position k, j.val ∈ ps → j.val ∉ exceptions2L (Replay2L.tree2L k) (drawPrefix2L L req) →
    ∀ row, Opened2L (Replay2L.tree2L k) root L j.val row →
      Opened2L (Replay2L.tree2L k) root pre j.val row ∧ Unambiguous2L (Replay2L.tree2L k) pre root j.val

theorem prefix_cut2L {L t : Log} {v : Proof} {k : Fin 2} {req : Request2L}
    {initial : Digest × Array Sample} {c w : Cursor} {j : Fin L.length} {d : Digest}
    (clean : ¬ FullBad L) (dh : DrawHistory2L L v k req t)
    (seed : Seeded2L L k initial c w) (atSeed : At2L L v (seedRootAt2L k + 36) w.st)
    (entry : TrialRoot2L (Replay2L.tree2L k) L initial.1 j) (draw : (req.query, d) ∈ L) :
    j.val + 1 ≤ (drawPrefix2L L req).length := by
  obtain ⟨xs, ys, e⟩ := List.append_of_mem draw
  rw [← List.singleton_append, ← List.append_assoc] at e
  rw [drawPrefix2L_eq clean e]
  have hist := dh.hist.prefix clean e
  rw [List.append_assoc] at e
  obtain ⟨_, eq⟩ := frozen_draw2L clean dh seed atSeed entry e hist
  have h := congrArg List.length eq
  rw [frozenPrefix, List.length_take, List.length_take] at h
  omega

theorem bind_tree2L {L t : Log} {v : Proof} {k : Fin 2} {req : Request2L}
    {initial : Digest × Array Sample} {c w : Cursor} {j : Fin L.length}
    (clean : ¬ FullBad L) (safe : ¬ JointLate2L.Bad L) (cap : L.length ≤ logCap)
    (hn : req.nonce.size ≤ 8) (dh : DrawHistory2L L v k req t)
    (seed : Seeded2L L k initial c w) (atSeed : At2L L v (seedRootAt2L k + 36) w.st)
    (entry : TrialRoot2L (Replay2L.tree2L k) L initial.1 j)
    (top : ¬ ragBadTop28 L) (no : ¬ privateRetro2L L) :
    Bound2L L k initial.1 req (L.take (j.val + 1)) := by
  have sub : List.IsPrefix (drawPrefix2L L req) L := List.takeWhile_prefix _
  constructor
  · apply exceptions2L_le_truncHitWeight
    obtain ⟨ys, he⟩ := sub
    exact ragNot_badTop28_of_append (he.symm ▸ top)
  · intro last ps _ run _ p _ miss row op
    obtain ⟨d, draw, pay⟩ := paid2L run
    have le := prefix_cut2L clean dh seed atSeed entry draw
    have hp : p.val < (Replay2L.tree2L k).sites := op.1
    refine ⟨op.freeze entry.early ?_, unique_cut2L le sub clean hp miss initial.1⟩
    intro s i eq pos late
    obtain ⟨q, a, node, mem, absent, short, key⟩ := late_request2L le sub clean top hp miss eq pos late
    have hi : i < 2 * (Replay2L.tree2L k).sites := by
      rw [← eq]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) ((Replay2L.tree2L k).leaf_range p.val hp).2
    exact no (admit_late2L clean safe cap hn dh seed atSeed entry draw pay pos hi node mem absent short key)

/-! ### 3. `Posted2L`, `DrawHistory2L.coverage2L`, `DrawHistory2L.recover2L`, `Trail2L.rowsAt`, `Trail2L.fiveAt`, `switch_clear2L` -/

private theorem logged_points2L (L : Log) (u : Assignment JointDomain2L.keys) (k : Fin 2) :
    ∀ j : JointDomain2L.Position k, ∀ z, ((Replay2L.tree2L k).point2L j.val).runLog L = some z →
      z = (JointDomain2L.coordinates (Table.complete L u) k j).toNat := by
  intro j z log
  exact (JointDomain2L.logged_coordinate (Replay2L.tree2L k) k (by fin_cases k <;> decide) L u j z log).symm

theorem _root_.Packed674.S2.JointDomain2L.Good2L.repeats {u : Assignment JointDomain2L.keys} (good : Good2L u) (k : Fin 2) :
    ¬ Lvm6.Balanced.Repeats (repeatBound2L k) (JointDomain2L.coordinates u k) := by
  obtain ⟨a, b⟩ := JointDomain2L.few good
  fin_cases k
  · exact a
  · exact b

theorem _root_.Packed674.S2.JointDomain2L.Good2L.repeats19 {u : Assignment JointDomain2L.keys} (good : Good2L u) (k : Fin 2) :
    ¬ Lvm6.Balanced.Repeats 19 (JointDomain2L.coordinates u k) :=
  not_repeats_mono (by fin_cases k <;> decide) (good.repeats k)

attribute [local irreducible] JointDomain2L.keys Table.complete JointDomain2L.coordinates issue2L drawSites2L

structure Posted2L (r : Route2L) (u : Assignment JointDomain2L.keys) (L : Log) (j : Fin L.length)
    (k : Fin 2) (v : PartialOpening2L) (b : Exec2L.Block2L) (W : Tup E2 5 →ₗ[E2] E2) : Prop where
  root : TrialRoot2L (Replay2L.tree2L k) L v.next.1 j
  seeded : ∃ c : Cursor, ∃ t,
    c.k + 40 ≤ c.pi.size ∧ ¬ Layer2L.IsMerkleSize b.seed.query.size ∧
    b.seed.query = Wire.seedQuery c ∧ Wire.seedRoot c = v.next.1 ∧
    History L b.seed.query t ∧ t.length = seedRootAt2L k
  rounds : ∃ c d : Cursor, ∃ ss t,
    c.pending = .empty ∧ b.Layout L c d ss ∧ History L b.first.segment.query t ∧
    t.length = startAt2L k ∧ ∀ i, ∀ hr : ¬ Lvm6.Balanced.Repeats 19 (JointDomain2L.coordinates u k),
      Events2L.Reads2L (JointDomain2L.coordinates u k) (r.feed u i k) b.first.segment.query t
        (initialLayer2L k (JointDomain2L.coordinates u k) (rowsBefore2L L k (j.val + 1) v.next.1)
          W v.target.toE2 b.first.data.cs (chartAt2L u k i hr)) b.first.data.cs L

theorem Posted2L.assigned {r : Route2L} {u : Assignment JointDomain2L.keys} {L : Log}
    {j : Fin L.length} {k : Fin 2} {v : PartialOpening2L} {b : Exec2L.Block2L}
    {W : Tup E2 5 →ₗ[E2] E2}
    (h : Posted2L r u L j k v b W) (clean : ¬ FullBad L) (good : Good2L u)
    (R : ↥(Charts.choices (JointDomain2L.coordinates u k))) :
    let hr := good.repeats19 k
    let i := (mask_slot2L k hr).some R
    let data := rowsBefore2L L k (j.val + 1) v.next.1
    JointAssigned2L (JointDomain2L.coordinates u k) data L (plans2L r.events u i)
      (initialLayer2L k (JointDomain2L.coordinates u k) data W v.target.toE2 b.first.data.cs R.val) b := by
  let hr := good.repeats19 k
  let i := (mask_slot2L k hr).some R
  let g := issue2L r.events u i
  obtain ⟨c, t, size, sep, query, root, hist, len⟩ := h.seeded
  have entry := h.root
  rw [← root] at entry
  have seed := planned_joint_seed2L u clean size sep query hist entry rfl
    ⟨u, good, rfl⟩ hr R g (fun pre => r.seed u i k pre _ _ len)
  rw [root] at seed
  obtain ⟨a, d, ss, t', empty, layout, walk, count, ready⟩ := h.rounds
  have post := r.posts u i k
  rw [← count] at post
  have reads := ready i hr
  simp only [i, chartAt_slot2L] at reads
  exact ⟨seed, rounds_assigned2L _ clean empty layout walk post reads⟩

theorem Posted2L.recover {r : Route2L} {u : Assignment JointDomain2L.keys} {L : Log}
    {j : Fin L.length} {k : Fin 2} {v : PartialOpening2L} {b : Exec2L.Block2L}
    {W : Tup E2 5 →ₗ[E2] E2} {P : E2[X]}
    (h : Posted2L r (Table.complete L u) L j k v b W)
    (sel : Selected2L r.events L u) (clean : ¬ FullBad L)
    (eq : Equations2L L k v b W P) (deg : P.natDegree ≤ degree2L' k)
    (large : threshold2L k + (JointPrice2L.pad k + 1) ≤
      (sites2L k (L.take (j.val + 1)) v.next.1 (JointDomain2L.coordinates (Table.complete L u) k) b.challenges P).card)
    (visible : HiddenOK2L k (L.take (j.val + 1)) L v.next.1 (Table.complete L u) b P) :
    let x := JointDomain2L.coordinates (Table.complete L u) k
    let T := select2L x (rowsBefore2L L k (j.val + 1) v.next.1) b.first.data.cs
    W T = v.target.toE2 ∧ TrialMatches2L k L (L.take (j.val + 1)) v.next.1 b.challenges P T x := by
  let a := Table.complete L u
  let hr := sel.2.repeats k
  let hr19 := sel.2.repeats19 k
  let ix (R : Finset (JointDomain2L.Position k)) : Fin (JointDomain2L.maskLimit a) :=
    if e : R ∈ Charts.choices (JointDomain2L.coordinates a k) then (mask_slot2L k hr19).some ⟨R, e⟩ else primary a
  refine recover_rows2L eq deg clean (logged_points2L L u k) hr large visible
    (fun R => plans2L r.events a (ix R)) (fun R _ => sel.1 _) ?_
  intro R mem
  rw [show ix R = (mask_slot2L k hr19).some ⟨R, mem⟩ by unfold ix; exact dite_eq_left mem]
  exact h.assigned clean sel.2 ⟨R, mem⟩

theorem post_layer2L {L : Log} {v : Proof} {k : Fin 2} {j : Fin L.length}
    {seedCur endSeed cur last : Cursor} {b : Exec2L.Block2L}
    {st : PartialOpening2L} {u : Assignment JointDomain2L.keys} {r : Route2L}
    (clean : ¬ FullBad L) (ver : (piece v (span2L 1)).data.getD 7 0 = 3)
    (hv : 13056 ≤ v.size) (seed : Seeded2L L k st.next seedCur endSeed)
    (pin : b.seed.query = Wire.seedQuery seedCur)
    (seedAt : At2L L v (seedRootAt2L k + 36) endSeed.st)
    (foldAt : At2L L v (startAt2L k) cur.st) (empty : cur.pending = .empty)
    {ss : Array Sample} {y : FE2} (fold : Folded2L L k st cur last b ss y)
    (entry : TrialRoot2L (Replay2L.tree2L k) L st.next.1 j)
    (f : Log → (Tup E2 5 →ₗ[E2] E2) × E2) (W : Tup E2 5 →ₗ[E2] E2)
    (feed : ∀ i, r.feed u i k = seedFeed2L (JointDomain2L.coordinates u k) (seedRootAt2L k) (layerBase2L i k f))
    (readSamples : ∀ t, Trail2L L v t (startAt2L k) cur.st →
      samplesAt2L t (seedRootAt2L k) = st.next.2)
    (value : ∀ t, Trail2L L v t (startAt2L k) cur.st → History L b.first.segment.query t →
      f t = (W, st.target.toE2)) : Posted2L r u L j k st b W := by
  have layout := fold.layout
  obtain ⟨seg, _, query, _, fin, _⟩ := seed_capture2L seed.source.1 seed.source.2
  have a : At2L L v (seedRootAt2L k + 1) (seg.draw 0) := at_draw2L clean fin seedAt 0
  obtain ⟨z, prev, mem⟩ := a.prev
  rw [BEEP.Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have same := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem fin.1 rfl)
  change target2L v (seedRootAt2L k) z = seg.query at same
  obtain ⟨t, hist, tr⟩ := At2L.trail (p := seedRootAt2L k) (s := z) (L := L) (v := v)
    ⟨a.unique, by fin_cases k <;> decide, prev⟩ ver
  rw [same, query, ← pin] at hist
  have high : seedRootAt2L k + 36 < startAt2L k := by fin_cases k <;> decide
  refine ⟨entry, ⟨seedCur, t, (seed_logged2L seed.source.1).1, ?_, pin,
    (seed_root2L seed.source.1).symm, hist, tr.len⟩, ?_⟩
  · rw [pin, ← query, ← same]
    exact target2L_separate hv (by fin_cases k <;> decide) _
  obtain ⟨w, walk, trail⟩ := foldAt.fold_history ver empty layout
  refine ⟨cur, last, st.next.2, w, empty, layout, walk, trail.len, ?_⟩
  intro i hr pre tail eq prior
  rw [feed]
  have hdata : dataAt2L pre w k = rowsBefore2L L k (j.val + 1) st.next.1 := by
    funext idx
    unfold dataAt2L seedData2L rowsBefore2L
    rw [trail.frozen clean high.le seed seedAt eq prior entry,
      trail.rootAt clean high.le seed seedAt eq prior]
  simp only [seedFeed2L, layerBase2L, dite_eq_left hr, hdata,
    value w trail walk, readSamples w trail, fold.input]

theorem DrawHistory2L.coverage2L {vk : Digest} {L t : Log} {v : Proof} {k : Fin 2}
    {req : Request2L} {u : Assignment JointDomain2L.keys} {initial : Digest × Array Sample}
    {c w : Cursor} {j : Fin L.length}
    (h : DrawHistory2L L v k req t) (clean : ¬ FullBad L) (hn : req.nonce.size ≤ 8)
    (sel : Selected2L (route2L vk).events L u)
    (seed : Seeded2L L k initial c w) (a : At2L L v (seedRootAt2L k + 36) w.st)
    (entry : TrialRoot2L (Replay2L.tree2L k) L initial.1 j)
    {cs : Array (FE2 × FE2)} (cap : Captured2L L v (startAt2L k) cs) (P : E2[X])
    (fixed : ∀ pre tail, L = pre ++ tail → History pre req.query t →
      polynomials2L (Table.complete L u) k pre t = P)
    (bd : Bound2L L k initial.1 req (L.take (j.val + 1)))
    {poly : Array FE2} {out : Array Sample} {last : Cursor}
    (auth : AuthAt2L L (Replay2L.tree2L k) initial.1 cs poly req out last)
    (early : Replay2L.tree2L k ≠ .last → ∀ s ∈ out.toList, s.target.toE2 = P.eval s.z.toE2)
    (finalEq : Replay2L.tree2L k = .last → ∀ z : FK, (eval354 z poly).toE2 = P.eval (Quad.C z.toBF64)) :
    threshold2L k + (JointPrice2L.pad k + 1) ≤
      (sites2L k (L.take (j.val + 1)) initial.1 (JointDomain2L.coordinates (Table.complete L u) k) cs P).card := by
  obtain ⟨ps, z, draw, len, ev⟩ := auth.draw
  let x := JointDomain2L.coordinates (Table.complete L u) k
  let S := sites2L k (L.take (j.val + 1)) initial.1 x cs P
  let extraSet := exceptions2L (Replay2L.tree2L k) (drawPrefix2L L req)
  have hds : DensePruning2L.domainSize2L k = JointDomain2L.domainSize k := by fin_cases k <;> rfl
  let x' : Fin (DensePruning2L.domainSize2L k) → Word := fun idx => x ⟨idx.val, hds ▸ idx.isLt⟩
  have hpts : ∀ idx : Fin (DensePruning2L.domainSize2L k), ∀ z,
      ((Replay2L.tree2L k).point2L idx.val).runLog L = some z → z = (x' idx).toNat :=
    fun idx z hz => logged_points2L L u k ⟨idx.val, hds ▸ idx.isLt⟩ z hz
  have sampled := trial_sampled2L x' P hpts ev early finalEq
  have bound := trial_positions_bound2L ev
  have anchor : Anchored L req.state := ⟨_, auth.anchor.extend _, auth.mem⟩
  have covered : ∀ p ∈ ps, p ∈ S.image Fin.val ∪ extraSet := by
    intro p hp
    by_cases ex : p ∈ extraSet
    · exact mem_union_right _ ex
    let idx' : Fin (DensePruning2L.domainSize2L k) := ⟨p, bound p hp⟩
    let i : JointDomain2L.Position k := ⟨p, hds ▸ bound p hp⟩
    obtain ⟨row, op, eq⟩ := sampled idx' hp
    obtain ⟨opened, clear⟩ := bd.paths anchor draw len i hp ex row op
    exact mem_union_left _ (mem_image.mpr ⟨i, mem_filter.mpr
      ⟨mem_univ _, row, clear.row opened, eq⟩, rfl⟩)
  obtain ⟨d, mem, _⟩ := paid2L draw
  obtain ⟨pre, tail, eq⟩ := List.append_of_mem mem
  rw [← List.singleton_append, ← List.append_assoc] at eq
  have sep : ¬ Layer2L.IsMerkleSize req.query.size := by
    intro hm
    have := hm.gt_request
    have := nonce_cap2L hn
    rw [Request2L.query, ByteArray.size_append,
      show (digestBytes req.state).size = 32 from req.state.size_toArray] at hm
    have := hm.gt_request
    omega
  have preEq := drawPrefix2L_eq clean eq
  refine quota2L_bound clean sel h.hist h.len sep eq draw S extraSet ?_ ?_ covered
  · rw [← preEq]; exact bd.small
  obtain ⟨s, tr⟩ := h.past
  have hist := h.hist.prefix clean eq
  obtain ⟨q, hq⟩ := h.prev pre hist
  rw [List.append_assoc] at eq
  have hp := fixed _ _ eq hist
  have hr := tr.rootAt clean (draw_late2L k).1 seed a eq hq
  have hf := tr.frozen clean (draw_late2L k).1 seed a eq hq entry
  have hc := tr.challengesAt (draw_late2L k).2 cap
  change drawSites2L (Table.complete L u) k pre req.query t = _
  unfold drawSites2L
  dsimp only
  rw [hf, hr, hc, hp]
  unfold extraSet
  rw [preEq]

def selectedMessage2L (u : Assignment JointDomain2L.keys) (k : Fin 2) (L : Log) (j : Fin L.length)
    (root : Digest) (b : Exec2L.Block2L) : Tup E2 5 :=
  select2L (JointDomain2L.coordinates (Table.complete L u) k) (rowsBefore2L L k (j.val + 1) root) b.first.data.cs

attribute [local irreducible] route2L sites2L JointLedger2L.bindingCost

theorem DrawHistory2L.recover2L {vk : Digest} {L t : Log} {v π : Proof} {k : Fin 2}
    {req : Request2L} {u : Assignment JointDomain2L.keys} {st : PartialOpening2L}
    {c w : Cursor} {j : Fin L.length} {b : Exec2L.Block2L} {W : Tup E2 5 →ₗ[E2] E2}
    (h : DrawHistory2L L v k req t) (clean : ¬ FullBad L) (safe : ¬ JointLate2L.Bad L)
    (size : L.length ≤ logCap) (hn : req.nonce.size ≤ 8)
    (cost : JointLedger2L.bindingCost privateRetro2L L < 1)
    (sel : Selected2L (route2L vk).events L u)
    (seed : Seeded2L L k st.next c w) (a : At2L L v (seedRootAt2L k + 36) w.st)
    (posted : Posted2L (route2L vk) (Table.complete L u) L j k st b W)
    (cap : Captured2L L v (startAt2L k) b.challenges) (P : E2[X])
    (fixed : ∀ pre tail, L = pre ++ tail → History pre req.query t →
      polynomials2L (Table.complete L u) k pre t = P)
    {poly high : Array FE2} {out : Array Sample} {last : Cursor}
    (auth : AuthAt2L L (Replay2L.tree2L k) st.next.1 b.challenges poly req out last)
    (early : Replay2L.tree2L k ≠ .last → ∀ s ∈ out.toList, s.target.toE2 = P.eval s.z.toE2)
    (finalEq : Replay2L.tree2L k = .last → ∀ z : FK, (eval354 z poly).toE2 = P.eval (Quad.C z.toBF64))
    (eq : Equations2L L k st b W P) (deg : P.natDegree ≤ degree2L' k)
    (rootBytes : RootBytes2L k π st.next.1) (highBytes : PolyLog2L.Source k π L high)
    (visible : HiddenOK2L k (L.take (j.val + 1)) L st.next.1 (Table.complete L u) b P) :
    let T := selectedMessage2L u k L j st.next.1 b
    W T = st.target.toE2 ∧ TrialLayerFacts2L π L k b.challenges high P T := by
  have good : ¬ (ragBadTop28 L ∨ privateRetro2L L) := by
    intro bad
    rw [JointLedger2L.bindingCost, ite_eq_left bad] at cost
    exact lt_irrefl _ cost
  have bd := bind_tree2L clean safe size hn h seed a posted.root (fun bad => good (.inl bad))
    (fun bad => good (.inr bad))
  have large := h.coverage2L clean hn sel seed a posted.root cap P fixed bd auth early finalEq
  obtain ⟨value, matched⟩ := posted.recover sel clean eq deg large visible
  exact ⟨value, j, _, _, rootBytes, highBytes, posted.root, matched⟩

/-! ### 4. Row-read, FiveAt2L, MixInput2L, and L0->L1 `switch_clear2L` -/

theorem expand_pos2L {L : Log} {l : Layer2L} {n : Nat} {a d : Digest} {ps out : List Nat}
    (h : (TrialDraw2L.morePositions l n a ps).runLog L = some (out, d)) :
    ∃ x : Draw n, BEEP.Finish L (digestBytes a) d x ∧ morePos2L l x ps = out := by
  induction n generalizing a ps with
  | zero =>
    simp [TrialDraw2L.morePositions, OProg.runLog] at h
    exact ⟨fun i => Fin.elim0 i, by rw [BEEP.Finish, h.2], h.1⟩
  | succ n ih =>
    rw [TrialDraw2L.morePositions] at h
    obtain ⟨b, hb, hr⟩ := Layer.query_inv h
    obtain ⟨x, fin, eq⟩ := ih hr
    refine ⟨BEEP.consDraw b x, BEEP.finish_cons hb fin, ?_⟩
    rw [morePos2L, BEEP.consDraw, Fin.cons_zero, Fin.tail_cons]
    exact eq

theorem draw_pos2L {L : Log} {l : Layer2L} {a d : Digest} {nonce : ByteArray} {ps : List Nat}
    (h : (trialDraw l a nonce).runLog L = some (some (ps, d))) :
    ∃ x : Draw (TrialDraw2L.extra l + 1), BEEP.Finish L (digestBytes a ++ nonce) d x ∧ drawPos2L l x = ps := by
  unfold trialDraw at h
  split at h
  · obtain ⟨b, hb, hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨r, he, hr⟩ := bind_inv hr
      change some (some r) = some (some (ps, d)) at hr
      cases hr
      obtain ⟨x, fin, eq⟩ := expand_pos2L he
      refine ⟨BEEP.consDraw b x, BEEP.finish_cons hb fin, ?_⟩
      simp only [drawPos2L, BEEP.consDraw]
      exact eq
    · cases hr
  · cases h

theorem _root_.Packed674.S2.History2L.Trail2L.positionsAt {L t : Log} {v : Proof} {m p : Nat} {s a d : Digest}
    {l : Layer2L} {nonce : ByteArray} {ps : List Nat}
    (h : Trail2L L v t m s) (clean : ¬ FullBad L) (hi : p + (TrialDraw2L.extra l + 1) ≤ m)
    (endAt : At2L L v (p + (TrialDraw2L.extra l + 1)) d)
    (run : (trialDraw l a nonce).runLog L = some (some (ps, d))) :
    positionsAt2L t p l = ps := by
  obtain ⟨x, fin, eq⟩ := draw_pos2L run
  rw [positionsAt2L, h.drawsAt clean fin endAt hi, eq]

private theorem row_slices496 (b : ByteArray) (k n : Nat) :
    (b.extract k (k + (n + 1) * 496)).extract 0 496 = b.extract k (k + 496) ∧
    (b.extract k (k + (n + 1) * 496)).extract 496 (496 + n * 496) =
      b.extract (k + 496) (k + 496 + n * 496) := by
  constructor
  · rw [ByteArray.extract_extract, Nat.add_zero, Nat.min_eq_left (by omega)]
  · rw [ByteArray.extract_extract, Nat.min_eq_left (by omega),
      show k + (496 + n * 496) = k + 496 + n * 496 by omega]

theorem rowInputs2L_eq {L : Log} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {c : Cursor} {rows out : Array Sample}
    (x : JointDomain2L.Position 0 → Word)
    (consistent : ∀ j : JointDomain2L.Position 0, ∀ z,
      (Layer2L.first.point2L j.val).runLog L = some z → z = (x j).toNat)
    (ev : Evidence2L .first root L cs poly ps c rows out) :
    rowInputs2L x cs ps (c.pi.extract c.k (c.k + ps.length * 496)) rows = out := by
  induction ev with
  | done => rfl
  | @step p ps c u y row rows out read raw op rest ih =>
    have hp : p < JointDomain2L.domainSize 0 := op.1
    have hy : y = ⟨UInt64.ofBitVec (x ⟨p, hp⟩)⟩ := by
      have hpt : (Layer2L.first.point2L p).runLog L = some y.val.toNat := by
        unfold TrialReader2L.domainPoint at read
        unfold Layer2L.point2L
        simp only [OProg.runLog] at read ⊢
        cases hfind : L.find? (fun e => decide (e.1 = Lvm6.Balanced.DomainLog.request Layer2L.first.idx (p / 4))) with
        | none => rw [hfind] at read; cases read
        | some e =>
          rw [hfind] at read
          simp only [Option.bind_some, Option.some.injEq] at read ⊢
          subst read
          have hlt : Packed674.Layer.little ⟨e.2.toArray⟩ (8 * (p % 4)) 8 < UInt64.size := by
            unfold Packed674.Layer.little
            rw [ite_eq_left rfl]
            exact UInt64.toNat_lt _
          change _ = (Packed674.Layer.little ⟨e.2.toArray⟩ (8 * (p % 4)) 8).toUInt64.toNat
          rw [Nat.toUInt64, UInt64.toNat_ofNat']
          exact (Nat.mod_eq_of_lt hlt).symm
      have hz := consistent ⟨p, hp⟩ _ hpt
      have hyw : y.val = UInt64.ofBitVec (x ⟨p, hp⟩) := by
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        exact hz
      exact congrArg FK.mk hyw
    have hraw : c.k + 496 ≤ c.pi.size ∧ row = Layer2L.first.expandPayload (c.pi.extract c.k (c.k + 496)) ∧
        u = { c with k := c.k + 496, pending := c.pending ++ c.pi.extract c.k (c.k + 496) } := by
      simp only [Accepted2L.readRow2L, TrialReader2L.readRowL0, bind, pure, guard] at raw
      split at raw
      · rename_i hsz
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at raw
        exact ⟨hsz, raw.1.symm, raw.2.symm⟩
      · cases raw
    obtain ⟨a, b⟩ := row_slices496 c.pi c.k ps.length
    rw [rowInputs2L, List.length_cons, a, b, dite_eq_left hp, ← hy, ← hraw.2.1]
    rw [hraw.2.2] at ih
    exact ih

theorem _root_.Packed674.S2.History2L.Trail2L.rowsAt {L t : Log} {v : Proof} {m : Nat} {s root : Digest} {e : Early2L} {w : Cursor}
    (h : Trail2L L v t m s) (clean : ¬ FullBad L)
    (x : JointDomain2L.Position 0 → Word)
    (consistent : ∀ j : JointDomain2L.Position 0, ∀ z,
      (Layer2L.first.point2L j.val).runLog L = some z → z = (x j).toNat)
    (cap : Captured2L L v (startAt2L 0) e.block.challenges)
    (late : startAt2L 0 + 24 ≤ m) (afterDraw : drawAt2L 0 + (TrialDraw2L.extra .first + 1) ≤ m)
    (endAt : At2L L v (drawAt2L 0 + (TrialDraw2L.extra .first + 1)) e.groupStart.st)
    (authAt : AuthAt2L L .first root e.block.challenges #[] e.request e.rows e.groupStart)
    (grouped : Success L (group (10 + Layer2L.first.draws)) e.groupStart e.r w) :
    rowsAt2L x (BEEP.groupSeg e.groupStart w).query t = e.rows := by
  obtain ⟨n, auth⟩ := authAt.run
  obtain ⟨_, pos, buf, _⟩ := counters2L ⟨_, authAt.mem, auth⟩
  rw [rowsAt2L, h.challengesAt late cap, absorbed_group grouped, buf]
  obtain ⟨nonce, u, ps, last, read, draw, len, opened⟩ := rows_trace2L auth
  obtain ⟨_, rfl, _, rfl⟩ := take_raw2L read
  obtain ⟨st, _, _, _⟩ := trialOpenRows_state2L opened
  have ev := (trialOpenRows_evidence2L opened).2
  have hread := rowInputs2L_eq x consistent ev
  rw [len] at hread
  rw [st] at endAt
  rw [h.positionsAt clean afterDraw endAt draw]
  dsimp only at hread
  rw [show Layer2L.first.draws * 496 = 5952 by decide, ← pos] at hread
  exact hread

theorem _root_.Packed674.S2.History2L.Trail2L.through {L t : Log} {v : Proof} {m p : Nat} {s d : Digest} {q : ByteArray}
    (tr : Trail2L L v t m s) (h : History L q t) (hp : 0 < p) (hi : p + 1 ≤ m)
    (a : At2L L v (p + 1) d) : History L (digestBytes d) (through t (p + 1)) := by
  obtain ⟨z, u, hz, hu⟩ := tr.data p hi
  have eq : u = d := Option.some.inj (hu.symm.trans a.answer)
  subst u
  exact through_history h hp hz

theorem _root_.Packed674.S2.History2L.Trail2L.fiveAt {L t : Log} {π front v : Proof} {k : Fin 2} {b : Exec2L.Block2L}
    {st : PartialOpening2L} {c u : Cursor} {ss : Array Sample} {y : FE2} {m o : Nat}
    {s : Digest} {q : ByteArray}
    (tr : Trail2L L v t m s) (h : History L q t) (clean : ¬ FullBad L)
    (ver : (piece v (span2L 1)).data.getD 7 0 = 3) (late : startAt2L k + 24 ≤ m)
    (fold : Folded2L L k st c u b ss y) (a : CursorAt2L L v π (startAt2L k) o 0 c)
    (view : View2L π front v) (lo : 4000 ≤ o) (hi : o + 1064 ≤ 12368)
    (fit : Fits2L (startAt2L k) (five2L (o + 688)))
    (samples : samplesAt2L t (seedRootAt2L k) = st.next.2) :
    fiveAt2L t k = summary2L b := by
  obtain ⟨_, endFold⟩ := folds_trace2L view fold.run lo hi fit a
  obtain ⟨prior, hist, _⟩ := a.state.fold_history ver (by simp [a.pending]) fold.layout
  have hh := tr.through (p := startAt2L k + 23) h (by omega) late endFold.state
  have eq := History.unique clean hh (blockLog2L_history fold.layout hist) rfl
  rw [fiveAt2L, eq, samples, ← fold.input, replayFive2L_eq fold.layout]

def exactInput2L (e : Early2L) (W : Tup E2 5 →ₗ[E2] E2) : MixInput2L :=
  ⟨Terminal2L.projected2L (blockAlphas2L e.block) W, e.y.toE2, e.samples, e.tail⟩

theorem _root_.Packed674.S2.History2L.Trail2L.mix_input {L t : Log} {π front v : Proof} {n : Nat} {s : Digest} {q : ByteArray}
    {st z : PartialOpening2L} {i j c w : Cursor} {e : Early2L} {u : Assignment JointDomain2L.keys}
    (tr : Trail2L L v t n s) (hist : History L q t) (clean : ¬ FullBad L)
    (ver : (piece v (span2L 1)).data.getD 7 0 = 3) (view : View2L π front v)
    (a : CursorAt2L L v π (startAt2L 0) 4056 0 c)
    (cap : Captured2L L v (startAt2L 0) e.block.challenges)
    (run : EarlyAt2L L st z i j c w e)
    (consistent : ∀ j : JointDomain2L.Position 0, ∀ z,
      (Layer2L.first.point2L j.val).runLog L = some z → z = (JointDomain2L.coordinates u 0 j).toNat)
    (late : 223 ≤ n)
    (endAt : At2L L v 223 e.groupStart.st)
    (before : At2L L v 219 e.request.cursor.st)
    (samples : samplesAt2L t 2 = st.next.2)
    {prior : Log → (Tup E2 5 →ₗ[E2] E2) × E2} {W : Tup E2 5 →ₗ[E2] E2}
    (value : prior t = (W, st.target.toE2)) :
    mixInput2L u prior t (BEEP.groupSeg e.groupStart w).query = exactInput2L e W := by
  obtain ⟨_, fold, _⟩ := run.link
  have f := tr.fiveAt hist clean ver (by change 159 + 24 ≤ n; omega) fold a view
    (by decide) (by decide) schedule2L_fit.first samples
  have high := tr.highAt clean (by omega) run.link before (List.append_nil _).symm hist
  have rows := tr.rowsAt clean _ consistent cap (by change 159 + 24 ≤ n; omega)
    (by change 220 + (2 + 1) ≤ n; omega) endAt run.auth run.group
  rw [mixInput2L, f, high, value, rows]
  have hproj : (summary2L e.block).project W = Terminal2L.projected2L (blockAlphas2L e.block) W := by
    simp only [summary2L, Five2L.project, Terminal2L.projected2L, blockAlphas2L,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have claim : (summary2L e.block).eval st.target.toE2 = e.y.toE2 := fold.claim
  have output : (summary2L e.block).e.out = e.ss.toList := fold.output
  rw [hproj, claim, output, exactInput2L, Early2L.samples, e.highValid.2, highFive2L]

theorem _root_.Packed674.S2.History2L.Trail2L.mix_data {L t : Log} {v : Proof} {n : Nat} {s : Digest} {q : ByteArray}
    {st z : PartialOpening2L} {i j c w : Cursor} {e : Early2L}
    (tr : Trail2L L v t n s) (hist : History L q t) (clean : ¬ FullBad L)
    (run : EarlyAt2L L st z i j c w e)
    (hi : mixAt2L 1 < n) (atEnd : At2L L v (mixAt2L 1 + 1) w.st) :
    queryAt t (mixAt2L 1) = (BEEP.groupSeg e.groupStart w).query ∧
    Wire.fieldOf (Machine.Chain.digestAt t (mixAt2L 1)) = e.r.toE2 := by
  obtain ⟨z', d, get, ans⟩ := tr.data _ hi
  have eq : d = w.st := Option.some.inj (ans.symm.trans atEnd.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨_, get⟩))
  obtain ⟨_, read, _, field, _⟩ := group_ok run.group
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  rw [queryAt, Machine.Chain.digestAt, get, Option.getD_some]
  exact ⟨congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read eq),
    (congrArg Wire.fieldOf eq).trans field⟩

theorem exactInput2L_step {L : Log} {st z : PartialOpening2L} {i j c w : Cursor} {e : Early2L}
    (run : EarlyAt2L L st z i j c w e) (W : Tup E2 5 →ₗ[E2] E2) :
    step2L (exactInput2L e W) e.r.toE2 =
      (transmit2L (blockAlphas2L e.block) W e.r e.samples, z.target.toE2) := by
  refine Prod.ext rfl ?_
  have claim := congrArg PartialOpening2L.target run.next
  simp only [advanceClaim2L] at claim
  rw [claim, mix2L, Array.toList_append, ← Early2L.samples, ← e.highValid.2]
  exact (mix2L_read e.r e.tail e.samples (e.y, st.terms, e.r)).symm

theorem _root_.Packed674.S2.History2L.Trail2L.next_weight {L t : Log} {v : Proof} {n : Nat} {s : Digest} {q : ByteArray}
    {st z : PartialOpening2L} {i j c w : Cursor} {e : Early2L} {vk : Digest}
    {u : Assignment JointDomain2L.keys}
    (tr : Trail2L L v t n s) (hist : History L q t) (clean : ¬ FullBad L)
    (run : EarlyAt2L L st z i j c w e) (hi : mixAt2L 1 < n) (atEnd : At2L L v (mixAt2L 1 + 1) w.st)
    {W : Tup E2 5 →ₗ[E2] E2}
    (read : mixInput2L u (firstWeightAt2L vk) t (BEEP.groupSeg e.groupStart w).query = exactInput2L e W) :
    lastWeightAt2L vk u t = (transmit2L (blockAlphas2L e.block) W e.r e.samples, z.target.toE2) := by
  obtain ⟨qr, field⟩ := tr.mix_data hist clean run hi atEnd
  rw [lastWeightAt2L, qr, field, read]
  exact exactInput2L_step run W

theorem auth_piece2L {L : Log} {v : Proof} {r : Request2L} {root : Digest} {b : Exec2L.Block2L}
    {last : Cursor} {poly : Array FE2} {rows : Array Sample}
    (clean : ¬ FullBad L) (a : At2L L v 220 r.state)
    (auth : AuthAt2L L .first root b.challenges poly r rows last) :
    piece v (span2L 219) = r.cursor.pending := by
  obtain ⟨z, _, mem⟩ := a.prev
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem auth.mem rfl)
  change target2L v 219 z = digestBytes r.cursor.st ++ r.cursor.pending at eq
  rw [target2L, ite_eq_right (by decide)] at eq
  exact (previous_eq eq).2

theorem _root_.Packed674.S2.History2L.Trail2L.after_seed {L t : Log} {v : Proof} {n : Nat} {s : Digest}
    {st z : PartialOpening2L} {i j c w : Cursor} {e : Early2L}
    (h : Trail2L L v t n s) (clean : ¬ FullBad L) (hi : 219 < n)
    (run : EarlyAt2L L st z i j c w e)
    (a : At2L L v 219 e.request.cursor.st) (b : At2L L v 220 e.request.state) :
    samplesAt2L t 183 = z.next.2 := by
  obtain ⟨_, _, _, seed⟩ := run.link
  refine h.samplesAt (p := 183) clean hi seed a ?_
  rw [auth_piece2L (b := e.block) clean b run.auth,
    ← (seed_run2L seed.source.1 seed.source.2).2.2.2.1, ByteArray.extract_zero_size]

theorem _root_.Packed674.S2.History2L.Trail2L.earlyPolyAt {L t pre tail : Log} {v : Proof} {n : Nat} {s : Digest} {q : ByteArray}
    {st z : PartialOpening2L} {i j c w : Cursor} {e : Early2L}
    (h : Trail2L L v t n s) (clean : ¬ FullBad L) (hi : 219 < n)
    (run : EarlyAt2L L st z i j c w e)
    (a : At2L L v 219 e.request.cursor.st) (b : At2L L v 220 e.request.state)
    {idx : Fin L.length} (entry : TrialRoot2L (Replay2L.tree2L 1) L z.next.1 idx)
    (x : JointDomain2L.Position 1 → Word)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    earlyPolyAt2L x pre t =
      full2L (interleaved2L 9 (select2L x (rowsBefore2L L 1 (idx.val + 1) z.next.1) z.next.2.toList)) e.tail := by
  have high := h.highAt clean hi.le run.link a eq hist
  have samples := h.after_seed clean hi run a b
  obtain ⟨_, _, _, seed⟩ := run.link
  have hdata : dataAt2L pre t 1 = rowsBefore2L L 1 (idx.val + 1) z.next.1 := by
    funext p
    unfold dataAt2L seedData2L rowsBefore2L
    have hle : seedRootAt2L 1 + 36 ≤ n := by change 183 + 36 ≤ n; omega
    rw [h.frozen clean hle seed a eq hist entry, h.rootAt clean hle seed a eq hist]
  rw [earlyPolyAt2L, messageAt2L, show seedRootAt2L 1 = 183 from rfl, hdata, samples, high,
    highFive2L, e.highValid.2]

def switchLoss2L (e : Early2L) (W : Tup E2 5 →ₗ[E2] E2) (P : E2[X]) : Finset (Fin 1 → E2) :=
  BEEP.switchEvent (Terminal2L.projected2L (blockAlphas2L e.block) W P - e.y.toE2) P e.samples

theorem evidence_count2L {l : Layer2L} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {ps : List Nat} {c : Cursor} {ss out : Array Sample}
    (ev : Evidence2L l root L cs poly ps c ss out) : out.size ≤ ss.size + ps.length := by
  induction ev with
  | done => simp
  | step _ _ _ _ ih =>
    unfold TrialReader2L.collectRow at ih
    simp only [Array.size_push, List.length_cons] at *
    omega

theorem switch_price2L {L : Log} {st z : PartialOpening2L} {i j c w : Cursor} {e : Early2L}
    (run : EarlyAt2L L st z i j c w e) (P : E2[X]) (W : Tup E2 5 →ₗ[E2] E2) :
    (switchLoss2L e W P).card * 2 ^ 128 ≤ (10 + Layer2L.first.draws) * (2 ^ 128) ^ 1 := by
  obtain ⟨_, fold, _⟩ := run.link
  obtain ⟨ps, y, _, len, ev⟩ := run.auth.draw
  refine BEEP.switch_count _ _ _ _ ?_
  have count := evidence_count2L ev
  simp only [Array.size_empty, len] at count
  rw [Early2L.samples, List.length_append, Array.length_toList, Array.length_toList, fold.size]
  omega

theorem group_bounds2L {L : Log} {st z : PartialOpening2L} {i j c w : Cursor} {e : Early2L}
    (run : EarlyAt2L L st z i j c w e) :
    (BEEP.groupSeg e.groupStart w).query.size ≤ queryCap ∧
    ¬ Layer2L.IsMerkleSize (BEEP.groupSeg e.groupStart w).query.size := by
  obtain ⟨_, auth⟩ := run.auth.run
  obtain ⟨file, pos, buf, _⟩ := counters2L ⟨_, run.auth.mem, auth⟩
  have sz := (group_ok run.group).1
  rw [file] at sz
  have hpen : e.groupStart.pending.size = 5952 := by
    rw [buf, ByteArray.size_extract, pos]; omega
  have hq : (BEEP.groupSeg e.groupStart w).query.size = 32 + 5952 + 8 := by
    simp only [BEEP.groupSeg, ByteArray.size_append, hpen,
      show (digestBytes e.groupStart.st).size = 32 from e.groupStart.st.size_toArray,
      ByteArray.size_extract]
    rw [file]
    omega
  refine ⟨by rw [hq]; unfold queryCap; decide, Layer2L.not_merkle_of_aligned (by rw [hq])⟩

theorem assigned_group2L {vk : Digest} {L t : Log} {a : Assignment JointDomain2L.keys}
    {c w : Cursor} {r : FE2} {price : Nat} {l : Fin 2}
    (run : Success L (group price) c r w) (clean : ¬ FullBad L)
    (live : (book (plans2L (route2L vk).events a (primary a)) L).failed = false)
    (hist : History L (BEEP.groupSeg c w).query t) (len : t.length = mixAt2L l)
    (sep : ¬ Layer2L.IsMerkleSize (BEEP.groupSeg c w).query.size)
    (bad : Finset (Fin 1 → E2)) (bound : bad.card * 2 ^ 128 ≤ price * (2 ^ 128) ^ 1)
    (fixed : ∀ pre tail, L = pre ++ tail → History pre (BEEP.groupSeg c w).query t →
      ((route2L vk).mix a (primary a) l pre (BEEP.groupSeg c w).query t).val = Test.fields price bad bound) :
    (fun _ => r.toE2) ∉ bad := by
  obtain ⟨observed, field⟩ := BEEP.group_observed run
  rw [← field]
  refine Segment.clear observed clean live ?_
  refine fields2L (n := 0) (s := BEEP.groupSeg c w) hist clean
    (issue2L (route2L vk).events a (primary a)) price bad sep bound ?_
  intro pre tail eq
  have hp := hist.prefix clean eq
  rw [List.append_assoc] at eq
  rw [(route2L vk).hit a (primary a) (.mix l) (by simp) _ _ _ len]
  exact congrArg Test.run (fixed _ _ eq hp)

section ScopeLaterMix2L
attribute [local irreducible] mixInput2L earlyPolyAt2L BEEP.switchEvent switchLoss2L exactInput2L

theorem laterMix2L_eq {vk : Digest} {u : Assignment JointDomain2L.keys} {pre t : Log} {q : ByteArray}
    {e : Early2L} {W : Tup E2 5 →ₗ[E2] E2} {P : E2[X]}
    (ready : mixInput2L u (firstWeightAt2L vk) t q = exactInput2L e W)
    (result : earlyPolyAt2L (JointDomain2L.coordinates u 1) pre t = P)
    (price : (switchLoss2L e W P).card * 2 ^ 128 ≤ (10 + Layer2L.first.draws) * (2 ^ 128) ^ 1) :
    (laterMix2L vk u pre q t).val = Test.fields (10 + Layer2L.first.draws) (switchLoss2L e W P) price := by
  let test := fun (a : MixInput2L) (p : E2[X]) =>
    Machine.priceSwitch (10 + Layer2L.first.draws) (BEEP.switchEvent (a.proj p - a.y) p a.samples)
  have h1 : (laterMix2L vk u pre q t).val =
      test (mixInput2L u (firstWeightAt2L vk) t q) (earlyPolyAt2L (JointDomain2L.coordinates u 1) pre t) := rfl
  have h2 : test (exactInput2L e W) P =
      Machine.priceSwitch (10 + Layer2L.first.draws) (switchLoss2L e W P) := by
    unfold test exactInput2L switchLoss2L; rfl
  rw [h1, congrArg₂ test ready result, h2]
  exact Machine.priceSwitch_eq _ _ price
end ScopeLaterMix2L

theorem switch_clear2L {vk : Digest} {L : Log} {v : Proof} {u : Assignment JointDomain2L.keys}
    {st z : PartialOpening2L} {i j c w : Cursor} {e : Early2L} {idx : Fin L.length}
    (clean : ¬ FullBad L) (ver : (piece v (span2L 1)).data.getD 7 0 = 3)
    (sel : Selected2L (route2L vk).events L u) (W : Tup E2 5 →ₗ[E2] E2)
    (run : EarlyAt2L L st z i j c w e)
    (a : At2L L v 219 e.request.cursor.st) (b : At2L L v 220 e.request.state)
    (g : At2L L v 223 e.groupStart.st)
    (entry : TrialRoot2L (Replay2L.tree2L 1) L z.next.1 idx)
    (input : ∀ t, Trail2L L v t 223 e.groupStart.st → History L (BEEP.groupSeg e.groupStart w).query t →
      mixInput2L (Table.complete L u) (firstWeightAt2L vk) t (BEEP.groupSeg e.groupStart w).query =
        exactInput2L e W) :
    let T := select2L (JointDomain2L.coordinates (Table.complete L u) 1)
      (rowsBefore2L L 1 (idx.val + 1) z.next.1) z.next.2.toList
    (fun _ => e.r.toE2) ∉ switchLoss2L e W (full2L (interleaved2L 9 T) e.tail) := by
  intro T
  let seg := BEEP.groupSeg e.groupStart w
  obtain ⟨cap, sep⟩ := group_bounds2L run
  let buf := e.groupStart.pending ++ e.groupStart.pi.extract e.groupStart.k (e.groupStart.k + 8)
  obtain ⟨t, hist, tr⟩ := g.trail_for (by decide) ver buf cap
  change History L seg.query t at hist
  let A := Table.complete L u
  let P := full2L (interleaved2L 9 T) e.tail
  have ready := input _ tr hist
  have price := switch_price2L run P W
  refine assigned_group2L (vk := vk) (l := 1) run.group clean (sel.1 (primary A)) hist tr.len sep
    (switchLoss2L e W P) price ?_
  intro pre tail eq hp
  have result := tr.earlyPolyAt clean (by decide) run a b entry (JointDomain2L.coordinates A 1) eq hp
  unfold route2L
  exact laterMix2L_eq ready result price

/-! ### 5. `Start2L`, `Guards2L`, `endpoint2L`, `recover_last2L`, `recover_first2L`, `Recovered2L`, `rows2L`, `finish2L` -/

structure Start2L (vk stmt : Digest) (L : Log) (v π front : Proof) (c w : Cursor)
    (initial : Digest × Array Sample) (last : NS) (r : Compact.Result × Columns14.Internal.Extra)
    (eq : Equation) (e : Execution2L) : Prop where
  key : matchesHeader2L vk stmt front = true
  matrix : Columns14.Internal.checkedData.1 = true
  size : 13056 ≤ v.size
  room : c.pending.size + 72 ≤ queryCap
  clean : ¬ FullBad L
  view : View2L π front v
  ver : (piece v (span2L 1)).data.getD 7 0 = 3
  flag : Lvm6.V.flagB = true
  live : Unified.Terminal.liveOk = true
  seed : Seeded2L L 0 initial c w
  before : At2L L v 38 w.st
  buf : w.pending = π.extract 3904 4000
  stop : At2L L v 158 last.st
  drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
    (driveN front [] Columns14.Internal.schedule (BEEP.Grid.privateStart w) k).runLog L = some true
  cap : Columns14.Internal.capture stmt front last.acc.reverse = some (r, [])
  empty : last.buf.isEmpty = true
  run : Run2L L c w { w with st := last.st, pending := last.buf }
    (r.2.combined (r.1.claim (Columns14.Internal.headerView front))).v initial eq e
  history : HistoryAt2L L v π e
  alphasLen : eq.alphas.toList.length = 10
  polySize : numBands ≤ eq.poly.size
  check : project2LSpec (r.2.combined (r.1.claim (Columns14.Internal.headerView front))) eq = eq.required.toE2

theorem Start2L.trace {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L}
    (h : Start2L vk stmt L v π front c w initial last r eq e) :
    BEEP.Grid.Trace L front (BEEP.Grid.privateStart w) last
      (BEEP.Grid.privateGroups.flatMap BEEP.Grid.code) := by
  let k := fun z : NS => OProg.ret (decide (z = last))
  obtain ⟨z, ok, tr⟩ := BEEP.Grid.walk_runs Columns14.Internal.schedule simple_schedule2L
    (BEEP.Grid.privateStart w) k (h.drive k (by simp [k, OProg.runLog]))
  simp [k, OProg.runLog] at ok
  subst z
  rwa [BEEP.Grid.privateGrouped] at tr

theorem Start2L.roots {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L}
    (h : Start2L vk stmt L v π front c w initial last r eq e) :
    Nonempty (Roots2L L initial e) :=
  roots_of_run2L h.run h.clean h.room

def pick2L (k : Fin 2) (L : Log) (j : Fin L.length) (seed : Digest × Array Sample)
    (u : Assignment JointDomain2L.keys) : Tup E2 5 :=
  select2L (JointDomain2L.coordinates (Table.complete L u) k)
    (rowsBefore2L L k (j.val + 1) seed.1) seed.2.toList

def Guards2L (e : Execution2L) : Prop :=
  (∀ lo, 5 < (full2L lo e.first.tail).natDegree ∧ (full2L lo e.first.tail).natDegree ≤ RowFold2L.degree2L 0) ∧
  (5 < (Basis.message Recover10.terminalSize (highE e.last.rPoly)).natDegree ∧
    (Basis.message Recover10.terminalSize (highE e.last.rPoly)).natDegree ≤ RowFold2L.degree2L 1)

theorem Start2L.guards {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L}
    (h : Start2L vk stmt L v π front c w initial last r eq e) : Guards2L e := by
  constructor
  · intro lo
    have hhb := e.first.highValid.1
    have htail := e.first.highValid.2
    have hdeg := Terminal2L.guarded2L (n := 11168) (by decide) (by decide) lo (highE e.first.tail) ?_
    · refine ⟨hdeg.1, hdeg.2.trans (by decide)⟩
    · simp only [highBlock5, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hhb
      obtain ⟨j, hj, hnz⟩ := hhb
      refine ⟨j, hj, ?_⟩
      rw [highE, htail, getElem!_pos _ j (by rw [Array.size_ofFn]; exact hj), Array.getElem_ofFn]
      simp only [Nat.zero_add] at hnz
      exact fun hz => hnz (FE2.toE2_injective (hz.trans FE2.toE2_zero.symm))
  · have hhb := h.run.last.guarded
    have hrsz := (Recover10.checked_sound h.run.last.checked).1
    have hdeg := Terminal2L.guarded2L (n := numBands) (by decide) (by decide)
      (highE e.last.rPoly) (fun i => highE e.last.rPoly (numBands + i)) ?_
    · have hsplit : Basis.message Recover10.terminalSize (highE e.last.rPoly) =
          Basis.message (numBands + 5) (splitInput2L numBands (highE e.last.rPoly)
            (fun i => highE e.last.rPoly (numBands + i))) := by
        rw [show Recover10.terminalSize = numBands + 5 by decide]
        unfold Basis.message
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        unfold splitInput2L
        by_cases hlt : i < numBands
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt]; dsimp only; rw [Nat.add_sub_cancel' (by omega)]
      rw [hsplit]
      exact ⟨hdeg.1, hdeg.2.trans (by decide)⟩
    · simp only [highBlock5, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hhb
      obtain ⟨j, hj, hnz⟩ := hhb
      refine ⟨j, hj, ?_⟩
      obtain ⟨u1, u2, _, hraw0, hraw1⟩ := h.run.last.reads
      obtain ⟨_, _, hraw0_sz, _⟩ := take_raw2L hraw0
      obtain ⟨_, _, hraw1_sz, _⟩ := take_raw2L hraw1
      have hmid_sz := (foldl_bytesE_spec (fun idx => e.last.rPoly[omittedOffset + idx]!) omittedCount).1
      have h1184 : (e.last.raw0 ++ ((List.range omittedCount).foldl
          (fun b idx => b ++ bytesE e.last.rPoly[omittedOffset + idx]!) ByteArray.empty)).size = 1184 := by
        rw [ByteArray.size_append, hraw0_sz, hmid_sz]; decide
      have hchk' : Recover10.checked e.last.ss (rawPoly354 e.last.raw0 e.last.raw1) = some e.last.rPoly := by
        rw [← rawPoly354_eq]; exact h.run.last.checked
      have hraw_get : (rawPoly354 e.last.raw0 e.last.raw1)[numBands + j]! =
          readE e.last.raw1 (16 * (numBands + j - omittedOffset - omittedCount)) := by
        rw [rawPoly354_get! e.last.raw0 e.last.raw1 (numBands + j)
              (by unfold numBands Recover10.terminalSize; omega),
          ite_eq_right (by unfold numBands omittedOffset; omega),
          ite_eq_right (by unfold numBands omittedOffset omittedCount; omega)]
      have hval : readE (e.last.raw0 ++ ((List.range omittedCount).foldl
          (fun b idx => b ++ bytesE e.last.rPoly[omittedOffset + idx]!) ByteArray.empty) ++ e.last.raw1)
          (numBands * 16 + 16 * j) = e.last.rPoly[numBands + j]! := by
        rw [show numBands * 16 + 16 * j = (e.last.raw0 ++ ((List.range omittedCount).foldl
              (fun b idx => b ++ bytesE e.last.rPoly[omittedOffset + idx]!) ByteArray.empty)).size +
              16 * (numBands + j - omittedOffset - omittedCount) by
            rw [h1184]; unfold numBands omittedOffset omittedCount; omega,
          readE_append_right _ _ _ (by rw [hraw1_sz]; unfold numBands omittedOffset omittedCount; omega),
          checked_preserve hchk' (numBands + j) (.inr (by unfold numBands omittedOffset omittedCount; omega)),
          hraw_get]
      rw [hval] at hnz
      exact fun hz => hnz (FE2.toE2_injective (hz.trans FE2.toE2_zero.symm))

def _root_.Packed674.S2.History2L.Roots2L.visible {L : Log} {initial : Digest × Array Sample} {e : Execution2L}
    (h : Roots2L L initial e) (g : Guards2L e) : ∀ k, Visibility2L L k := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · refine ⟨L.take (h.j₀.val + 1), initial.1, e.first.block,
      fun u => full2L (interleaved2L 9 (pick2L 1 L h.j₁ e.a.next u)) e.first.tail,
      rfl, fun _ => g.1 _, ?_⟩
    intro u v eq
    unfold pick2L
    rw [eq 1 (by decide)]
  · exact ⟨L.take (h.j₁.val + 1), e.a.next.1, e.last.block,
      fun _ => Basis.message Recover10.terminalSize (highE e.last.rPoly),
      rfl, fun _ => g.2, fun _ _ _ => rfl⟩

def startWeight2L (r : Compact.Result × Columns14.Internal.Extra) (front : Proof) (eq : Equation) :
    Tup E2 5 →ₗ[E2] E2 :=
  initialWeight2L (r.2.combined (r.1.claim (Columns14.Internal.headerView front))) eq.lambda.toE2

def startState2L (r : Compact.Result × Columns14.Internal.Extra) (front : Proof) (eq : Equation)
    (e : Execution2L) (initial : Digest × Array Sample) : PartialOpening2L :=
  start2L initial (r.2.combined (r.1.claim (Columns14.Internal.headerView front))).v e.answers eq.lambda

def weight₁2L (e : Execution2L) (W : Tup E2 5 →ₗ[E2] E2) : Tup E2 5 →ₗ[E2] E2 :=
  transmit2L (blockAlphas2L e.first.block) W e.first.r e.first.samples

private theorem startWeight2L_ignores (r : Compact.Result × Columns14.Internal.Extra)
    (front : Proof) (eq : Equation) :
    IgnoresTail2L 11168 (startWeight2L r front eq) :=
  front2L_ignores _

attribute [local irreducible] Columns14.Internal.headerView Compact.Result.claim
  Columns14.Internal.Extra.combined initialWeight2L transmit2L Terminal2L.projected2L

theorem Start2L.lambda_eq {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L}
    (h : Start2L vk stmt L v π front c w initial last r eq e) : eq.lambda = e.lambda := by
  rw [h.run.last.eqDef]; rfl

theorem Start2L.weight_at {vk stmt : Digest} {L t : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L} {n : Nat} {s : Digest} {q : ByteArray}
    (h : Start2L vk stmt L v π front c w initial last r eq e)
    (tr : Trail2L L v t n s) (hi : 159 ≤ n) (hist : History L q t) :
    firstWeightAt2L vk t = (startWeight2L r front eq, (startState2L r front eq e initial).target.toE2) := by
  unfold startWeight2L startState2L
  rw [h.lambda_eq]
  exact first_weight2L h.key tr hi hist h.clean h.view h.before h.buf h.stop h.drive h.cap h.empty h.run h.history

theorem Start2L.last_input {vk stmt : Digest} {L t : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L} {n : Nat} {s : Digest} {q : ByteArray}
    (h : Start2L vk stmt L v π front c w initial last r eq e)
    (tr : Trail2L L v t n s) (hi : 223 ≤ n) (hist : History L q t)
    (u : Assignment JointDomain2L.keys) :
    mixInput2L (Table.complete L u) (firstWeightAt2L vk) t (BEEP.groupSeg e.first.groupStart e.i).query =
      exactInput2L e.first (startWeight2L r front eq) := by
  have hs : startState2L r front eq e initial =
      start2L initial (r.2.combined (r.1.claim (Columns14.Internal.headerView front))).v e.answers e.lambda := by
    unfold startState2L; rw [h.lambda_eq]
  refine tr.mix_input hist h.clean h.ver h.view h.history.first h.history.cs₀ h.run.first
    (logged_points2L L u 0) hi h.history.milestones.group h.history.milestones.beforeDraw ?_ ?_
  · change samplesAt2L t (seedRootAt2L 0) = initial.2
    exact tr.seed_samples h.clean h.view (by change 2 + 36 < n; omega) h.seed h.before h.buf
  · rw [← hs]; exact h.weight_at tr (by omega) hist

theorem Start2L.last_at {vk stmt : Digest} {L t : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L} {n : Nat} {s : Digest} {q : ByteArray}
    (h : Start2L vk stmt L v π front c w initial last r eq e)
    (tr : Trail2L L v t n s) (hi : 224 ≤ n) (hist : History L q t)
    (u : Assignment JointDomain2L.keys) :
    lastWeightAt2L vk (Table.complete L u) t = (weight₁2L e (startWeight2L r front eq), e.a.target.toE2) :=
  tr.next_weight hist h.clean h.run.first (by change 223 < n; omega) h.history.last.state
    (h.last_input tr (by omega) hist u)

theorem Start2L.posts {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L}
    (h : Start2L vk stmt L v π front c w initial last r eq e)
    (roots : Roots2L L initial e) (u : Assignment JointDomain2L.keys) :
    let A := Table.complete L u
    let W := startWeight2L r front eq
    Posted2L (route2L vk) A L roots.j₀ 0 (startState2L r front eq e initial) e.first.block W ∧
    Posted2L (route2L vk) A L roots.j₁ 1 e.a e.last.block (weight₁2L e W) := by
  intro A W
  obtain ⟨_, f₀, _, _⟩ := h.run.first.link
  have hs : startState2L r front eq e initial =
      start2L initial (r.2.combined (r.1.claim (Columns14.Internal.headerView front))).v e.answers e.lambda := by
    unfold startState2L; rw [h.lambda_eq]
  constructor
  · rw [hs]
    refine post_layer2L (k := 0) (st := start2L initial (r.2.combined (r.1.claim (Columns14.Internal.headerView front))).v e.answers e.lambda)
      (cur := e.v) (b := e.first.block) h.clean h.ver h.size h.seed h.run.first.seedQuery h.before
      h.history.first.state (by simp [h.history.first.pending]) f₀ roots.first
      (firstWeightAt2L vk) W (fun _ => by unfold route2L; rfl) ?_ ?_
    · intro t tr
      exact tr.seed_samples h.clean h.view (by decide) h.seed h.before h.buf
    · intro t tr hist
      rw [← hs]; exact h.weight_at tr le_rfl hist
  · refine post_layer2L (k := 1) (st := e.a) (cur := e.i) (b := e.last.block)
      h.clean h.ver h.size h.run.last.seed h.run.last.seedQuery h.history.milestones.beforeDraw
      h.history.last.state (by simp [h.history.last.pending]) h.run.last.fold roots.last
      (lastWeightAt2L vk A) (weight₁2L e W) (fun _ => by unfold route2L; rfl) ?_ ?_
    · intro t tr
      exact tr.after_seed h.clean (by decide) h.run.first
        h.history.milestones.beforeDraw h.history.milestones.draw
    · intro t tr hist
      exact h.last_at tr le_rfl hist u

theorem Start2L.first_query {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L}
    (h : Start2L vk stmt L v π front c w initial last r eq e) :
    let q := (BEEP.groupSeg e.u e.v).query
    q.size = 88 ∧ e.u.st = last.st ∧ q.extract 32 80 = e.answers := by
  obtain ⟨_, _, sz, hu⟩ := take_ok h.run.answers
  have clear : last.buf = .empty := by simpa [ByteArray.isEmpty] using h.empty
  have pending : e.u.pending = e.answers := by rw [hu]; simp [clear]
  have size : (digestBytes e.u.st).size = 32 := e.u.st.size_toArray
  have bound := (group_ok h.run.mix).1
  refine ⟨?_, by rw [hu], ?_⟩
  · simp only [BEEP.groupSeg, ByteArray.size_append, pending, sz, size, ByteArray.size_extract]; omega
  · rw [BEEP.groupSeg, ByteArray.extract_append_right_exact _ _ _ _ size.le, size, pending]
    change (e.answers ++ _).extract 0 48 = _
    rw [ByteArray.extract_append_left_exact _ _ _ _ sz.ge, ← sz, ByteArray.extract_zero_size]

theorem firstMix2L_eq {vk : Digest} {u : Assignment JointDomain2L.keys} {pre t : Log}
    {cl : FClaim} {q v : ByteArray} {T : Tup E2 5}
    (data : FrontData2L vk t 158 cl)
    (msg : messageAt2L 0 (JointDomain2L.coordinates u 0) pre t = T)
    (payload : q.extract 32 80 = v) :
    ((route2L vk).mix u (primary u) 0 pre q t).val =
      Test.fields 4 (firstLoss2L T cl v) (firstPrice2L _ _ _) := by
  subst T v
  have ex : ∃ a, FrontData2L vk t 158 a := ⟨cl, data⟩
  have eq := ex.choose_spec.unique data le_rfl
  simp only [route2L, Matrix.cons_val_zero]
  rw [firstMix2L, dite_eq_left ex]
  subst cl
  rfl

theorem Start2L.first_clear {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L} {j : Fin L.length} {u : Assignment JointDomain2L.keys}
    (h : Start2L vk stmt L v π front c w initial last r eq e)
    (entry : TrialRoot2L (Replay2L.tree2L 0) L initial.1 j)
    (sel : Selected2L (route2L vk).events L u) :
    let T := select2L (JointDomain2L.coordinates (Table.complete L u) 0)
      (rowsBefore2L L 0 (j.val + 1) initial.1) initial.2.toList
    (fun _ => eq.lambda.toE2) ∉ firstLoss2L T
      (r.2.combined (r.1.claim (Columns14.Internal.headerView front))) e.answers := by
  intro T
  obtain ⟨size, st, payload⟩ := h.first_query
  have start : At2L L v 158 e.u.st := st.symm ▸ h.stop
  obtain ⟨t, hist, tr⟩ := start.trail_for (by decide) h.ver
    (e.u.pending ++ e.u.pi.extract e.u.k (e.u.k + 8)) (by
      change (BEEP.groupSeg e.u e.v).query.size ≤ queryCap
      rw [size]; decide)
  change History L (BEEP.groupSeg e.u e.v).query t at hist
  have fd : FrontData2L vk t 158 (r.2.combined (r.1.claim (Columns14.Internal.headerView front))) :=
    ⟨⟨L, v, π, front, e.u.st, w, last, r, stmt, tr, h.view, h.key, ⟨_, hist⟩, h.clean,
      h.before, h.buf, h.stop, h.drive, h.cap, rfl⟩⟩
  rw [h.lambda_eq]
  let A := Table.complete L u
  refine assigned_group2L (vk := vk) (l := 0) (a := A) h.run.mix h.clean (sel.1 (primary A)) hist tr.len
    (Layer2L.not_merkle_of_aligned (by rw [size]))
    (firstLoss2L T (r.2.combined (r.1.claim (Columns14.Internal.headerView front))) e.answers)
    (firstPrice2L T _ _) ?_
  intro pre tail he hp
  have samples := tr.seed_samples h.clean h.view (by decide) h.seed h.before h.buf
  have hdata : dataAt2L pre t 0 = rowsBefore2L L 0 (j.val + 1) initial.1 := by
    funext idx
    unfold dataAt2L seedData2L rowsBefore2L
    rw [tr.frozen h.clean (by decide) h.seed h.before he hp entry,
      tr.rootAt h.clean (by decide) h.seed h.before he hp]
  have msg : messageAt2L 0 (JointDomain2L.coordinates (Table.complete L u) 0) pre t = T := by
    rw [messageAt2L, hdata, samples]
  exact firstMix2L_eq fd msg payload

private theorem prior_of2L {L t : Log} {d : Digest} {b : ByteArray}
    (hist : History L (digestBytes d ++ b) t) (len : t.length = 38) : BEEP.Grid.Prior L d t := by
  generalize eq : digestBytes d ++ b = y at hist
  cases hist with
  | start => simp at len
  | next past mem _ =>
    have same := (previous_eq eq).1
    subst d
    exact fun _ cap => .next past mem cap

theorem Start2L.good {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L} {j : Fin L.length} {u : Assignment JointDomain2L.keys}
    (h : Start2L vk stmt L v π front c w initial last r eq e)
    (entry : TrialRoot2L (Replay2L.tree2L 0) L initial.1 j)
    (sel : Selected2L (route2L vk).events L u)
    {s : Stack} (hs : s = recover2L (select2L (JointDomain2L.coordinates (Table.complete L u) 0)
      (rowsBefore2L L 0 (j.val + 1) initial.1) initial.2.toList))
    (holds : (r.2.combined (r.1.claim (Columns14.Internal.headerView front))).dec.Holds 21 s) :
    Shared.PrivateGrid.good (Columns14.Internal.headerView front) s ∧
      stmt = Lvm.KSponge.stDigest (Unified.Terminal.Placement.st s 2501) := by
  let i := primary (Table.complete L u)
  have low : IsLowB s := by rw [hs]; exact recover2L_low _
  obtain ⟨t, hist, tr⟩ := h.before.trail h.ver
  rw [target2L, ite_eq_right (by decide)] at hist
  have prior := prior_of2L hist tr.len
  have fixed := grid_start2L h.key h.clean h.seed h.view h.before entry tr i hs low h.live h.matrix
  exact privateOpened2L
    (f := issue2L (route2L vk).events (Table.complete L u) i)
    h.clean (sel.1 i) low h.live h.matrix h.trace
    (seed_run2L h.seed.source.1 h.seed.source.2).2.2.2.1 prior fixed h.cap h.flag holds

theorem Start2L.finish {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L} {j : Fin L.length} {u : Assignment JointDomain2L.keys}
    (h : Start2L vk stmt L v π front c w initial last r eq e)
    (entry : TrialRoot2L (Replay2L.tree2L 0) L initial.1 j)
    (sel : Selected2L (route2L vk).events L u)
    {T : Tup E2 5}
    (chosen : select2L (JointDomain2L.coordinates (Table.complete L u) 0)
      (rowsBefore2L L 0 (j.val + 1) initial.1) initial.2.toList = T)
    (value : startWeight2L r front eq T = (startState2L r front eq e initial).target.toE2) :
    Shared.PrivateGrid.good (Columns14.Internal.headerView front) (recover2L T) ∧
      stmt = Lvm.KSponge.stDigest (Unified.Terminal.Placement.st (recover2L T) 2501) := by
  refine h.good entry sel (by rw [chosen]) ?_
  have clear := h.first_clear entry sel
  dsimp only at clear
  rw [chosen, firstLoss2L] at clear
  split at clear
  next ok => exact ok
  next bad =>
    apply False.elim
    apply clear
    refine mem_image.mpr ⟨eq.lambda.toE2, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    unfold startState2L start2L initialTarget2L at value
    exact (value.trans (BEEP.initialBatch _ _ _)).symm

theorem Start2L.endpoint {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L}
    (h : Start2L vk stmt L v π front c w initial last r eq e) :
    Terminal2L.projected2L (blockAlphas2L e.last.block) (weight₁2L e (startWeight2L r front eq))
      (Basis.message Recover10.terminalSize (highE e.last.rPoly)) = e.last.y.toE2 := by
  have h1 := congrArg PartialOpening2L.alphas h.run.first.next
  have h2 := congrArg PartialOpening2L.terms h.run.first.next
  simp only [advanceClaim2L, start2L] at h1 h2
  have ha : (e.a.alphas ++ e.last.block.challenges.map Prod.fst).toList =
      (blockAlphas2L e.first.block).alphas ++ (blockAlphas2L e.last.block).alphas := by
    rw [h1, Array.toList_append, Array.toList_append, Array.toList_empty, List.nil_append]
    simp only [Array.toList_map, Exec2L.Block2L.challenges, Terminal2L.Block2L.alphas, blockAlphas2L,
      BEEP.Round.pairFE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, List.map_cons, List.map_nil]
  have heq := h.run.last.eqDef
  have hreq := equation2L_required e.a eq.lambda e.last.block.challenges e.last.y e.last.rPoly
  rw [h.lambda_eq] at hreq
  rw [← heq] at hreq
  have hp_eq : eq.poly = e.last.rPoly.extract 0 numBands := by
    rw [heq]; rfl
  have ha_eq : eq.alphas = e.a.alphas ++ e.last.block.challenges.map Prod.fst := by
    rw [heq]; rfl
  have hrsz : numBands ≤ e.last.rPoly.size := by
    rw [(Recover10.checked_sound h.run.last.checked).1]; decide
  have hspec := project2LSpec_eq (r.2.combined (r.1.claim (Columns14.Internal.headerView front)))
    eq (blockAlphas2L e.first.block) (blockAlphas2L e.last.block) (ha_eq.symm ▸ ha)
  rw [h.check, hp_eq] at hspec
  change eq.required.toE2 =
    (Terminal2L.projected2L (blockAlphas2L e.first.block) (startWeight2L r front eq))
      (baseView2L (blockAlphas2L e.last.block) (e.last.rPoly.extract 0 numBands)) at hspec
  have htp := terminal_projection2L (startWeight2L r front eq)
    (blockAlphas2L e.first.block) (blockAlphas2L e.last.block)
    e.first.r e.first.y e.first.tail e.first.samples eq.alphas e.last.rPoly (ha_eq.symm ▸ ha) hrsz
  rw [weight₁2L, htp, ← hspec, hreq, ← ha_eq, h2, e.first.highValid.2,
    Early2L.samples, ← Array.toList_append, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem Start2L.last_equations {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L}
    (h : Start2L vk stmt L v π front c w initial last r eq e) :
    Equations2L L 1 e.a e.last.block (weight₁2L e (startWeight2L r front eq))
      (Basis.message Recover10.terminalSize (highE e.last.rPoly)) ∧
    e.last.block.first.data.cs = e.a.next.2.toList := by
  have fold := h.run.last.fold
  have hsound := Recover10.checked_sound h.run.last.checked
  refine ⟨⟨fold.seen, fold.probes, ?_, h.endpoint.trans fold.claim.symm⟩, fold.input⟩
  rw [fold.output]
  intro s hs
  have hchk := hsound.2.2 s (Array.mem_toList_iff.mp hs)
  simp only [Recover10.terminalCheck354, Bool.and_eq_true, beq_iff_eq] at hchk
  have hev := evaluate9_zero_spec s.z e.last.rPoly hsound.1
  rw [hchk.2, hev]
  rfl

theorem Start2L.recover_last {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L} {pi : Proof} {u : Assignment JointDomain2L.keys}
    (h : Start2L vk stmt L v π front c w initial last r eq e)
    (roots : Roots2L L initial e) (bytes : Bytes2L L pi initial e)
    (safe : ¬ JointLate2L.Bad L) (size : L.length ≤ logCap)
    (cost : JointLedger2L.bindingCost privateRetro2L L < 1)
    (sel : Selected2L (route2L vk).events L u)
    (vis : ∀ k, (roots.visible h.guards k).visible u) :
    let T := pick2L 1 L roots.j₁ e.a.next u
    weight₁2L e (startWeight2L r front eq) T = e.a.target.toE2 ∧
      TrialLayerFacts2L pi L 1 e.last.block.challenges e.last.rPoly
        (Basis.message Recover10.terminalSize (highE e.last.rPoly)) T := by
  obtain ⟨req, _, hnsz, auth, t, dh, hpoly⟩ := final_draw_history2L h.view h.run.last h.history.last h.ver
  obtain ⟨equations, cs⟩ := h.last_equations
  have post := (h.posts roots u).2
  have hdeg : (Basis.message Recover10.terminalSize (highE e.last.rPoly)).natDegree ≤ degree2L' 1 :=
    (h.guards.2.2).trans (by decide)
  have hsound := Recover10.checked_sound h.run.last.checked
  have result := dh.recover2L (k := 1) (st := e.a) (b := e.last.block)
    h.clean safe size (by omega) cost sel h.run.last.seed h.history.milestones.beforeDraw
    post h.history.cs₁ (Basis.message Recover10.terminalSize (highE e.last.rPoly))
    (fun _ _ _ _ => by change Basis.message Recover10.terminalSize (highE (terminalAt2L t)) = _; rw [hpoly])
    auth (fun ne => False.elim (ne rfl))
    (fun _ z => eval354_spec z e.last.rPoly hsound.1) equations hdeg
    bytes.root₁ bytes.high₁ (vis 1)
  unfold selectedMessage2L at result
  rw [cs] at result
  exact result

theorem Start2L.recover_first {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L} {pi : Proof} {u : Assignment JointDomain2L.keys}
    (h : Start2L vk stmt L v π front c w initial last r eq e)
    (roots : Roots2L L initial e) (bytes : Bytes2L L pi initial e)
    (safe : ¬ JointLate2L.Bad L) (size : L.length ≤ logCap)
    (cost : JointLedger2L.bindingCost privateRetro2L L < 1)
    (sel : Selected2L (route2L vk).events L u)
    (vis : ∀ k, (roots.visible h.guards k).visible u)
    (value : weight₁2L e (startWeight2L r front eq) (pick2L 1 L roots.j₁ e.a.next u) = e.a.target.toE2) :
    let T := pick2L 0 L roots.j₀ initial u
    startWeight2L r front eq T = (startState2L r front eq e initial).target.toE2 ∧
      TrialLayerFacts2L pi L 0 e.first.block.challenges e.first.tail
        (full2L (interleaved2L 9 (pick2L 1 L roots.j₁ e.a.next u)) e.first.tail) T := by
  let T₁ := pick2L 1 L roots.j₁ e.a.next u
  let P := full2L (interleaved2L 9 T₁) e.first.tail
  have outside := switch_clear2L h.clean h.ver sel (startWeight2L r front eq) h.run.first
    h.history.milestones.beforeDraw h.history.milestones.draw h.history.milestones.group
    roots.last (fun _ tr hist => h.last_input tr le_rfl hist u)
  have htarget := congrArg PartialOpening2L.target h.run.first.next
  simp only [advanceClaim2L] at htarget
  rw [htarget] at value
  have outside' : (fun _ => e.first.r.toE2) ∉
      BEEP.switchEvent (Terminal2L.projected2L (blockAlphas2L e.first.block) (startWeight2L r front eq) P - e.first.y.toE2)
        P (e.first.ss ++ e.first.rows).toList := by
    simpa only [switchLoss2L, Early2L.samples, Array.toList_append, T₁, P, pick2L] using outside
  have hval_eq : transmit2L (blockAlphas2L e.first.block) (startWeight2L r front eq) e.first.r
        (e.first.ss ++ e.first.rows).toList T₁ =
      (mix2L e.first.r e.first.tail e.first.y (startState2L r front eq e initial).terms
        (e.first.ss ++ e.first.rows).toList).1.toE2 := by
    have hterms : (startState2L r front eq e initial).terms =
        (start2L initial (r.2.combined (r.1.claim (Columns14.Internal.headerView front))).v
          e.answers e.lambda).terms := by
      unfold startState2L; rw [h.lambda_eq]
    rw [e.first.highValid.2, hterms]
    simpa only [weight₁2L, Early2L.samples, Array.toList_append] using value
  obtain ⟨heq, holds, hrows⟩ := lower_unbatch2L (blockAlphas2L e.first.block) (startWeight2L r front eq)
    (startWeight2L_ignores r front eq) T₁ e.first.r e.first.y e.first.tail (startState2L r front eq e initial).terms
    e.first.ss e.first.rows outside' hval_eq
  obtain ⟨_, fold, _⟩ := h.run.first.link
  have hs : startState2L r front eq e initial =
      start2L initial (r.2.combined (r.1.claim (Columns14.Internal.headerView front))).v e.answers e.lambda := by
    unfold startState2L; rw [h.lambda_eq]
  have equations : Equations2L L 0 (startState2L r front eq e initial) e.first.block
      (startWeight2L r front eq) P :=
    ⟨fold.seen, fold.probes, by rw [fold.output]; exact holds, by rw [hs]; exact heq.trans fold.claim.symm⟩
  have hnsz : e.first.request.nonce.size ≤ 8 := by
    obtain ⟨ps, z, hdraw, _⟩ := h.run.first.auth.draw
    unfold trialDraw at hdraw
    split at hdraw
    · omega
    · simp [OProg.runLog] at hdraw
  obtain ⟨t, dh⟩ := early_draw_history2L hnsz h.history.milestones.draw h.ver
  have fixed : ∀ pre tail, L = pre ++ tail → History pre e.first.request.query t →
      polynomials2L (Table.complete L u) 0 pre t = P := by
    intro pre tail he hp
    obtain ⟨s, tr⟩ := dh.past
    rw [drawPast2L, drawSpan2L, ite_eq_right (by decide), ite_eq_right (by decide)] at tr
    exact tr.earlyPolyAt h.clean (by decide) h.run.first h.history.milestones.beforeDraw
      h.history.milestones.draw roots.last _ he hp
  have post := (h.posts roots u).1
  have hdeg : P.natDegree ≤ degree2L' 0 := (h.guards.1 _).2.trans (by decide)
  have result := dh.recover2L (k := 0) (st := startState2L r front eq e initial) (b := e.first.block)
    h.clean safe size hnsz cost sel h.seed h.before post h.history.cs₀ P fixed
    h.run.first.auth (fun _ => hrows) (fun hc => by cases hc) equations hdeg
    bytes.root₀ bytes.high₀ (vis 0)
  unfold selectedMessage2L at result
  rw [fold.input] at result
  exact result

theorem Start2L.rows {vk stmt : Digest} {L : Log} {v π front : Proof} {c w : Cursor}
    {initial : Digest × Array Sample} {last : NS} {r : Compact.Result × Columns14.Internal.Extra}
    {eq : Equation} {e : Execution2L} {pi : Proof} {u : Assignment JointDomain2L.keys}
    (h : Start2L vk stmt L v π front c w initial last r eq e)
    (roots : Roots2L L initial e) (bytes : Bytes2L L pi initial e)
    (history : TrialCaptured2L stmt pi L e.blocks)
    (safe : ¬ JointLate2L.Bad L) (size : L.length ≤ logCap)
    (cost : JointLedger2L.bindingCost privateRetro2L L < 1)
    (sel : Selected2L (route2L vk).events L u)
    (vis : ∀ k, (roots.visible h.guards k).visible u) :
    ∃ cs tail0 poly1 T₀ T₁, TrialFacts2L stmt pi L cs tail0 poly1 T₀ T₁ ∧
      Shared.PrivateGrid.good (Columns14.Internal.headerView front) (recover2L T₀) ∧
      stmt = Lvm.KSponge.stDigest (Unified.Terminal.Placement.st (recover2L T₀) 2501) := by
  obtain ⟨v₁, f₁⟩ := h.recover_last roots bytes safe size cost sel vis
  obtain ⟨v₀, f₀⟩ := h.recover_first roots bytes safe size cost sel vis v₁
  refine ⟨e.blocks, e.first.tail, e.last.rPoly,
    pick2L 0 L roots.j₀ initial u, pick2L 1 L roots.j₁ e.a.next u,
    ⟨history, f₁, f₀⟩, ?_⟩
  exact h.finish roots.first sel (T := pick2L 0 L roots.j₀ initial u) (by rw [pick2L]) v₀

structure Recovered2L (L : Log) (c : Digest) (pi front : Proof) : Prop where
  rows : ∃ cs tail0 poly1 T₀ T₁, TrialFacts2L c pi L cs tail0 poly1 T₀ T₁ ∧
    Shared.PrivateGrid.good (Columns14.Internal.headerView front) (recover2L T₀) ∧
    c = Lvm.KSponge.stDigest (Unified.Terminal.Placement.st (recover2L T₀) 2501)

attribute [local irreducible] logicalPrefix2L Columns14.Internal.unpackHeader

theorem rows2L {vk c : Digest} {L : Log} {pi : Proof}
    (size : L.length ≤ logCap) (no : ¬ JointLate2L.Bad L) (clean : ¬ FullBad L)
    (budget : price2L (route2L vk).events L < 1)
    (flag : Lvm6.V.flagB = true) (valid : layout2L vk c pi = true)
    (accepted : (verify2L vk c pi).runLog L = some true)
    (front : Proof) (expand : Columns14.Internal.expand (Columns14.Internal.unpackHeader vk c pi) = some front) :
    Recovered2L L c pi front := by
  obtain ⟨hlo, front', a, st, u, initial, last, r, eq, e, hexp, hfsz, hhdr, q₀, q₁, anchor,
    seeded, view, _, _, walk, _, empty, live, capture, run, before, stop, history, cap2, _, bytes,
    halphas, hpoly, hchk⟩ := executed2L valid accepted clean
  have same := Option.some.inj (hexp.symm.trans expand)
  subst front'
  have hlive : Unified.Terminal.liveOk = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).1
  have hmatrix : Columns14.Internal.checkedData.1 = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).2
  let packed := Columns14.Internal.unpackHeader vk c pi
  let v := logicalPrefix2L packed front
  let cursor : Cursor :=
    { pi := packed, st := st, k := frontPackedSize, path := pathStart2L }
  have buf : u.pending = packed.extract 3904 4000 := by
    have sq : Wire.seedQuery cursor = digestBytes cursor.st ++ piece packed (3864, 40) := by
      simp [Wire.seedQuery, cursor, piece, frontPackedSize, Columns14.Internal.packedSize]
    obtain ⟨_, _, _, bp⟩ := seed_route2L (v := packed) seeded 3864 40 sq
    simpa only [cursor, frontPackedSize, Columns14.Internal.packedSize] using bp
  have ver : (piece v (span2L 1)).data.getD 7 0 = 3 := by
    rw [piece, schedule2L_fit.header]
    change (v.extract 0 56).data.getD 7 0 = 3
    rw [view.header]
    exact seed_version2L expand
  have lenV := virtualPrefix2L_size view.hp view.hf
  have hroom : cursor.pending.size + 72 ≤ queryCap := by
    change ByteArray.empty.size + 72 ≤ queryCap; decide
  have start : Start2L vk c L v packed front cursor u initial last r eq e :=
    ⟨hhdr, hmatrix, lenV.ge, hroom, clean, view, ver, flag, hlive, ⟨seeded, anchor⟩,
      before, buf, stop, walk, capture, empty, run, history, halphas, hpoly, hchk⟩
  obtain ⟨roots⟩ := start.roots
  obtain ⟨cost, v, vis, sel⟩ := choose_visible2L (List.ne_nil_of_mem q₀) budget (roots.visible start.guards)
  exact ⟨start.rows roots bytes cap2 no size cost sel vis⟩

theorem finish2L (outside : Digest → Proof → Log → Option Wit)
    {vk c : Digest} {pi : Proof} {L : Log} (clean : ¬ FullBad L) (hb : Cert.isB pi = true)
    (accepted : (dispatch2L vk c pi).runLog L = some true)
    (recovered : ∀ front, Columns14.Internal.expand (Columns14.Internal.unpackHeader vk c pi) = some front →
      Recovered2L L c pi front) :
    ∃ w, Rel (accV dispatch2L vk) c w ∧
      (InDomFinal c pi L →
        decodeWit (semXIR (extractorInput c pi L).toArray trial_terminal2L
          (initStFinal (extractorInput c pi L))).o.toList = some w) := by
  obtain ⟨flag, _, valid, ok⟩ := terminal_accepted2L hb accepted
  obtain ⟨_, _, front, a, st, u, initial, last, r, eq, t, hexp, hfsz, hhdr, first, _, _, _, _, _,
    _, _, guard, _⟩ := accepted_opening2L ok
  have len : Verifier2L.minPhysicalSize ≤ pi.size := (layout2L_spec valid hexp).1
  obtain ⟨cs, tail0, poly1, T₀, T₁, facts, grid, result⟩ := (recovered front hexp).rows
  have live := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).1
  simp only [Lvm6.V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨gs, ks⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := flag
  obtain ⟨h, checked⟩ := Shared.PrivateGrid.checked_packet live gs ks (header_key2L hfsz hhdr) result grid
  refine ⟨_, checked_rel2L outside checked, ?_⟩
  intro dom
  exact finish_prefix2L (extractorInput c pi L) T₀ facts.first.degree checked
    (facts.run len (List.length_pos_of_mem first) clean dom)

end
end Packed674.S2.Recovery2L
