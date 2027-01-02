import S2BitGrade
import PackedBundle0037
import LvmLog

namespace Packed674.S2
open RecursionFast Lvm.Bip
set_option autoImplicit false

/-- Exact 2-layer S2 PCS layer selector (`first`: `H0=24, C0=31` [496 B, 4 keyed perms/leaf];
    `last`: `H1=21, f1=32` [512 B]). -/
inductive Layer2L where | first | last
  deriving DecidableEq, Repr

namespace Layer2L
def idx : Layer2L → Nat | .first => 0 | .last => 1
def sites : Layer2L → Nat | .first => 27262976 | .last => 10485760
def depth : Layer2L → Nat | .first => 25 | .last => 24
def draws : Layer2L → Nat | .first => 12 | .last => 9
def degree : Layer2L → Nat | .first => 11182 | .last => 354
def ticket : Layer2L → Nat | .first => 2609669847767 | .last => 3678589798461
def seedPrice : Layer2L → Nat | .first => 19047 | .last => 196
def trialPrices : Layer2L → Array Nat
  | .first => #[38088, 38095, 38096, 38095, 19049]
  | .last  => #[385, 385, 385, 385, 198]

/-- L0 carries 31 live E2 columns (`496 B`, 1 zero-padded lane -> 32 = 2^5, STILL 4 keyed perms/leaf!);
    L1 carries all 32 folded E2 columns (`512 B`). -/
def payloadSize : Layer2L → Nat | .first => 496 | .last => 512
def leafQuerySize (l : Layer2L) : Nat := l.payloadSize + 5

/-- Only the three active 2-layer Merkle shapes: internal (`69 B`), L0 leaf (`501 B`), L1 leaf (`517 B`). -/
abbrev IsMerkleSize (n : Nat) : Prop :=
  n = 69 ∨ n = Layer2L.first.leafQuerySize ∨ n = Layer2L.last.leafQuerySize

theorem IsMerkleSize.odd {n : Nat} (h : IsMerkleSize n) : n % 2 = 1 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem IsMerkleSize.gt_request {n : Nat} (h : IsMerkleSize n) : 40 < n := by
  rcases h with rfl | rfl | rfl <;> decide

theorem not_merkle_of_aligned {n : Nat} (h : n % 8 = 0) : ¬ IsMerkleSize n := by
  intro hm; have := hm.odd; omega

theorem merkleSize (l : Layer2L) (i : Nat) :
    IsMerkleSize ((if i < l.sites then 64 else l.payloadSize) + 5) := by
  split <;> cases l <;> decide

def payload (l : Layer2L) (row : ByteArray) : ByteArray := row.extract 0 l.payloadSize
def expandPayload (l : Layer2L) (q : ByteArray) : ByteArray :=
  q ++ ByteArray.mk (Array.replicate (512 - l.payloadSize) 0)

def ValidRow (l : Layer2L) (row : ByteArray) : Prop :=
  row.size = 512 ∧ l.expandPayload (l.payload row) = row

instance (l : Layer2L) (row : ByteArray) : Decidable (l.ValidRow row) := by
  unfold ValidRow; infer_instance

theorem payload_size (l : Layer2L) {row : ByteArray} (hs : row.size = 512) :
    (l.payload row).size = l.payloadSize := by
  rw [payload, ByteArray.size_extract, hs]; cases l <;> decide

theorem expand_valid (l : Layer2L) {q : ByteArray} (hq : q.size = l.payloadSize) :
    l.ValidRow (l.expandPayload q) ∧ l.payload (l.expandPayload q) = q := by
  have eq : l.payload (l.expandPayload q) = q :=
    ByteArray.extract_append_eq_left hq.symm
  refine ⟨⟨?_, by rw [eq]⟩, eq⟩
  rw [expandPayload, ByteArray.size_append, hq]
  cases l <;> decide

theorem payload_injective {l : Layer2L} {r s : ByteArray}
    (hr : l.ValidRow r) (hs : l.ValidRow s) (eq : l.payload r = l.payload s) : r = s :=
  hr.2.symm.trans ((congrArg l.expandPayload eq).trans hs.2)

/-- Heap-indexed binary tree (`2^(depth-1) < sites ≤ 2^depth`): first `deep` leaves at depth `depth`,
    remaining `sites - deep` leaves at depth `depth - 1` (exact match to 3ee65a79 `Trial.leaf`). -/
def deep (l : Layer2L) : Nat := 2 * l.sites - 2 ^ l.depth

def leaf (l : Layer2L) (p : Nat) : Nat :=
  if p < l.deep then 2 ^ l.depth + p else l.sites + p - l.deep

theorem leaf_range (l : Layer2L) (p : Nat) (hp : p < l.sites) :
    l.sites ≤ l.leaf p ∧ l.leaf p < 2 * l.sites := by
  unfold leaf; split <;> cases l <;> simp [deep, sites, depth] at * <;> omega

theorem sites_le_pow (l : Layer2L) : l.sites ≤ 2 ^ l.depth := by
  cases l <;> decide

def width (l : Layer2L) (id : Nat) : Nat :=
  let d := id.log2
  let r := l.depth - d
  if d = 0 then 32 else BitGrade2L.grade l.idx r

theorem width_ok (l : Layer2L) (i : Nat) :
    (4 ≤ l.width i ∧ l.width i < 23) ∨ l.width i = 31 ∨ l.width i = 32 := by
  unfold width
  dsimp only
  split
  · exact .inr (.inr rfl)
  · exact (BitGrade2L.range _ _).imp_right Or.inl

theorem sibling_width (l : Layer2L) {i : Nat} (hi : 0 < i) :
    l.width (2 * i + 1) = l.width (2 * i) := by
  have same : Nat.log2 (2 * i + 1) = Nat.log2 (2 * i) := by
    have hb := (Nat.log2_eq_iff (n := 2 * i) (by omega)).mp rfl
    apply (Nat.log2_eq_iff (by omega)).mpr
    rw [pow_succ] at hb ⊢
    constructor <;> omega
  simp only [width, same]

def header (l : Layer2L) (id : Nat) : ByteArray :=
  let tag := if id ≥ l.sites then 160 else 128
  ⟨(hdr5Bytes (tag + mchgDropBits (l.width id)).toUInt8 (l.idx * 2^29 + id)).toArray⟩

def pair (l : Layer2L) (id : Nat) (a b : Digest) : ByteArray :=
  let w := l.width (2 * id)
  ByteArray.mk (trimMchg w a).toArray ++ ByteArray.mk (trimMchg w b).toArray ++ l.header id

def leafQuery (l : Layer2L) (p : Nat) (row : ByteArray) : ByteArray :=
  l.payload row ++ l.header (l.leaf p)

theorem row_of_query_eq {l : Layer2L} {r s a b : ByteArray}
    (hr : l.ValidRow r) (hs : l.ValidRow s)
    (h : l.payload r ++ a = l.payload s ++ b) : r = s := by
  apply payload_injective hr hs
  have eq := congrArg (fun q : ByteArray => q.extract 0 l.payloadSize) h
  rwa [ByteArray.extract_append_eq_left (l.payload_size hr.1).symm,
       ByteArray.extract_append_eq_left (l.payload_size hs.1).symm] at eq

end Layer2L
end Packed674.S2
