import BipartiteMerkle
import PackedBundle0037
import LvmLog

section ScopePackedTree

namespace Packed674
open RecursionFast Lvm.Bip

inductive Layer where | first | middle | last
  deriving DecidableEq

namespace Layer
def idx : Layer → Nat | .first => 0 | .middle => 1 | .last => 2
def count : Layer → Nat | .first => 8388608 | .middle => 8388608 | .last => 3145728
def height : Layer → Nat | .last => 22 | _ => 23
def draws : Layer → Nat | .first => 17 | .middle => 11 | .last => 9
-- Only L0 has two zero field elements after the fourteen live columns.
def payloadSize : Layer → Nat | .first => 224 | _ => 256
def leafQuerySize (l : Layer) := l.payloadSize + 5
end Layer

/-- Only the three active Merkle shapes, excluding other machine index tags. -/
abbrev IsMerkleSize (n : Nat) : Prop :=
  n = 69 ∨ n = Layer.first.leafQuerySize ∨ n = Layer.middle.leafQuerySize

theorem IsMerkleSize.odd {n : Nat} (h : IsMerkleSize n) : n % 2 = 1 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem IsMerkleSize.gt_request {n : Nat} (h : IsMerkleSize n) : 40 < n := by
  rcases h with rfl | rfl | rfl <;> decide

theorem not_merkle_of_aligned {n : Nat} (h : n % 8 = 0) : ¬ IsMerkleSize n := by
  intro hm
  have := hm.odd
  omega

namespace Layer
theorem merkleSize (l : Layer) (i : Nat) :
    IsMerkleSize ((if i < l.count then 64 else l.payloadSize) + 5) := by
  split <;> cases l <;> decide

def sortLeaf : Layer → Nat | .first => 1 | _ => 2
def payload (l : Layer) (row : ByteArray) := row.extract 0 l.payloadSize
def expandPayload (l : Layer) (q : ByteArray) :=
  q ++ ByteArray.mk (Array.replicate (256 - l.payloadSize) 0)

def ValidRow (l : Layer) (row : ByteArray) : Prop :=
  row.size = 256 ∧ l.expandPayload (l.payload row) = row

instance (l : Layer) (row : ByteArray) : Decidable (l.ValidRow row) := by
  unfold ValidRow; infer_instance

theorem payload_size (l : Layer) {row : ByteArray} (hs : row.size = 256) :
    (l.payload row).size = l.payloadSize := by
  rw [payload, ByteArray.size_extract, hs]; cases l <;> decide

theorem expand_valid (l : Layer) {q : ByteArray} (hq : q.size = l.payloadSize) :
    l.ValidRow (l.expandPayload q) ∧ l.payload (l.expandPayload q) = q := by
  have eq : l.payload (l.expandPayload q) = q :=
    ByteArray.extract_append_eq_left hq.symm
  refine ⟨⟨?_, by rw [eq]⟩, eq⟩
  rw [expandPayload, ByteArray.size_append, hq]
  cases l <;> decide

theorem ValidRow.decode_encode {l : Layer} {r : ByteArray} (h : l.ValidRow r) :
    l.expandPayload (l.payload r) = r := h.2

theorem payload_injective {l : Layer} {r s : ByteArray}
    (hr : l.ValidRow r) (hs : l.ValidRow s) (eq : l.payload r = l.payload s) : r = s :=
  hr.decode_encode.symm.trans ((congrArg l.expandPayload eq).trans hs.decode_encode)

def deep (l : Layer) := 2 * l.count - 2 ^ l.height
def leaf (l : Layer) (p : Nat) :=
  if p < l.deep then 2 ^ l.height + p else l.count + p - l.deep

theorem leaf_range (l : Layer) (p : Nat) (hp : p < l.count) :
    l.count ≤ l.leaf p ∧ l.leaf p < 2 * l.count := by
  unfold leaf; split <;> cases l <;> simp [deep, count, height] at * <;> omega

def width (l : Layer) (id : Nat) : Nat :=
  let d := id.log2
  let r := l.height - d
  if d = 0 then 32 else if l = .first ∧ r < 3 then 29
  else if r < (match l with | .first => 6 | .middle => 3 | .last => 2) then 30 else 31

def header (l : Layer) (id : Nat) : ByteArray :=
  let tag := if id ≥ l.count then 224 else 240
  ⟨(hdr5Bytes (tag + (32 - l.width id)).toUInt8 (l.idx * 2^29 + id)).toArray⟩

def leafQuery (l : Layer) (p : Nat) (row : ByteArray) :=
  l.payload row ++ l.header (l.leaf p)

/-- The extractor can recover the row from the prefix independently of the header. -/
theorem row_of_query_eq {l : Layer} {r s a b : ByteArray}
    (hr : l.ValidRow r) (hs : l.ValidRow s)
    (h : l.payload r ++ a = l.payload s ++ b) : r = s := by
  apply payload_injective hr hs
  have eq := congrArg (fun q : ByteArray => q.extract 0 l.payloadSize) h
  rwa [ByteArray.extract_append_eq_left (l.payload_size hr.1).symm,
    ByteArray.extract_append_eq_left (l.payload_size hs.1).symm] at eq

def pair (l : Layer) (id : Nat) (a b : Digest) : ByteArray :=
  let w := l.width (2 * id)
  ByteArray.mk (trimMchg w a).toArray ++ ByteArray.mk (trimMchg w b).toArray ++ l.header id

abbrev Live := List (Nat × Digest)

-- Keep larger heap indices first. Duplicate draws must agree.
def insert (i : Nat) (d : Digest) : Live → Option Live
  | [] => some [(i,d)]
  | (j,e) :: xs =>
    if i > j then some ((i,d) :: (j,e) :: xs)
    else if i = j then if d == e then some ((j,e) :: xs) else none
    else ((j,e) :: ·) <$> insert i d xs

def sibling (w j : Nat) (xs : Live) (buf : ByteArray) (k : Nat) :
    Option (Digest × Live × Nat) := do
  if let (u,h) :: rest := xs then
    if u = j then return (h,rest,k)
  guard (k + w ≤ buf.size)
  let d : Digest := Vector.ofFn fun i =>
    if i.val < 24 then buf[k+i.val]!
    else if i.val < 56-w then 0 else buf[k+i.val-(32-w)]!
  return (d,xs,k+w)

-- Return the cursor immediately after the final sibling.
def ascend (l : Layer) (root : Digest) (buf : ByteArray) :
    Nat → Live → Nat → OProg (Option Nat)
  | _, [], _ => .ret none
  | 0, _, _ => .ret none
  | n+1, (i,d) :: xs, k =>
    if i = 1 then .ret (if xs.isEmpty && d == root then some k else none)
    else
      let even := i % 2 == 0
      match sibling (l.width i) (if even then i+1 else i-1) xs buf k with
      | none => .ret none
      | some (s,rest,k') =>
        .query (if even then l.pair (i/2) d s else l.pair (i/2) s d) fun h =>
          match insert (i/2) h rest with
          | none => .ret none
          | some ys => ascend l root buf n ys k'

end Layer
end Packed674

namespace Packed674.Layer
open RecursionFast

end Packed674.Layer

end ScopePackedTree

section ScopePackedDraw

namespace Packed674.Layer
open RecursionFast

def threshold : Layer → Nat
  | .first => 267698353477
  | .middle => 917411716447
  | .last => 1053867546472

def extra : Layer → Nat | .first => 3 | .middle => 2 | .last => 1

def littleLoop (a : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut v := 0
  for j in [:n] do v := v + a[i+j]!.toNat * 256^j
  return v

-- Expose each constant exponent to the compiler, including the 56-bit lane.
-- Keep the generic loop for all other widths, including five-byte draws.
private def eight (g : Nat → UInt64) := 0 + g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7

private theorem eightEq (f g : Nat → Nat) :
    eight (fun j => UInt64.ofNat (f j) * UInt64.ofNat (g j)) =
      UInt64.ofNat ((List.range' 0 8).foldl (fun x j => x + f j * g j) 0) := by
  change _ = UInt64.ofNat ([0,1,2,3,4,5,6,7].foldl (fun x j => x + f j * g j) 0)
  simp only [eight,List.foldl_cons,List.foldl_nil,UInt64.ofNat_add,UInt64.ofNat_mul]
  rfl

private theorem auxFold (a : ByteArray) (i n : Nat) :
    littleLoop a i n = (List.range' 0 n).foldl (fun x j => x+a[i+j]!.toNat*256^j) 0 := by
  simp only [littleLoop,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Std.Legacy.Range.size,Nat.sub_zero,
    Nat.add_sub_cancel,Nat.div_one]
  rfl

private theorem loopSucc (b : ByteArray) (i n : Nat) :
    littleLoop b i (n+1) = littleLoop b i n + b[i+n]!.toNat * 256^n := by
  rw [auxFold,auxFold,List.range'_concat,List.foldl_append]
  simp

private theorem loopBound (b : ByteArray) (i n : Nat) : littleLoop b i n < 256^n := by
  induction n with
  | zero => simp [auxFold]
  | succ n ih =>
    rw [loopSucc,pow_succ]
    have hb := UInt8.toNat_lt b[i+n]!
    have h := Nat.mul_le_mul_right (256^n) (show b[i+n]!.toNat ≤ 255 by omega)
    omega

private def word8 (a : ByteArray) (i : Nat) : UInt64 :=
  0 +
  UInt64.ofNat a[i+0]!.toNat * UInt64.ofNat (256^0) +
  UInt64.ofNat a[i+1]!.toNat * UInt64.ofNat (256^1) +
  UInt64.ofNat a[i+2]!.toNat * UInt64.ofNat (256^2) +
  UInt64.ofNat a[i+3]!.toNat * UInt64.ofNat (256^3) +
  UInt64.ofNat a[i+4]!.toNat * UInt64.ofNat (256^4) +
  UInt64.ofNat a[i+5]!.toNat * UInt64.ofNat (256^5) +
  UInt64.ofNat a[i+6]!.toNat * UInt64.ofNat (256^6) +
  UInt64.ofNat a[i+7]!.toNat * UInt64.ofNat (256^7)

private def read8 (a : ByteArray) (i : Nat) := (word8 a i).toNat

private theorem word8_eq (a : ByteArray) (i : Nat) :
    word8 a i = UInt64.ofNat (littleLoop a i 8) :=
  (eightEq (fun j => a[i+j]!.toNat) (fun j => 256^j)).trans
    (congrArg UInt64.ofNat (auxFold a i 8).symm)

private theorem read8_eq (a : ByteArray) (i : Nat) : read8 a i = littleLoop a i 8 := by
  rw [read8,word8_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by exact loopBound a i 8)]

def little (a : ByteArray) (i n : Nat) := if n = 8 then read8 a i else littleLoop a i n

theorem little_loop (a : ByteArray) (i n : Nat) : little a i n = littleLoop a i n := by
  unfold little
  split
  · subst n
    exact read8_eq a i
  · rfl

def positions (l : Layer) (a : ByteArray) (n : Nat) : List Nat :=
  (List.range n).map fun j => (little a (5*j) 5 % 2^40) * l.count / 2^40

def expand (l : Layer) : Nat → Digest → List Nat → OProg (List Nat × Digest)
  | 0, d, ps => .ret (ps.take l.draws,d)
  | n+1, d, ps => .query ⟨d.toArray⟩ fun h =>
    l.expand n h (ps ++ l.positions ⟨h.toArray⟩ 6)

def draw (l : Layer) (st : Digest) (nonce : ByteArray) : OProg (Option (List Nat × Digest)) :=
  if nonce.size = 8 then
    .query (ByteArray.mk st.toArray ++ nonce) fun d =>
      let a := ByteArray.mk d.toArray
      if little a 16 8 < l.threshold then
        let first := a.extract 0 16 ++ a.extract 24 32
        (l.expand l.extra d (l.positions first 4)).bind fun r => .ret (some r)
      else .ret none
  else .ret none

def domainQuery (l : Layer) (p : Nat) : ByteArray :=
  ("BEEPv1D".toUTF8.push l.idx.toUInt8) ++ ByteArray.mk (enc64 (p/4)).toArray

def point (l : Layer) (p : Nat) : OProg Nat :=
  .query (l.domainQuery p) fun d => .ret (little ⟨d.toArray⟩ (8*(p%4)) 8)

end Packed674.Layer

end ScopePackedDraw

section ScopePackedPaths

namespace Packed674.Layer
open RecursionFast

-- Paths use the actual variable-width parent queries. This statement
-- deliberately makes no collision or uniqueness assumption.
inductive Linked (l : Layer) (root : Digest) (L : Log) : Nat → Digest → Prop
  | top : Linked l root L 1 root
  | left {i a b h} : (l.pair i a b, h) ∈ L → Linked l root L i h →
      Linked l root L (2*i) a
  | right {i a b h} : (l.pair i a b, h) ∈ L → Linked l root L i h →
      Linked l root L (2*i+1) b

def Valid (l : Layer) (root : Digest) (L : Log) (xs : Live) :=
  ∀ x ∈ xs, Linked l root L x.1 x.2

variable {l : Layer} {root : Digest} {L : Log} {i : Nat} {d : Digest} {xs ys : Live}

theorem insert_valid (e : insert i d xs = some ys) (v : Valid l root L ys) :
    Linked l root L i d ∧ Valid l root L xs := by
  induction xs generalizing ys with
  | nil => simp [insert] at e; subst ys; exact ⟨v (i,d) (.head _), by simp [Valid]⟩
  | cons x xs ih =>
    obtain ⟨j,a⟩ := x
    rw [insert] at e
    split at e
    · cases e; exact ⟨v _ (.head _),fun x hx => v x (.tail _ hx)⟩
    split at e
    · next eq =>
        split at e
        · next h => cases e; subst j; rw [beq_iff_eq.mp h]; exact ⟨v _ (.head _),v⟩
        · contradiction
    cases he : insert i d xs with
    | none => simp [he] at e
    | some zs =>
      simp [he] at e
      subst ys
      obtain ⟨hd,hxs⟩ := ih he (fun x hx => v x (.tail _ hx))
      refine ⟨hd, ?_⟩
      intro x hx
      cases hx with
      | head => exact v _ (.head _)
      | tail _ h => exact hxs _ h

theorem sibling_valid {w j k k' : Nat} {buf : ByteArray}
    (e : sibling w j xs buf k = some (d,ys,k'))
    (v : Valid l root L ys) (h : Linked l root L j d) : Valid l root L xs := by
  match xs with
  | [] => simp [Valid]
  | (u,a)::rest =>
    by_cases hj : u = j
    · subst u
      simp [sibling] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      simp [Valid,h] at v ⊢
      exact v
    · by_cases hb : k+w ≤ buf.size <;> simp [sibling,hj,hb] at e
      rw [e.2.1]; exact v

theorem query_inv {α : Type} {q : ByteArray} {f : Digest → OProg α} {z : α}
    (e : (OProg.query q f).runLog L = some z) :
    ∃ h, (q,h) ∈ L ∧ (f h).runLog L = some z := by
  rw [OProg.runLog] at e
  cases he : L.find? (fun x => decide (x.1 = q)) with
  | none => simp [he] at e
  | some x =>
    have h := List.find?_some he
    simp at h
    subst q
    exact ⟨x.2, List.mem_of_find?_eq_some he, by simpa [he] using e⟩

theorem ascend_valid {buf : ByteArray} {n k stop : Nat}
    (e : (l.ascend root buf n xs k).runLog L = some (some stop)) :
    Valid l root L xs := by
  induction n generalizing xs k with
  | zero => cases xs <;> simp [ascend,OProg.runLog] at e
  | succ n ih =>
    match xs with
    | [] => simp [Valid]
    | (i,d)::rest =>
      rw [ascend] at e
      split at e
      · next hi =>
        simp [OProg.runLog] at e
        obtain ⟨⟨rfl,rfl⟩,_⟩ := e
        subst i
        simp [Valid, Linked.top]
      dsimp only at e
      split at e
      · simp [OProg.runLog] at e
      next s tail k' hs =>
        obtain ⟨h,hh,hr⟩ := query_inv e
        split at hr
        · simp [OProg.runLog] at hr
        next zs hz =>
          obtain ⟨hp,ht⟩ := insert_valid hz (ih hr)
          have pair : Linked l root L i d ∧
              Linked l root L (if i % 2 == 0 then i+1 else i-1) s := by
            split at hh <;> rename_i hm
            · simp [hm]; simp at hm
              convert And.intro (Linked.left hh hp) (Linked.right hh hp) using 2 <;> omega
            · simp [hm]; simp at hm
              convert And.intro (Linked.right hh hp) (Linked.left hh hp) using 2 <;> omega
          have hv := sibling_valid hs ht pair.2
          simp [Valid,pair.1] at hv ⊢
          exact hv

def Opened (l : Layer) (root : Digest) (L : Log) (p : Nat) (row : ByteArray) :=
  p < l.count ∧ l.ValidRow row ∧ ∃ d, (l.payload row ++ l.header (l.leaf p),d) ∈ L ∧
    Linked l root L (l.leaf p) d

end Packed674.Layer

end ScopePackedPaths

section ScopePackedRow

namespace Packed674
open Lvm

def readE (b : ByteArray) (i : Nat) : FE2 :=
  ⟨⟨(Layer.little b i 8).toUInt64⟩, ⟨(Layer.little b (i+8) 8).toUInt64⟩⟩

def bytesE (x : FE2) : ByteArray :=
  ByteArray.mk (FK.toBytes x.re).toArray ++ ByteArray.mk (FK.toBytes x.im).toArray

-- Normalized additive basis at an arbitrary K point. The basis vectors
-- are the same as #674, even though the evaluation points are random.
def roots16 : Array FK := Id.run do
  let mut rs := #[]
  for i in [:16] do
    let mut x : FK := ⟨(Lvm6.Subfield32.encode (2^i)).toUInt64⟩
    for r in rs do x := x * x + r * x
    rs := rs.push x
  return rs

-- Shared by the terminal evaluations in a single badge process.
def rootsAndInv : Array (FK × FK) := roots16.map fun r => (r,r⁻¹)

def roots8AndInv : Array (FK × FK) :=
  (roots16.extract 0 8).map fun r => (r,r⁻¹)

def eval132 (x : FK) (poly : Array FE2) : FE2 := Id.run do
  let mut basis : Array FK := #[1]
  let mut w := x
  for (r,ir) in roots8AndInv do
    let f := w * ir
    for j in [:min basis.size (132 - basis.size)] do
      basis := basis.push (basis[j]! * f)
    w := w*w + r*w
  let mut y : FE2 := 0
  for a in poly, v in basis do y := y + a.mulK v
  return y

def foldRow (x : FK) (cs : Array (FE2 × FE2)) (row : Array FE2) : FE2 := Id.run do
  let mut vs := row
  for (a,b) in cs do
    let t := a + b.mulK x
    vs := Array.ofFn fun i : Fin (vs.size/2) => vs[2*i.val+1]! + t * vs[2*i.val]!
  return vs[0]!

def restore (x : FK) (cs : Array (FE2 × FE2)) (poly : Array FE2)
    (wire : ByteArray) : Option ByteArray := do
  guard (wire.size = 240 ∧ cs.size = 4 ∧ poly.size = 132)
  let row := (Array.ofFn fun i : Fin 15 => readE wire (16*i.val)).push 0
  let missing := eval132 x poly + foldRow x cs row
  return wire ++ bytesE missing
end Packed674

end ScopePackedRow

section ScopePackedAmbiguity

namespace Packed674.Layer
open RecursionFast Lvm.Bip

-- Two competing paths need only agree up to the bits retained by
-- their parent. A collision witness records the exact node and queries.
theorem sibling_width (l : Layer) {i : Nat} (hi : 0 < i) :
    l.width (2*i+1) = l.width (2*i) := by
  have same : Nat.log2 (2*i+1) = Nat.log2 (2*i) := by
    have hb := (Nat.log2_eq_iff (n := 2*i) (by omega)).mp rfl
    apply (Nat.log2_eq_iff (by omega)).mpr
    rw [pow_succ] at hb ⊢
    constructor <;> omega
  simp only [width,same]

theorem Linked.positive {l : Layer} {L : Log} {root d : Digest} {i : Nat}
    (h : Linked l root L i d) : 0 < i := by
  induction h <;> omega

end Packed674.Layer

end ScopePackedAmbiguity

section ScopePackedEquations

namespace Packed674
open Lvm

structure Sample where
  z : FE2
  weights : List FE2
  target : FE2
  deriving Inhabited

def twist32 (a : FE2) : FE2 := Nat.repeat FE2.sq 32 a

def initialTarget (t : FE2) (a : Array FE2) (r : FE2) : FE2 :=
  t + twist32 (a[0]! + twist32 (a[1]! + twist32 a[2]!)) +
  r * (a[0]! + r * (a[1]! + r * a[2]!))

def updateTarget (t a b : FE2) (v : Array FE2) : FE2 :=
  v[0]! + a * (t + v[0]!) + a.sq * v[1]! + b * (v[2]! + a * (v[2]! + v[3]!))

def Sample.step (s : Sample) (a b advice : FE2) : Sample :=
  { s with weights := s.weights.tail,
           target := s.target + (s.weights.head! + a + s.z * b) * advice }

-- A point evaluation carried through the next four or eight lane folds.
-- A previous layer is truncated to a power of two before zero extension,
-- so its contribution to each later four-coefficient overflow is zero.
structure Term where
  z : FE2
  scale : FE2
  skip : Nat

def factors (z : FE2) : Array FE2 := Id.run do
  let mut w := z
  let mut fs := #[]
  for (r,ir) in rootsAndInv do
    fs := fs.push (w.mulK ir)
    w := w.sq + w.mulK r
  return fs

def evaluate7Slow (fs : Array FE2) (skip : Nat) (poly : Array FE2) : FE2 := Id.run do
  let mut xs := #[ (1 : FE2) ]
  for j in [:7] do
    let f := fs[skip+j]!
    for k in [:xs.size] do xs := xs.push (xs[k]! * f)
  let mut acc : FE2 := 0
  for x in xs, c in poly do acc := acc + x*c
  return acc

-- The 28 row points are in the base field. Check the actual factor here.
@[inline] def basisMul (f a : FE2) : FE2 :=
  if f.im = 0 then a.mulK f.re else f * a

-- Each high half is the corresponding low basis multiplied by one factor.
def evalTree (fs : Array FE2) (skip : Nat) (poly : Array FE2) : Nat → Nat → Nat → FE2
  | 0, j, _ => poly[j]!
  | n+1, j, width =>
    let half := width / 2
    evalTree fs skip poly n j half + basisMul fs[skip+n]! (evalTree fs skip poly n (j+half) half)

def evaluate7 (fs : Array FE2) (skip : Nat) (poly : Array FE2) : FE2 :=
  if 128 ≤ poly.size then evalTree fs skip poly 7 0 128 else evaluate7Slow fs skip poly

def overflow (fs : Array FE2) (i : Nat) (v : Array FE2) : FE2 :=
  fs[i]! * (v[0]! + fs[0]!*v[1]! + fs[1]!*(v[2]! + fs[0]!*v[3]!))

def Term.final (t : Term) (alphas poly : Array FE2) : FE2 := Id.run do
  let fs := factors t.z
  let mut scale := t.scale
  for i in [:t.skip] do
    let a := alphas[12-t.skip+i]!
    scale := scale * (1 + a + a*fs[i]!)
  return scale * evaluate7 fs t.skip poly

def terminalCheck (s : Sample) (poly : Array FE2) : Bool :=
  let fs := factors s.z
  s.weights.isEmpty && s.target == evaluate7 fs 0 poly + overflow fs 7 (poly.extract 128 132)

structure Equation where
  lambda : FE2
  alphas : Array FE2
  poly : Array FE2
  required : FE2

end Packed674

end ScopePackedEquations

section ScopePackedHighGuard

namespace Packed674
open RecursionFast Lvm

-- The folded row has degree at most four. Each target must use a higher
-- coefficient so its equality to a fixed row is a nontrivial point test.
def highBlock (π : Proof) (off : Nat) : Bool :=
  (List.range 4).any fun j => decide (readE π (off + 16*j) ≠ 0)

def highGuard (π : Proof) : Bool :=
  highBlock π 6808 && highBlock π 12192 && highBlock π 18088

end Packed674

end ScopePackedHighGuard

section ScopePackedTranscript

namespace Packed674.Wire
open RecursionFast Lvm

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

-- Fixed front and algebraic messages, including all opened rows.
def pathStart : Nat := 20320

structure Cursor where
  pi : ByteArray
  k : Nat
  st : Digest
  pending : ByteArray := .empty
  path : Nat := pathStart

abbrev Read := OptionT (StateT Cursor OProg)

def oracle {α : Type} (p : OProg α) : Read α :=
  fun c => p.bind fun a => .ret (some a,c)

def ask (q : ByteArray) : Read Digest := oracle (.query q .ret)

def takeBytes (n : Nat) (absorb := true) : Read ByteArray := do
  let c ← get
  guard (c.k + n ≤ c.pi.size)
  let b := c.pi.extract c.k (c.k+n)
  set { c with k := c.k+n, pending := if absorb then c.pending ++ b else c.pending }
  return b

def advance : Read Digest := do
  let c ← get
  let d ← ask (ByteArray.mk c.st.toArray ++ c.pending)
  set { c with st := d, pending := .empty }
  return d

def fee (price : Nat) : Nat := 1895 * 2^53 / price

def group (price : Nat) : Read FE2 := do
  let _ ← takeBytes 8
  let d ← advance
  let a := ByteArray.mk d.toArray
  guard (Layer.little a 16 8 < fee price)
  return readE a 0

def field : Read FE2 := do return readE (← takeBytes 16) 0

def sample (z : FE2) (bits : Nat) : Read Sample := do
  let mut ws := #[]
  for _ in [:bits] do
    let d ← advance
    ws := ws.push (readE ⟨d.toArray⟩ 0)
  return ⟨z,ws.toList,0⟩

def seed (l : Layer) : Read (Digest × Array Sample) := do
  let cap ← takeBytes 32
  let z ← group (match l with | .first => 6889 | .middle => 128 | .last => 11)
  let mut ss := #[← sample z 4]
  for _ in [:5] do
    let d ← advance
    ss := ss.push (← sample (readE ⟨d.toArray⟩ 0) 4)
  for j in [:6] do
    let y ← field
    ss := ss.modify j fun s => {s with target := y}
  return (Vector.ofFn fun i => cap[i.val]!, ss)

def prices : Layer → Array Nat
  | .first => #[8286,9846,13152,13267]
  | .middle => #[139,156,211,259]
  | .last => #[15,17,23,30]

def folds (l : Layer) (samples : Array Sample) (target : FE2) :
    Read (Array (FE2 × FE2) × Array Sample × FE2) := do
  let mut cs := #[]
  let mut ss := samples
  let mut t := target
  for price in prices l, j in [:4] do
    let v ← takeBytes ((10+j)*16)
    let a ← group price
    let d ← advance
    let b := readE ⟨d.toArray⟩ 0
    cs := cs.push (a,b)
    t := updateTarget t a b (Array.ofFn fun i : Fin 4 => readE v (16*i.val))
    ss := ss.mapIdx fun i s => s.step a b (readE v (64+16*i))
    if j < 3 then
      let fresh ← advance
      let s ← sample (readE ⟨fresh.toArray⟩ 0) (3-j)
      let y ← field
      ss := ss.push { s with target := y }
  return (cs,ss,t)

-- Keep point and leaf requests interleaved in proof order.
def readRow (l : Layer) (cs : Array (FE2 × FE2)) (poly : Array FE2)
    (x : Nat) (c : Cursor) : Option (ByteArray × Cursor) := do
  let n := if l == .last then 240 else 256
  guard (c.k + n ≤ c.pi.size)
  let wire := c.pi.extract c.k (c.k+n)
  let row ← if l == .last then restore ⟨x.toUInt64⟩ cs poly wire else some wire
  guard (l.ValidRow row)
  return (row,{ c with k := c.k+n, pending := if l != .last then c.pending ++ wire else c.pending })

def collect (l : Layer) (cs : Array (FE2 × FE2)) (x : Nat)
    (row : ByteArray) (rows : Array Sample) : Array Sample :=
  if l != .last then
    let point : FK := ⟨x.toUInt64⟩
    let values := Array.ofFn fun i : Fin 16 => readE row (16*i.val)
    rows.push (Sample.mk (FE2.ofK point) [] (foldRow point cs values))
  else rows

def openRows (l : Layer) (root : Digest) (cs : Array (FE2 × FE2)) (poly : Array FE2)
    (start : Nat) : List Nat → Layer.Live → Array Sample → Cursor →
      OProg (Option (Nat × Array Sample) × Cursor)
  | [], live, rows, c =>
    (l.ascend root c.pi (l.draws*l.height+1) live c.path).bind fun result =>
      match result with
      | none => .ret (none,c)
      | some stop => .ret (some (c.k-start,rows),{ c with path := stop })
  | p::ps, live, rows, c =>
    if p < l.count then
      (l.point p).bind fun x =>
        match readRow l cs poly x c with
        | none => .ret (none,c)
        | some (row,c') =>
          .query (l.leafQuery p row) fun d =>
            match Layer.insert (l.leaf p) d live with
            | none => .ret (none,c')
            | some xs => openRows l root cs poly start ps xs (collect l cs x row rows) c'
    else .ret (none,c)

def authenticate (l : Layer) (root : Digest) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : Read (Nat × Array Sample) := do
  let _ ← advance
  let nonce ← takeBytes 8 false
  let some (ps,h) ← oracle (l.draw (← get).st nonce) | failure
  guard (ps.length = l.draws)
  modify fun c => { c with st := h }
  let start := (← get).k
  (show Read (Nat × Array Sample) from openRows l root cs poly start ps [] #[])

-- The only remaining equality is the front's batched linear functional
-- evaluated on the folded low coefficients. No weight table is transmitted.
def opening (target : FE2) (initial : Digest × Array Sample) : Read (Array Nat × Equation) := do
  let mut next := initial
  let answers ← takeBytes 48
  let lambda ← group 4
  let mut t := initialTarget target (Array.ofFn fun i : Fin 3 => readE answers (16*i.val)) lambda
  let mut sizes := #[]
  let mut alphas := #[]
  let mut terms : Array Term := #[]
  let mut poly := #[]
  for l in [Layer.first,.middle,.last] do
    let (root,samples) := next
    let (cs,ss,y) ← folds l samples t
    t := y
    alphas := alphas ++ cs.map Prod.fst
    let high ← takeBytes (if l == .last then 2112 else 64)
    if l == .last then
      poly := Array.ofFn fun i : Fin 132 => readE high (16*i.val)
      guard (ss.all (fun s => terminalCheck s poly))
    else
      next ← seed (if l == .first then .middle else .last)
    let (bytes,rows) ← authenticate l root cs poly
    sizes := sizes.push bytes
    if l != .last then
      let r ← group (9+l.draws)
      let mut power := r
      let tail := Array.ofFn fun i : Fin 4 => readE high (16*i.val)
      for s in ss ++ rows do
        let bits := if l == .first then 15 else 11
        t := t + power * (s.target + overflow (factors s.z) bits tail)
        terms := terms.push ⟨s.z,power,bits-7⟩
        power := power * r
  let c ← get
  guard (c.k = pathStart ∧ c.path = c.pi.size)
  for term in terms do t := t + term.final alphas poly
  return (sizes, ⟨lambda,alphas,poly.extract 0 128,t⟩)

end Packed674.Wire

end ScopePackedTranscript

section ScopePackedOpenings

namespace Packed674.Wire
open RecursionFast Lvm

-- The list of draws is ordered and includes repetitions. Every point
-- is read from the same log that contains the full reconstructed leaf.
inductive Evidence (l : Layer) (root : Digest) (L : Log) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : List Nat → Cursor → Array Sample → Array Sample → Prop
  | done {c rows} : Evidence l root L cs poly [] c rows rows
  | step {p ps c rows out x row c'} :
      (l.point p).runLog L = some x →
      readRow l cs poly x c = some (row,c') →
      l.Opened root L p row →
      Evidence l root L cs poly ps c' (collect l cs x row rows) out →
      Evidence l root L cs poly (p::ps) c rows out

theorem bind_inv {α β : Type} {L : Log} {p : OProg α} {f : α → OProg β} {z : β}
    (e : (p.bind f).runLog L = some z) :
    ∃ x, p.runLog L = some x ∧ (f x).runLog L = some z := by
  induction p with
  | ret a => exact ⟨a,rfl,e⟩
  | query q k ih =>
    simp only [OProg.bind,OProg.runLog] at e ⊢
    cases he : L.find? (fun x => decide (x.1 = q)) with
    | none => simp [he] at e
    | some a =>
      simp only [he,Option.bind_some] at e ⊢
      exact ih _ e

theorem readRow_size {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {x : Nat} {c c' : Cursor} {row : ByteArray}
    (e : readRow l cs poly x c = some (row,c')) : l.ValidRow row := by
  cases l <;> simp [readRow,guard] at e <;> split at e <;> simp_all [Option.bind_eq_some_iff] <;> grind

theorem openRows_valid {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {start size : Nat} {ps : List Nat} {live : Layer.Live}
    {rows out : Array Sample} {c c' : Cursor}
    (e : (openRows l root cs poly start ps live rows c).runLog L = some (some (size,out),c')) :
    l.Valid root L live ∧ Evidence l root L cs poly ps c rows out := by
  induction ps generalizing live rows c with
  | nil =>
    rw [openRows] at e
    obtain ⟨res,he,hr⟩ := bind_inv e
    cases res with
    | none => simp [OProg.runLog] at hr
    | some k =>
      simp [OProg.runLog] at hr
      exact ⟨Layer.ascend_valid he, by rw [← hr.1.2]; exact .done⟩
  | cons p ps ih =>
    rw [openRows] at e
    split at e
    · next hp =>
      obtain ⟨x,hx,hr⟩ := bind_inv e
      split at hr
      · simp [OProg.runLog] at hr
      next row cur hrow =>
        obtain ⟨d,hd,hs⟩ := Layer.query_inv hr
        split at hs
        · simp [OProg.runLog] at hs
        next ys hy =>
          obtain ⟨v,ev⟩ := ih hs
          obtain ⟨hl,vl⟩ := Layer.insert_valid hy v
          exact ⟨vl,.step hx hrow ⟨hp,readRow_size hrow,d,hd,hl⟩ ev⟩
    · simp [OProg.runLog] at e
end Packed674.Wire

end ScopePackedOpenings

section ScopePackedAuthenticate

namespace Packed674.Wire
open RecursionFast Lvm

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def Success {α : Type} (L : Log) (p : Read α) (c : Cursor) (v : α) (t : Cursor) :=
  (p.run.run c).runLog L = some (some v,t)

theorem success_bind {α β : Type} {L : Log} {p : Read α} {f : α → Read β}
    {c t : Cursor} {v : β} (h : Success L (p >>= f) c v t) :
    ∃ x u, Success L p c x u ∧ Success L (f x) u v t := by
  unfold Success at h
  simp only [bind,OptionT.bind,OptionT.run,StateT.run] at h
  obtain ⟨⟨o,u⟩,hp,hf⟩ := bind_inv h
  cases o with
  | none => change some (none,u) = some (some v,t) at hf; cases hf
  | some x => exact ⟨x,u,hp,hf⟩

theorem success_oracle {α : Type} {L : Log} {p : OProg α}
    {c t : Cursor} {v : α} (h : Success L (oracle p) c v t) :
    p.runLog L = some v ∧ c = t := by
  change (p.bind fun a => .ret (some a,c)).runLog L = some (some v,t) at h
  obtain ⟨a,ha,hr⟩ := bind_inv h
  simp [OProg.runLog] at hr
  exact ⟨hr.1 ▸ ha,hr.2⟩

end Packed674.Wire

end ScopePackedAuthenticate
