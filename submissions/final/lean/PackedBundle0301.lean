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
def count : Layer → Nat | .first => 13631488 | .middle => 4980736 | .last => 3407872
def height : Layer → Nat | .first => 24 | .middle => 23 | .last => 22
def draws : Layer → Nat | .first => 16 | .middle => 12 | .last => 9
def deep (l : Layer) := 2 * l.count - 2 ^ l.height
def leaf (l : Layer) (p : Nat) :=
  if p < l.deep then 2 ^ l.height + p else l.count + p - l.deep

theorem leaf_range (l : Layer) (p : Nat) (hp : p < l.count) :
    l.count ≤ l.leaf p ∧ l.leaf p < 2 * l.count := by
  unfold leaf; split <;> cases l <;> simp [deep, count, height] at * <;> omega

theorem leaf_inj (l : Layer) {p q : Nat} (hp : p < l.count) (hq : q < l.count)
    (h : l.leaf p = l.leaf q) : p = q := by
  unfold leaf at h; split at h <;> split at h <;> cases l <;> simp [deep, count, height] at * <;> omega

def widthByRem (t r : Nat) : Nat :=
  if t = 0 then
    if r ≤ 3 then 4 else if r ≤ 13 then r + 1 else if r ≤ 15 then 3 * r - 26 else 31
  else if t = 1 then
    if r ≤ 1 then 5 else if r ≤ 9 then r + 4 else if r ≤ 12 then 2 * r - 5 else 31
  else
    if r ≤ 6 then r + 7 else if r ≤ 9 then 2 * r + 1 else 31

def width (l : Layer) (id : Nat) : Nat :=
  let d := id.log2
  if d = 0 then 32 else widthByRem l.idx (l.height - d)

def header (l : Layer) (id : Nat) : ByteArray :=
  let tag := if id ≥ l.count then 160 else 128
  ⟨(hdr5Bytes (tag + mchgDropBits (l.width id)).toUInt8 (l.idx * 2^29 + id)).toArray⟩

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

@[inline] def readByteLE (buf : ByteArray) (bitPos : UInt64) : UInt8 :=
  let idx := (bitPos >>> (3 : UInt64)).toNat
  let r := (bitPos &&& (7 : UInt64)).toUInt8
  if r == (0 : UInt8) then buf[idx]!
  else (buf[idx]! >>> r) ||| (buf[idx + 1]! <<< ((8 : UInt8) - r))

@[inline] def siblingByte (buf : ByteArray) (k nb : UInt64) (i : Fin 32) : UInt8 :=
  let iu := i.val.toUInt64
  if iu < (24 : UInt64) then
    readByteLE buf (k + (iu <<< (3 : UInt64)))
  else
    let u := iu - (24 : UInt64)
    let drop := (256 : UInt64) - nb
    let qdrop := drop >>> (3 : UInt64)
    let rem := drop &&& (7 : UInt64)
    if u < qdrop then (0 : UInt8)
    else if u == qdrop && rem != (0 : UInt64) then
      let p0 := k + (192 : UInt64)
      let idx := (p0 >>> (3 : UInt64)).toNat
      let r := p0 &&& (7 : UInt64)
      let r8 := r.toUInt8
      let raw :=
        if r + ((8 : UInt64) - rem) ≤ (8 : UInt64) then buf[idx]! >>> r8
        else (buf[idx]! >>> r8) ||| (buf[idx + 1]! <<< ((8 : UInt8) - r8))
      raw <<< rem.toUInt8
    else
      readByteLE buf (k + nb - (64 : UInt64) + (u <<< (3 : UInt64)))

def sibling (w j : Nat) (xs : Live) (buf : ByteArray) (k : Nat) :
    Option (Digest × Live × Nat) := do
  if let (u,h) :: rest := xs then
    if u = j then return (h,rest,k)
  let nb := mchgBitWidth w
  guard (k + nb ≤ 8 * buf.size)
  let d : Digest := Vector.ofFn (siblingByte buf k.toUInt64 nb.toUInt64)
  return (d,xs,k+nb)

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

def hashRows (l : Layer) (root : Digest) (buf : ByteArray) (k : Nat) :
    List (Nat × ByteArray) → Live → OProg (Option Nat)
  | [], xs => l.ascend root buf (l.draws*l.height+1) xs k
  | (p,row) :: rows, xs =>
    if p < l.count ∧ row.size = 256 then
      .query (row ++ l.header (l.leaf p)) fun d =>
        match insert (l.leaf p) d xs with
        | some ys => hashRows l root buf k rows ys
        | none => .ret none
    else .ret none

def check (l : Layer) (root : Digest) (rows : List (Nat × ByteArray))
    (buf : ByteArray) (k : Nat) : OProg (Option Nat) :=
  if rows.length = l.draws ∧ k ≤ 8 * buf.size then l.hashRows root buf k rows [] else .ret none
end Layer
end Packed674

namespace Packed674.Layer
open RecursionFast

theorem ascend_bound (l : Layer) (root : Digest) (buf : ByteArray)
    (H : ByteArray → Digest) (n : Nat) (xs : Live) (k : Nat) :
    ((l.ascend root buf n xs k).queries H).length ≤ n := by
  induction n generalizing xs k with
  | zero => cases xs <;> simp [ascend, OProg.queries]
  | succ n ih =>
    match xs with
    | [] => simp [ascend, OProg.queries]
    | (i,d) :: rest =>
      rw [ascend]
      split
      · simp [OProg.queries]
      · dsimp only
        split
        · simp [OProg.queries]
        · rw [OProg.queries, List.length_cons]
          apply Nat.succ_le_succ
          split
          · simp [OProg.queries]
          · apply ih

theorem hashRows_bound (l : Layer) (root : Digest) (buf : ByteArray)
    (H : ByteArray → Digest) (k : Nat) (rows : List (Nat × ByteArray)) (xs : Live) :
    ((l.hashRows root buf k rows xs).queries H).length ≤ rows.length + (l.draws*l.height+1) := by
  induction rows generalizing xs with
  | nil => simpa [hashRows] using ascend_bound l root buf H (l.draws*l.height+1) xs k
  | cons row rest ih =>
    obtain ⟨p,row⟩ := row
    rw [hashRows, List.length_cons, Nat.succ_add]
    split
    · rw [OProg.queries, List.length_cons]
      apply Nat.succ_le_succ
      split
      · apply ih
      · simp [OProg.queries]
    · simp [OProg.queries]

theorem check_bound (l : Layer) (root : Digest) (buf : ByteArray)
    (H : ByteArray → Digest) (k : Nat) (rows : List (Nat × ByteArray)) :
    ((l.check root rows buf k).queries H).length ≤ l.draws * (l.height+1) + 1 := by
  unfold check
  split
  · next h =>
      have hb := hashRows_bound l root buf H k rows []
      rw [h.1] at hb
      rw [Nat.mul_add, Nat.mul_one]
      omega
  · simp [OProg.queries]
end Packed674.Layer

end ScopePackedTree

section ScopePackedDraw


namespace Packed674.Layer
open RecursionFast

def threshold : Layer → Nat
  | .first => 5192553185373
  | .middle => 7136174466669
  | .last => 4706259474938

def extra : Layer → Nat | .first => 2 | .middle => 2 | .last => 1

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

theorem positions_range (l : Layer) (a : ByteArray) (n p : Nat)
    (h : p ∈ l.positions a n) : p < l.count := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^40)).2
  rw [Nat.mul_comm l.count]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by cases l <;> decide)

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

theorem expand_queries (l : Layer) (H : ByteArray → Digest)
    (n : Nat) (d : Digest) (ps : List Nat) :
    ((l.expand n d ps).queries H).length = n := by
  induction n generalizing d ps with
  | zero => rfl
  | succ n ih => simp [expand, OProg.queries, ih]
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
    · by_cases hb : k + Lvm.Bip.mchgBitWidth w ≤ 8 * buf.size <;> simp [sibling,hj,hb] at e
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
  p < l.count ∧ row.size = 256 ∧ ∃ d, (row ++ l.header (l.leaf p),d) ∈ L ∧
    Linked l root L (l.leaf p) d

theorem hashRows_valid {buf : ByteArray} {k stop : Nat} {rows : List (Nat × ByteArray)}
    (e : (l.hashRows root buf k rows xs).runLog L = some (some stop)) :
    Valid l root L xs ∧ ∀ x ∈ rows, Opened l root L x.1 x.2 := by
  induction rows generalizing xs with
  | nil => exact ⟨ascend_valid (by rw [hashRows] at e; exact e), by simp⟩
  | cons x rows ih =>
    obtain ⟨p,row⟩ := x
    rw [hashRows] at e
    split at e
    · next hp =>
      obtain ⟨d,hd,hr⟩ := query_inv e
      split at hr
      · next ys hy =>
        obtain ⟨vy,vr⟩ := ih hr
        obtain ⟨hl,vx⟩ := insert_valid hy vy
        refine ⟨vx,?_⟩
        intro x hx
        cases hx with
        | head => exact ⟨hp.1,hp.2,d,hd,hl⟩
        | tail _ h => exact vr _ h
      · simp [OProg.runLog] at hr
    · simp [OProg.runLog] at e

theorem check_valid {buf : ByteArray} {k stop : Nat} {rows : List (Nat × ByteArray)}
    (e : (l.check root rows buf k).runLog L = some (some stop)) :
    rows.length = l.draws ∧ ∀ x ∈ rows, Opened l root L x.1 x.2 := by
  unfold check at e
  split at e
  · next h => exact ⟨h.1,(hashRows_valid e).2⟩
  · simp [OProg.runLog] at e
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
def Clash (l : Layer) (L : Log) (i : Nat) : Prop :=
  ∃ q q' a b, (q,a) ∈ L ∧ (q',b) ∈ L ∧ q ≠ q' ∧
    trimMchg (l.width i) a = trimMchg (l.width i) b ∧
    ((∃ x y x' y', q = l.pair i x y ∧ q' = l.pair i x' y') ∨
     (∃ r r' : ByteArray, q = r ++ l.header i ∧ q' = r' ++ l.header i ∧
       r.size = 256 ∧ r'.size = 256))

theorem pair_inj (l : Layer) (i : Nat) (a b c d : Digest)
    (he : l.pair i a b = l.pair i c d) :
    trimMchg (l.width (2*i)) a = trimMchg (l.width (2*i)) c ∧
    trimMchg (l.width (2*i)) b = trimMchg (l.width (2*i)) d := by
  have eq := congrArg (fun q => q.data.toList) he
  simp only [pair,ByteArray.data_append,Array.toList_append,List.append_cancel_right_eq] at eq
  have aux (x y z w : Digest) (h : x.toArray.toList ++ y.toArray.toList =
      z.toArray.toList ++ w.toArray.toList) : x = z ∧ y = w := by
    have e := congrArg (List.take 32) h
    have hf (a b : Digest) : (a.toArray.toList ++ b.toArray.toList).take 32 = a.toArray.toList := by
      have ha : a.toArray.toList.length = 32 := by simp
      simpa only [ha] using List.take_left (l₁ := a.toArray.toList) (l₂ := b.toArray.toList)
    rw [hf,hf] at e
    rw [e,List.append_cancel_left_eq] at h
    exact ⟨by cases x; cases z; simp_all,by cases y; cases w; simp_all⟩
  exact aux _ _ _ _ eq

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

theorem linked_unique {l : Layer} {L : Log} {root d e : Digest} {i : Nat}
    (h : Linked l root L i d) (g : Linked l root L i e)
    (hc : ∀ j, 0 < j → j < i → ¬ Clash l L j) :
    trimMchg (l.width i) d = trimMchg (l.width i) e := by
  induction h generalizing e with
  | top =>
    generalize he : 1 = k at g
    cases g with
    | top => rfl
    | left _ _ => omega
    | right _ h => have := h.positive; omega
  | @left i a b d hd pp ih =>
    have hp := pp.positive
    generalize he : 2*i = k at g
    cases g with
    | top => omega
    | @left j c f parent he' gp =>
      have : j = i := by omega
      subst j
      have eq := ih gp (fun j hj hji => hc j hj (by omega))
      refine (pair_inj l i a b e f ?_).1
      by_contra hn
      exact hc i hp (by omega) ⟨_,_,_,_,hd,he',hn,eq,.inl ⟨_,_,_,_,rfl,rfl⟩⟩
    | right _ _ => omega
  | @right i a b d hd pp ih =>
    have hp := pp.positive
    generalize he : 2*i+1 = k at g
    cases g with
    | top => omega
    | left _ _ => omega
    | @right j c f parent he' gp =>
      have : j = i := by omega
      subst j
      have eq := ih gp (fun j hj hji => hc j hj (by omega))
      rw [sibling_width l hp]
      refine (pair_inj l i a b c e ?_).2
      by_contra hn
      exact hc i hp (by omega) ⟨_,_,_,_,hd,he',hn,eq,.inl ⟨_,_,_,_,rfl,rfl⟩⟩

theorem opening_unique {l : Layer} {L : Log} {root : Digest} {p : Nat} {r s : ByteArray}
    (a : Opened l root L p r) (b : Opened l root L p s)
    (hc : ∀ j, 0 < j → j ≤ l.leaf p → ¬ Clash l L j) : r = s := by
  obtain ⟨_,hr,d,hd,pa⟩ := a
  obtain ⟨_,hs,e,he,pb⟩ := b
  have eq := linked_unique pa pb (fun j hj h => hc j hj h.le)
  by_contra hn
  have hne : r ++ l.header (l.leaf p) ≠ s ++ l.header (l.leaf p) := by
    intro h
    apply hn
    have hh := congrArg ByteArray.data h
    have hh := congrArg Array.toList hh
    simp only [ByteArray.data_append,Array.toList_append,List.append_cancel_right_eq] at hh
    exact ByteArray.ext (Array.toList_inj.mp hh)
  exact hc _ pa.positive le_rfl ⟨_,_,_,_,hd,he,hne,eq,.inr ⟨r,s,rfl,rfl,hr,hs⟩⟩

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
  highBlock π 7216 && highBlock π 12344 && highBlock π 18496

end Packed674

end ScopePackedHighGuard

section ScopePackedTranscript


namespace Packed674.Wire
open RecursionFast Lvm

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

-- Fixed front and algebraic messages, including all opened rows.
def pathStart : Nat := 20728

structure Cursor where
  pi : ByteArray
  k : Nat
  st : Digest
  pending : ByteArray := .empty
  path : Nat := 8 * pathStart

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
  let z ← group (match l with | .first => 33597 | .middle => 1666 | .last => 33)
  let mut ss := #[← sample z 4]
  for _ in [:5] do
    let d ← advance
    ss := ss.push (← sample (readE ⟨d.toArray⟩ 0) 4)
  for j in [:6] do
    let y ← field
    ss := ss.modify j fun s => {s with target := y}
  return (Vector.ofFn fun i => cap[i.val]!, ss)

def prices : Layer → Array Nat
  | .first => #[74436,74182,73930,40081]
  | .middle => #[3467,3562,3662,2101]
  | .last => #[51,58,67,48]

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
  guard (row.size = 256)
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
          .query (row ++ l.header (l.leaf p)) fun d =>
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
  guard (c.k = pathStart ∧ (c.path + 7) / 8 = c.pi.size)
  for term in terms do t := t + term.final alphas poly
  return (sizes, ⟨lambda,alphas,poly.extract 0 128,t⟩)

def parse (target : FE2) : Read (Array Nat × Equation) := do
  opening target (← seed .first)

def replay (pi hdr : ByteArray) (target : FE2) : OProg (Option (Array Nat × Equation)) :=
  .query ("lvm6/1".toUTF8.push 0) fun a =>
  .query (ByteArray.mk a.toArray ++ hdr) fun st =>
  ((parse target).run.run { pi := ByteArray.mk (Array.replicate 6208 0) ++ pi, st, k := 6208 }).bind fun r => .ret r.1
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
    (e : readRow l cs poly x c = some (row,c')) : row.size = 256 := by
  cases l <;> simp [readRow,guard] at e <;> split at e <;> simp_all [Option.bind_eq_some_iff] <;>
    (rw [← e.1]; simp; omega)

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

theorem authenticate_valid {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {c t : Cursor} {size : Nat} {out : Array Sample}
    (h : Success L (authenticate l root cs poly) c (size,out) t) :
    ∃ state nonce ps digest u,
      (l.draw state nonce).runLog L = some (some (ps,digest)) ∧ ps.length = l.draws ∧
      (openRows l root cs poly u.k ps [] #[] u).runLog L = some (some (size,out),t) ∧
      Evidence l root L cs poly ps u #[] out := by
  unfold authenticate at h
  obtain ⟨_,a,_,h⟩ := success_bind h
  obtain ⟨nonce,b,_,h⟩ := success_bind h
  obtain ⟨state,u,_,h⟩ := success_bind h
  obtain ⟨res,v,hd,h⟩ := success_bind h
  obtain ⟨he,_⟩ := success_oracle hd
  cases res with
  | none => change some (none,v) = some (some (size,out),t) at h; cases h
  | some r =>
    obtain ⟨ps,digest⟩ := r
    obtain ⟨_,w,hg,h⟩ := success_bind h
    have hl : ps.length = l.draws := by
      by_contra hn
      simp only [guard,hn,ite_false] at hg
      change some (none,v) = some (some _,w) at hg
      cases hg
    obtain ⟨_,z,_,h⟩ := success_bind h
    obtain ⟨start,last,hget,h⟩ := success_bind h
    change some (some z,z) = some (some start,last) at hget
    cases hget
    exact ⟨state.st,nonce,ps,digest,_,he,hl,h,(openRows_valid h).2⟩

end Packed674.Wire

end ScopePackedAuthenticate
