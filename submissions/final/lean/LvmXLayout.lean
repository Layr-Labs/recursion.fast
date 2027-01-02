import LvmSchedule
import RecursionFast.Library.Fast
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import PackedBundle0043
section BroadPackedBundle0062
section ScopeLvmDriver
set_option autoImplicit false
namespace Lvm
open RecursionFast
def u64At (b : ByteArray) (o : Nat) : Nat :=
  let g (i : Nat) : UInt64 := (b.get! (o + i)).toUInt64 <<< (8 * i).toUInt64
  (g 0 ||| g 1 ||| g 2 ||| g 3 ||| g 4 ||| g 5 ||| g 6 ||| g 7).toNat
def digestAt (b : ByteArray) (o : Nat) : Digest := Vector.ofFn fun i => b.get! (o + i.val)
def digestBytes (d : Digest) : ByteArray := ⟨d.toArray⟩
def zeroDigest : Digest := Vector.replicate 32 0
def answerBits (a : Digest) : Nat :=
  let b := digestBytes a
  u64At b 0 + 2 ^ 64 * u64At b 8 + 2 ^ 128 * u64At b 16
end Lvm
end ScopeLvmDriver
section ScopeLvmReassemble
set_option autoImplicit false
namespace Lvm.Replay
open RecursionFast Lvm
def bl (b : ByteArray) : List UInt8 := b.data.toList
def dflt : ByteArray × Digest := (ByteArray.empty, zeroDigest)
def qOf (tr : Trace) (i : Nat) : ByteArray := (tr.getD i dflt).1
def aOf (tr : Trace) (i : Nat) : Digest := (tr.getD i dflt).2
inductive EK where
  | q0
  | fs (st : Nat)
  | leaf
  | node (pe h j lvl : Nat) (cap : Option (Nat × Nat × Nat))
  deriving DecidableEq, Repr, Inhabited
structure PE where
  k : EK
  len : Nat
  deriving DecidableEq, Repr, Inhabited
end Lvm.Replay
end ScopeLvmReassemble
section ScopeLvmReplayBase
set_option autoImplicit false
namespace Lvm.Replay
open RecursionFast Lvm
theorem ba_ext {a b : ByteArray} (h : bl a = bl b) : a = b :=
  ByteArray.ext (Array.ext' h)
theorem bl_append (a b : ByteArray) : bl (a ++ b) = bl a ++ bl b := by
  simp [bl, ByteArray.data_append]
theorem bl_extract (b : ByteArray) (i j : Nat) : bl (b.extract i j) = ((bl b).drop i).take (j - i) := by
  rw [bl, ByteArray.data_extract, Array.toList_extract, List.extract]; rfl
theorem bl_digestBytes (d : Digest) : bl (digestBytes d) = d.toList := by
  simp [bl, digestBytes, Vector.toList]
theorem size_bl (b : ByteArray) : b.size = (bl b).length := by
  rw [bl, Array.length_toList]; rfl
theorem get!_bl (b : ByteArray) (i : Nat) : b.get! i = (bl b).getD i 0 := by
  rw [ByteArray.get!, getElem!_def, List.getD_eq_getElem?_getD, bl, Array.getElem?_toList]
  rfl
theorem bl_mk (l : List UInt8) : bl ⟨l.toArray⟩ = l := rfl
end Lvm.Replay
end ScopeLvmReplayBase
section ScopeLvm6QPlan
set_option autoImplicit false
namespace Lvm6.Q
open RecursionFast Lvm Lvm.Replay
def q06 : List UInt8 := [0x6C, 0x76, 0x6D, 0x36, 0x2F, 0x31, 0x00]
def drawN (a : Digest) : ℕ := u64At (digestBytes a) 0 + 2 ^ 64 * u64At (digestBytes a) 8
def powLane (a : Digest) : ℕ := u64At (digestBytes a) 16
def ppa (h : ℕ) : ℕ := 128 / h
inductive It where
  | E (k : ℕ)
  | K (k : ℕ)
  | cap (i : ℕ)
  | G (g : ℕ)
  | D (k : ℕ)
  | B
  | «open» (i : ℕ)
  deriving DecidableEq, Repr, Inhabited
structure Lv where
  ht : ℕ
  lv : ℕ
  leaf : ℕ
  t : ℕ
  gap : ℕ
  deriving DecidableEq, Repr, Inhabited
def Lv.d (L : Lv) : ℕ := (L.t + ppa L.ht - 1) / ppa L.ht
def Lv.path (L : Lv) : ℕ := L.ht - L.lv
inductive EK6 where
  | q0
  | seed
  | fs (st g : ℕ)
  | leaf
  | node (pd sh h lvl : ℕ) (cap : Option (ℕ × ℕ × ℕ))
  deriving DecidableEq, Repr, Inhabited
structure PE6 where
  k : EK6
  len : ℕ
  deriving DecidableEq, Repr, Inhabited
structure WS6 where
  i : ℕ
  pend : ℕ
  st : ℕ
  pcaps : List (ℕ × ℕ × ℕ)
  caps : List (ℕ × ℕ × ℕ × ℕ)
  run : ℕ
  ok : Bool
  deriving Repr
def WS6.settle (w : WS6) : WS6 :=
  { w with caps := w.pcaps.map (fun c => (c.1, w.i, 32 + c.2.1, c.2.2)) ++ w.caps, pcaps := [] }
def openPlan6 (L : Lv) (pd0 ce co : ℕ) : List PE6 :=
  (List.range L.t).flatMap fun j => ⟨.leaf, L.leaf⟩ :: (List.range L.path).map fun lvl =>
    ⟨.node (pd0 + j / ppa L.ht) (j % ppa L.ht * L.ht) L.ht lvl
      (if lvl + 1 = L.path then some (ce, co, L.path) else none), 64⟩
def walkIt (lv : ℕ → Lv) (w : WS6) : It → List PE6 × WS6
  | .E k => ([], { w with pend := w.pend + 16 * k })
  | .K k => ([], { w with pend := w.pend + 8 * k })
  | .cap i => ([], { w with pcaps := (i, w.pend, 32 * 2 ^ (lv i).lv) :: w.pcaps,
                             pend := w.pend + 32 * 2 ^ (lv i).lv })
  | .G g => ([⟨.fs w.st g, 40 + w.pend⟩],
      { w.settle with i := w.i + 1, pend := 0, st := w.i, run := 1,
                      ok := w.ok && decide (1 ≤ g) && decide (g ≤ 23) })
  | .B => ([⟨.fs w.st 0, 32 + w.pend⟩],
      { w.settle with i := w.i + 1, pend := 0, st := w.i, run := 0 })
  | .D k => ((List.range k).map (fun m => ⟨.fs (if m = 0 then w.st else w.i + m - 1) 0, 32⟩),
      { w with i := w.i + k, st := if k = 0 then w.st else w.i + k - 1, run := w.run + k,
               ok := w.ok && w.pend == 0 && w.pcaps.isEmpty && decide (1 ≤ w.run) })
  | .open i =>
    let L := lv i
    match w.caps.find? (·.1 == i) with
    | none => ([], { w with ok := false })
    | some (_, ce, co, nb) =>
      (openPlan6 L (w.i - 1 - L.gap - (L.d - 1)) ce co,
        { w with i := w.i + L.t * (1 + L.path), run := 0,
                 ok := w.ok && w.pend == 0 && w.pcaps.isEmpty && decide (1 ≤ L.d) &&
                   decide (L.d + L.gap = w.run) && decide (1 ≤ L.path) &&
                   decide (L.lv ≤ L.ht) && decide (1 ≤ L.ht) && decide (L.ht ≤ 128) &&
                   decide (nb = 32 * 2 ^ L.lv) })
def walk (lv : ℕ → Lv) : WS6 → List It → List PE6 × WS6
  | w, [] => ([], w)
  | w, it :: its =>
    let a := walkIt lv w it
    let b := walk lv a.2 its
    (a.1 ++ b.1, b.2)
def w06 : WS6 := ⟨2, 0, 1, [], [], 0, true⟩
def posOf (tr : Trace) (pd sh h : ℕ) : ℕ := (drawN (aOf tr pd) >>> sh) % 2 ^ h
def contrib6 (tr : Trace) (i : ℕ) (e : PE6) : List UInt8 :=
  match e.k with
  | .q0 => []
  | .seed => (bl (qOf tr i)).drop 64
  | .fs _ _ => (bl (qOf tr i)).drop 32
  | .leaf => bl (qOf tr i)
  | .node .. =>
    if (bl (qOf tr i)).take 32 = (Multiproof.TruncatedMerkle.trimDigest (aOf tr (i - 1))).toList then (bl (qOf tr i)).drop 32
    else (bl (qOf tr i)).take 32
def bodyTo (tr : Trace) (P : List PE6) (k : ℕ) : List UInt8 :=
  (List.range k).flatMap fun i => contrib6 tr i (P.getD i default)
def reassemble6 (P : List PE6) (tr : Trace) : ByteArray := ⟨(bodyTo tr P P.length).toArray⟩
end Lvm6.Q
end ScopeLvm6QPlan
section ScopeLvm6QDrive
set_option autoImplicit false
namespace Lvm6.Q
open RecursionFast Lvm Lvm.Replay
theorem bl_size (b : ByteArray) : (bl b).length = b.size := (size_bl b).symm
theorem ba_of_bl {a b : ByteArray} (h : bl a = bl b) : a = b := ba_ext h
theorem bl_extract_body {π : ByteArray} {a : ℕ} {c rest : List UInt8} (h : (bl π).drop a = c ++ rest)
    {n : ℕ} (hn : c.length = n) : bl (π.extract a (a + n)) = c := by
  rw [bl_extract, h, Nat.add_sub_cancel_left, List.take_left' hn]
section
variable {P : List PE6} {c : Digest} {tr : Trace}
end
end Lvm6.Q
end ScopeLvm6QDrive
end BroadPackedBundle0062
section BroadLvmXLayout
namespace Lvm.X
open RecursionFast Lvm
end Lvm.X
end BroadLvmXLayout
