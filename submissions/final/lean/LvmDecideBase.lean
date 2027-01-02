import PackedBundle0037
import LvmSchedule
import LvmKeccakSpec
import LvmFieldCorrect
section
set_option autoImplicit false
namespace Lvm
def gen : FE := FE.ofK FK.x
def kToNat (a : FK) : Nat := a.val.toNat
def eToNat (e : FE) : Nat := kToNat e.c₀ + 2 ^ 64 * kToNat e.c₁ + 2 ^ 128 * kToNat e.c₂
def gpow (index : Nat) : FE := gen ^ index
def bitLength (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1
def dot (left right : List FE) : FE :=
  (List.zipWith (· * ·) left right).foldl (· + ·) 0
def laneAt (b : ByteArray) (o : Nat) : UInt64 :=
  let g (i : Nat) : UInt64 := (b.get! (o + i)).toUInt64 <<< (8 * i).toUInt64
  g 0 ||| g 1 ||| g 2 ||| g 3 ||| g 4 ||| g 5 ||| g 6 ||| g 7
@[inline] def kAt (b : ByteArray) (o : Nat) : FK := ⟨laneAt b o⟩
@[inline] def feAt (b : ByteArray) (o : Nat) : FE := ⟨kAt b o, kAt b (o + 8), kAt b (o + 16)⟩
namespace DM
end DM
end Lvm
end
section
section ScopeLvmDecideKeccak
set_option autoImplicit false
namespace Lvm
open DM
def keccakRC : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
def keccakRho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
def keccakPi (i : Nat) : Nat := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)
def keccakBits : Nat := 1600
def embedBits : Nat := 24
def rmfeFactors : List (Nat × Nat) :=
  [(0b10, 1), (0b11, 1), (0b1011, 2), (0b1101, 2), (0b100101, 3), (0b101001, 3), (0b101111, 3)]
def carrylessAux : (fuel a b out : Nat) → Nat
  | 0, _, _, out => out
  | fuel + 1, a, b, out =>
    if b = 0 then out
    else carrylessAux fuel (a <<< 1) (b >>> 1) (if b % 2 = 1 then out ^^^ a else out)
def carryless (a b : Nat) : Nat := carrylessAux b a b 0
def carrylessDivmodAux : (fuel f quotient a : Nat) → Nat × Nat
  | 0, _, quotient, a => (quotient, a)
  | fuel + 1, f, quotient, a =>
    if a ≠ 0 ∧ bitLength f ≤ bitLength a then
      let shift := bitLength a - bitLength f
      carrylessDivmodAux fuel f (quotient ||| (1 <<< shift)) (a ^^^ (f <<< shift))
    else (quotient, a)
def carrylessDivmod (a f : Nat) : Nat × Nat := carrylessDivmodAux (bitLength a + 1) f 0 a
def bitParity (n : Nat) : Nat := ((List.range (bitLength n)).countP fun i => n.testBit i) % 2
def rmfeModulus : Nat :=
  match rmfeFactors.map Prod.fst with
  | [] => 0
  | f :: fs => fs.foldl carryless f
def rmfeFactor (modulus f bits : Nat) : List Nat × List Nat :=
  let cofactor := (carrylessDivmod modulus f).1
  let degree := bitLength f - 1
  let inverse := (((List.range (2 ^ degree)).drop 1).find? fun g =>
    (carrylessDivmod (carryless (carrylessDivmod cofactor f).2 g) f).2 = 1).getD 0
  let lift := (carrylessDivmod (carryless cofactor inverse) modulus).2
  let residues : List Nat := if bits = 1 then [1] else if bits = 2 then [0b11, 0b10]
    else [0b011, 0b010, 0b110]
  let embed := residues.map fun r => (carrylessDivmod (carryless lift r) modulus).2
  let masks := (List.range productBits).foldl (fun masks c =>
    let g := (carrylessDivmod (1 <<< c) f).2
    let atZero := g % 2
    let atOne := bitParity g
    let values : List Nat := if bits = 1 then [if f = 0b10 then atZero else atOne]
      else if bits = 2 then [atZero, atOne] else [atZero, atOne, g >>> 4]
    List.zipWith (fun mask value => mask ||| (value <<< c)) masks values)
    (List.replicate bits 0)
  (embed, masks)
def rmfe : List Nat × List Nat :=
  let (embed, project) := rmfeFactors.foldl (fun (acc : List Nat × List Nat) (f, bits) =>
    let (e, p) := rmfeFactor rmfeModulus f bits
    (acc.1 ++ e, acc.2 ++ p)) ([], [])
  (embed ++ [rmfeModulus], project ++ [1 <<< (productBits - 1)])
def rmfeEmbed : List Nat := rmfe.1
def rmfeProject : List Nat := rmfe.2
def keccakAlong (j k : Nat) : Nat :=
  let lane := j / 64
  let z := j % 64
  64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z
end Lvm
end ScopeLvmDecideKeccak
section ScopeLvmQKeccakSpec
set_option autoImplicit false
namespace Lvm.Q1
open Lvm
def rho (l : Nat) : Nat := keccakRho.getD l 0
def iotaPos (i : Nat) : Nat := 2 ^ i - 1
end Lvm.Q1
end ScopeLvmQKeccakSpec
end
section
section ScopeLvmDecideV0
section
set_option autoImplicit false
namespace Lvm
structure Acc where
  pt : List FE
  y : FE
  deriving Inhabited
structure Pub where
  vk : List FK
  c : List FK
  b : Nat
  cL : List FK
  s : List FK
  n : Nat
  h : List FK
  sigLeaf : List FK
  accIn : Acc
  deriving Inhabited
end Lvm
end
set_option autoImplicit false
namespace Lvm
end Lvm
end ScopeLvmDecideV0
end
section
set_option autoImplicit false
namespace Lvm
def rhoA : Array Nat := keccakRho.toArray
section Helpers
open Finset
end Helpers
end Lvm
end
