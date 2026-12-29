import LvmKeccakSpec
import CompPoly.Fields.Binary.BF64.Basic
import CompPoly.Fields.Binary.BF64.Reduce
import CompPoly.Fields.Binary.BF64.Impl
import CompPoly.Fields.Binary.BF64.Ext3
import CompPoly.Fields.Extension
-- Ported from leanVM `formal/Statement/Field.lean` (formal rev 40f877dc) as `LvmFields` for lvm (WP-2).






/-!
# The fields
`K = GF(2^64)`, `E = GF(2^192)` and the generator `g` of leanVM (specification §2,
`doc/leanvm/body/02-vm-specification.tex:6-12`), on CompPoly's computable carriers:
```text
K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)      CompPoly's BF64
E = K[y]/(y^3 + y + 1)                       CompPoly's BF64.Ext3
g = x                                        a generator of K^× (order 2^64 - 1)
```
`K` wraps a `BitVec 64` whose bit `i` is the coefficient of `x^i`; `E` is a `Vector K 3` whose
limb `i` is the coefficient of `y^i`. Natural-number casts follow characteristic two
(`2 : K = 0`); wire words go through `K.ofBits`. Then the field encodings of Keccak
(`crates/verifier/src/field.rs` and `hash.rs`, read at `../leanvm-rev`): a lane as a `K` word, a
`K` word as bytes, and a digest as two `E` elements.
-/
section
namespace LeanVM.Parameters
open CompPoly.Extension
/-- `K = GF(2^64)`, CompPoly's `BF64`. -/
abbrev K:Type:=BF64
def K.ofBits (n:ℕ):K:=BF64.ofBitVec (BitVec.ofNat 64 n)
instance instDecidableEqK:DecidableEq K:=fun a b ↦
  decidable_of_iff (a.toBitVec=b.toBitVec) BF64.toBitVec_injective.eq_iff
/-- `E = K[y]/(y^3 + y + 1)`, CompPoly's `BF64.Ext3`. -/
abbrev E:Type:=BF64.Ext3
abbrev ofK (a:K):E:=Ext.ofBase a
abbrev E.limb (x:E) (i:Fin 3):K:=Ext.coeff x i
def E.ofLimbs (c0 c1 c2:K):E:=Ext.ofVector #v[c0,c1,c2]
def IsInK (x:E):Prop:=x.limb 1=0∧x.limb 2=0
def IsCanonical128 (x:E):Prop:=x.limb 2=0
instance:DecidablePred IsInK :=
  fun x ↦ inferInstanceAs (Decidable (x.limb 1=0∧x.limb 2=0))
instance:DecidablePred IsCanonical128 :=
  fun x ↦ inferInstanceAs (Decidable (x.limb 2=0))
def g:K:=K.ofBits 0x2
abbrev addressOfIndex (i:ℕ):K:=g ^ i
def K.ofLane (w:UInt64):K:=BF64.ofBitVec w.toBitVec
def K.lane (a:K):UInt64:=⟨a.toBitVec⟩
end LeanVM.Parameters
namespace LeanVM.Protocol.KeccakHash
open LeanVM.Parameters LeanVM.Semantics
end LeanVM.Protocol.KeccakHash
/-! ### The duplex sponge
The Fiat-Shamir sponge of the leanVM verifier and of LeanDA's membership challenges, the Rust's
(`crates/verifier/src/transcript.rs:17-75`, `Sponge`; the prover's `crates/fiat_shamir/src/lib.rs`):
a duplex over a permutation `π` of the Keccak state (deployed: Keccak-f[1600]) in overwrite mode,
the rate lanes `0..16`, the capacity lanes `16..25`, and up to four absorbed scalars waiting, each
with a tag, `1` for a scalar the prover sent (`DS_OBSERVE`) and `4` for a proof-of-work nonce
(`DS_POW_NONCE`). A permutation writes waiting scalar `i` over lanes `4i..4i+4` (its three limbs,
then its tag), zeroes the rest of the rate, keeps the capacity, and empties the queue; absorbing a
fifth scalar permutes the four waiting first. The sponge starts at `π` of the IV's and the public
input's words, the other lanes zero (`Sponge::new`, `transcript.rs:34-46`). -/
namespace LeanVM.Protocol.Compile
open LeanVM.Parameters LeanVM.Semantics
section Duplex
variable {m:Type→Type} [Monad m] (π:KeccakState→m KeccakState)
end Duplex
end LeanVM.Protocol.Compile
namespace LeanVM.Protocol.Verifier
open LeanVM.Parameters
def eOfNat (n:ℕ):E:=ofK (K.ofBits n)
def gen:E:=eOfNat 2
end LeanVM.Protocol.Verifier
end
