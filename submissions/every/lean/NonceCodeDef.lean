import RecursionFast.Contract.Machine
import RecursionFast.Contract.Extractor
import RecursionFast.Library.Words

/-!
# Escape-coded fields of the compact front: the decoder

Each nonce field of the compact front (and two constant words) is stored as a three-tier escape
code in one bit stream: `t1` bits `f1`; if `f1 = 2^t1 - 1`, then `t2` bits `f2`; if also
`f2 = 2^t2 - 1`, then `t3` bits `f3`. The value is `f1 + f2 + f3` over the tiers present.

The verifier and the extractor decode the stream with the same function `decodeAll`, written in
the machine's own word operations (`XOp.eval`). Stream words are addressed by
`(p >>> 6) &&& 1023`, so every read stays in a fixed window of 1025 words whatever the stream holds.
-/

set_option autoImplicit false

namespace NonceCode
open RecursionFast

/-- The three tier widths of one coded field. -/
structure Spec where
  t1 : Nat
  t2 : Nat
  t3 : Nat
deriving DecidableEq, Repr

/-- `2^t - 1` as a word. -/
def ones (t : Nat) : Word := toWord (2 ^ t - 1)

/-- The 64 stream bits from bit `p % 64` of `lo`, continued in `hi`, as the machine joins them. -/
def window (lo hi p : Word) : Word :=
  XOp.add.eval (XOp.shr.eval lo (XOp.and.eval p 63))
    (XOp.shl.eval (XOp.shl.eval hi 1) (XOp.sub.eval 63 (XOp.and.eval p 63)))

/-- Tier-one field and its escape flag. -/
def f1 (sp : Spec) (w : Word) : Word := XOp.and.eval w (ones sp.t1)
def e1 (sp : Spec) (w : Word) : Word := XOp.eq.eval (f1 sp w) (ones sp.t1)
/-- The bits after tier one, kept only on an escape. -/
def g1 (sp : Spec) (w : Word) : Word := XOp.mul.eval (XOp.shr.eval w (toWord sp.t1)) (e1 sp w)
def f2 (sp : Spec) (w : Word) : Word := XOp.and.eval (g1 sp w) (ones sp.t2)
def e2 (sp : Spec) (w : Word) : Word :=
  XOp.mul.eval (XOp.eq.eval (f2 sp w) (ones sp.t2)) (e1 sp w)
def f3 (sp : Spec) (w : Word) : Word :=
  XOp.and.eval (XOp.mul.eval (XOp.shr.eval (g1 sp w) (toWord sp.t2)) (e2 sp w)) (ones sp.t3)

/-- Decoded value of a window. -/
def value (sp : Spec) (w : Word) : Word :=
  XOp.add.eval (XOp.add.eval (f1 sp w) (f2 sp w)) (f3 sp w)

/-- Coded length of a window, in bits. -/
def length (sp : Spec) (w : Word) : Word :=
  XOp.add.eval (XOp.add.eval (XOp.mul.eval (e1 sp w) (toWord sp.t2)) (toWord sp.t1))
    (XOp.mul.eval (e2 sp w) (toWord sp.t3))

/-- Tape index of the first stream word read at bit pointer `p`. -/
def wordIx (base : Nat) (p : Word) : Word :=
  XOp.add.eval (XOp.and.eval (XOp.shr.eval p 6) 1023) (toWord base)

/-- The window at bit pointer `p` of the stream whose words are `get base, get (base+1), …`. -/
def windowAt (get : Nat → Word) (base : Nat) (p : Word) : Word :=
  window (get (wordIx base p).toNat) (get (XOp.add.eval (wordIx base p) 1).toNat) p

/-- **The decoder**: the values of the fields `specs`, from bit pointer `p`. -/
def decodeAll (get : Nat → Word) (base : Nat) : List Spec → Word → List Word
  | [], _ => []
  | sp :: rest, p =>
    value sp (windowAt get base p) ::
      decodeAll get base rest (XOp.add.eval p (length sp (windowAt get base p)))

theorem decodeAll_length (get : Nat → Word) (base : Nat) :
    ∀ (specs : List Spec) (p : Word), (decodeAll get base specs p).length = specs.length
  | [], _ => rfl
  | _ :: rest, _ => by simp [decodeAll, decodeAll_length get base rest]

theorem wordIx_range (base : Nat) (p : Word) (hb : base + 1025 < 2 ^ 64) :
    base ≤ (wordIx base p).toNat ∧ (wordIx base p).toNat + 1 < base + 1025 ∧
      (XOp.add.eval (wordIx base p) 1).toNat = (wordIx base p).toNat + 1 := by
  let u : Word := XOp.and.eval (XOp.shr.eval p 6) 1023
  have m : u.toNat ≤ 1023 := by
    change (XOp.shr.eval p 6 &&& 1023).toNat ≤ 1023
    rw [BitVec.toNat_and]
    exact Nat.le_trans Nat.and_le_right (by decide)
  have e : (wordIx base p).toNat = u.toNat + base := by
    change (u + toWord base).toNat = _
    rw [BitVec.toNat_add, toNat_toWord (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  change (wordIx base p + 1).toNat = _
  rw [BitVec.toNat_add, e, show (1 : Word).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

/-- The decoder reads only the words `base … base + 1024`. -/
theorem decodeAll_congr (g₁ g₂ : Nat → Word) (base : Nat) (hb : base + 1025 < 2 ^ 64)
    (same : ∀ x < 1025, g₁ (base + x) = g₂ (base + x)) :
    ∀ (specs : List Spec) (p : Word), decodeAll g₁ base specs p = decodeAll g₂ base specs p := by
  have win : ∀ p, windowAt g₁ base p = windowAt g₂ base p := by
    intro p
    obtain ⟨lo, hi, succ⟩ := wordIx_range base p hb
    have a := same ((wordIx base p).toNat - base) (by omega)
    have b := same ((wordIx base p).toNat + 1 - base) (by omega)
    rw [Nat.add_sub_cancel' lo] at a
    rw [show base + ((wordIx base p).toNat + 1 - base) = (wordIx base p).toNat + 1 by omega] at b
    simp only [windowAt, succ, a, b]
  intro specs
  induction specs with
  | nil => intro p; rfl
  | cons sp rest ih => intro p; simp only [decodeAll, win, ih]

end NonceCode
