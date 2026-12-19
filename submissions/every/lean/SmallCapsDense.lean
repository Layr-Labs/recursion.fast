import SmallCapsVerify
import SmallCapsRestore
import NonceCodeDef

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm6.V

/-- Size of every compact proof. -/
def packedBytes : Nat := 156712

/-- Start of the payload: the stored words, then the coded stream. -/
def shortFrontBytes : Nat := 66088

/-- Byte offset of the chain checkpoint, after the 8197 stored words. -/
def ckByte : Nat := 65576

/-- Byte offset of the coded stream, after the stored words and the checkpoint. -/
def streamByte : Nat := 65608

/-- Extractor-tape index of the stream's first word (proof word `k` is tape word `5 + k`). -/
def streamBase : Nat := 5 + streamByte / 8

/-- Segments of the logical front: `(0, n)` the next `n` stored words, `(1, n)` the next `n`
coded fields, `(2, o)` a repeat of the stored word at byte `o`, `(3, n)` `n` words the verifier
derives while it replays the transcript (not on the wire; zero in the expanded front). -/
def frontSegs : List (Nat × Nat) := [
    (0, 231), (1, 1), (0, 6), (1, 1), (0, 16), (1, 1), (3, 42),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 6),
    (1, 1), (3, 6), (1, 1), (3, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (3, 2), (0, 92), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (3, 2), (0, 126), (1, 12), (0, 50),
    (1, 1), (0, 6), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (3, 2), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (3, 2),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (3, 2), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (3, 2), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (3, 2), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1),
    (0, 6), (1, 1), (0, 6), (1, 1), (0, 6), (1, 1), (0, 6),
    (1, 1), (3, 2), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (3, 2),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (3, 2), (0, 126), (1, 17), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (3, 2), (0, 6), (1, 20), (0, 2), (2, 53416), (2, 53424),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (3, 2), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4),
    (1, 1), (0, 4), (1, 1), (0, 4), (1, 1), (0, 4), (1, 1),
    (0, 16), (1, 2), (2, 808), (2, 816), (3, 2), (0, 84), (1, 2),
    (0, 8), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 8),
    (1, 1), (0, 8), (1, 1), (0, 74), (1, 1), (0, 2), (1, 1),
    (0, 8), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 8),
    (1, 1), (0, 40), (1, 1), (0, 2), (1, 1), (0, 8), (1, 1),
    (0, 8), (1, 1), (0, 8), (1, 1), (0, 8), (1, 1), (0, 1032),
    (1, 1), (3, 4), (1, 1), (3, 4), (1, 1), (3, 4), (1, 1),
    (3, 4), (1, 1), (3, 4), (1, 1), (3, 4), (1, 1), (3, 4),
    (1, 1), (3, 4), (1, 1), (3, 4), (1, 1)
  ]

/-- Expand the segments from byte offset `off` and coded index `ci`. -/
def buildSlots : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], _, _ => []
  | (0, n) :: rest, off, ci => (List.range n).map (fun i => (off + 8*i, 8)) ++ buildSlots rest (off + 8*n) ci
  | (1, n) :: rest, off, ci => (List.range n).map (fun i => (ci + i, 0)) ++ buildSlots rest off (ci + n)
  | (2, o) :: rest, off, ci => (o, 8) :: buildSlots rest off ci
  | (_, n) :: rest, off, ci => List.replicate n (0, 9) ++ buildSlots rest off ci

/-- The source of each of the 9384 logical front words: `(o, 8)` the stored word at byte `o`,
`(i, 0)` the `i`-th coded field, `(0, 9)` a derived word. -/
def frontSlots : List (Nat × Nat) := buildSlots frontSegs 0 0

/-- Runs `(n, t1, t2, t3)` of equal codes of the coded fields, in stream order. -/
def codedRuns : List (Nat × Nat × Nat × Nat) := [
    (1, 21, 0, 32), (1, 7, 7, 16), (1, 2, 3, 8), (1, 4, 5, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16),
    (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8),
    (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16),
    (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8),
    (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16),
    (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8),
    (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16), (26, 3, 4, 8), (1, 8, 8, 16),
    (26, 3, 4, 8), (1, 8, 8, 16), (34, 3, 4, 8), (12, 2, 3, 8), (1, 5, 6, 16), (172, 3, 4, 8), (17, 2, 3, 8),
    (12, 3, 4, 8), (20, 2, 3, 8), (42, 3, 4, 8), (2, 2, 3, 8), (1, 8, 8, 16), (1, 17, 0, 32), (2, 13, 0, 32),
    (3, 11, 11, 16), (1, 20, 0, 32), (1, 21, 0, 32), (4, 11, 11, 16), (2, 20, 0, 32), (4, 11, 11, 16), (1, 20, 0, 32),
    (2, 3, 4, 8), (3, 3, 4, 16), (4, 3, 4, 8)
  ]

def codedSpecs : List NonceCode.Spec :=
  codedRuns.flatMap fun (n, a, b, c) => List.replicate n ⟨a, b, c⟩

/-- A stored field, zero-extended to a word. -/
def inflateWord (packed : Proof) (field : Nat × Nat) : ByteArray :=
  packed.extract field.1 (field.1+field.2) ++ ⟨Array.replicate (8-field.2) 0⟩

/-- Proof word `t - 5`, little-endian: what the extractor's tape holds at index `t`. -/
def tapeWord (packed : Proof) (t : Nat) : Word :=
  toWord (ofLE ((List.range 8).map fun i => packed.get! (8*(t-5)+i)))

/-- The coded fields' values. -/
def codedValues (packed : Proof) : List Word :=
  NonceCode.decodeAll (tapeWord packed) streamBase codedSpecs 0

/-- The 8 bytes of one logical front word. -/
def frontPiece (packed : Proof) (vals : List Word) (f : Nat × Nat) : ByteArray :=
  if f.2 = 0 then ⟨(wordBytes (vals.getD f.1 0)).toArray⟩
  else if f.2 = 9 then ⟨Array.replicate 8 0⟩ else inflateWord packed f

/-- The front, assembled left to right (each append extends the accumulator in place). -/
def assemble (pieces : Nat × Nat → ByteArray) (slots : List (Nat × Nat)) : ByteArray :=
  slots.foldl (fun acc f => acc ++ pieces f) ByteArray.empty

def expandFront (packed : Proof) : Option Proof :=
  if packed.size ≠ packedBytes then none else
    some (assemble (frontPiece packed (codedValues packed)) frontSlots)

/-! ## The same front, computed fast

The badge runs `expandFrontW`: the coded fields decoded with `UInt64` operations (each the
`XOp.eval` of the same name, `bv_*`), stored runs copied as one slice, coded words written byte by
byte. `expandFrontW_eq` proves it equal to `expandFront`, which the extractor's lemmas use. -/

/-- One coded field's constants as machine words. -/
structure SpecW where
  t1 : UInt64
  t2 : UInt64
  t3 : UInt64
  o1 : UInt64
  o2 : UInt64
  o3 : UInt64

def SpecW.of (sp : NonceCode.Spec) : SpecW :=
  ⟨.ofBitVec (toWord sp.t1), .ofBitVec (toWord sp.t2), .ofBitVec (toWord sp.t3),
   .ofBitVec (NonceCode.ones sp.t1), .ofBitVec (NonceCode.ones sp.t2), .ofBitVec (NonceCode.ones sp.t3)⟩

def codedSpecsW : List SpecW := codedSpecs.map SpecW.of

/-- Little-endian word at byte `o`. -/
def rd64 (p : ByteArray) (o : Nat) : UInt64 :=
  (p.get! o).toUInt64 + 256 * ((p.get! (o+1)).toUInt64 + 256 * ((p.get! (o+2)).toUInt64 +
  256 * ((p.get! (o+3)).toUInt64 + 256 * ((p.get! (o+4)).toUInt64 + 256 * ((p.get! (o+5)).toUInt64 +
  256 * ((p.get! (o+6)).toUInt64 + 256 * (p.get! (o+7)).toUInt64))))))

def eqW (a b : UInt64) : UInt64 := if a = b then 1 else 0

/-- Value and coded length of one window. -/
def stepW (sp : SpecW) (w : UInt64) : UInt64 × UInt64 :=
  let f1 := w &&& sp.o1
  let e1 := eqW f1 sp.o1
  let g1 := (w >>> sp.t1) * e1
  let f2 := g1 &&& sp.o2
  let e2 := eqW f2 sp.o2 * e1
  let f3 := ((g1 >>> sp.t2) * e2) &&& sp.o3
  (f1 + f2 + f3, e1 * sp.t2 + sp.t1 + e2 * sp.t3)

def windowW (get : Nat → UInt64) (base p : UInt64) : UInt64 :=
  let ix := ((p >>> 6) &&& 1023) + base
  let lo := get ix.toNat
  let hi := get (ix + 1).toNat
  let s := p &&& 63
  (lo >>> s) + ((hi <<< 1) <<< (63 - s))

def decodeW (get : Nat → UInt64) (base : UInt64) : List SpecW → UInt64 → Array UInt64 → Array UInt64
  | [], _, acc => acc
  | sp :: rest, p, acc =>
    let r := stepW sp (windowW get base p)
    decodeW get base rest (p + r.2) (acc.push r.1)

def tapeWordW (packed : ByteArray) (t : Nat) : UInt64 := rd64 packed (8*(t-5))

def codedValuesW (packed : ByteArray) : Array UInt64 :=
  decodeW (tapeWordW packed) (.ofBitVec (toWord streamBase)) codedSpecsW 0 #[]

/-- The 8 little-endian bytes of a word appended. -/
def pushWord (acc : ByteArray) (v : UInt64) : ByteArray :=
  ((((((((acc.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8).push
    (v >>> 32).toUInt8).push (v >>> 40).toUInt8).push (v >>> 48).toUInt8).push (v >>> 56).toUInt8)

def pushVals (vals : Array UInt64) : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | n+1, ci, acc => pushVals vals n (ci+1) (pushWord acc vals[ci]!)

def assembleW (packed : ByteArray) (vals : Array UInt64) : List (Nat × Nat) → Nat → Nat → ByteArray → ByteArray
  | [], _, _, acc => acc
  | (0, n) :: rest, off, ci, acc => assembleW packed vals rest (off + 8*n) ci (acc ++ packed.extract off (off + 8*n))
  | (1, n) :: rest, off, ci, acc => assembleW packed vals rest off (ci + n) (pushVals vals n ci acc)
  | (2, o) :: rest, off, ci, acc => assembleW packed vals rest off ci (acc ++ packed.extract o (o + 8))
  | (_, n) :: rest, off, ci, acc => assembleW packed vals rest off ci (pushZeros (8*n) acc)

/-- `expandFront` computed with machine words and whole-run copies (`expandFrontW_eq`). -/
def expandFrontW (packed : Proof) : Option Proof :=
  if packed.size ≠ packedBytes then none else
    some (assembleW packed (codedValuesW packed) frontSegs 0 0 (ByteArray.emptyWithCapacity 53360))


theorem bv_shr (a b : UInt64) : (a >>> b).toBitVec = XOp.shr.eval a.toBitVec b.toBitVec := by
  simp [XOp.eval, UInt64.toBitVec_shiftRight]
theorem bv_shl (a b : UInt64) : (a <<< b).toBitVec = XOp.shl.eval a.toBitVec b.toBitVec := by
  simp [XOp.eval, UInt64.toBitVec_shiftLeft]
theorem bv_and (a b : UInt64) : (a &&& b).toBitVec = XOp.and.eval a.toBitVec b.toBitVec := rfl
theorem bv_add (a b : UInt64) : (a + b).toBitVec = XOp.add.eval a.toBitVec b.toBitVec := rfl
theorem bv_sub (a b : UInt64) : (a - b).toBitVec = XOp.sub.eval a.toBitVec b.toBitVec := rfl
theorem bv_mul (a b : UInt64) : (a * b).toBitVec = XOp.mul.eval a.toBitVec b.toBitVec := rfl
theorem bv_eq (a b : UInt64) : (eqW a b).toBitVec = XOp.eq.eval a.toBitVec b.toBitVec := by
  unfold eqW; simp only [XOp.eval]
  by_cases h : a = b
  · simp [h]
  · have : a.toBitVec ≠ b.toBitVec := fun e => h (UInt64.toBitVec_inj.mp e)
    simp [h, this]

theorem stepW_of (sp : NonceCode.Spec) (w : UInt64) :
    stepW (SpecW.of sp) w = (UInt64.ofBitVec (NonceCode.value sp w.toBitVec), UInt64.ofBitVec (NonceCode.length sp w.toBitVec)) := by
  simp only [stepW, Prod.mk.injEq]
  constructor
  · apply UInt64.toBitVec_inj.mp
    simp only [bv_add, bv_and, bv_mul, bv_shr, bv_eq, NonceCode.value, NonceCode.f1, NonceCode.f2, NonceCode.f3, NonceCode.g1, NonceCode.e1, NonceCode.e2, SpecW.of]
  · apply UInt64.toBitVec_inj.mp
    simp only [bv_add, bv_and, bv_mul, bv_shr, bv_eq, NonceCode.length, NonceCode.f1, NonceCode.f2, NonceCode.g1, NonceCode.e1, NonceCode.e2, SpecW.of]

theorem windowW_eq (getW : Nat → UInt64) (get : Nat → Word) (hg : ∀ n, (getW n).toBitVec = get n)
    (base : Nat) (p : UInt64) :
    (windowW getW (.ofBitVec (toWord base)) p).toBitVec = NonceCode.windowAt get base p.toBitVec := by
  simp only [windowW, NonceCode.windowAt, NonceCode.window, NonceCode.wordIx, bv_add, bv_and, bv_shr, bv_shl, bv_sub, hg]
  rfl

theorem decodeW_eq (getW : Nat → UInt64) (get : Nat → Word) (hg : ∀ n, (getW n).toBitVec = get n)
    (base : Nat) : ∀ (specs : List NonceCode.Spec) (p : UInt64) (acc : Array UInt64),
    (decodeW getW (.ofBitVec (toWord base)) (specs.map SpecW.of) p acc).toList =
      acc.toList ++ (NonceCode.decodeAll get base specs p.toBitVec).map UInt64.ofBitVec
  | [], _, _ => by simp [decodeW, NonceCode.decodeAll]
  | sp :: rest, p, acc => by
    simp only [List.map_cons, decodeW, NonceCode.decodeAll, stepW_of]
    rw [decodeW_eq getW get hg base rest]
    have hw := windowW_eq getW get hg base p
    simp only [hw, Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]
    rfl
theorem le_step (x : UInt8) (y : UInt64) (k : Nat) (hk : k ≤ 56) (hy : y.toNat < 2 ^ k) :
    (x.toUInt64 + 256 * y).toNat = x.toNat + 256 * y.toNat ∧
      (x.toUInt64 + 256 * y).toNat < 2 ^ (k + 8) := by
  have hx := x.toNat_lt
  have h2 : 2 ^ (k + 8) = 256 * 2 ^ k := by rw [Nat.pow_add]; omega
  have h3 : 2 ^ k ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) hk
  have h64 : (2:Nat) ^ 64 = 256 * 2 ^ 56 := rfl
  have e : (x.toUInt64 + 256 * y).toNat = x.toNat + 256 * y.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64]
    rw [show (256 : UInt64).toNat = 256 from rfl]
    have h4 : 256 * y.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt (by omega)]
  exact ⟨e, by omega⟩

theorem rd64_eq (p : ByteArray) (o : Nat) :
    (rd64 p o).toBitVec = toWord (ofLE ((List.range 8).map fun i => p.get! (o+i))) := by
  apply BitVec.eq_of_toNat_eq
  have b8 : (p.get! (o+7)).toUInt64.toNat < 2 ^ 8 := by
    rw [UInt8.toNat_toUInt64]; exact (p.get! (o+7)).toNat_lt
  obtain ⟨q7, b7⟩ := le_step (p.get! (o+6)) _ 8 (by omega) b8
  obtain ⟨q6, b6⟩ := le_step (p.get! (o+5)) _ 16 (by omega) b7
  obtain ⟨q5, b5⟩ := le_step (p.get! (o+4)) _ 24 (by omega) b6
  obtain ⟨q4, b4⟩ := le_step (p.get! (o+3)) _ 32 (by omega) b5
  obtain ⟨q3, b3⟩ := le_step (p.get! (o+2)) _ 40 (by omega) b4
  obtain ⟨q2, b2⟩ := le_step (p.get! (o+1)) _ 48 (by omega) b3
  obtain ⟨q1, b1⟩ := le_step (p.get! o) _ 56 (by omega) b2
  have lt : (rd64 p o).toNat < 2 ^ 64 := b1
  rw [UInt64.toNat_toBitVec, toWord, BitVec.toNat_ofNat]
  simp only [rd64, ofLE, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, List.foldr_cons, List.foldr_nil,
    Nat.add_zero, UInt8.toNat_toUInt64] at q1 q2 q3 q4 q5 q6 q7 lt ⊢
  rw [q1, q2, q3, q4, q5, q6, q7] at lt ⊢
  exact (Nat.mod_eq_of_lt lt).symm
theorem byte_eq (v : UInt64) (s i : Nat) (hs : s < 64) (h : 2 ^ s = 256 ^ i) :
    (v >>> (UInt64.ofNat s)).toUInt8 = (v.toNat / 256 ^ i).toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt8, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt hs, h]

theorem push8 (d : Array UInt8) (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) :
    (((((((d.push a0).push a1).push a2).push a3).push a4).push a5).push a6).push a7 =
      d ++ #[a0, a1, a2, a3, a4, a5, a6, a7] := by
  apply Array.toList_inj.mp
  simp

theorem pushWord_eq (acc : ByteArray) (v : UInt64) :
    pushWord acc v = acc ++ ⟨(wordBytes v.toBitVec).toArray⟩ := by
  apply ByteArray.ext
  have b0 : v.toUInt8 = (v.toNat / 256 ^ 0).toUInt8 := by
    apply UInt8.toNat_inj.mp; rw [UInt64.toNat_toUInt8, Nat.toUInt8, UInt8.toNat_ofNat']; simp
  have b1 : (v >>> 8).toUInt8 = (v.toNat / 256 ^ (0+1)).toUInt8 := byte_eq v 8 1 (by omega) rfl
  have b2 : (v >>> 16).toUInt8 = (v.toNat / 256 ^ (0+1+1)).toUInt8 := byte_eq v 16 2 (by omega) rfl
  have b3 : (v >>> 24).toUInt8 = (v.toNat / 256 ^ (0+1+1+1)).toUInt8 := byte_eq v 24 3 (by omega) rfl
  have b4 : (v >>> 32).toUInt8 = (v.toNat / 256 ^ (0+1+1+1+1)).toUInt8 := byte_eq v 32 4 (by omega) rfl
  have b5 : (v >>> 40).toUInt8 = (v.toNat / 256 ^ (0+1+1+1+1+1)).toUInt8 := byte_eq v 40 5 (by omega) rfl
  have b6 : (v >>> 48).toUInt8 = (v.toNat / 256 ^ (0+1+1+1+1+1+1)).toUInt8 := byte_eq v 48 6 (by omega) rfl
  have b7 : (v >>> 56).toUInt8 = (v.toNat / 256 ^ (0+1+1+1+1+1+1+1)).toUInt8 := byte_eq v 56 7 (by omega) rfl
  simp only [pushWord, wordBytes, enc64, UInt64.toNat_toBitVec, ByteArray.data_append, ByteArray.data_push,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
  rw [b0, b1, b2, b3, b4, b5, b6, b7, push8]
theorem append_zeros (b : ByteArray) : b ++ (⟨Array.replicate 0 0⟩ : ByteArray) = b := by
  apply ByteArray.ext; simp

theorem stored_run (packed : ByteArray) (valsL : List Word) (off : Nat) : ∀ (n : Nat) (acc : ByteArray),
    ((List.range n).map (fun i => (off + 8*i, 8))).foldl (fun a f => a ++ frontPiece packed valsL f) acc =
      acc ++ packed.extract off (off + 8*n)
  | 0, acc => by simp
  | n+1, acc => by
    rw [List.range_succ, List.map_append, List.foldl_append, stored_run packed valsL off n acc]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, frontPiece, inflateWord]
    rw [if_neg (by omega), if_neg (by omega), show 8 - 8 = 0 from rfl, append_zeros,
      ByteArray.append_assoc, ByteArray.extract_append_extract, Nat.min_eq_left (by omega),
      Nat.max_eq_right (by omega), show off + 8*n + 8 = off + 8*(n+1) by omega]

theorem coded_run (packed : ByteArray) (vals : Array UInt64) (valsL : List Word)
    (hv : ∀ i, vals[i]! = UInt64.ofBitVec (valsL.getD i 0)) : ∀ (n ci : Nat) (acc : ByteArray),
    ((List.range n).map (fun i => (ci + i, 0))).foldl (fun a f => a ++ frontPiece packed valsL f) acc =
      pushVals vals n ci acc
  | 0, _, acc => by simp [pushVals]
  | n+1, ci, acc => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons]
    have e : ((fun i => (ci + i, 0)) ∘ Nat.succ) = (fun i => (ci + 1 + i, 0)) := by
      funext i; simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    rw [e, coded_run packed vals valsL hv n (ci+1), pushVals]
    congr 1
    simp only [frontPiece, Nat.add_zero, ite_true, pushWord_eq, hv]

theorem derived_run (packed : ByteArray) (valsL : List Word) : ∀ (n : Nat) (acc : ByteArray),
    (List.replicate n ((0, 9) : Nat × Nat)).foldl (fun a f => a ++ frontPiece packed valsL f) acc =
      pushZeros (8*n) acc
  | 0, acc => by simp [pushZeros]
  | n+1, acc => by
    have e : frontPiece packed valsL (0, 9) = ⟨Array.replicate 8 0⟩ := by simp [frontPiece]
    rw [List.replicate_succ, List.foldl_cons, derived_run packed valsL n, pushZeros_eq, pushZeros_eq, e]
    apply ByteArray.ext
    simp only [ByteArray.data_append]
    rw [Array.append_assoc, Array.replicate_append_replicate]
    congr 2
    omega

theorem assembleW_eq (packed : ByteArray) (vals : Array UInt64) (valsL : List Word)
    (hv : ∀ i, vals[i]! = UInt64.ofBitVec (valsL.getD i 0)) : ∀ (segs : List (Nat × Nat)) (off ci : Nat)
    (acc : ByteArray), assembleW packed vals segs off ci acc =
      (buildSlots segs off ci).foldl (fun a f => a ++ frontPiece packed valsL f) acc
  | [], _, _, _ => by simp [assembleW, buildSlots]
  | (0, n) :: rest, off, ci, acc => by
    rw [assembleW, buildSlots, List.foldl_append, stored_run, assembleW_eq packed vals valsL hv rest]
  | (1, n) :: rest, off, ci, acc => by
    rw [assembleW, buildSlots, List.foldl_append, coded_run packed vals valsL hv,
      assembleW_eq packed vals valsL hv rest]
  | (2, o) :: rest, off, ci, acc => by
    rw [assembleW, buildSlots, List.foldl_cons, assembleW_eq packed vals valsL hv rest]
    simp only [frontPiece, inflateWord]
    rw [if_neg (by omega), if_neg (by omega), show 8 - 8 = 0 from rfl, append_zeros]
  | (k+3, n) :: rest, off, ci, acc => by
    rw [assembleW, buildSlots, List.foldl_append, derived_run, assembleW_eq packed vals valsL hv rest]
    all_goals omega

theorem codedValuesW_toList (p : ByteArray) :
    (codedValuesW p).toList = (codedValues p).map UInt64.ofBitVec := by
  unfold codedValuesW codedValues codedSpecsW
  rw [decodeW_eq (tapeWordW p) (tapeWord p) (fun n => rd64_eq p _) streamBase codedSpecs 0 #[]]
  rfl

theorem codedValuesW_get (p : ByteArray) (i : Nat) :
    (codedValuesW p)[i]! = UInt64.ofBitVec ((codedValues p).getD i 0) := by
  have h := codedValuesW_toList p
  rw [getElem!_def, ← Array.getElem?_toList, h, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (codedValues p)[i]? <;> rfl

theorem expandFrontW_eq (p : ByteArray) : expandFrontW p = expandFront p := by
  unfold expandFrontW expandFront
  split
  · rfl
  · rw [assembleW_eq p (codedValuesW p) (codedValues p) (codedValuesW_get p)]
    rfl

/-- The chain position whose answer a compact proof carries as its checkpoint: the state in front
of the first fold round of the opening. -/
def ckChain : Nat := 1022

/-- The chain checkpoint of a compact proof: 32 bytes after the stored words. -/
def ckOf (packed : Proof) : Digest := wordDigest (packed.extract ckByte (ckByte + 32))

/-- Every derived word lies in `[fillLo, fillHi)` of the expanded front: the tree phase's layers and
its slice read. The verifier fills nothing outside this range. -/
def fillLo : Nat := 2048

def fillHi : Nat := 63848

/-- The tail of the front: the nine rounds after the last opening, from this byte of the expanded
front to its end. The verifier derives their eighteen scalars; the coded nonces between them are on
the wire. -/
def tailLo : Nat := 74712

/-- `front` is `front0` with bytes changed only inside `[fillLo, fillHi)` and from `tailLo` on. -/
def Filled (front0 front : Proof) : Prop :=
  front.size = front0.size ∧
    (∀ a b, b ≤ fillLo → front.extract a b = front0.extract a b) ∧
    (∀ a b, fillHi ≤ a → b ≤ tailLo → front.extract a b = front0.extract a b)

theorem Filled.refl (front : Proof) : Filled front front := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Every derived slot of the layout is a word inside `[fillLo, fillHi)` or from `tailLo` on. -/
theorem derived_in_range :
    frontSlots.zipIdx.all (fun x => x.1.2 != 9 ||
      (decide (fillLo ≤ 8*x.2) && decide (8*x.2+8 ≤ fillHi)) || decide (tailLo ≤ 8*x.2)) = true := by
  decide +kernel

abbrev expandFrontFast := expandFrontW

theorem expandFrontFast_eq : expandFrontFast = expandFront := funext expandFrontW_eq

def verifyCompact (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (packed : Proof) : OProg (Option Decoded) :=
  match expandFront packed with
  | none => .ret none
  | some front => verifyWith shape decision vk c front (packed.extract shortFrontBytes packed.size)

def verifyCompactFast (shape : VShape) (decision : ByteArray → List NV → Bool)
    (vk c : Digest) (packed : Proof) : OProg Bool :=
  match expandFrontFast packed with
  | none => .ret false
  | some front => verifyWithFast shape decision vk c front (packed.extract shortFrontBytes packed.size)

end Multiproof.SmallCaps
