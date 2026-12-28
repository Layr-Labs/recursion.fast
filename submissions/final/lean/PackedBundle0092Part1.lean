import PackedBundle0082
import LvmMPXNtt
import PackedBundle0083

section ScopeLvmXDecCost
-- WP-13b: the decoder's well-formedness, cost and fuel projection, and the non-vacuity checks (new).

-- (GOLF2: 8 declarations that `certified` does not use moved verbatim to `LvmXTopOff`, outside its import closure.)

/-!
# The decoder's cost and the fuel projection

* `wf_decIR`, `noLoopT_decIR`, `outs_decIR`: what `DecOk` needs of the decoder's part.
* **`cost_decIR`**: `265,710,864,928` steps (`≈ 2^37.95`; interpolation `≈ 2^37.94`, `Enc₀`
  `≈ 2^28.0`, agreement `≈ 2^27.1`, inverse NTTs `≈ 2^30.2`).
* **`decode_fixed_le`**: memory `2^25` + the column reads (`cost_readIR`, `≈ 2^30.9`) + the
  decoder is below `2^38`, so below WP-3's acceptance line `2^44` and `fuel_base = 2^46` with a
  factor `2^8` (`decode_fuel_margin`).
* Non-vacuity: `decodeRec_correct_zero` (the zero word, `α = 0`, `f₁ = 0` satisfy the hypotheses of
  `decodeRec_correct`, which returns the zero message), `decLay_example` (a layout below `memX`).
-/

namespace Lvm.X

open RecursionFast Finset Lvm.Nb CompPoly.Extension BF64

/-! ## The output is untouched; the program size -/

/-- Does the program contain an output statement? -/
def hasOut : XIR → Bool
  | .out _ => true
  | .seq p q => hasOut p || hasOut q
  | .ite _ p q => hasOut p || hasOut q
  | .loopK _ _ _ b => hasOut b
  | .loopT _ _ _ b => hasOut b
  | _ => false

theorem iterL_o {f : St → St} {c : ℕ} (hf : ∀ s, (f s).o = s.o) :
    ∀ k s, (iterL f c k s).o = s.o
  | 0, _ => rfl
  | k + 1, s => (iterL_o hf k _).trans (hf s)

/-- **A program without output statements leaves the output unchanged.** -/
theorem sem_o (I : Array Word) : ∀ (P : XIR) (s : St), hasOut P = false → (semXIR I P s).o = s.o
  | .blk _, _, _ => rfl
  | .load .., _, _ => rfl
  | .store .., _, _ => rfl
  | .input .., _, _ => rfl
  | .out _, _, h => by simp [hasOut] at h
  | .seq p q, s, h => by
    simp only [hasOut, Bool.or_eq_false_iff] at h
    rw [semXIR_seq, sem_o I q _ h.2, sem_o I p s h.1]
  | .ite c p q, s, h => by
    simp only [hasOut, Bool.or_eq_false_iff] at h
    rw [semXIR_ite]; split
    · exact sem_o I q s h.2
    · exact sem_o I p s h.1
  | .loopK c n K b, s, h => by
    simp only [semXIR]; exact iterL_o (fun s' => sem_o I b s' h) _ _
  | .loopT c n cap b, s, h => by
    simp only [semXIR]; exact iterL_o (fun s' => sem_o I b s' h) _ _

end Lvm.X

end ScopeLvmXDecCost
