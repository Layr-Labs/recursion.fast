import Lvm6PhBSp

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters Lvm6.SPB Lvm6.KsH

/-- The first 256 rows in the signature band of each child start independent sponges. -/
def freshRow (child i : ℕ) : ℕ := 4096 * child + 3072 + i

/-- Physical message address in the inherited stack. -/
def messageAddr (child i lane : ℕ) : ℕ := 2048 * (928 + lane) + 1024 * child + i

/-- Address of the same word in the input checkpoint. -/
def inputAddr (child i lane : ℕ) : ℕ := 8192 * lane + freshRow child i

theorem fresh_not_cont {child i : ℕ} (hc : child < 2) (hi : i < 256) :
    freshRow child i ∉ contRowsB := by
  rw [mem_contRowsB]
  unfold freshRow
  omega

/-- In a linked logical stack the 8,704 omitted message words have a second source. -/
theorem linked_message {q : Stack} (link : LinkRelB q) {child i lane : ℕ}
    (hc : child < 2) (hi : i < 256) (hl : lane < 17) :
    q (messageAddr child i lane) = q (inputAddr child i lane) := by
  have bounds : freshRow child i < 2^13 := by unfold freshRow; omega
  have half : freshRow child i / 4096 = child := by unfold freshRow; omega
  have row : freshRow child i % 4096 = 3072+i := by unfold freshRow; omega
  have e := link (freshRow child i) bounds lane (by omega)
  rw [ite_eq_right (fresh_not_cont hc hi), ite_eq_left hl, zero_add] at e
  simp only [spOfB, msgH, Lvm.KG.ksSplitN, Nat.reducePow, Nat.reduceSub, row,
    half, show ¬3072+i < 3072 by omega, ite_false, xOfB] at e
  unfold messageAddr inputAddr
  rw [show 8192*lane + freshRow child i = freshRow child i + 8192*lane by omega, e]
  apply congrArg q
  omega

/-- Read the logically retained X words through the corresponding input checkpoint. -/
def messageSource (a : ℕ) : ℕ :=
  if 2048*928 ≤ a ∧ a < 2048*945 ∧ a % 1024 < 256 then
    inputAddr (a / 1024 % 2) (a % 1024) (a / 2048 - 928)
  else a

theorem source_message {child i lane : ℕ} (hc : child < 2) (hi : i < 256) (hl : lane < 17) :
    messageSource (messageAddr child i lane) = inputAddr child i lane := by
  unfold messageSource messageAddr
  split_ifs with h
  · unfold inputAddr freshRow
    omega
  · omega

theorem source_input {child i lane : ℕ} (hc : child < 2) (hi : i < 256) (hl : lane < 17) :
    messageSource (inputAddr child i lane) = inputAddr child i lane := by
  unfold messageSource inputAddr freshRow
  split_ifs <;> omega

/-- On an arbitrary physical witness, reads of both copies give the same restored word. -/
theorem restored_message (physical : Stack) {child i lane : ℕ}
    (hc : child < 2) (hi : i < 256) (hl : lane < 17) :
    (physical ∘ messageSource) (messageAddr child i lane) =
      (physical ∘ messageSource) (inputAddr child i lane) := by
  simp only [Function.comp_apply, source_message hc hi hl, source_input hc hi hl]

/-- Restoring this subcube represents the same logical stack on any linked witness. -/
theorem source_preserves {q : Stack} (link : LinkRelB q) (a : ℕ) :
    q (messageSource a) = q a := by
  unfold messageSource
  split_ifs with h
  · have hc : a/1024%2 < 2 := Nat.mod_lt _ (by decide)
    have hl : a/2048 - 928 < 17 := by omega
    rw [← linked_message link hc h.2.2 hl]
    congr 1
    unfold messageAddr
    omega
  · rfl

/-- Slot 37 holds the logical result pages whose physical cells are X prefixes in slot 29. -/
def childAddr (a : ℕ) : ℕ :=
  if 37*65536 ≤ a ∧ a < 37*65536+17*2048 ∧ a%1024 < 256 then a-8*65536
  else messageSource a

def childStack (q : Stack) : Stack := q ∘ childAddr

end Lvm6.KBB.Four
