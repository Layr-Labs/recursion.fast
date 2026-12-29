import Std

/- A layer is a little-endian natural with exactly ceil(sum widths / 8)
   bytes. Each field is already projected to its retained bits. The empty
   suffix must decode to zero, including any padding in the last byte. -/
namespace BitLabels

def pack : List Nat → List Nat → Option Nat
  | [], [] => some 0
  | w :: ws, v :: vs =>
    if v < 2 ^ w then (pack ws vs).map (fun tail => v + 2 ^ w * tail)
    else none
  | _, _ => none

def read : List Nat → Nat → Option (List Nat)
  | [], n => if n = 0 then some [] else none
  | w :: ws, n => (read ws (n / 2 ^ w)).map (fun vs => n % 2 ^ w :: vs)

theorem read_pack {ws vs : List Nat} {n : Nat} (h : pack ws vs = some n) :
    read ws n = some vs := by
  induction ws generalizing vs n with
  | nil => cases vs <;> simp [pack] at h; subst n; rfl
  | cons w ws ih =>
    cases vs with
    | nil => simp [pack] at h
    | cons v vs =>
      simp only [pack] at h
      split at h
      · rename_i hv
        cases e : pack ws vs with
        | none => simp [e] at h
        | some t =>
          simp [e] at h
          subst n
          rw [read, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
              Nat.div_eq_of_lt hv, Nat.zero_add, ih e, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hv]
          rfl
      · contradiction

theorem pack_read {ws vs : List Nat} {n : Nat} (h : read ws n = some vs) :
    pack ws vs = some n := by
  induction ws generalizing vs n with
  | nil =>
    simp only [read] at h
    split at h
    · rename_i hn
      subst n
      cases h
      rfl
    · contradiction
  | cons w ws ih =>
    rw [read] at h
    cases e : read ws (n / 2 ^ w) with
    | none => simp [e] at h
    | some tail =>
      simp [e] at h
      subst vs
      rw [pack, ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos w)), ih e, Option.map_some,
          Nat.mod_add_div]

def decode (ws : List Nat) (bytes n : Nat) :=
  if bytes = (ws.sum + 7) / 8 then read ws n else none

theorem canonical {ws vs : List Nat} {bytes n : Nat} :
    decode ws bytes n = some vs ↔ bytes = (ws.sum + 7) / 8 ∧ pack ws vs = some n := by
  unfold decode
  split
  · rename_i h
    exact ⟨fun r => ⟨h,pack_read r⟩, fun s => read_pack s.2⟩
  · simp_all

end BitLabels

namespace BitLabels

structure Layer where
  height : Nat
  draws : Nat
  allowance : Nat
  ticket : Nat

def layers : List Layer :=
  [⟨24,15,112020,4902385640642⟩, ⟨22,12,8120,5553547296460⟩, ⟨22,9,770,4780808441939⟩]

def shortOK (bank : Nat) (l : Layer) (r b : Nat) : Bool :=
  let a := l.allowance
  decide (1895 * 2^238 * ((a + 2^r)^l.draws - a^l.draws) ≤ bank * 2^b * a^l.draws ∧
    (33 * 2^51 * l.ticket + 4440) * 2^139 ≤ (1895 - bank) * 2^b)

-- The 248-bit case uses the separate top-band bound.
def valid (bank : Nat) (rows : List (List Nat)) : Bool :=
  rows.length == layers.length && (layers.zip rows).all fun (l, row) =>
    row.length == l.height && row.zipIdx.all fun (b,r) =>
      229 ≤ b && b ≤ 248 && (b == 248 || shortOK bank l r b) && !shortOK bank l r (b-1)

def widths1841 : List (List Nat) :=
  [[232, 232, 232, 232, 232, 232, 232, 233, 234, 235, 236, 237, 238, 239, 241, 244, 248, 248, 248, 248, 248, 248, 248, 248],
   [232, 232, 232, 232, 233, 234, 235, 236, 237, 239, 240, 242, 246, 248, 248, 248, 248, 248, 248, 248, 248, 248],
   [232, 233, 234, 235, 236, 237, 239, 240, 242, 245, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248]]

theorem valid1841 : valid 1841 widths1841 = true := by decide +kernel

def widths1583 : List (List Nat) :=
  [[229, 229, 229, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 240, 242, 244, 248, 248, 248, 248, 248, 248, 248, 248],
   [230, 230, 231, 232, 233, 234, 235, 236, 238, 239, 240, 243, 246, 248, 248, 248, 248, 248, 248, 248, 248, 248],
   [232, 233, 234, 235, 236, 238, 239, 240, 242, 245, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248]]

theorem valid1583 : valid 1583 widths1583 = true := by decide +kernel

def widths1600 : List (List Nat) :=
  [[229, 229, 229, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 240, 241, 244, 248, 248, 248, 248, 248, 248, 248, 248],
   [230, 230, 231, 232, 233, 234, 235, 236, 238, 239, 240, 243, 246, 248, 248, 248, 248, 248, 248, 248, 248, 248],
   [232, 233, 234, 235, 236, 238, 239, 240, 242, 245, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248]]

theorem valid1600 : valid 1600 widths1600 = true := by decide +kernel

/-- Tighter Merkle label widths certified by the linear-ramp capped birthday bank
    with per-depth bank/retroactive budget splitting (`bankUnits + retroUnits = 1895`).
    Every width stays in `227..248`, reusing existing `0x80..0xBF` 1-bit tags. -/
def widthsCapped : List (List Nat) :=
  [[227, 227, 227, 227, 227, 228, 228, 230, 232, 234, 236, 237, 238, 239, 241, 244, 248, 248, 248, 248, 248, 248, 248, 248],
   [228, 227, 228, 229, 231, 233, 235, 237, 237, 239, 240, 242, 246, 248, 248, 248, 248, 248, 248, 248, 248, 248],
   [230, 231, 232, 236, 236, 237, 239, 240, 242, 245, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248]]

/-- Per-depth retroactive unit allocation (`retroShare t r ∈ [0, 1895]`). -/
def retroShareTable : List (List Nat) :=
  [[1178, 1178, 1178, 1178, 1178, 589, 589, 148, 37, 10, 3, 2, 1, 1, 1, 1],
   [667, 1334, 667, 334, 84, 21, 6, 2, 2, 1, 1, 1, 1, 0, 0, 0],
   [144, 72, 36, 3, 3, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]]

/-- Per-depth linear-ramp node saturation cap `K` (`0` = uncapped, `> 0` = capped at `K`). -/
def capKTable : List (List Nat) :=
  [[0, 705 * 2^110, 701 * 2^109, 688 * 2^108, 629 * 2^107, 560 * 2^108,
    859 * 2^106, 745 * 2^107, 746 * 2^108, 742 * 2^109, 0, 0, 0, 0, 0, 0],
   [871 * 2^109, 537 * 2^106, 998 * 2^106, 641 * 2^107, 676 * 2^108,
    746 * 2^109, 769 * 2^110, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [601 * 2^109, 535 * 2^109, 690 * 2^108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def retroShare (t r : Nat) : Nat :=
  (retroShareTable.getD t []).getD r 0

def capK (t r : Nat) : Nat :=
  (capKTable.getD t []).getD r 0

end BitLabels
