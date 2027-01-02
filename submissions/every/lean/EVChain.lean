import SmallCapsDense2
import Lvm6XChain
open Lvm6 Lvm6.V Lvm6.X Lvm6.PQ2Params17 Multiproof.SmallCaps2
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000
namespace EvChain
def msgs2 := (0, Lvm6.hdrLen P17) :: msgsAux levsPQ2 itsPQ2 (Lvm6.hdrLen P17) 0
def msg2 (p : Nat) := msgs2.getD (p-1) (0,0)
def nCh2 := msgs2.length+1
theorem contig : contigAux itsPQ2 0 = true := by decide +kernel
def localOffset2 (off : Nat) : Nat :=
  if off < 49752 then off
  else if off < 106664 then off - 55200
  else if off < 143864 then off - 89056
  else off - 102112

/-- The raw word of front word `j` at stage 2. -/
def layoutWord2 (j : Nat) : Nat :=
  if j < 6219 then j
  else if j < 6433 then j + 6900
  else if j < 6851 then j + 11132
  else j + 12764

def allowedMsg2 (m : Nat × Nat) : Prop :=
  m.2 = 0 ∨ (m.1 % 8 = 0 ∧ m.2 % 8 = 0 ∧
    ((m.1+m.2 ≤ 49752) ∨
      (104952 ≤ m.1 ∧ m.1+m.2 ≤ 106664) ∨
      (140520 ≤ m.1 ∧ m.1+m.2 ≤ 143864) ∨
      (156920 ≤ m.1 ∧ m.1+m.2 ≤ 156920)))

instance (m : Nat × Nat) : Decidable (allowedMsg2 m) := by
  unfold allowedMsg2
  infer_instance

-- M-hr: the messages' check and their count in one kernel evaluation of `msgs2` (`nCh2_eq` reads the count).
theorem msgs2_checks : msgs2.all (fun m => decide (allowedMsg2 m)) = true ∧ msgs2.length = 1105 := by
  decide +kernel

/-- **Every stage-2 message lies in a region the compact front keeps.** -/
theorem msgs2_kept : msgs2.all (fun m => decide (allowedMsg2 m)) = true :=
  msgs2_checks.1

theorem layoutWord2_local {m : Nat × Nat} (kept : allowedMsg2 m) (nonzero : m.2 ≠ 0)
    {j : Nat} (hj : j < m.2/8) :
    localOffset2 m.1 % 8 = 0 ∧ localOffset2 m.1/8+j < 6851 ∧
    layoutWord2 (localOffset2 m.1/8+j) = m.1/8+j := by
  obtain ⟨ha, hl, ranges⟩ := kept.resolve_left nonzero
  rcases ranges with h | h | h | h
  · have h₁ : m.1 < 49752 := by omega
    have h₂ : m.1 / 8+j < 6219 := by omega
    simp [localOffset2, h₁, layoutWord2, h₂, ha]
    omega
  · have a : ¬ m.1 < 49752 := by omega
    have b : m.1 < 106664 := by omega
    have x : ¬ (m.1-55200)/8+j < 6219 := by omega
    have y : (m.1-55200)/8+j < 6433 := by omega
    simp [localOffset2, a, b, layoutWord2, x, y]
    omega
  · have a : ¬ m.1 < 49752 := by omega
    have b : ¬ m.1 < 106664 := by omega
    have c : m.1 < 143864 := by omega
    have x : ¬ (m.1-89056)/8+j < 6219 := by omega
    have y : ¬ (m.1-89056)/8+j < 6433 := by omega
    have z : (m.1-89056)/8+j < 6851 := by omega
    simp [localOffset2, a, b, c, layoutWord2, x, y, z]
    omega
  · omega

def compactMsg2 (p : Nat) : Nat × Nat :=
  let m := msg2 p
  (if m.2 = 0 then 0 else localOffset2 m.1, m.2)
def chainCut2 : Nat := 1106
def ckTl2 := 32+(compactMsg2 (ckChain2+1)).2
def ckOff2 := 5+(compactMsg2 (ckChain2+1)).1/8
theorem counts : nCh2 = chainCut2 ∧ ckTl2 = 104 ∧ ckOff2 = 6133 := by
  decide +kernel
end EvChain
