import PackedBundle0078
import PackedBundle0098
import PackedBundle0123

set_option maxHeartbeats 1500000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Multiproof.TruncatedMerkle

attribute [local irreducible] trimDigest

theorem xWin_eq_win (q : ByteArray) (k : Nat) : xWin q k = win q k := rfl

private theorem path_tail (L : Log) (A : Option (ByteArray × Digest)) (n p : Nat)
    (h : ∀ v, followPath L true n p v = Scheme.descendInner L n v p) :
    (A.bind (fun e => if e.1.size = 64 then
      some (trimDigest (if p / 2^n % 2 = 0 then xWin e.1 0 else xWin e.1 32)) else none)).bind
        (followPath L true n p) =
    A.bind (fun e => if e.1.size = 64 then Scheme.descendInner L n (Scheme.child e.1 (p / 2^n % 2)) p
      else none) := by
  rw [Option.bind_assoc]
  apply congrArg (fun f => A.bind f)
  funext e
  by_cases he : e.1.size = 64
  · simp only [he, if_true, Option.bind_some, h, xWin_eq_win, Scheme.child]
  · simp only [he, if_false, Option.bind_none]

theorem followPath_inner (L : Log) : ∀ (n : Nat) (v : Digest) (p : Nat),
    followPath L true n p v = Scheme.descendInner L n v p
  | 0, _, _ => rfl
  | n+1, v, p => by
    rw [followPath, readStep, Scheme.descendInner]
    change ((Scheme.findProjected L v).bind _).bind _ = _
    apply path_tail
    intro d
    exact followPath_inner L n d p

theorem followPath_root (L : Log) (n : Nat) (v : Digest) (p : Nat) :
    followPath L false n p v = Scheme.descend L n v p := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [followPath, readStep, Scheme.descend]
    change ((Scheme.findA L v).bind _).bind _ = _
    exact path_tail L _ n p (fun d => followPath_inner L n d p)

end Lvm6.X
