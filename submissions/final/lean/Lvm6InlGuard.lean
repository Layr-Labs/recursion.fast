-- New for v4c R2 (2026-12-16): `inlGuardB`, the inline set's hygiene check at start-up (no proof depends on it).
import Lvm6NodeAsmChk
import LvmWiring

/-!
# `inlGuardB`: the words the inline set must not touch (v4c R2)

The soundness of inlining needs only `Lvm6.Inl.plan`'s checks (`relL_extendE`): the statement side reads every cell
through the extended words (`memTi = memOf lay zX`), so a word's other readers see its form's value. `inlGuardB`
is a separate start-up conjunct that rejects an inline set touching a word some non-entry reader or alias names,
computed from `Q`'s templates and the layout (not from a list):
* the operand words of every `readd` instance (`readd`'s address, at every iteration);
* the words of every alias target (`CSrc.alias`: a `readd` result cell shares its target's word);
* the operand words of every `loadE` result (`CSrc.load`, `K` and `E` results);
* the words of every auxiliary operand (`AOp.word`, `AOp.cell`), at every iteration;
* word `0` (`Lay.wordK` gives it to `loadE` results and to cells outside every region).

With no inline set it is `true` without work. No theorem uses it (`staticOk6_ok` drops it). The cells' words are read
through the start-up caches (`K.FL`: an owner by bisection, v4c R2 round 1) rather than `Lay.cellEnts`'s linear owner
search. Not covered (no reader needs it): general word aliasing (two cells on one word) other than `CSrc.alias`
targets, and named cells (`dstC`, `hdC`): their readers read the extended words like every other cell.
-/

set_option autoImplicit false

namespace Lvm6.Inl

open Lvm Lvm.Loop Lvm.Typed

/-- The inline set's words as flags (size: one past the largest). -/
def inlMark (inl : List (ℕ × ℕ × Bool)) : Array Bool :=
  inl.foldl (fun a it ↦ a.set! it.2.1 true)
    (Array.replicate (inl.foldl (fun m it ↦ max m (it.2.1 + 1)) 0) false)

/-- **No protected word is inlined** (`mk`: the inlined words' flags). -/
def protOkB (Q : Program) (lay : Lay) (mk : Array Bool) : Bool :=
  let F := K.FL.ofLay Q lay
  let free : ℕ → Bool := fun w ↦ !mk.getD w false
  let cellFree : Ty → ℕ → Bool := fun τ n ↦ (F.cellEntsF τ n 1).all fun p ↦ free p.1
  let loadFree : List ℕ → List CSrc → Bool := fun dims srcs ↦ srcs.all fun s ↦
    match s with
    | .load args => (List.range (2 ^ dims.sum)).all fun jf ↦
        args.all fun a ↦ cellFree a.ty (a.at (unflat dims jf))
    | .alias tgt => tgt.all fun t ↦ free (F.wordD .K t 0)
    | .slot _ => true
  free 0 &&
    (Q.blocks.all fun B ↦ B.tpl.all fun r ↦
      match r.op with
      | .readd _ _ => (List.range B.size).all fun jf ↦
          let a := r.args.getD 0 default
          cellFree a.ty (a.at (unflat B.dims jf))
      | _ => true) &&
    (lay.blocks.all fun B ↦ loadFree B.dims B.srcK && loadFree B.dims B.srcE) &&
    (lay.aux.all fun b ↦ b.rows.all fun r ↦ r.ops.all fun op ↦
      match op.2.1 with
      | .word base stride => (List.range (2 ^ b.l)).all fun j ↦ free (base + stride * j)
      | .cell a => (List.range (2 ^ b.l)).all fun j ↦ cellFree a.ty (a.at [j])
      | .one => true)

/-- **The inline set's hygiene check** (v4c R2; start-up only, no proof depends on it): no inlined word is a
protected word (`protOkB`). `true` for an empty set. -/
def inlGuardB (Q : Program) (lay : Lay) : Bool :=
  match lay.inl with
  | [] => true
  | inl => protOkB Q lay (inlMark inl)

end Lvm6.Inl
