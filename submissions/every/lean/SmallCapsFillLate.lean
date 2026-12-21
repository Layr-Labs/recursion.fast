import SmallCapsFillSources
import SmallCapsCheckpointChain

/-!
# The fill reads nothing before the checkpoint and nothing of the tail

A compact proof carries neither the chain answers up to position `ckChain` nor the derived front
words below `fillHi`, and neither the answers from position `chainCut` on nor the tail's words (raw
bytes from 177912 on, front bytes from `tailLo` on). Every source the fill requests (the sources
of `reqs` among the opening's events `fillSources`; the tail's own events are not requested) is a
draw after `ckChain` and in front of `chainCut`, or a read from raw byte `fillHi` on that ends in
front of the tail (`fillSources_late`), so every copy of the fill block is (`fillTab_late`), and a
draw's cell is filled from the answers the front holds (`req_smp_late`, the
twin of `req_smp` for a front that holds the answers after `ckChain` and in front of `chainCut`
only).
-/

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X

/-- A source of the opening is behind the checkpoint and in front of the tail: a draw after
position `ckChain` and in front of `chainCut`, a 16-byte read from raw byte `fillHi` on that ends
in front of raw byte 177912 (the tail). -/
def sourceLate : Src → Bool
  | .rd off 16 => decide (fillHi ≤ off ∧ off+16 ≤ 177912)
  | .smp p => decide (ckChain < p ∧ p < chainCut)
  | _ => true

/-- Every source the fill requests is behind the checkpoint and in front of the tail. (The
opening's events from `chainCut` on, the tail's reads and draws, are sources of no request.) -/
theorem fillSources_late :
    reqs.all (fun r => sourceLate (fillSources.getD (r.1-5412) default)) = true := by
  decide +kernel

/-- A copy of the fill block is behind the checkpoint and in front of the tail: its source is a
chain answer after position `ckChain` and in front of `chainCut`, or a proof word from raw byte
`fillHi` on that ends in front of raw byte 176136. -/
def fillLate (e : Bool × Nat × Nat) : Bool :=
  if e.1 then decide (ansB + 4*(ckChain+1) ≤ e.2.1 ∧ e.2.1 < ansB + 4*chainCut)
  else decide (fillHi ≤ 8*(e.2.1-5) ∧ 8*(e.2.1-5)+8 ≤ 177912)

section Copies

attribute [local irreducible] fillSources reqs fillTab

/-- **The fill reads nothing before the checkpoint and nothing of the tail.** -/
theorem fillTab_late : fillTab.all fillLate = true := by
  rw [fillTab_memo,List.all_eq_true]
  intro entry h
  obtain ⟨r,hr,belongs⟩ := List.mem_flatMap.mp h
  have check := List.all_eq_true.mp fill_ok.2.2.1 r hr
  have above := of_decide_eq_true (List.all_eq_true.mp reqs_ge r hr)
  unfold reqOK at check
  rw [getD_eq_getD_drop _ _ above,fillSources_eq] at check
  have late : sourceLate (fillSources.getD (r.1-5412) default) = true :=
    List.all_eq_true.mp fillSources_late r hr
  generalize fillSources.getD (r.1-5412) default = src at check belongs late
  cases src with
  | cap | opn => simp [cpOf] at belongs
  | smp p =>
    simp only [sourceLate,decide_eq_true_eq] at late
    simp only [cpOf,List.mem_cons,List.not_mem_nil,or_false] at belongs
    rcases belongs with rfl|rfl <;> simp only [fillLate,if_true,decide_eq_true_eq] <;> omega
  | rd off width =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at check
    have widthEq := check.1.1
    have aligned := check.1.2
    subst width
    simp only [sourceLate,decide_eq_true_eq] at late
    simp only [cpOf,List.mem_cons,List.not_mem_nil,or_false] at belongs
    rcases belongs with rfl|rfl <;>
      simp only [fillLate,Bool.false_eq_true,if_false,decide_eq_true_eq] <;> omega

end Copies

section Draws

open Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E E2 e2OfE)

/-- `req_smp` for a front that holds only the chain answers after `ckChain` and in front of
`chainCut`: every draw the fill copies is one of them (`fillTab_late`). -/
theorem req_smp_late {I : Array Word} {Mf M : Mem} {S : Scheme} {π : Proof} {L : Log}
    {h : List Ev} (hf : List.Forall₂ (EvSrc S P17 π L) srcsD h)
    (hfill : ∀ e ∈ fillTab, rd M e.2.2 = cpV I Mf e)
    (hch : ∀ p, ckChain < p → p < chainCut → ∀ a, fmAns (fsQ6 P17 π) zeroDL L p = some a → ∀ m < 4,
      rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : ℕ} (hr : (n, dst) ∈ reqs) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    Lvm6.X.rdE2 M dst = e2OfE cc := by
  have hev := ev_at hf he
  have hok := List.all_eq_true.1 fill_ok.2.2.1 _ hr
  unfold reqOK at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (srcsD.getD n default) dst, e ∈ fillTab := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcsD.getD n default with
  | smp p =>
    intro hev hok hmem
    obtain ⟨a, ha, rfl⟩ := hev
    simp only [decide_eq_true_eq] at hok
    have m0 := hmem (true, ansB + 4 * p, dst) (by simp [cpOf])
    have late := List.all_eq_true.mp fillTab_late _ m0
    simp only [fillLate, if_true, decide_eq_true_eq] at late
    have after : ckChain < p := by omega
    have before : p < chainCut := by omega
    have w0 := hfill _ m0
    have w1 := hfill _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, if_true] at w0 w1
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [w0, w1]
    have c0 := hch p after before a ha 0 (by norm_num)
    have c1 := hch p after before a ha 1 (by norm_num)
    rw [Nat.add_zero] at c0
    rw [c0, c1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
    rfl
  | rd off w => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

end Draws

end Multiproof.SmallCaps
