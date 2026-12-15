-- H19 two-copy read proof. Based on Lvm6PhBTabRead (#229) and T24HBus (#140).
import Lvm6PhBSpecTy
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000
namespace Lvm6.H19.Copies
open RecursionFast Lvm Lvm.Loop Lvm.Typed Lvm.Loop.Build Lvm.Har LeanVM.Protocol LeanVM.Parameters
open Lvm6.Node.R14 Lvm6.Node.Mb Lvm6.Node.Dep Lvm6.Ty
open Lvm6.H19.Terminal Lvm6.H19.Deploy
open Lvm6.Ty.TInst6 (comCell)
attribute [local irreducible] capTaus24 seedBlocks24

def readAt (l : Lay) (t τ y : ℕ) :=
  2^τ * (relocated t (alignW (mbPar24 l) τ y) / 2^τ)

-- Statement in the physical coordinates of the two-copy terminal heap.
def Reads (l : Lay) (q : Stack) : Prop :=
  ∀ t < 2, ∀ k (hk : k < capTaus24.length), ∀ x < 2^capTaus24[k],
    ∃ i, ∃ hi : i < seedBlocks24.length, ∃ y < 2^mbBlk6,
      q (readAt l t capTaus24[k] (pairFst (copyWords24 l) k) + x) =
        FK.toBF64 (FK.x ^ (sbC + 2^mbBlk6 * seedBlocks24[i] + 1*y)) ∧
      q (readAt l t capTaus24[k] (pairSnd (copyWords24 l) k) + x) =
        q (stream t + (2^mbBlk6 * seedBlocks24[i] + y))

theorem logical_row {l : Lay} {t τ y j : ℕ} (q : Stack)
    (h : rowCheck t (alignW (mbPar24 l) τ y) (2^τ) = true) (hj : j < 2^τ) :
    comCell L6 (toPair24 (view page t q)).1 (toPair24 (view page t q)).2 false
      (alignW (mbPar24 l) τ y + j) = q (readAt l t τ y + j) := by
  obtain ⟨⟨_, hb, ha, _⟩, hs⟩ := row_ok h
  have hd := Nat.dvd_of_mod_eq_zero ha
  rw [comCell_main24 _ (by omega), view, hs j hj, readAt, Nat.mul_div_cancel' hd]
  rfl

theorem logical_seed (t : ℕ) (q : Stack) {i y : ℕ} (hi : i < seedBlocks24.length) (hy : y < 2^mbBlk6) :
    comCell L6 (toPair24 (view page t q)).1 (toPair24 (view page t q)).2 false
      (streamIdx24 (2^mbBlk6 * seedBlocks24[i]) + y) = q (stream t + (2^mbBlk6 * seedBlocks24[i] + y)) := by
  have hs : seedBlocks24[i] < 4352 :=
    of_decide_eq_true (List.all_eq_true.mp seeds_in_trace _ (List.getElem_mem hi))
  have ht : 2^mbBlk6 * seedBlocks24[i] + y < 69632 := by simp only [mbBlk6] at hy ⊢; omega
  have e : streamIdx24 (2^mbBlk6 * seedBlocks24[i]) + y = recOff24 + (2^mbBlk6 * seedBlocks24[i] + y) :=
    by unfold streamIdx24; omega
  rw [e, comCell_main24 _ (by unfold recOff24; omega), view, trace_addr page t _ ht]
  rfl

theorem physical_to_copy {l : Lay} {q : Stack} (h : hotOK l = true) (hr : Reads l q)
    {t : ℕ} (ht : t < 2) :
    PointerCopy (mbPar24 l) (pairFst (copyWords24 l)) (pairSnd (copyWords24 l)) (view page t q) := by
  intro k hk x hx
  obtain ⟨i, hi, y, hy, ha, hv⟩ := hr t ht k hk x hx
  obtain ⟨a, v⟩ := pair_ok l h ht hk
  refine ⟨i,hi,y,hy,?_,?_⟩
  · rw [logical_row q a hx]; exact ha
  · rw [logical_row q v hx, logical_seed t q hi hy]; exact hv

open Lvm6.PhBTab (PtrB pos pos_fit pos_actual heights19 comCellG_pair)
attribute [local irreducible] actual PhBTab.positionsOf

theorem ptr_reads {d : Payload} (ho : actual = some d) (hh : hotOK d.lay = true)
    {q : Stack} (hp : PtrB (PhB.toPairBS q)) : Reads d.lay q := by
  unfold PtrB PhB.toPairBS at hp
  rw [← heights19] at hp
  intro t ht k hk x hx
  obtain ⟨i,hi,y,hy,ha,hv⟩ := hp t ht k hk x hx
  have hτ : capTaus24[k] ≤ 6 := of_decide_eq_true
    (List.all_eq_true.mp mbGeometry24.2.2.2.1 _ (List.getElem_mem hk))
  have fit (v : Bool) := pos_fit v k ht hτ
  have fits (v : Bool) : pos v t capTaus24[k] k + x < 2^23 :=
    lt_of_lt_of_le (Nat.add_lt_add_left hx _) (fit v)
  have hs : seedBlocks24[i] < 4352 :=
    of_decide_eq_true (List.all_eq_true.mp seeds_in_trace _ (List.getElem_mem hi))
  have hw : 2^mbBlk6 * seedBlocks24[i] + y < 69632 := by simp only [mbBlk6] at hy ⊢; omega
  have tr : NodeB.stB t (2^mbBlk6 * seedBlocks24[i] + y) =
      stream t + (2^mbBlk6 * seedBlocks24[i] + y) := by
    rw [NodeB.stB, ite_eq_left (by omega)]
    unfold SPB.streamSlotB stream
    split <;> omega
  have hsl := NodeB.stB_lt ht (show 2^mbBlk6 * seedBlocks24[i] + y < 2^18 by omega)
  rw [comCellG_pair q (fits false)] at ha
  rw [comCellG_pair q (fits true), comCellG_pair q hsl, tr] at hv
  have matchPos (v : Bool) : pos v t capTaus24[k] k =
      readAt d.lay t capTaus24[k] (PhBTab.selected v k (copyWords24 d.lay)) := by
    have he := pos_actual actual d ho v ht hk hh
    change pos v t capTaus24[k] k = _ at he
    rw [he, readAt]
    symm
    apply Nat.mul_div_cancel'
    apply Nat.dvd_of_mod_eq_zero
    obtain ⟨a,b⟩ := pair_ok d.lay hh ht hk
    cases v
    · rw [PhBTab.selected_false_eq]
      exact (row_ok a).1.2.2.1
    · rw [PhBTab.selected_true_eq]
      exact (row_ok b).1.2.2.1
  rw [matchPos false, PhBTab.selected_false_eq] at ha
  rw [matchPos true, PhBTab.selected_true_eq] at hv
  exact ⟨i,hi,y,hy,ha,hv⟩

theorem both_copies {d : Payload} (ho : actual = some d) (hg : baseOK d = true)
    (hh : hotOK d.lay = true)
    (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (pB : List E2) (q : Stack)
    (tabs : List Lvm.M3.Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ PhB.LB.μ)
    (hw : PhB.TGoodB d.ti pwA pwB tabs hτ pB (PhB.toPairBS q)) :
    ∀ t < 2, OkAt (ctxOf d.ti.Q)
      (Lvm6.Node.memTi d.ti L6 (PhB.pwOfB d.ti pwA pwB pB t) (toPair24 (view page t q)))
      (famQ24 d.lay d.ti.mbT) ⟨nK,0⟩ := by
  intro t ht
  have hwire := hw.1 t ht
  unfold PhB.zzB PhB.pOfB PhB.viewB at hwire
  have he : view page t (PhB.sOfB (PhB.toPairBS q)) = view page t q := view_sOfB page ht q
  rw [he] at hwire
  exact view_rows d.lay d.pt (Bool.and_eq_true_iff.mp hg).2 _ q t hwire
    (physical_to_copy hh (ptr_reads ho hh hw.2) ht)

#print axioms ptr_reads
#print axioms both_copies
end Lvm6.H19.Copies
