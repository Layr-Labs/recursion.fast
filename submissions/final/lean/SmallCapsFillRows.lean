import SmallCapsFillWord

set_option autoImplicit false
set_option maxRecDepth 1500

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6 Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open ShortFrontAligned (denseBase)

attribute [local irreducible] semXIR fillTab layeredFillTab cpsIR

theorem restoreRows {raw : Proof} {L : Log} {h : List Ev} {A B : Mem}
    (source : FrontReady A raw L)
    (comm : commits h = (List.range 3).map fun i =>
      (ht6 i,zp6 i+occ6 i,fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap6 raw i) p))
    (keep : ∀ y, regs ≤ y → 67108864 ≤ y → rd B y = rd A y) :
    RowsD B h := by
  unfold RowsD
  constructor
  · rw [comm,List.length_map,List.length_range]
  · intro i hi
    have q : (commits h).getD i default =
        (ht6 i,zp6 i+occ6 i,fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap6 raw i) p) := by
      rw [comm,List.getD_eq_getElem _ _ (by simpa only [List.length_map,List.length_range] using hi),
        List.getElem_map,List.getElem_range]
    rw [q]
    refine ⟨rfl,rfl,fun p t hz => ?_,fun p hp t ht => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa only [List.length_replicate] using hz),List.getD_replicate]
      simp [hz]
    · have high : 67108864 ≤ wB6 i := by
        rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> decide
      let a := wB6 i+occ6 i*p+t
      have hA : rdK B a = rdK A a := by
        unfold rdK
        rw [keep a (by change 256 ≤ _; unfold a; omega) (by unfold a; omega)]
      change rdK B a = _
      rw [hA,source.1 i hi p hp t ht,List.getD_append_right _ _ _ _ (by simp only [List.length_replicate]; omega),
        List.length_replicate,Nat.add_sub_cancel_left]

end Multiproof.SmallCaps
