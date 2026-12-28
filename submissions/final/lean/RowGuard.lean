import RowPermutation

namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm Lvm.E2V Lvm.E2T Lvm6 Lvm6.Ty Lvm.Typed Lvm.Loop Lvm6.V
open Packed674.Compact Packed674.Shared
set_option autoImplicit false

def unpackEntry (e : Entry) : EntT :=
  ⟨e.2 % 4,e.2 / 4 % 1048576,e.2 / 4194304,e.1⟩

theorem unpack_key (e : EntT) (ho : e.o < 4) (hx : e.x < 2^xVars) :
    unpackEntry (keyE e) = e := by
  change e.x < 1048576 at hx
  simp only [unpackEntry,keyE,Ty.EntT.idxE]
  change EntT.mk ((e.o+4*(e.x+1048576*e.y))%4)
    ((e.o+4*(e.x+1048576*e.y))/4%1048576) ((e.o+4*(e.x+1048576*e.y))/4194304) e.c = e
  cases e
  congr <;> simp only at * <;> omega

def rowGuard (a : Array Entry) := a.all (fun e => decide (e.2 / 4 % 1048576 < 524288))

def affected (e : EntT) := decide (redirect e.y ≠ e.y)

def corrections (a : Array Entry) : List EntT :=
  ((a.filter (fun e => affected (unpackEntry e))).map unpackEntry).toList

variable (Q : Program) (ly : Lay) (ok : ly.Ok Q)
include ok

theorem unpack_all :
    ((Compact.rows Q ly).toList.map unpackEntry).Perm (Matrix.substitute columns (entsE Q ly)) := by
  have p := (rows_perm Q ly ok).map unpackEntry
  rw [List.map_map] at p
  refine p.trans (List.Perm.of_eq ?_)
  conv_rhs => rw [← List.map_id (l := Matrix.substitute columns (entsE Q ly))]
  apply List.map_congr_left
  intro e he
  have h := Matrix.substitute_fit columns columns_fit Q ly ok e he
  exact unpack_key e h.1 h.2.1

theorem low_checked (h : rowGuard (Compact.rows Q ly) = true) :
    ∀ e ∈ Matrix.substitute columns (entsE Q ly), e.x < 524288 := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((unpack_all Q ly ok).mem_iff.mpr he)
  simp only [rowGuard,Array.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
  exact h i (by simpa using hi)

theorem corrections_perm :
    (corrections (Compact.rows Q ly)).Perm ((Matrix.substitute columns (entsE Q ly)).filter affected) := by
  have p := (unpack_all Q ly ok).filter affected
  simpa only [corrections,Array.toList_map,Array.toList_filter,List.filter_map,Function.comp_def] using p

end Packed674.Columns14.Internal
