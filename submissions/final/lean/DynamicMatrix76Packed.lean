import DynamicMatrix76Fast
namespace Trial.Entry.DynamicMatrix
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Inner4Ary
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open LeanVM.Parameters Packed674.Compact.Matrix Lvm6.PhB Packed674.Shared Lvm6.Ty
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
private theorem offset_mem {depth x j : Nat}
    (hx : x < 2^(2*depth+6)) (h : j ∈ routeOffsets depth x) : j ≤ 279 := by
  obtain ⟨k,hk,hj⟩ := List.mem_flatMap.mp h
  have eq : j = k := by simpa using hj
  subst j
  rcases List.mem_append.mp hk with hl|hr
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    omega
  · rw [List.mem_singleton] at hr
    rw [hr,capChunkOffset4,capChunkStride4,Nat.shiftRight_eq_div_pow]
    have small : x/2^(2*depth) < 64 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.mul_comm]
      rw [pow_add] at hx
      exact hx
    omega
private theorem bounded {o : Open4Q} {a : Array Nat} {d j : Nat}
    (hz : o.h = 2*d+6) (h : j ∈ (positions o a).toList.flatMap (routeOffsets d)) :
    j ≤ 279 := by
  obtain ⟨x,hx,hj⟩ := List.mem_flatMap.mp h
  apply offset_mem _ hj
  simp only [positions,Array.toList_map,List.mem_map] at hx
  obtain ⟨_,_,rfl⟩ := hx
  rw [hz]
  exact Nat.mod_lt _ (by positivity)
theorem offset_bound (a b : Array Nat) (i : Nat) :
    (values a b).offsets.getD i 0 ≤ 279 := by
  rw [Array.getD_eq_getD_getElem?]
  cases h : (values a b).offsets[i]? with
  | none => decide
  | some j =>
    have hm : j ∈ (values a b).offsets.toList := by
      rw [← Array.getElem?_toList] at h
      exact List.mem_of_getElem? h
    simp only [values,List.toList_toArray,List.mem_append] at hm
    rcases hm with ha|hb
    · exact bounded rfl ha
    · exact bounded rfl hb
def validGroup (h : Group) : Bool := h.o < 4 && h.x < 4096 && h.y < 32768
def validPatch (p : Patch) : Bool :=
  p.base.o < 4 && p.base.x < 524288 && p.base.y + 279 < 2097152 &&
  p.field < 3 && p.idx < (if p.field = 0 then 1756 else 11137)
def valid (t : Template) := t.groups.toList.all validGroup && t.patches.toList.all validPatch
theorem materialize_fits (a b : Array Nat) (p : Patch) (ok : validPatch p = true) :
    let e := materialize (values a b) p
    e.o < 4 ∧ e.x < 524288 ∧ e.y < 2097152 := by
  simp [validPatch] at ok
  have := offset_bound a b p.idx
  simp only [materialize,relocate]
  split_ifs <;> omega
theorem fits (t : Template) (ok : valid t = true) (a b : Array Nat) :
    Fits (entries76 t a b) := by
  simp only [valid,Bool.and_eq_true] at ok
  obtain ⟨good,patches⟩ := ok
  intro e he
  rcases List.mem_append.mp he with c|v
  · obtain ⟨h,hh,mem⟩ := List.mem_flatMap.mp c
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    have hg := List.all_eq_true.mp good h hh
    simp [validGroup] at hg
    change h.o < 4 ∧ _ < 1048576 ∧ _ < 2097152
    simp only [combine]
    omega
  · rcases List.mem_append.mp v with m|r
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
      obtain ⟨o,x,y⟩ := materialize_fits a b p (List.all_eq_true.mp patches p hp)
      exact ⟨o,lt_trans x (by decide),y⟩
    · exact product_fit e r
abbrev Packed := Nat × FK × FK
def packEntry (e : EntT) : Packed :=
  (e.o + 4*e.x + 4194304*e.y,e.c.re,e.c.im)
def unpackEntry (u : Packed) : EntT :=
  ⟨u.1%4,u.1/4%1048576,u.1/4194304,⟨u.2.1,u.2.2⟩⟩
theorem roundtrip (e : EntT) (ho : e.o < 4) (hx : e.x < 1048576) :
    unpackEntry (packEntry e) = e := by
  cases e
  simp only [unpackEntry,packEntry] at *
  congr 1 <;> omega
def patchWord (v : Values) (p : Patch) : Packed :=
  let w := packEntry p.base
  let c := v.coeff.getD p.idx 0
  if p.field = 0 then (w.1 + ((v.offsets.getD p.idx 0) <<< 22),w.2)
  else if p.field = 1 then (w.1,c,w.2.2)
  else (w.1,w.2.1,c)
def hide (e : EntT) : EntT := {e with y := relocate e.y}
theorem patch_eq (v : Values) (p : Patch) (ok : validPatch p = true) :
    hide (unpackEntry (patchWord v p)) = materialize v p := by
  simp [validPatch] at ok
  by_cases z : p.field = 0
  · have eq : patchWord v p = packEntry {p.base with y := p.base.y + v.offsets.getD p.idx 0} := by
      simp only [patchWord,packEntry,z,ite_true,Nat.shiftLeft_eq]
      congr 1; omega
    rw [eq,roundtrip {p.base with y := p.base.y + v.offsets.getD p.idx 0} ok.1.1.1.1 (lt_trans ok.1.1.1.2 (by decide))]
    simp [materialize,hide,z]
  · have e := roundtrip p.base ok.1.1.1.1 (lt_trans ok.1.1.1.2 (by decide))
    have eo := congrArg EntT.o e
    have ex := congrArg EntT.x e
    have ey := congrArg EntT.y e
    simp only [unpackEntry,packEntry] at eo ex ey
    by_cases q : p.field = 1
    · simp [patchWord,hide,unpackEntry,materialize,q,eo,ex,ey,packEntry]
    · have r : p.field = 2 := by omega
      simp [patchWord,hide,unpackEntry,materialize,r,eo,ex,ey,packEntry]
end Trial.Entry.DynamicMatrix
