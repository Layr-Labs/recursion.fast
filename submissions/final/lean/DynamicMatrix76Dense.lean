import DynamicMatrix76Symbolic
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def dense (e : Ent) : EntT :=
  ⟨e.o % 4,e.x,e.y,FE2.ofK e.c.c₀ * xPowT (e.o / 4)⟩
def active (es : List EntT) := es.filter fun e => e.c != 0
def Equivalent (es fs : List EntT) := (active es).Perm (active fs)
theorem table_active (es : List EntT) (z : Sparse.Memory) :
    Shared.table (active es) z = Shared.table es z := by
  funext k i
  induction es with
  | nil => rfl
  | cons e es ih =>
    change Shared.table (active es) z k i = _ at ih
    simp only [active,List.filter_cons] at *
    split
    · simp only [Shared.table,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
    · rename_i h
      have ez : e.c = 0 := by simpa using h
      simp only [Shared.table,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]; simp [cE,ez]
theorem Equivalent.table {es fs : List EntT} (h : Equivalent es fs) (z : Sparse.Memory) :
    Shared.table es z = Shared.table fs z := by
  rw [← table_active es,← table_active fs]
  funext k i
  exact (List.Perm.map _ h).sum_eq
private theorem split (e : Ent) :
    ((splitEnt e).filter fun f => decide (f.o < 4)) =
    if e.c.c₀ = 0 then [] else [dense e] := by
  have t : e.o % 4 < 4 := Nat.mod_lt _ (by decide)
  have f1 : ¬ e.o % 4 + 4 < 4 := by omega
  have f2 : ¬ e.o % 4 + 8 < 4 := by omega
  simp only [splitEnt,show List.range 3 = [0,1,2] from rfl, List.filterMap_cons,
    List.filterMap_nil,feCoord,beq_iff_eq]
  split_ifs <;> simp [dense,t,f1,f2]
def denseRows (q : Program) (ly : Lay) :=
  (Lvm.Typed.entsX q ly).map dense
theorem denseRows_equiv (q : Program) (ly : Lay) : Equivalent (denseRows q ly) (Ty.entsE q ly) := by
  unfold denseRows Ty.entsE Lvm.Typed.entsT Equivalent
  apply List.Perm.of_eq
  generalize Lvm.Typed.entsX q ly = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.flatMap_cons,List.filter_append,split]
    by_cases h : e.c.c₀ = 0
    · have h0 : (dense e).c = 0 := by simp [dense,h,show FE2.ofK 0 = 0 from rfl]
      simp only [active,List.filter_cons,h0,h,ite_true,List.nil_append] at *
      simpa using ih
    · rw [ite_eq_right h]
      unfold active at ih ⊢
      simp only [List.singleton_append,List.filter_cons,ih]
end Trial.Entry.DynamicMatrix.Child
