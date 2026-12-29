import Lvm6Inner4Q

namespace Packed674.Unified
open Lvm Lvm.QSig Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm6 Lvm6.Q
set_option autoImplicit false

/-- All addresses are fixed by the public schedule. No indirect reads or
    padding entries are needed to check the length and four digest words. -/
def directEntry (flag : Nat) (e : Nat × Nat × Nat) : BM Unit := do
  assertEqK (kc e.1) (kOf e.2.2) (kc flag)
  let _ ← seqAll ((List.range 4).map fun i =>
    assertEq (kc (e.1 + 1 + i)) (kc (e.2.1 + i)) (kc flag))
  pure ()

def directTable (P : List PE6) (lay : Layout6) : BM (List Unit) :=
  seqAll ((qltEntries6F P lay).map (directEntry lay.fg))

/-- The conclusion is the one used from qlt_entry6. -/
theorem directTable_spec {c : Ctx} {M : Mem} {P : List PE6} {lay : Layout6} {p : Ptr}
    (h : Ok c M (directTable P lay) p) (hg : M.k lay.fg = 1)
    {e : Nat × Nat × Nat} (he : e ∈ qltEntries6 P lay) :
    M.k e.1 = kOf e.2.2 ∧ ∀ l < 4, M.k (e.1 + 1 + l) = M.k (e.2.1 + l) := by
  unfold directTable at h
  rw [qltEntries6F_eq] at h
  obtain ⟨q,hq⟩ := ok_seqAll _ _ h _ (List.mem_map.mpr ⟨e,he,rfl⟩)
  unfold directEntry at hq
  obtain ⟨_,hk,hrest⟩ := ok_bind hq
  refine ⟨assertEqK_spec' hk hg,?_⟩
  intro l hl
  obtain ⟨_,hs,_⟩ := ok_bind hrest
  obtain ⟨_,hi⟩ := ok_seqAll _ _ hs _ (List.mem_map.mpr ⟨l,List.mem_range.mpr hl,rfl⟩)
  exact assertEqKK_spec hi.1 hi.2 hg

end Packed674.Unified
