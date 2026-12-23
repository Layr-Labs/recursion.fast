-- New for lvm6 (WP-V1, part 2): S's bridge `Stmt.hdrView_okV`: a header the scheme's check accepts
-- (`V.hdrOkWith` on its bytes, `u64At`/`digestAt`) has a well-formed view (`hdrView`, `rdU64`/`rdD`) whose
-- statement is `c` and whose key is `vk`.
import PackedBundle0183Part1
import PackedBundle0134Part1

/-!
# The header codec bridge

* `toNat_rdU64`: S's `rdU64 x o` is `Lvm.u64At` of the same bytes (`toNat_kOfBytes`, `toNat_laneAt`);
* `rdD_eq`: S's `rdD x o` is `Lvm.digestAt` of the same bytes;
* **`hdrView_okV`**: `Stmt.hdrView_okV` (S `5697db44`, `Lvm6Stmt`).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters Lvm.Replay

theorem toNat_rdU64 (x : List UInt8) (o : Nat) : (rdU64 x o).toNat = Lvm.u64At ⟨x.toArray⟩ o := by
  show (Lvm.FS.kOfBytes (x.drop o)).toBitVec.toNat = (Lvm.laneAt ⟨x.toArray⟩ o).toNat
  rw [Lvm.VEq.toNat_kOfBytes, Lvm.VEq.toNat_laneAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Lvm.VEq.getD_drop_bytes, get!_bl, bl_mk]

theorem rdD_eq (x : List UInt8) (o : Nat) : rdD x o = Lvm.digestAt ⟨x.toArray⟩ o := by
  apply Vector.ext
  intro i hi
  simp only [rdD, Lvm.FS.dg, Lvm.digestAt, Vector.getElem_ofFn]
  rw [Lvm.VEq.getD_drop_bytes, get!_bl, bl_mk]

theorem rdU64_eq_zero (x : List UInt8) (o : Nat) : rdU64 x o = 0 ↔ Lvm.u64At ⟨x.toArray⟩ o = 0 := by
  rw [← toNat_rdU64]
  exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.mp (by rw [h]; rfl)⟩

theorem rdU64_eq_one (x : List UInt8) (o : Nat) : rdU64 x o = 1 ↔ Lvm.u64At ⟨x.toArray⟩ o = 1 := by
  rw [← toNat_rdU64]
  exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.mp (by rw [h]; rfl)⟩

private theorem hdrView_stmt (sh : Shape) (x : List UInt8) :
    stmtOf (hdrView sh x) = V.stmtWith leafStmt nodeStmt ⟨x.toArray⟩ := by
  simp only [stmtOf, hdrView, V.stmtWith, rdU64_eq_zero, rdD_eq, toNat_rdU64, leafStmtF_eq, nodeStmtF_eq]

theorem hdrView_of_checks (sh : Shape) (vk c : Digest) (x : List UInt8) {magicOK : Bool}
    (h : let bytes : ByteArray := ⟨x.toArray⟩
      (magicOK && decide (Lvm.digestAt bytes 88 = vk) &&
        (Lvm.u64At bytes 8 == 0 || Lvm.u64At bytes 8 == 1) &&
        Lvm.u64At bytes 16 == 2 ^ sh.logN &&
        (Lvm.u64At bytes 8 != 0 || decide (Lvm.digestAt bytes 56 = Lvm.zeroDigest)) &&
        decide (c = V.stmtWith leafStmt nodeStmt bytes)) = true) :
    HdrWF sh (hdrView sh x) ∧ stmtOk c (hdrView sh x) = true ∧ (hdrView sh x).vk = vk := by
  obtain ⟨h, hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hc'⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hn⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, hvk⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [hdrView, rdU64_eq_zero, rdU64_eq_one] using
      (Bool.or_eq_true_iff.mp hb).imp beq_iff_eq.mp beq_iff_eq.mp
  · simpa only [hdrView, toNat_rdU64] using beq_iff_eq.mp hn
  · intro h0
    simp only [hdrView, rdU64_eq_zero] at h0
    simp only [hdrView, rdD_eq]
    rcases Bool.or_eq_true_iff.mp hc' with h1 | h1
    · exact absurd h0 (bne_iff_ne.mp h1)
    · exact of_decide_eq_true h1
  · simp [hdrView]
  · rw [stmtOk, hdrView_stmt]
    exact hc
  · simpa only [hdrView, rdD_eq] using of_decide_eq_true hvk

theorem hdrView_of_ok (sh : Shape) (vk c : Digest) (x : List UInt8)
    (h : V.hdrOkWith leafStmt nodeStmt (2 ^ sh.logN) vk c ⟨x.toArray⟩ = true) :
    HdrWF sh (hdrView sh x) ∧ stmtOk c (hdrView sh x) = true ∧ (hdrView sh x).vk = vk := by
  unfold V.hdrOkWith at h
  exact hdrView_of_checks sh vk c x h

/-- **`Stmt.hdrView_okV`** (S `5697db44`: the key read at offset 88 is the checked `vk`). -/
theorem hdrView_okV : Stmt.hdrView_okV :=
  fun vk c x _ h ↦ hdrView_of_ok P17 vk c x h

end Lvm6
