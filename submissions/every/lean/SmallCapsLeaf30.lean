import SmallCapsRead30

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option autoImplicit false

namespace Multiproof.SmallCaps
open RecursionFast RecursionFast.Keccak Lvm Lvm.X Lvm6 Lvm6.X

/-- Load n before h, so the tag temporaries are available during reconstruction. -/
def leafStmt30 (hW : ℕ) : XIR :=
  .seq (read30 false) (.seq (readAt 212 hW) (.seq (readAt 213 (hW + 1))
    (.seq (readAt 214 (hW + 2)) (.seq (readAt 215 (hW + 3)) (.seq (.blk kcInitPs)
      (.seq (kcRoundsIR rc.toList) (.seq (.out 128) (.seq (.out 129) (.seq (.out 130) (.out 131))))))))))

theorem lo_leafStmt30 (hW : ℕ) : Lo (leafStmt30 hW) := by
  refine ⟨read30_lo false, ?_⟩
  simp only [readAt, Lo, List.mem_singleton, forall_eq, Prim.dst, rA, regs,
    lo_kcRoundsIR, and_true]
  exact ⟨by decide, by decide, by decide, by decide,
    fun p hp => by have := kcInitPs_dst p hp; show p.dst < 256; (clear * - this; omega)⟩

theorem wf_leafStmt30 (hW : ℕ) : WF (leafStmt30 hW) := by
  refine ⟨read30_wf false, ?_⟩
  simp only [readAt, WF, List.mem_singleton, forall_eq, Prim.dst, rA,
    wf_kcRoundsIR, and_true]
  exact ⟨by decide, by decide, by decide, by decide,
    fun p hp => by have := (kcInitPs_dst p hp).1; show 4 ≤ p.dst; (clear * - this; omega)⟩

theorem noLoopT_leafStmt30 (hW : ℕ) : NoLoopT (leafStmt30 hW) := by
  simp only [leafStmt30, read30_noLoop, readAt, NoLoopT, noLoopT_kcRoundsIR, and_self]

theorem outs_leafStmt30 (hW : ℕ) : ∀ t, outs (leafStmt30 hW) t = 4 := by
  intro t
  simp only [leafStmt30, read30_outs, readAt, outs, outs_kcRoundsIR]

theorem sizeIR_leafStmt30 (hW : ℕ) : sizeIR (leafStmt30 hW) ≤ 12000 := by
  have h := read30_size false
  simp only [leafStmt30, readAt, sizeIR, sizeIR_kcRoundsIR, rc_toList_length, kcInitPs_length,
    List.length_singleton, blkSteps]
  generalize sizeIR (read30 false) = m at *
  simp
  omega

theorem leafStmt30_sem (I : Array Word) (s : St) (hM : Inv s.M) {hW : ℕ} (h : Digest) (n : ℕ)
    (hh : ∀ i < 4, I.getD (hW + i) 0 = (packBytes h.toList).getD i 0) (hn : value30 I false = toWord n)
    (hn64 : n < 2 ^ 64) (hb : hW + 4 < 2^64) :
    (semXIR I (leafStmt30 hW) s).o.toList = s.o.toList ++ packBytes (leafStmt h n).toList ∧
    ∀ y, regs ≤ y → rd (semXIR I (leafStmt30 hW) s).M y = rd s.M y := by
  refine ⟨?_, hframe I _ s (lo_leafStmt30 hW)⟩
  have hr : (212 : ℕ) < regs ∧ (213 : ℕ) < regs ∧ (214 : ℕ) < regs ∧ (215 : ℕ) < regs ∧
      (216 : ℕ) < regs := by decide
  obtain ⟨e0, -, o0⟩ := read30_sem I s hM false
  let s0 := semXIR I (read30 false) s
  have e216 : rd s0.M 216 = toWord n := e0.trans hn
  have z0 : regs ≤ s0.M.size := (inv_sem I (read30_wf false) hM).1
  obtain ⟨e1, o1, z1⟩ := kc_readAt I s0 z0 hr.1 (pos := hW) (by (clear * - hb; omega))
  obtain ⟨e2, o2, z2⟩ := kc_readAt I _ z1 hr.2.1 (pos := hW + 1) (by (clear * - hb; omega))
  obtain ⟨e3, o3, z3⟩ := kc_readAt I _ z2 hr.2.2.1 (pos := hW + 2) (by (clear * - hb; omega))
  obtain ⟨e4, o4, z4⟩ := kc_readAt I _ z3 hr.2.2.2.1 (pos := hW + 3) (by (clear * - hb; omega))
  generalize hs5 : semXIR I (readAt 215 (hW + 3))
    (semXIR I (readAt 214 (hW + 2)) (semXIR I (readAt 213 (hW + 1))
      (semXIR I (readAt 212 hW) s0))) = s5 at e4 o4 z4
  have z5 := z4
  have w0 : rd s5.M 212 = (packBytes h.toList).getD 0 0 := by
    rw [e4, e3, e2, e1, ← hh 0 (by decide)]; simp [upd, rA]
  have w1 : rd s5.M 213 = (packBytes h.toList).getD 1 0 := by
    rw [e4, e3, e2, ← hh 1 (by decide)]; simp [upd, rA]
  have w2 : rd s5.M 214 = (packBytes h.toList).getD 2 0 := by
    rw [e4, e3, ← hh 2 (by decide)]; simp [upd, rA]
  have w3 : rd s5.M 215 = (packBytes h.toList).getD 3 0 := by
    rw [e4, ← hh 3 (by decide)]; simp [upd, rA]
  have wn : rd s5.M 216 = toWord n := by
    rw [e4,e3,e2,e1]; simp [upd, rA, e216]
  have hi := kc_init_run (rd s5.M)
  rw [← kc_blk_rd (fun p hp => by have := kcInitPs_dst p hp; (clear * - this; omega)) I s5 z5, w0, w1, w2, w3, wn]
    at hi
  have z6 : regs ≤ (semXIR I (.blk kcInitPs) s5).M.size := by rw [size_sem]; exact z5
  have hR := kcRoundsIR_sem I rc.toList _ _ z6 hi.1 hi.2
  rw [Vector.foldl_toList, ← keccakFF] at hR
  simp only [leafStmt30, kc_sem_seq]
  dsimp only [s0] at hs5
  rw [hs5]
  simp only [kc_sem_out, Array.toList_push, hR.2, kc_blk_o, o4, o3, o2, o1, show s0.o = s.o from o0, leafStmt_kc,
    kc_packBytes_outBytes, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨a0, a1, a2, a3, -⟩ := hR.1
  rw [a0, a1, a2, a3]

end Multiproof.SmallCaps
