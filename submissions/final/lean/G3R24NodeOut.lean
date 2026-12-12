import G3R24Read
import Lvm6XNode

set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 500000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X

def leftBlocks24 : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(1, 4128), (1, 40)]),
  (23, [(1, 32)]),
  (1, [(1, 88)]),
  (16, [(1, 32)]),
  (1, [(1, 168), (1, 376)]),
  (4, [(1, 32)]),
  (24, [(1, 792), (14, 72), (12, 88)]),
  (11, [(1, 72)]),
  (1, [(1, 1064)]),
  (12, [(1, 40)]),
  (1, [(1, 440)]),
  (5, [(1, 32)]),
  (1, [(1, 808)]),
  (11, [(10, 72), (12, 88), (1, 792)]),
  (10, [(1, 72)]),
  (12, [(1, 88)]),
  (6, [(1, 72)]),
  (1, [(1, 88)]),
  (9, [(1, 72)]),
  (1, [(1, 1064)]),
  (17, [(1, 40)]),
  (13, [(1, 72)]),
  (1, [(1, 104)]),
  (19, [(1, 40)]),
  (20, [(1, 72)]),
  (1, [(1, 88)]),
  (21, [(1, 72)]),
  (1, [(1, 200)]),
  (17, [(1, 72)]),
  (1, [(1, 56), (1, 40), (1, 744), (1, 40)]),
  (4, [(1, 32)]),
  (1, [(1, 72), (1, 232), (1, 32), (1, 40), (2, 104), (1, 232), (1, 32), (1, 40)]),
  (4, [(1, 104)]),
  (1, [(1, 232), (1, 32), (1, 40)]),
  (6, [(1, 104)]),
  (1, [(1, 232), (1, 32), (1, 40)]),
  (8, [(1, 104)]),
  (1, [(1, 232), (1, 32), (1, 40)]),
  (10, [(1, 104)]),
  (1, [(1, 232), (2, 32), (1, 40)]),
  (32, [(1, 32)]),
  (6, [(1, 104), (1, 32)]),
  (1, [(1, 2176), (1, 40)]),
  (17, [(1, 32)]),
  (1, [(1, 56)]),
  (20, [(1, 32)]),
  (117, [(1, 144), (13, 64)]),
  (4, [(1, 104), (1, 32)]),
  (1, [(1, 2144), (1, 40)]),
  (13, [(1, 32)]),
  (1, [(1, 56)]),
  (8, [(1, 32)]),
  (56, [(1, 256), (12, 64)]),
  (4, [(1, 104), (1, 32)]),
  (1, [(1, 2144), (1, 40)]),
  (9, [(1, 32)]),
  (1, [(1, 56)]),
  (4, [(1, 32)]),
  (28, [(1, 256), (12, 64)]),
  (4, [(1, 104), (1, 32)]),
  (1, [(1, 2144), (1, 40)]),
  (5, [(1, 32)]),
  (1, [(1, 56)]),
  (4, [(1, 32)]),
  (28, [(1, 256), (9, 64)]),
  (4, [(1, 104), (1, 32)]),
  (1, [(1, 168), (2, 32)]),
  (29, [(1, 256), (6, 64)]),
  (1, [(2, 72)])
]

def seedLength24 : ℕ := 856

theorem lens24_blocks : Cert.lens24 = seedLength24 :: blkLens leftBlocks24 := by
  decide +kernel

def leftSeg24 : Seg := leftSegB Cert.leafLs24 seedLength24 leftBlocks24

theorem leftSeg24_sound (W : ℕ → Word) :
    segOut W false 0 leftSeg24 = segOut W false 0 (leftSeg Cert.leafLs24 Cert.lens24) := by
  rw [leftSeg24, segOut_leftSegB, ← lens24_blocks]

theorem leftSeg24_facts : okX leftSeg24 = true ∧ depthSeg leftSeg24 ≤ 9 ∧
    Cert.lens24.all (fun n ↦ decide (n % 8 = 0 ∧ n < 2 ^ 32)) = true := by
  have seg : okX leftSeg24 = true ∧ depthSeg leftSeg24 ≤ 9 := by decide +kernel
  exact ⟨seg.1, seg.2, Cert.streamChecks24.2.1⟩

attribute [local irreducible] Cert.lens24 leftSeg24

/-- Absolute heap bases of the slot-14 transcript and its two stored signatures. -/
def tB24 : ℕ := colB6 + 14 * stride6
def sB24 : ℕ := tB24 + QD.sB
def sLB24 : ℕ := sB24 + 597

def nodeOutIR24At (sg : Seg) : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (tcp6IR 12 4) (.seq (leafStmtIR 8 7)
    (.seq (leftOutIR sg tB24 sB24) (rightOutIR nD colB6 stride6 sLB24))))

def nodeOutIR24 : XIR := nodeOutIR24At leftSeg24

theorem nodeOutIR24At_sem {sg : Seg} {lens leafLs : List ℕ} (hX : okX sg = true) (hD : depthSeg sg ≤ 9)
    (hsg : ∀ W, segOut W false 0 sg = segOut W false 0 (leftSeg leafLs lens))
    (hlo : ∀ len ∈ lens, len % 8 = 0 ∧ len < 2 ^ 32)
    (hla : 6 + lanesOf lens ≤ 2 ^ 18) (I : Array Word) (s : St) (hM : Inv s.M) (c' h : Digest) (n : ℕ)
    (hc : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8 + i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2 ^ 64) :
    (semXIR I (nodeOutIR24At sg) s).o.toList = s.o.toList ++ witWords (nodeWit6 lens leafLs c' (leafStmt h n) nD
      (fun m r => rd s.M (colB6 + m * stride6 + r)) (rd s.M) tB24 sB24 sLB24) ∧
    (∀ x, regs ≤ x → rd (semXIR I (nodeOutIR24At sg) s).M x = rd s.M x) ∧ Inv (semXIR I (nodeOutIR24At sg) s).M := by
  simp only [nodeOutIR24At, semXIR_seq]
  -- the tag
  obtain ⟨e1, f1⟩ := emit6IR_sem I s hM (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hM
  have g1 : ∀ x, regs ≤ x → rd (semXIR I (emit6IR (toWord 1)) s).M x = rd s.M x :=
    fun x hx => f1 x (by simp only [oW6, regs] at hx ⊢ <;> omega)
  generalize semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 g1
  -- `c'`
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I s1 i1 (a := 12) (n := 4) (by norm_num)
  have g2 : ∀ x, regs ≤ x → rd (semXIR I (tcp6IR 12 4) s1).M x = rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6, regs] at hx ⊢ <;> omega) (by simp only [oP6, regs] at hx ⊢ <;> omega)
      (by simp only [oN6, regs] at hx ⊢ <;> omega) (by simp only [oC6, regs] at hx ⊢ <;> omega)
      (by simp only [cTmp, regs] at hx ⊢ <;> omega)
  generalize semXIR I (tcp6IR 12 4) s1 = s2 at e2 i2 g2
  -- `L`
  obtain ⟨e3, g3⟩ := leafStmtIR_sem I s2 i2 h n hh hn hn64 (by norm_num) (by norm_num)
  have i3 := inv_sem I (wf_leafStmtIR 8 7) i2
  generalize semXIR I (leafStmtIR 8 7) s2 = s3 at e3 i3 g3
  -- the left child
  obtain ⟨e4, g4, i4⟩ := leftOutIR_sem I s3 i3 (lens := lens) (leafLs := leafLs) (tB := tB24) (sB := sB24) hX hD hsg hlo
    (by norm_num [regs, tB24, colB6, stride6] <;> omega) (by norm_num [tB24, colB6, stride6] <;> omega)
    (by norm_num [regs, sB24, tB24, colB6, stride6, QD.sB] <;> omega) (by norm_num [sB24, tB24, colB6, stride6, QD.sB])
  generalize semXIR I (leftOutIR sg tB24 sB24) s3 = s4 at e4 i4 g4
  -- the right child
  obtain ⟨e5, g5, i5⟩ := rightOutIR_sem I s4 i4 (n := nD) (colB := colB6) (S := stride6) (sLB := sLB24)
    (by simp only [regs, colB6] <;> omega) (by simp only [colB6, nD, stride6]; norm_num)
    (by norm_num [regs, sLB24, sB24, tB24, colB6, stride6, QD.sB] <;> omega) (by norm_num [sLB24, sB24, tB24, colB6, stride6, QD.sB])
  have G : ∀ x, regs ≤ x → rd s4.M x = rd s.M x := fun x hx =>
    (g4 x hx).trans ((g3 x hx).trans ((g2 x hx).trans (g1 x hx)))
  refine ⟨?_, fun x hx => (g5 x hx).trans (G x hx), i5⟩
  have hl : leftOf6 lens leafLs (rd s3.M) tB24 sB24 = leftOf6 lens leafLs (rd s.M) tB24 sB24 :=
    leftOf6_congr (fun u _ => (g3 (tB24 + u) (by norm_num [regs, tB24, colB6, stride6] <;> omega)).trans
      ((g2 (tB24 + u) (by norm_num [regs, tB24, colB6, stride6] <;> omega)).trans (g1 (tB24 + u) (by norm_num [regs, tB24, colB6, stride6] <;> omega))))
      (fun j _ => (g3 (sB24 + j) (by norm_num [regs, sB24, tB24, colB6, stride6, QD.sB] <;> omega)).trans
      ((g2 (sB24 + j) (by norm_num [regs, sB24, tB24, colB6, stride6, QD.sB] <;> omega)).trans (g1 (sB24 + j) (by norm_num [regs, sB24, tB24, colB6, stride6, QD.sB] <;> omega))))
  have hq : (fun m r => rd s4.M (colB6 + m * stride6 + r)) = (fun m r => rd s.M (colB6 + m * stride6 + r)) :=
    funext fun m => funext fun r => G (colB6 + m * stride6 + r) (by simp only [regs, colB6] <;> omega)
  have hσ : sigOf (rd s4.M) sLB24 = sigOf (rd s.M) sLB24 :=
    sigOf_congr fun j _ => G (sLB24 + j) (by norm_num [regs, sLB24, sB24, tB24, colB6, stride6, QD.sB] <;> omega)
  rw [e5, e4, e3, e2, e1, hc]
  simp only [hl, hq, hσ, nodeWit6, witWords, List.append_assoc, List.cons_append,
    List.nil_append]



set_option maxHeartbeats 1200000 in
/-- The machine emits the signed node witness using the exact T24 stream geometry. -/
theorem nodeOutIR24_sem (I : Array Word) (s : St) (hM : Inv s.M) (c' h : Digest) (n : ℕ)
    (hc : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8 + i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2 ^ 64) :
    (semXIR I nodeOutIR24 s).o.toList = s.o.toList ++ witWords (nodeWit6 Cert.lens24 Cert.leafLs24
      c' (leafStmt h n) nD (fun m r => rd s.M (colB6 + m * stride6 + r)) (rd s.M) tB24 sB24 sLB24) ∧
    (∀ x, regs ≤ x → rd (semXIR I nodeOutIR24 s).M x = rd s.M x) ∧ Inv (semXIR I nodeOutIR24 s).M := by
  unfold nodeOutIR24
  exact @nodeOutIR24At_sem leftSeg24 Cert.lens24 Cert.leafLs24
    leftSeg24_facts.1 leftSeg24_facts.2.1 leftSeg24_sound
    (fun len hl ↦ of_decide_eq_true (List.all_eq_true.mp leftSeg24_facts.2.2 len hl))
    Cert.laneLimit24 I s hM c' h n hc hh hn hn64

#print axioms lens24_blocks
#print axioms nodeOutIR24_sem

end Lvm6.X
