-- CryptoOps H19 specialization of ArthurOstapenko #229 R15Union.
-- H19 two-copy tape sizes, with the #229 subfield descent and compact front.
-- This module targets the separate terminal environment. No old child is called.
import Subfield32Static
set_option autoImplicit false
set_option maxRecDepth 800000
set_option maxHeartbeats 5500000
namespace Lvm6.CompactB.R15
open RecursionFast Lvm Lvm.X Lvm6.X Lvm6.Subfield32.Static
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
  (7, [(1, 104), (1, 32)]),
  (1, [(1, 2192), (1, 40), (16, 32), (1, 56), (19, 32)]),
  (114, [(1, 224), (12, 64)]),
  (4, [(1, 104), (1, 32)]),
  (1, [(1, 2144), (1, 40), (12, 32), (1, 56), (10, 32)]),
  (78, [(1, 256), (10, 64)]),
  (4, [(1, 104), (1, 32)]),
  (1, [(1, 1120), (1, 40), (8, 32), (1, 56), (5, 32)]),
  (40, [(1, 256), (9, 64)]),
  (4, [(1, 104), (1, 32)]),
  (1, [(1, 616), (3, 32)]),
  (31, [(1, 256), (8, 64)]),
  (1, [(5, 72)])
]


def sg : Seg := leftSegB [224,256] 856 leftBlocks24
def output : XIR :=
  .seq (emit6IR (toWord 1)) (.seq (tcp6IR 10 4) (.seq (leafStmtIRConst 6 (toWord 131072))
    (.seq (leftOutIR sg XB.tBA XB.sBA) (leftOutIR sg XB.tBB XB.sBB))))
def downward := Lvm6.Subfield32.Desc.descBcC
def terminal : XIR := .seq frontAllBC (.seq downward output)

-- Selector for the H19 child and the compact terminal. The child body is a parameter
-- so the proof need not load two incompatible versions of the #140 and #229 modules.
def both (child : XIR) : XIR :=
  .seq (parseIR 246040) (.ite rIsK (.ite rIsSz child (elseBC terminal)) wIR)

theorem addresses :
    XB.tBA = colB6 + 15 * 262144 ∧ XB.tBB = colB6 + 16 * 262144 ∧
    XB.sBA = colB6 + 5144576 ∧ XB.sBB = colB6 + 5210112 ∧
    sizesBC = H19.sizesBC ∧ (∀ n ∈ sizesBC, n ≠ 246040) := by decide +kernel

def lens : List ℕ := 856 :: blkLens leftBlocks24
abbrev leafWidths : List ℕ := [224,256]
theorem segment : ∀ W, segOut W false 0 sg = segOut W false 0 (leftSeg leafWidths lens) :=
  fun W => segOut_leftSegB W leafWidths 856 leftBlocks24
theorem segment_ok : okX sg = true ∧ depthSeg sg ≤ 9 ∧
    lens.all (fun n ↦ decide (n % 8 = 0 ∧ n < 2 ^ 32)) = true ∧ 6 + lanesOf lens ≤ 69632 := by
  decide +kernel
theorem lens_ok : ∀ n ∈ lens, n % 8 = 0 ∧ n < 2 ^ 32 :=
  fun n hn => of_decide_eq_true ((List.all_eq_true.mp segment_ok.2.2.1) n hn)
attribute [local irreducible] lens sg

theorem output_sem (I : Array Word) (s : St) (hM : Inv s.M) (c' h : Digest)
    (hc : (List.range 4).map (fun j => I.getD (10 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (6 + i) 0 = (packBytes h.toList).getD i 0) :
    (semXIR I output s).o.toList = s.o.toList ++ witWords (.node c' (leafStmt h 131072)
      (leftOf6 lens leafWidths (rd s.M) XB.tBA XB.sBA) (leftOf6 lens leafWidths (rd s.M) XB.tBB XB.sBB)) ∧
    (∀ x, regs ≤ x → rd (semXIR I output s).M x = rd s.M x) ∧ Inv (semXIR I output s).M := by
  have hX := segment_ok.1
  have hD : depthSeg sg ≤ 9 := segment_ok.2.1
  have hlo := lens_ok
  have hla : 6 + lanesOf lens ≤ 2 ^ 18 := segment_ok.2.2.2.trans (by decide)
  simp only [output, semXIR_seq]
  obtain ⟨e1, f1⟩ := emit6IR_sem I s hM (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hM
  have g1 : ∀ x, regs ≤ x → rd (semXIR I (emit6IR (toWord 1)) s).M x = rd s.M x :=
    fun x hx => f1 x (by simp only [oW6, regs] at hx ⊢; omega)
  generalize semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 g1
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I s1 i1 (a := 10) (n := 4) (by norm_num)
  have g2 : ∀ x, regs ≤ x → rd (semXIR I (tcp6IR 10 4) s1).M x = rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6, regs] at hx ⊢; omega) (by simp only [oP6, regs] at hx ⊢; omega)
      (by simp only [oN6, regs] at hx ⊢; omega) (by simp only [oC6, regs] at hx ⊢; omega)
      (by simp only [cTmp, regs] at hx ⊢; omega)
  generalize semXIR I (tcp6IR 10 4) s1 = s2 at e2 i2 g2
  obtain ⟨e3, g3⟩ := leafStmtIRConst_sem I s2 i2 h 131072 hh (by decide) (by decide)
  have i3 := inv_sem I (wf_leafStmtIRConst 6 (toWord 131072)) i2
  generalize semXIR I (leafStmtIRConst 6 (toWord 131072)) s2 = s3 at e3 i3 g3
  obtain ⟨e4, g4, i4⟩ := leftOutIR_sem I s3 i3 (lens := lens) (leafLs := leafWidths) (tB := XB.tBA) (sB := XB.sBA) hX hD
    segment hlo (by simp only [regs, XB.tBA]; omega) (by simp only [XB.tBA]; omega)
    (by simp only [regs, XB.sBA]; omega) (by simp only [XB.sBA]; norm_num)
  generalize semXIR I (leftOutIR sg XB.tBA XB.sBA) s3 = s4 at e4 i4 g4
  obtain ⟨e5, g5, i5⟩ := leftOutIR_sem I s4 i4 (lens := lens) (leafLs := leafWidths) (tB := XB.tBB) (sB := XB.sBB) hX hD
    segment hlo (by simp only [regs, XB.tBB]; omega) (by simp only [XB.tBB]; omega)
    (by simp only [regs, XB.sBB]; omega) (by simp only [XB.sBB]; norm_num)
  have G3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx =>
    (g3 x hx).trans ((g2 x hx).trans (g1 x hx))
  have G4 : ∀ x, regs ≤ x → rd s4.M x = rd s.M x := fun x hx => (g4 x hx).trans (G3 x hx)
  refine ⟨?_, fun x hx => (g5 x hx).trans (G4 x hx), i5⟩
  have hA : leftOf6 lens leafWidths (rd s3.M) XB.tBA XB.sBA = leftOf6 lens leafWidths (rd s.M) XB.tBA XB.sBA :=
    leftOf6_congr (fun u _ => G3 (XB.tBA + u) (by simp only [regs, XB.tBA]; omega))
      (fun j _ => G3 (XB.sBA + j) (by simp only [regs, XB.sBA]; omega))
  have hB : leftOf6 lens leafWidths (rd s4.M) XB.tBB XB.sBB = leftOf6 lens leafWidths (rd s.M) XB.tBB XB.sBB :=
    leftOf6_congr (fun u _ => G4 (XB.tBB + u) (by simp only [regs, XB.tBB]; omega))
      (fun j _ => G4 (XB.sBB + j) (by simp only [regs, XB.sBB]; omega))
  rw [e5, e4, e3, e2, e1, hc]
  simp only [hA, hB, witWords, List.append_assoc, List.cons_append, List.nil_append]



-- Count the fixed copy instructions once, without unfolding the 602 scheduled reads.
private theorem copy_checks (tab : List (Bool × Nat × Nat)) :
    wellFormed (cpsIR tab) = true ∧ fixed (cpsIR tab) = true ∧
    Lvm6.FD.hasOutF (cpsIR tab) = false ∧ cost (cpsIR tab) 0 = 11 * tab.length + 1 ∧
    sizeIR (cpsIR tab) = 12 * tab.length + 1 := by
  refine ⟨(wellFormed_iff _).mpr (wf_cpsIR tab), (fixed_iff _).mpr (noLoopT_cpsIR tab), ?_⟩
  induction tab with
  | nil => decide
  | cons e l ih =>
    have ho : Lvm6.FD.hasOutF (cp1IR e) = false := by
      rcases e with ⟨b,x,y⟩; cases b <;> rfl
    have hc : cost (cp1IR e) 0 = 10 := (cost_cp1IR _ _).trans rfl
    have hs : sizeIR (cp1IR e) = 11 := (sizeIR_cp1IR _).trans rfl
    rw [cpsIR, Lvm6.FD.hasOutF, ho, ih.1, cost, hc, ih.2.1, sizeIR_seq, hs, ih.2.2, List.length_cons]
    exact ⟨rfl, by omega, by omega⟩

private theorem join_checks (a b : XIR) (ac az bc bz : Nat)
    (ha : wellFormed a = true ∧ fixed a = true ∧ Lvm6.FD.hasOutF a = false ∧ cost a 0 = ac ∧ sizeIR a = az)
    (hb : wellFormed b = true ∧ fixed b = true ∧ Lvm6.FD.hasOutF b = false ∧ cost b 0 ≤ bc ∧ sizeIR b = bz) :
    wellFormed (.seq a b) = true ∧ fixed (.seq a b) = true ∧
    Lvm6.FD.hasOutF (.seq a b) = false ∧ cost (.seq a b) 0 ≤ ac + bc + 1 ∧
    sizeIR (.seq a b) = az + bz + 1 := by
  rw [wellFormed, ha.1, hb.1, fixed, ha.2.1, hb.2.1, Lvm6.FD.hasOutF, ha.2.2.1, hb.2.2.1, cost,
      ha.2.2.2.1, sizeIR_seq, ha.2.2.2.2, hb.2.2.2.2]
  exact ⟨rfl,rfl,rfl,Nat.add_le_add_right (Nat.add_le_add_left hb.2.2.2.1 _) _,rfl⟩

private theorem body_checks :
    let b := Lvm6.Subfield32.Desc.descB FDep
    wellFormed b = true ∧ fixed b = true ∧ Lvm6.FD.hasOutF b = false ∧
    cost b 0 ≤ 275999999993376 ∧ sizeIR b = 333929 := by
  decide +kernel

theorem descent_checked :
    wellFormed downward = true ∧ fixed downward = true ∧
    Lvm6.FD.hasOutF downward = false ∧ cost downward 0 ≤ 276000000000000 ∧
    sizeIR downward = 341155 := by
  have h := copy_checks fillTabBC
  rw [fillTabBC_facts.2.2] at h
  exact join_checks _ _ _ _ 275999999993376 333929 h body_checks


theorem terminal_size : sizeIR terminal = 775089 := by
  have hf : sizeIR frontAllBC = 394924 := by decide +kernel
  have ho : sizeIR output = 39008 := by decide +kernel
  rw [terminal, sizeIR_seq, sizeIR_seq, hf, descent_checked.2.2.2.2, ho]

private theorem selector_size (child endProg : XIR) (ht : sizeIR endProg = 775089) (hc : sizeIR child = 264277) :
    (toProg XB.mem6B mpwX (.seq (parseIR 246040) (.ite rIsK (.ite rIsSz child (elseBC endProg)) wIR))).body.size = 1039448 := by
  have h : sizeIR (.seq (parseIR 246040) (.ite rIsK (.ite rIsSz child (elseBC endProg)) wIR)) = sizeIR child + sizeIR endProg + 74 := by
    have hp : sizeIR (parseIR 0) = 19 := by decide +kernel
    have hw : sizeIR wIR = 30 := by decide +kernel
    unfold elseBC
    change sizeIR (parseIR 246040) + (sizeIR child + (sizeIR (parseIR 0) +
      (sizeIR (.blk []) + sizeIR endProg + 1) + 1) + 1 + sizeIR wIR + 1) + 1 = _
    rw [sizeIR_parseIR 246040, hp, hw, show sizeIR (.blk []) = 1 from rfl]
    omega
  rw [body_size_toProg,h,hc,ht]

theorem both_size (child : XIR) (hc : sizeIR child = 264277) :
    (toProg XB.mem6B mpwX (both child)).body.size = 1039448 := by
  exact selector_size child terminal terminal_size hc

theorem within_cap (child : XIR) (hc : sizeIR child = 264277) :
    (toProg XB.mem6B mpwX (both child)).body.size ≤ progCap := by
  rw [both_size _ hc]; decide

#print axioms descent_checked
#print axioms terminal_size
#print axioms both_size
#print axioms within_cap

#print axioms addresses
#print axioms segment_ok
#print axioms output_sem
-- The specialized checked runLog theorem is R16Wire.accepted.
end Lvm6.CompactB.R15
