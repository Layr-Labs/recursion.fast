import SmallCapsChildEncoding
import SmallCapsMachineFacts

set_option autoImplicit false
set_option maxRecDepth 30000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Cert
open Lvm.Replay

noncomputable def nodeOutputSpec (M : Mem) (c' h : Digest) (n : Nat) : Wit :=
  .node c' (leafStmt h n)
    (storedLeft (fun j => rd M (tB6+physicalWord j)) (fun j => rd M (tB6+j)) (sigOf (rd M) sB6))
    (rightOf nD (fun m r => rd M (treeColB6+m*treeStride6+r)) (sigOf (rd M) sLB6))

attribute [local irreducible] semXIR

theorem layeredNodeOut_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (room : canonicalBase+streamWords ≤ s.M.size) (c' h : Digest) (n : Nat)
    (hc : (List.range 4).map (fun j => I.getD (12+j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8+i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2^64) :
    (semXIR I layeredNodeOut s).o.toList = s.o.toList ++ witWords (nodeOutputSpec s.M c' h n) := by
  -- M-hr (F-p2's fix): `semXIR_seq`/`semXIR_ite` as hypotheses, so that simp rewrites by proof terms instead of by unfolding `semXIR`.
  have sq : ∀ p q (t : St), semXIR I (.seq p q) t = semXIR I q (semXIR I p t) := fun p q t => semXIR_seq I p q t
  simp only [layeredNodeOut, sq]
  -- the tag
  obtain ⟨e1, f1⟩ := emit6IR_sem I s hM (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hM
  have g1 : ∀ x, regs ≤ x → rd (semXIR I (emit6IR (toWord 1)) s).M x = rd s.M x :=
    fun x hx => f1 x (by simp only [oW6, regs] at hx ⊢; omega)
  generalize h1 : semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 g1
  -- `c'`
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I s1 i1 (a := 12) (n := 4) (by norm_num)
  have g2 : ∀ x, regs ≤ x → rd (semXIR I (tcp6IR 12 4) s1).M x = rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6, regs] at hx ⊢; omega) (by simp only [oP6, regs] at hx ⊢; omega)
      (by simp only [oN6, regs] at hx ⊢; omega) (by simp only [oC6, regs] at hx ⊢; omega)
      (by simp only [cTmp, regs] at hx ⊢; omega)
  generalize h2 : semXIR I (tcp6IR 12 4) s1 = s2 at e2 i2 g2
  -- `L`
  obtain ⟨e3, g3⟩ := leafStmtIR_sem I s2 i2 h n hh hn hn64 (by norm_num) (by norm_num)
  have i3 := inv_sem I (wf_leafStmtIR 8 7) i2
  generalize h3 : semXIR I (leafStmtIR 8 7) s2 = s3 at e3 i3 g3
  have room3 : canonicalBase+streamWords ≤ s3.M.size := by
    rw [← ‹semXIR I (leafStmtIR 8 7) s2 = s3›, size_sem, ← ‹semXIR I (tcp6IR 12 4) s1 = s2›,
      size_sem, ← ‹semXIR I (emit6IR (toWord 1)) s = s1›, size_sem]
    exact room
  obtain ⟨e4, g4, i4⟩ := emitLeftChild_sem I s3 i3 room3
  generalize semXIR I emitLeftChild s3 = s4 at e4 i4 g4
  obtain ⟨e5, _, _⟩ := rightOutIR_sem I s4 i4 (n := nD) (colB := treeColB6) (S := treeStride6) (sLB := sLB6)
    (by decide) (by decide) (by decide) (by decide)
  have all3 (j : Nat) (hj : regs ≤ j) : rd s3.M j = rd s.M j :=
    (g3 j hj).trans ((g2 j hj).trans (g1 j hj))
  have all4 (j : Nat) (hj : regs ≤ j) (hv : j < canonicalBase) : rd s4.M j = rd s.M j :=
    (g4 j hj hv).trans (all3 j hj)
  have leftEq :
      storedLeft (fun j => rd s3.M (tB6+physicalWord j)) (fun j => rd s3.M (tB6+j)) (sigOf (rd s3.M) sB6) =
      storedLeft (fun j => rd s.M (tB6+physicalWord j)) (fun j => rd s.M (tB6+j)) (sigOf (rd s.M) sB6) := by
    have a : (fun j => rd s3.M (tB6+physicalWord j)) = (fun j => rd s.M (tB6+physicalWord j)) :=
      funext fun j => all3 _ (by simp only [regs,tB6]; omega)
    have b : (fun j => rd s3.M (tB6+j)) = (fun j => rd s.M (tB6+j)) :=
      funext fun j => all3 _ (by simp only [regs,tB6]; omega)
    rw [a,b,sigOf_congr (fun j _ => all3 _ (by simp only [regs,sB6]; omega))]
  have rightEq :
      rightOf nD (fun m r => rd s4.M (treeColB6+m*treeStride6+r)) (sigOf (rd s4.M) sLB6) =
      rightOf nD (fun m r => rd s.M (treeColB6+m*treeStride6+r)) (sigOf (rd s.M) sLB6) := by
    have a : xs6 nD (fun m r => rd s4.M (treeColB6+m*treeStride6+r)) =
        xs6 nD (fun m r => rd s.M (treeColB6+m*treeStride6+r)) := by
      apply xs6_congr
      intro m hm r hr
      apply all4
      · simp only [regs,treeColB6]; omega
      · simp only [canonicalBase,treeColB6,nD,treeStride6] at hr ⊢
        omega
    have b := sigOf_congr (fun j hj => all4 (sLB6+j) (by simp only [regs,sLB6]; omega)
      (by simp only [canonicalBase,sLB6]; omega))
    simp only [rightOf, a, b]
  rw [e5,e4,e3,e2,e1,hc,leftEq,rightEq]
  simp only [nodeOutputSpec, witWords, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]

end Multiproof.SmallCaps
