import Subfield32Inverse
import Lvm6FDSemBase
import LvmXLoop

set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.Machine
open RecursionFast Lvm.X Lvm6.FD

/-- Apply one elementary binary change of coordinates, using registers 7–8 as workspace. -/
def shearCode (r : Nat) (g : Shear) : List Prim :=
  [.const 7 (toWord g.bit), .op .shr 8 r 7, .op .and 8 8 cOne,
   .const 7 (toWord g.targets), .op .mul 8 8 7, .op .xor r r 8]

def basisCode (r : Nat) : List Shear → XIR
  | [] => .blk []
  | g :: gs => .seq (.blk (shearCode r g)) (basisCode r gs)

theorem shear_word (g : Shear) (hk : g.bit < 64) (n : Nat) (hn : n < 2^64) :
    XOp.xor.eval (toWord n) (XOp.mul.eval
      (XOp.and.eval (XOp.shr.eval (toWord n) (toWord g.bit)) 1)
      (toWord g.targets)) = toWord (g.run n) := by
  rw [shr_toWord hn hk, and_one_toWord ((Nat.div_le_self _ _).trans_lt hn), bit_eq]
  cases h : n.testBit g.bit <;> simp [h, Shear.run, XOp.eval, toWord, BitVec.ofNat_xor]

theorem shear_sem (r : Nat) (hr : 8 < r) (hr' : r < 256) (g : Shear) (hk : g.bit < 64)
    (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (.blk (shearCode r g)) s).M r = toWord (g.run (rd s.M r).toNat) := by
  have hz : 256 ≤ s.M.size := hM.1
  have hc : rd s.M 0 = 1 := hM.2 0 (by decide)
  have hr0 : r ≠ cOne := by simp only [cOne]; omega
  have h7 : (7 : Nat) ≠ cOne := by decide
  have h8 : (8 : Nat) ≠ cOne := by decide
  rw [semBlk]
  simp (disch := first | decide | (try simp only [size_set]); omega) only
    [shearCode, runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne, hc, cOne]
  simpa only [toWord, BitVec.ofNat_toNat, BitVec.setWidth_eq] using shear_word g hk (rd s.M r).toNat (rd s.M r).isLt

theorem shear_wf (r : Nat) (hr : 8 < r) (g : Shear) : WF (.blk (shearCode r g)) := by
  simp [WF, shearCode, Prim.dst]; omega

theorem basis_wf (r : Nat) (hr : 8 < r) : ∀ gs, WF (basisCode r gs)
  | [] => by simp [basisCode, WF]
  | g::gs => ⟨shear_wf r hr g, basis_wf r hr gs⟩

theorem basis_sem (r : Nat) (hr : 8 < r) (hr' : r < 256) (gs : List Shear)
    (hgs : ∀ g ∈ gs, g.Good ∧ g.bit < 64) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (basisCode r gs) s).M r = toWord (change gs (rd s.M r).toNat) := by
  induction gs generalizing s with
  | nil => simp [basisCode, change, semBlk, runPrims, toWord]
  | cons g gs ih =>
    rw [basisCode, semXIR_seq, ih (fun h hh => hgs h (by simp [hh]))
      _ (inv_sem I (shear_wf r hr g) hM), shear_sem r hr hr' g (hgs g (by simp)).2 I s hM,
      toNat_toWord ((g.bounded (hgs g (by simp)).1) (rd s.M r).isLt)]
    rfl

theorem basis_no_write (r q : Nat) (hr : q ≠ r) (h1 : q ≠ 7) (h2 : q ≠ 8) :
    ∀ gs, ¬ Writes (basisCode r gs) q
  | [] => by simp [basisCode, Writes]
  | g::gs => by
    simp [basisCode, Writes, shearCode, Prim.dst, hr.symm, h1.symm, h2.symm,
      hr, h1, h2, basis_no_write r q hr h1 h2 gs]

theorem basis_cost (r t : Nat) : ∀ gs, cost (basisCode r gs) t = 12*gs.length + 1
  | [] => rfl
  | g::gs => by simp [basisCode, cost, shearCode, blkSteps, basis_cost r t gs]; omega

theorem basis_size (r : Nat) : ∀ gs, sizeIR (basisCode r gs) = 12*gs.length + 1
  | [] => rfl
  | g::gs => by simp [basisCode, sizeIR, shearCode, blkSteps, basis_size r gs]; omega


theorem basis_low (r : Nat) (hr : r < regs) : ∀ gs, Lo (basisCode r gs)
  | [] => by simp [basisCode, Lo]
  | g::gs => by simp [basisCode, Lo, shearCode, Prim.dst, regs, basis_low r hr gs]; exact hr

theorem basis_get (r q : Nat) (hr : 8 < r) (hq : q < regs) (hqr : q ≠ r) (h1 : q ≠ 7)
    (h2 : q ≠ 8) (gs : List Shear) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (basisCode r gs) s).M q = rd s.M q :=
  frame I _ s (basis_wf r hr gs) hM q hq (basis_no_write r q hqr h1 h2 gs)

theorem gates_bounded : ∀ g ∈ gates, g.Good ∧ g.bit < 64 := by
  have e : gates.all (fun g => decide (g.bit < 64)) = true := by decide
  exact fun g hg => ⟨gates_good g hg, of_decide_eq_true (List.all_eq_true.mp e g hg)⟩

end Lvm6.Subfield32.Machine
