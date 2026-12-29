import SparseStack

namespace Packed674.Machine.Sparse
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Transfer SparsePages
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

namespace Routing
variable (r : Routing)

/-- Two data lanes and two zero lanes per logical page. The normalization
    buffer remains unchanged. Each source reads every fourth coefficient
    from the slice selected by the physical page. -/
def layout (i : Nat) : Layout :=
  let d := r.dst (232+i/4)
  ⟨Basis.slot 0 (column d (i%4/2)) + (8192*(d%4)+d/64),
   XB.tBA + i/4*8192 + i%4, 4, 4, 2048, i%2 == 1⟩

def install := many r.layout 64

theorem valid : Valid r.layout 64 2048 := by
  constructor
  · intro i hi
    have hd : r.dst (232+i/4) < 256 := r.bound _ (by omega)
    constructor <;> norm_num [layout,column,origin,Transfer.address,Basis.slot,Basis.dim,
      Basis.bits,Basis.buffer,XB.mem6B,XB.tBA,regs] <;> omega
  · intro i _; rfl
  · intro i _ j hj k _ l _
    norm_num [layout,column,Transfer.address,origin,Basis.slot,Basis.dim,Basis.bits,Basis.buffer,XB.tBA]
    omega
  · intro i hi j hj k hk l hl
    simp only [Transfer.address,layout]; omega

theorem install_static (t : Nat) :
    WF r.install ∧ NoLoopT r.install ∧ hasOut r.install = false ∧
      sizeIR r.install ≤ 3138 ∧ cost r.install t ≤ 4196418 :=
  many_static r.valid (by decide) t 64 le_rfl

theorem install_sem (T : Tup E2 4) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size)
    (data : ∀ i < 32, ∀ j < Basis.dim 0,
      rdK s.M (Basis.slot 0 i+j) = gridValue 0 (decoded 0 T) i j) :
    let t := semXIR I r.install s
    X.Inv t.M ∧ XB.HeapHoldsB t.M (padded (r.stack (stackOf (stackPacked T)))) := by
  obtain ⟨hi,out,_⟩ := many_sem r.valid I s hs hz 64 le_rfl
  refine ⟨hi,?_⟩
  intro w lo high
  unfold XB.halfStrideB at lo high
  let i := 4 * (w / 8192 - 232) + w % 4
  let j := w % 8192 / 4
  have b : i < 64 := by unfold i; omega
  have c : j < 2048 := by unfold j; omega
  have eq : colB6 + w = Transfer.address (r.layout i) j := by
    rw [Transfer.address,layout,XB.tBA_eq]
    dsimp only [i,j,XB.halfStrideB]; omega
  rw [install,eq,out i b j c]
  simp only [value,layout,origin,beq_iff_eq,stW,padded]
  have ix : i%2 = w%2 := by unfold i; omega
  by_cases even : w%2 = 0
  · rw [ite_eq_right (show ¬i%2 = 1 by omega),ite_eq_left even]
    let d := r.dst (232+i/4)
    have hd : d < 256 := r.bound _ (by omega)
    have h := r.child_page T (i/4) (i%4/2) j (by omega) (by omega) c
    rw [show 29*32768 + 4096*(i/4) + 2*j + i%4/2 = w/2 by unfold i j; omega,
      ← data (column d (i%4/2)) (by unfold column; omega)
        (row d j) (by change row d j < 32768; unfold row; omega)] at h
    rw [h,row]; simp only [Nat.add_assoc]
    rfl
  · rw [ite_eq_left (show i%2 = 1 by omega),ite_eq_right even]
    rfl

end Routing

end Packed674.Machine.Sparse
