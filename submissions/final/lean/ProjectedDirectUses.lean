import ProjectedDirect
import ProjectedSwitchRig
import ProjectedSeedDriver
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix.X
open Quad.Tasks.Inner.Physical
set_option maxRecDepth 6000
set_option maxHeartbeats 500000
namespace ProjectedRow.Fold
def separateExec:Side→Dense.Op
  | .first => .block (Lut.limbExec 148 144 ++ Lut.limbExec 150 145)
  | .middle => .block (pairAdd 148 144 32)
theorem separate_exec (j:Side):separate j=separateExec j:=by
  cases j <;> simp only [separate,separateExec,Lut.limb_exec]
end ProjectedRow.Fold
namespace ProjectedRow.Recode.Transfer
def factorExec (l:ℕ):Word:=if l=0 then 1 else 2
theorem factor_exec (l:ℕ):factor l=factorExec l:=by
  unfold factor factorExec
  split <;> rfl
def changeLaneExec:Stage→ℕ→List Prim
  | .first,l => Lut.table (Lut.direct ⟨l%2,by omega⟩) 151 150
  | .middle,l => set 151 (factorExec l).toNat :: Machine.mul 151 151 150
theorem changeLane_exec (j:Stage) (l:ℕ):changeLane j l=changeLaneExec j l:=by
  cases j
  · exact Lut.table_direct ⟨l%2,by omega⟩ (by dsimp;omega) _ _
  · rw [changeLane,changeLaneExec,factor_exec]
end ProjectedRow.Recode.Transfer
namespace ProjectedRow.Rhs
def actExec:Mode→List Prim
  | .split => Lut.limbExec 151 150 ++ combine
  | .preserve => [cp 151 150]
  | .pad => [SuffixCheckBridge.Matrix.X.set 151 0]
theorem act_exec (m:Mode):act m=actExec m:=by
  cases m <;> simp only [act,actExec,Lut.limb_exec]
end ProjectedRow.Rhs
