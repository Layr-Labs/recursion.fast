import ProjectedDirectUses
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ProjectedRow.Fold
open Delivery Recode
def bodyExec (j:Side):Dense.Op :=
  each (fetch j) 32 ;; .block combine ;; separateExec j ;; each (save j) (lanes j) ;; .block (bump j)
def programExec (j:Side):Dense.Op :=
  .block (prepareWeights (step j)) ;; .block (beginAt j) ;; .repeatK 200 133 (length j) (bodyExec j)
theorem body_exec (j:Side):body j=bodyExec j:=by
  rw [body,bodyExec,separate_exec]
theorem program_exec (j:Side):program j=programExec j:=by
  rw [program,programExec,body_exec]
end ProjectedRow.Fold
namespace ProjectedRow.Recode.Transfer
def stepExec (j:Stage) (l:ℕ):Dense.Op :=
  .block (address j l) ;; .load 150 149 ;; .block (changeLaneExec j l) ;; .store 160 151 ;;
  .block [set 144 1,.op .add 143 143 144,.op .add 160 160 144]
def copyLaneExec (j:Stage) (l:ℕ):Dense.Op :=
  .block (beginTransfer j l) ;; .repeatK 200 191 (2^depth j) (stepExec j l)
def programExec (j:Stage):=each (copyLaneExec j) (lanes j)
theorem program_exec (j:Stage):program j=programExec j:=by
  have h:copyLane j=copyLaneExec j:=by
    funext l
    unfold copyLane copyLaneExec step stepExec
    rw [changeLane_exec]
  rw [program,programExec,h]
end ProjectedRow.Recode.Transfer
