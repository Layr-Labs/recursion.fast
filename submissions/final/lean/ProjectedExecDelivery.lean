import ProjectedDirectUses
import ProjectedWiringCost
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix.X
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace ProjectedRow.Rhs
def oneExec (m:Mode):Dense.Op :=
  .load 150 160 ;; .block (actExec m) ;; .store 31 151 ;; .block bump
def rangeExec (m:Mode) (n:ℕ):Dense.Op :=
  .block [SuffixCheckBridge.Matrix.X.set 158 n] ;; .repeatK 201 158 n (oneExec m)
def emitExec:Stage→Dense.Op
  | .first => rangeExec .split 24 ;; rangeExec .pad 14
  | .middle => rangeExec .preserve 32
def buildExec (j:Stage) (a b:ℕ):Dense.Op :=
  .block (Collect.beginRows j a) ;;
    .repeatK 200 192 (Collect.count j) (setup j b ;; emitExec j)
theorem build_exec (j:Stage) (a b:ℕ):build j a b=buildExec j a b:=by
  cases j <;> simp only [build,buildExec,row,emit,emitExec,range,rangeExec,one,oneExec,act_exec]
end ProjectedRow.Rhs
namespace ProjectedRow.Delivery
def dispatchExec {j:Stage} (L:Map j):XIR :=
  .seq (Filter.scan (Collect.length j) L.a L.f).ir (Rhs.buildExec j L.a L.c).ir
def middleExec (L:Map .middle):XIR :=
  .seq (dispatchExec L) (Collect.middle L.a L.b)
def outerExec (L:Map .first):XIR :=
  .seq (dispatchExec L) (.seq (Collect.collect .first L.a L.b) (.seq Dense.Probes.irExec Dense.coreIR))
theorem middle_exec (L:Map .middle):middle L=middleExec L:=by
  rw [middle,middleExec,dispatch,dispatchExec,Rhs.build_exec]
theorem outer_exec (L:Map .first):outer L=outerExec L:=by
  rw [outer,outerExec,dispatch,dispatchExec,Rhs.build_exec,Collect.outer,
    ProjectedOuterRecovery.decoder,Dense.Probes.ir_exec]
end ProjectedRow.Delivery
