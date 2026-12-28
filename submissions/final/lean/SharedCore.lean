-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Use the compact matrix, witness arrangement and five halving rounds.
import Lvm6KMultiTwB
import PackedBundle0212
import CompactEval

/-! Executable shared verifier phases. The caller supplies the public matrix.
The resulting witness evaluation and bit-plane evaluation are separate claims. -/
namespace Lvm6.VBMulti.Shared
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.KBB Lvm6.Tower32

abbrev BlockOut := FE2 × List FE2 × List FE2 × FE2

def fastBlock (r : List FE2) (d g e m : ℕ) (u v : FE2) : VF BlockOut :=
  VF.bind (fE2Sample 1) fun b =>
  VF.bind (fSumcheckB 2 (u+b*v) (d+1) (r.map some)) fun x =>
  VF.bind (fSumcheckB g x.2 (e+1) (List.replicate m none)) fun t =>
  VF.pure (b,x.1,t.1,t.2)

structure Top where
  layer : LClaim
  endpoint : KClaimF
  rx : List FE2
  abc : List FE2

def top (r tau : List FE2) : VF Top :=
  let rxm := r.take 15
  let rzy := (r.drop 15).take 9
  let rc := r.drop 24
  let eqZ := eqKernelAFB (z6 rzy)
  let eqY := eqKernelAFB (rzy.drop 6)
  let w : WRep := .tro (z6 rzy) eqZ (laneWMitmB eqY (eqKernelAFB rc))
    (z6_length _) (eqKernelAFB_eq _)
  let init := iotaGB 12 1 rxm w.rc
  VF.bind (fastBlock rxm 3 3 4 5 init 0) fun b =>
  let α := b.1
  let u := b.2.2
  VF.guard (decide (α ≠ 0)) <|
  VF.bind (fE2Reads 3) fun abc =>
  let gate := abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0
  let rem := u.2 + α * eqPtPolyB tau u.1 * gate
  VF.bind (fSumcheckB gC4B rem 5 (List.replicate 4 none)) fun v =>
  let zy := u.1 ++ v.1
  let eqZ' := eqKernelAFB (z6 zy)
  let eqY' := eqKernelAFB (zy.drop 6)
  let wf : Array FE2 := (Array.range 5).map fun x => w.dotB (z6 zy) eqZ' (eqLx9 eqY' x)
  let eqRzy := eqPtPolyB rzy zy
  VF.bind (fMitmTailBB 12 (fun x => wf.getD x 0) (fun x => eqRzy * eqAtFB rc x)
    b.2.1 (zy,v.2)) fun p =>
  VF.pure ⟨p.1,p.2,b.2.1 ++ u.1,abc⟩

def scale (a : List FE2) := a.foldl (fun c x => c * x * (1+x)) 1

/-- Only the public matrix uses the changed coordinates. -/
def shift : List FE2 → List FE2 → FE2 × List FE2
  | [], ys => (1,ys)
  | a::as, y::ys =>
    let d := a+y
    let p := shift as ys
    (d*p.1,(y*(1+a)*d⁻¹)::p.2)
  | _::_, [] => (0,[])

abbrev MatrixEval := FE2 → List FE2 → FE2

structure Mid where
  layer : LClaim
  ry : List FE2
  full : FE2

def middle (matrix : MatrixEval) (t : Top) (γ : FE2) : VF Mid :=
  let c := t.layer
  let s := scale c.point
  let init := c.value + iotaGB 12 2 c.point c.W.rc
  VF.bind (fastBlock c.point 2 2 3 6 init (s*wBatchF γ t.abc)) fun b =>
  let η := b.1
  let u := b.2.2
  VF.guard (decide (s ≠ 0 ∧ η ≠ 0)) <|
  VF.bind fReadF fun full =>
  let ry := b.2.1 ++ u.1
  let p := shift c.point ry
  VF.guard (decide (p.1 ≠ 0)) <|
  let rem := u.2 + η*p.1*matrix γ (t.rx ++ p.2)*full
  VF.bind (fSumcheckB gC3 rem 4 (List.replicate 3 none)) fun v =>
  let zy := u.1 ++ v.1
  let eqZ := eqKernelAFB (z6 zy)
  let eqY := eqKernelAFB (zy.drop 6)
  let W : Array FE2 := (Array.range 5).map fun x => c.W.dotB (z6 zy) eqZ (eqLx9 eqY x)
  VF.bind (fLayerTailMultiWB (fun x => W.getD x 0) b.2.1 (zy,v.2)) fun p =>
  VF.pure ⟨p,ry,full⟩

structure Output where
  sp : KClaimF × KClaimF
  ry : List FE2
  wEval : FE2
  full : FE2

def verify (matrix : MatrixEval) : VF Output :=
  VF.bind (fGPoint gMitmStartB 26) fun r =>
  VF.bind (fE2Samples 1 5) fun tau =>
  VF.bind (top r tau) fun t =>
  VF.bind (fE2Sample 2) fun γ =>
  VF.bind (middle matrix t γ) fun m =>
  VF.bind (fLayerMultiB 12 3 m.layer) fun bot =>
  VF.bind fReadF fun wEval =>
  VF.pure ⟨(toKFB bot,t.endpoint),m.ry,wEval,m.full⟩

end Lvm6.VBMulti.Shared

