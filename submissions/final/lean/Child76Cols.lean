import Child76Suffix
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
variable {c : Ctx} {M : Mem} {z one : C2}
private theorem col (hz : z.val M = 0) (hone : ev2 M one = 1) (x : Nat) (y : List C2) :
    HsA c M (prodFG z one (fun j v => g2Lin (1+(V.nwF (kOf x)).getD j 0) 0 one v) 15 y)
      fun r => ev2 M r = Whir.colL 15 x (y.map (ev2 M)) := by
  refine hsA_mono (hsA_prodFG hz hone 15 _
    (fun j X => 1 + (1 + algebraMap K E2 (FK.toBF64 ((V.nwF (kOf x)).getD j 0))) * X)
    (fun j v => hsA_of_hs (hs_mono (hs_g2Lin _ _ _ _) fun r h => ?_)) y) fun r hr => ?_
  · change FE2.toE2 (r.val M) = _
    rw [h,V.toE2_add',V.toE2_zero',add_zero,V.toE2_add',V.toE2_mul',V.toE2_ofK',
      FK.toBF64_add,FK.toBF64_one,map_add,map_one]
    rw [ev2] at hone
    rw [hone]
    rfl
  · rw [hr]
    apply prodL_congr
    intro i hi X
    rw [V.nwF_spec _ _ (by omega),show FK.toBF64 (kOf x) = K.ofBits x from rfl,CharTwo.sub_eq_add]
    ring
private def step (z one lam : C2) (y : List C2) (uv : C2 × C2) (i : Nat) := do
  let w ← g2Mul uv.1 lam z
  let c ← prodFG z one (fun j x => g2Lin (1+(V.nwF (kOf i)).getD j 0) 0 one x) 15 y
  let t ← g2Mul w c uv.2
  pure (w,t)
private theorem cols (hz : z.val M = 0) (hone : ev2 M one = 1) (lam : C2)
    (y : List C2) (xs : List Nat) (m : Nat) (pw acc : C2)
    (hpw : ev2 M pw = ev2 M lam ^ (m+1)) :
    HsA c M (xs.foldlM (step z one lam y) (pw,acc)) fun r =>
      ev2 M r.2 = ev2 M acc + colsV (ev2 M lam) (fun x => Whir.colL 15 x (y.map (ev2 M))) xs m := by
  induction xs generalizing m pw acc with
  | nil => exact hsA_pure (by simp [colsV])
  | cons x xs ih =>
    rw [List.foldlM_cons]
    have hs : HsA c M (step z one lam y (pw,acc) x) fun q =>
        ev2 M q.1 = ev2 M lam ^ (m+2) ∧
        ev2 M q.2 = ev2 M lam ^ (m+2) * Whir.colL 15 x (y.map (ev2 M)) + ev2 M acc := by
      unfold step
      refine hsA_bind (hsA_of_hs (hs_g2Mul pw lam z)) fun w hw =>
        hsA_bind (col hz hone x y) fun cv hv =>
        hsA_bind (hsA_of_hs (hs_g2Mul w cv acc)) fun t ht => hsA_pure ?_
      have e : ev2 M w = ev2 M lam ^ (m+2) := by
        rw [ev2_mul hw,Lvm6.QC.ev2_of_zero hz,add_zero,hpw,pow_succ _ (m+1)]
      exact ⟨e,by dsimp only; rw [ev2_mul ht,e,hv]⟩
    refine hsA_bind hs fun q hq => hsA_mono (ih (m+1) q.1 q.2 hq.1) fun r hr => ?_
    rw [hr,hq.2,colsV]
    ring
theorem publicCols_ok (hz : z.val M = 0) (hone : ev2 M one = 1) (lam : C2)
    (y : List C2) (ps : Array Nat) (pw acc : C2)
    (hpw : ev2 M pw = ev2 M lam ^ 2) :
    HsA c M (Trial.publicCols ps z one lam y pw acc) fun r =>
      ev2 M r = ev2 M acc + colsV (ev2 M lam) (fun x => Whir.colL 15 x (y.map (ev2 M))) ps.toList 1 := by
  unfold Trial.publicCols
  exact hsA_bind (cols hz hone lam y ps.toList 1 pw acc hpw) fun r h => hsA_pure h
end Trial.Entry.Child76.Refine
