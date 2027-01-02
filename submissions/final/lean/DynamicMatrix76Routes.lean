import DynamicMatrix76Build
import DynamicMatrix76Uniform
import DynamicMatrix76Labels
import DynamicMatrix76Symbolic
section
section
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
def path (p : List PE6) (o : Open4Q) (n : Nat) (word : Nat → Nat → Coeff)
    (link : Nat → Nat → Nat → Offset) : Asm Unit := do
  let base := eLane6 p o.i0
  let cap := eLane6 p o.ce + 5
  let _ ← repeatT n fun j => do
    let a := ansLane6 p (o.pd0+j)
    repeatT 4 fun l => digest (kc (a+l)) gateC (word j l)
  let _ ← repeatT o.t fun i => do
    let leaf := base+i*posStride4 o
    let first := leaf+5+o.row/8
    lift (assertEqK (kc leaf) (kOf o.row) gateC)
    let _ ← repeatT o.path4 fun j => do
      let k := first+j*21
      lift (assertEqK (kc k) (kOf 128) gateC)
      repeatT 4 fun l => route (kc (k-4+l)) gateC (k+1+l) (link i j l)
    repeatT 4 fun l => route (kc (first+21*o.path4-4+l)) gateC (cap+l) (link i o.path4 l)
  pure ()
theorem forN_eq {α : Type} {n : Nat} {f g : Nat → BM α} (h : ∀ i < n,f i = g i) :
    forN n f = forN n g := by
  unfold forN
  rw [List.map_congr_left (g := g) (fun i hi => h i (List.mem_range.mp hi))]
theorem bindEq {α β : Type} {x y : BM α} {f g : α → BM β} (hx : x = y) (hf : ∀ a, f a = g a) :
    (x >>= f) = (y >>= g) := by rw [hx,funext hf]
theorem path_ok (s : Pins) (p : List PE6) (o : Open4Q) (ds : Array Nat)
    (n : Nat) (word : Nat → Nat → Coeff) (link : Nat → Nat → Nat → Offset)
    (hn : ds.size = n)
    (hw : ∀ i < n,∀ l < 4,s.word (word i l) = kOf (ds[i]! >>> (64*l)))
    (hl : ∀ i < o.t,∀ j ≤ o.path4,∀ l < 4,
      s.addr (link i j l) = if j < o.path4 then 4*(((positions o ds)[i]! >>> (2*j))%4)
        else capChunkOffset4 ((positions o ds)[i]! >>> (2*o.path4))) :
    run s (path p o n word link) = Trial.route p o ds := by
  simp only [path,Trial.route,hn,run_bind,run_repeatT,run_lift,run_pure,run_digest,run_route]
  refine bindEq ?_ (fun _ => bindEq ?_ (fun _ => rfl))
  · apply forN_eq
    intro i hi
    apply forN_eq
    intro l hl'
    rw [hw i hi l hl']
  apply forN_eq
  intro i hi
  refine bindEq rfl (fun _ => bindEq ?_ ?_)
  · apply forN_eq
    intro j hj
    refine bindEq rfl (fun _ => ?_)
    apply forN_eq
    intro l hl'
    rw [hl i hi j hj.le l hl',ite_eq_left hj]
    rw [Nat.add_right_comm _ l]
  · intro _
    apply forN_eq
    intro l hl'
    rw [hl i hi o.path4 le_rfl l hl',ite_eq_right (Nat.lt_irrefl _)]
    rw [Nat.add_right_comm _ l]
end Trial.Entry.DynamicMatrix.Child.Shape
end
section
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
def foldT (c : Coeff) (z : C2) : Nat → List RndC → List C2 → Asm C2
  | 0, _, ls => pure (ls.headD z)
  | j+1, rc, ls => do
    let r := rc.headD (zR z)
    let w ← linear c r.α r.β
    let next ← lift (mapB (fun i =>
      let l := ls.getD (2*i) z
      let h := ls.getD (2*i+1) z
      if l == z then pure h else g2Mul w l h) (List.range (2^j)))
    foldT c z j rc.tail next
theorem fold_ok (s : Pins) (c : Coeff) (z : C2) (n : Nat) (rc : List RndC) (ls : List C2) :
    run s (foldT c z n rc ls) = Trial.fold (some (s.word c)) z z n rc ls := by
  induction n generalizing rc ls with
  | zero => rfl
  | succ n ih => simp only [foldT,Trial.fold,run_bind,run_linear,run_lift,ih]
theorem map_eq {α : Type} {n : Nat} {f g : Nat → BM α} (h : ∀ i < n,f i = g i) :
    mapB f (List.range n) = mapB g (List.range n) := by
  suffices ∀ xs : List Nat,(∀ i ∈ xs,f i = g i) → mapB f xs = mapB g xs from
    this _ (fun i hi => h i (List.mem_range.mp hi))
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons i is ih =>
    intro he
    simp only [mapB,he i List.mem_cons_self,ih (fun u hu => he u (List.mem_cons_of_mem _ hu))]
def valuesT (rc : List RndC) (rows : List (List (Option Nat))) (g : Cell) :
    Asm (List C2 × List (List C2)) := do
  let z ← lift (g2Zero ⟨g,g⟩)
  let vs ← mapT (fun i => do
    let v ← foldT (.first ⟨i%31,by omega⟩) z 7 rc (lanes z (rows.getD i []))
    lift (g2Add v (ld2 (pbC+200+2*i)))) (List.range 31)
  pure (vs,[])
def finalsT (n : Nat) (rc : List RndC) (rows : List (List (Option Nat))) (g : Cell) :
    Asm (List C2) := do
  let z ← lift (g2Zero ⟨g,g⟩)
  mapT (fun i => foldT (.second ⟨i%20,by omega⟩) z n rc
    (lanesC false z.re n (rows.getD i []))) (List.range 20)
theorem values_ok (a b : Array Nat) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option Nat))) (g : Cell) :
    run (pins a b) (valuesT rc rows g) = publicVals (positions Auth.first a) rc hi ps rows g := by
  have len : (positions Auth.first a).size = 31 := by simp [positions,Auth.first]
  simp only [valuesT,publicVals,run_bind,run_lift,run_mapT,run_pure,fold_ok,len]
  refine bindEq rfl fun z => bindEq ?_ fun _ => rfl
  apply map_eq
  intro i hi
  simp only [pins,Coeff.read,Nat.mod_eq_of_lt hi]
theorem finals_ok (a b : Array Nat) (n : Nat) (rc : List RndC)
    (rows : List (List (Option Nat))) (g : Cell) :
    run (pins a b) (finalsT n rc rows g) = (do
      let z ← g2Zero ⟨g,g⟩
      mapB (fun i => Trial.fold (some (kOf (positions Auth.second b)[i]!)) z z n rc
        (lanesC false z.re n (rows.getD i []))) (List.range (positions Auth.second b).size)) := by
  have len : (positions Auth.second b).size = 20 := by simp [positions,Auth.second]
  simp only [finalsT,run_bind,run_lift,run_mapT,fold_ok,len]
  refine bindEq rfl fun z => ?_
  apply map_eq
  intro i hi
  simp only [pins,Coeff.read,Nat.mod_eq_of_lt hi]
end Trial.Entry.DynamicMatrix.Child.Shape
end
section
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
def prodT (z one : C2) : (Nat → C2 → Asm C2) → Nat → List C2 → Asm C2
  | _,0,_ => pure one
  | fac,n+1,y => fac 0 (y.headD z) >>= fun f =>
      prodT z one (fun j => fac (j+1)) n y.tail >>= fun p => lift (g2Mul f p z)
theorem product_ok (s : Pins) (z one : C2) (n : Nat) (y : List C2)
    (fac : Nat → C2 → Asm C2) (g : Nat → C2 → BM C2)
    (ok : ∀ i < n,∀ x,run s (fac i x) = g i x) :
    run s (prodT z one fac n y) = prodFG z one g n y := by
  induction n generalizing y fac g with
  | zero => rfl
  | succ n ih =>
    simp only [prodT,prodFG,run_bind,run_lift]
    refine bindEq (ok _ (by omega) _) fun _ => bindEq ?_ fun _ => rfl
    apply ih
    intro i hi x
    exact ok _ (by omega) _
def restrictT {α : Type} (f : α → Nat → Asm α) : List Nat → α → Asm α
  | [],p => pure p
  | i::is,p => f p i >>= fun q => restrictT f is q
theorem restrict_ok {α : Type} (s : Pins) (f : α → Nat → Asm α)
    (g : α → Nat → BM α) (ps : Array Nat) (m : Nat) (p : α) (h : ps.size = m)
    (ok : ∀ x,∀ i < m,run s (f x i) = g x ps[i]!) :
    run s (restrictT f (List.range m) p) = ps.toList.foldlM g p := by
  have eq : ps.toList = (List.range m).map fun i => ps[i]! := by
    apply List.ext_getElem
    · simp [h]
    intro i hi _
    have hi' : i < ps.size := by simpa using hi
    simp [getElem!_pos ps i hi']
  rw [eq]
  suffices ∀ xs : List Nat,(∀ i ∈ xs,i < m) → ∀ u,
      run s (restrictT f xs u) = (xs.map fun i => ps[i]!).foldlM g u from
    this _ (fun i hi => List.mem_range.mp hi) p
  intro xs
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    intro h u
    simp only [restrictT,run_bind,List.map_cons,List.foldlM_cons]
    exact bindEq (ok u i (h i List.mem_cons_self)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
def colsT (z one lam : C2) (y : List C2) (pw acc : C2) : Asm C2 := do
  let r ← restrictT (fun (u,v) i => do
    let w ← lift (g2Mul u lam z)
    let c ← prodT z one (fun j x =>
      linear (.column ⟨i%31,by omega⟩ ⟨j%15,by omega⟩) one x) 15 y
    let t ← lift (g2Mul w c v)
    pure (w,t)) (List.range 31) (pw,acc)
  pure r.2
theorem cols_ok (a b : Array Nat) (z one lam : C2) (y : List C2) (pw acc : C2) :
    run (pins a b) (colsT z one lam y pw acc) =
      publicCols (positions Auth.first a) z one lam y pw acc := by
  simp only [colsT,publicCols,run_bind,run_pure]
  refine bindEq ?_ fun _ => rfl
  apply restrict_ok
  · simp [positions,Auth.first]
  intro x i hi
  rcases x with ⟨u,v⟩
  simp only [run_bind,run_lift,run_pure]
  refine bindEq rfl fun _ => bindEq ?_ fun _ => rfl
  apply product_ok
  intro j hj w
  simp only [run_linear,pins,Coeff.read,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
end Trial.Entry.DynamicMatrix.Child.Shape
end
section
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
def glueT (wGp : List RndC → List C2 → Cell → BM C2) (rcP : List RndC) (oc : TailOut2C)
    (rc : List RndC) (τ : List C2) (gate : Cell) : Asm C2 := do
  let y := rc.map (·.α) ++ τ
  let pv ← lift (wGp rcP y gate)
  let z ← lift (g2Zero oc.lam)
  let one ← lift (g2Const 1 z)
  let ev ← lift (prodFG z one (eqFac z one oc.z) oc.z.length y)
  let acc1 ← lift (g2Mul oc.lam ev pv)
  let lam2 ← lift (g2Mul oc.lam oc.lam z)
  let ev' ← lift (prodFG z one (eqFac z one oc.z') oc.z'.length y)
  let acc2 ← lift (g2Mul lam2 ev' acc1)
  colsT z one oc.lam y lam2 acc2
theorem glue_ok (a b : Array Nat) (w : List RndC → List C2 → Cell → BM C2)
    (rs : List RndC) (oc : TailOut2C) (ws : List (List C2)) (rc : List RndC)
    (τ : List C2) (gate : Cell) :
    run (pins a b) (glueT w rs oc rc τ gate) =
      Trial.glue (positions Auth.first a) w rs oc ws rc τ gate := by
  simp only [glueT,Trial.glue,run_bind,run_lift,cols_ok]
def middleT (ℓ ko aRnd aHi aOod aY aLam : Nat) (o : Open4Q) (eOpen wdI : Nat) (gate : Cell) :
    Asm (List RndC × TailOut2C × List (List C2)) :=
  lift (roundsGen 16 ℓ aRnd gate) >>= fun rc =>
  pure ([] : List Cell) >>= fun ps =>
  valuesT rc (canonOpenRows4 o wdI (eOpen+1)) gate >>= fun r =>
  pure (rc, ⟨(List.range ℓ).map fun j => ld2 (aHi+2*j),
    (List.range (ko+1)).map fun j => ld2 (aOod+9*j),
    (List.range (ko+1)).map fun j => ld2 (aOod+9*(ko+1+j)),
    ld2 aY,ld2 (aY+2),ps,ansAt aLam 0,r.1⟩,r.2)
theorem middle_ok (a b : Array Nat) (kq ℓ ko t aRnd aHi aOod aY aPos aLam : Nat)
    (o : Open4Q) (eOpen wdI : Nat) (gate : Cell) :
    run (pins a b) (middleT ℓ ko aRnd aHi aOod aY aLam o eOpen wdI gate) =
      levelGenW4_2 (kq := kq) ℓ ko t (fun _ _ => pure [])
        (publicVals (positions Auth.first a)) aRnd aHi aOod aY aPos aLam o eOpen wdI gate := by
  simp only [middleT,levelGenW4_2,run_bind,run_lift,run_pure]
  refine bindEq rfl fun rc => bindEq rfl fun ps => bindEq (values_ok a b rc _ ps _ _) fun _ => rfl
def finalT (nf κ ℓ : Nat) (wG : List RndC → List C2 → Cell → Asm C2)
    (aRnd aSc aSum : Nat) (o : Open4Q) (eOpen wdI : Nat) (σc : C2) (gate : Cell) : Asm FinOutC :=
  let rc := roundsCells ℓ aRnd
  let sc := (List.range nf).map fun j => ld2 (aSc+2*j)
  pure ([] : List Cell) >>= fun ps =>
  finalsT ℓ rc (canonOpenRows4 o wdI (eOpen+1)) gate >>= fun fs =>
  pure ((List.range 20).map fun i => ld2 (pbC+400+2*i)) >>= fun es =>
  lift (chkEqsG fs es gate) >>= fun _ =>
  lift (foldsCG σc rc) >>= fun σf =>
  lift (sc2 κ aSum σf) >>= fun sr =>
  lift (g2Zero σc) >>= fun z =>
  lift (mleG z κ sc sr.1) >>= fun mv =>
  wG rc sr.1 gate >>= fun wv =>
  lift (g2Mul wv mv sr.2) >>= fun e =>
  lift (g2Assert e gate) >>= fun _ =>
  pure ⟨rc,sc,ps,sr.1⟩
theorem final_ok (a b : Array Nat) (kq nf κ ℓ : Nat)
    (w : List RndC → List C2 → Cell → BM C2) (rs : List RndC) (oc : TailOut2C)
    (ws : List (List C2)) (aRnd aSc aPos aSum : Nat) (o : Open4Q)
    (eOpen wdI : Nat) (σc : C2) (gate : Cell) :
    run (pins a b) (finalT nf κ ℓ (glueT w rs oc) aRnd aSc aSum o eOpen wdI σc gate) =
      finGen4 (kq := kq) nf κ ℓ (fun _ _ => pure [])
        (fun rc _ rows g => do
          let zz ← g2Zero ⟨g,g⟩
          mapB (fun i => Trial.fold (some (kOf (positions Auth.second b)[i]!)) zz zz ℓ rc
            (lanesC false zz.re ℓ (rows.getD i []))) (List.range (positions Auth.second b).size))
        (fun _ _ _ => pure ((List.range (positions Auth.second b).size).map fun i => ld2 (pbC+400+2*i)))
        (Trial.glue (positions Auth.first a) w rs oc ws)
        aRnd aSc aPos aSum o eOpen wdI σc gate := by
  have len : (positions Auth.second b).size = 20 := by simp [positions,Auth.second]
  simp only [finalT,finGen4,run_bind,run_lift,run_pure,finals_ok,len,glue_ok a b w rs oc ws]
end Trial.Entry.DynamicMatrix.Child.Shape
end
section
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
def batchT (c : Config) (geo : Geo4) (plan : List PE6) (os : List Open4Q) (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (gate : Cell)
    (z one : C2) (rp : RingPhC) : Asm Unit := do
  let z0All := geo.drawsIn 1 2
  let z0 := z0All.take 22
  let z0' := z0All.drop 22
  let o0 := os.getD 0 default
  let o1 := os.getD 1 default
  let i0Rnd := iopen
  let i0Hi  := i0Rnd + 21
  let i0Ood := i0Hi + 3
  let i0Y   := i0Ood + 1
  let i0Pos := i0Ood + 2
  let i0Lam := i0Pos + 1
  let i1Rnd := i0Lam + 2
  let i1Sc  := i1Rnd + 3*c.r
  let i1Pos := i1Sc + 2
  let i1Sum := i1Pos + 2
  let (r0,c0,_) ← middleT 7 14 (geo.laneAt i0Rnd) (geo.laneAt i0Hi) (geo.laneAt i0Ood)
    (geo.laneAt i0Y) (geo.laneAt i0Lam) o0 (eLane6 plan o0.i0) 97 gate
  let s1 ← lift (claimGlue2G rp.val r0 c0)
  let rS := o.sp.r
  let rhoP := o.link.shift
  let lamL := o.link.kchal.drop 12
  let rY := o.ty.ry.take 21
  let tY := o.ty.ry.getD 21 z
  let rhoXFull := rhoP.take 9 ++ [rhoP.getD 11 z]
  let rhoXLo64 := rhoP.take 6 ++ [z, z, z, rhoP.getD 11 z]
  let rhoX60_63 := rhoP.take 2 ++ [one, one, one, one, z, z, z, rhoP.getD 11 z]
  let nodeGs : List (List C2 → Cell → BM (List C2)) :=
    [wSingle (eqBitsClaimG (rS ++ o.sp.ϱm) 0 2),
     eqBitsFanG rS 5 3 4 25,
     wSingle (laneSumG lamL rhoP 25 96 5 9),
     wSingle (laneSumG lamL rhoP 25 0 5 9),
     wSingle (cM2G 21 15 5 nBlkLeaf4_t8 lamL rhoP),
     wSingle (laneSumG lamL rhoXFull 17 1536 5 11),
     wSingle (laneSumG lamL rhoXLo64 17 1536 5 11),
     wSingle (laneSumG lamL rhoX60_63 17 1536 5 11),
     wSingle (sflat2ClaimG rY tY o.isB2 (sflatBgOf layL) (sflatBgOf layP)),
     wSingle (sig2ClaimG rY tY o.isB2 (sigBgOf layL) (sigBgOf layP)),
     wSingle (reg2ClaimG rY tY o.isB2
       (regQs (regsOf4 0 false layL .com)) (regQs (regsOf4 0 true layP .com))
       (regQs (regsOf4 1 false layL .com))),
     wSingle (reg2ClaimG rY tY o.isB2
       (regQs (regsOf4 0 false layL .ks)) (regQs (regsOf4 0 true layP .ks))
       (regQs (regsOf4 1 false layL .ks)))]
  let w0 := fun (rc : List RndC) (τ : List C2) (g : Cell) => do
    let x := τ ++ rc.map (·.α)
    let top := x.getD 21 z
    let bot ← g2Add one top
    let y ← eqClaimG z0 x g
    let y' ← eqClaimG z0' x g
    let rt ← ringClaimG 22 (t.pt.take 21 ++ [one]) rp.ft rp.gt x g
    let rs ← ringClaimG 22 (((o.sp.pt ++ bitC z one 0 2).take 21) ++ [z]) rp.fs rp.gs x g
    let tree ← restrictHalf top [eqBitsEvenFanG t.ρ 3, fun u _ => do
      let e0 ← eqAtG z one (u.take 18) 0
      let eTop ← g2Mul e0 (u.getD 20 z) z
      eqTreeScaledG z eTop ((u.drop 18).take 2)] x g
    let node ← restrictHalf bot nodeGs x g
    QC.hornerG z rp.lam (placeC rt rs ([y,y'] ++ tree ++ node))
  let _ ← finalT c.nf c.low c.r (glueT w0 r0 c0) (geo.laneAt i1Rnd) (geo.laneAt i1Sc)
    (geo.laneAt i1Sum) o1 (eLane6 plan o1.i0) (2^c.r.succ) s1 gate
  pure ()
def finishT (c : Config) (geo : Geo4) (plan : List PE6) (os : List Open4Q) (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (gate : Cell) : Asm Unit := do
  let (z, one, tv) ← lift (ccPreL t)
  let y0 := geo.scalarsAt 2
  let vs := y0 ++ tv ++ ((List.range 4).map fun m ↦ t.dd.getD (4 + m) z) ++
    ((List.range 4).map fun m ↦ (⟨hdrLaneC (21 + m), z.re⟩ : C2)) ++
    [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
    [o.ty.rv.getD 1 z, o.ty.rv.getD 2 z, o.ty.rv.getD 0 z, o.ty.rv.getD 3 z]
  let rp ← lift (ringPhaseGen 17 t.s o.sp.s vs (geo.laneAt iring) gate)
  batchT c geo plan os t o layL layP gate z one rp
theorem batch_ok (a b : Array Nat) (c : Config) (hc : c.specialize = true)
    (geo : Geo4) (plan : List PE6) (os : List Open4Q)
    (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (B : Nat) (gate : Cell)
    (z one : C2) (rp : RingPhC) :
    run (pins a b) (batchT c geo plan os t o layL layP gate z one rp) =
      Trial.batch c geo plan os (positions Auth.first a) (positions Auth.second b)
        t o layL layP B gate z one rp := by
  simp only [batchT,Trial.batch,hc,ite_true,run_bind,run_lift,run_pure]
  refine bindEq ?_ ?_
  · apply middle_ok
  · rintro ⟨r0,c0,p0⟩
    refine bindEq rfl fun s1 => bindEq ?_ fun _ => rfl
    apply final_ok
theorem finish_ok (a b : Array Nat) (c : Config) (hc : c.specialize = true)
    (geo : Geo4) (plan : List PE6) (os : List Open4Q)
    (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (B : Nat) (gate : Cell) :
    run (pins a b) (finishT c geo plan os t o layL layP gate) =
      Trial.finish c geo plan os (positions Auth.first a) (positions Auth.second b)
        t o layL layP B gate := by
  simp only [finishT,Trial.finish,run_bind,run_lift]
  refine bindEq rfl ?_
  rintro ⟨z,one,tv⟩
  exact bindEq rfl fun rp => batch_ok a b c hc geo plan os t o layL layP B gate z one rp
end Trial.Entry.DynamicMatrix.Child.Shape
end
section
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
def word (base i l : Nat) : Coeff := .digest ⟨(base+i)%11,by omega⟩ ⟨l%4,by omega⟩
def firstLink (i j l : Nat) : Offset :=
  .first ⟨i%31,by omega⟩ ⟨j%9,by omega⟩ ⟨l%4,by omega⟩
def secondLink (i j l : Nat) : Offset :=
  .second ⟨i%20,by omega⟩ ⟨j%8,by omega⟩ ⟨l%4,by omega⟩
def links (p : List PE6) : Asm Unit := do
  let _ ← lift (directTable p Cost.layout)
  path p Auth.first 7 (word 0) firstLink
  path p Auth.second 4 (word 7) secondLink
  lift (seedChk p Cost.layout)
theorem links_ok (p : List PE6) (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) :
    run (pins a b) (links p) = publicLinks p Auth.first Auth.second a b := by
  simp only [links,publicLinks,run_bind,run_lift]
  refine bindEq rfl fun _ => bindEq (path_ok _ _ _ _ _ _ _ ha ?_ ?_) fun _ =>
    bindEq (path_ok _ _ _ _ _ _ _ hb ?_ ?_) fun _ => rfl
  · intro i hi l hl
    have h : i < a.size := by omega
    have h' : i < (a++b).size := by simp; omega
    simp only [pins,word,Coeff.read,Nat.zero_add,Nat.mod_eq_of_lt (by omega : i < 11),
      Nat.mod_eq_of_lt hl,getElem!_pos (a++b) i h',Array.getElem_append_left h,getElem!_pos a i h]
  · intro i hi j hj l _
    change i < 31 at hi
    change j ≤ 8 at hj
    simp only [pins,firstLink,Offset.read,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega : j < 9)]
    rfl
  · intro i hi l hl
    have h : i < b.size := by omega
    have h' : 7+i < (a++b).size := by simp; omega
    simp only [pins,word,Coeff.read,Nat.mod_eq_of_lt (by omega : 7+i < 11),
      Nat.mod_eq_of_lt hl,getElem!_pos (a++b) (7+i) h',Array.getElem_append_right (by omega : a.size ≤ 7+i),
      getElem!_pos b i h]
    simp [ha]
  · intro i hi j hj l _
    change i < 20 at hi
    change j ≤ 7 at hj
    simp only [pins,secondLink,Offset.read,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega : j < 8)]
    rfl
end Trial.Entry.DynamicMatrix.Child.Shape
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
inductive Mark where
  | fixed : EntT → Mark
  | route : Fin 4 → Fin 1048576 → Nat → FE2 → Offset → Mark
  | real : Fin 4 → Fin 1048576 → Nat → Coeff → Mark
  | imag : Fin 4 → Fin 1048576 → Nat → Coeff → Mark
def Mark.encode : Mark → Raw
  | .fixed e => .constant e
  | .route o x y c j => .variableWord ⟨⟨o,x,y,c⟩,0,j.index⟩
  | .real o x y j => .variableWord ⟨⟨o,x,y,0⟩,1,j.index⟩
  | .imag o x y j => .variableWord ⟨⟨o,x,y,0⟩,2,j.index⟩
def Mark.eval (a b : Array Nat) : Mark → EntT
  | .fixed e => e
  | .route o x y c j => ⟨o,x,y+j.read a b,c⟩
  | .real o x y j => ⟨o,x,y,⟨j.read a b,0⟩⟩
  | .imag o x y j => ⟨o,x,y,⟨0,j.read a b⟩⟩
theorem Mark.correct (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) (m : Mark) :
    m.encode.apply (values a b) = m.eval a b := by
  cases m with
  | fixed => rfl
  | route o x y c j =>
    have e : patchWord (values a b) ⟨⟨o,x,y,c⟩,0,j.index⟩ =
        packEntry ⟨o,x,y+j.read a b,c⟩ := by
      simp only [patchWord,packEntry,j.correct a b,Nat.shiftLeft_eq,ite_true]
      congr 1; omega
    rw [encode,Raw.apply,e,roundtrip _ o.isLt x.isLt]
    rfl
  | real o x y j =>
    have e : patchWord (values a b) ⟨⟨o,x,y,0⟩,1,j.index⟩ =
        packEntry ⟨o,x,y,⟨j.read a b,0⟩⟩ := by
      rw [← j.correct a b ha hb]
      rfl
    rw [encode,Raw.apply,e,roundtrip _ o.isLt x.isLt]
    rfl
  | imag o x y j =>
    have e : patchWord (values a b) ⟨⟨o,x,y,0⟩,2,j.index⟩ =
        packEntry ⟨o,x,y,⟨0,j.read a b⟩⟩ := by
      rw [← j.correct a b ha hb]
      rfl
    rw [encode,Raw.apply,e,roundtrip _ o.isLt x.isLt]
    rfl
theorem marks_dense {s : Inputs} {small : Bool} {ly : Lay} {a b : Array Nat}
    (ha : a.size = 7) (hb : b.size = 4) (ms : List Mark)
    (matchRaw : s.terms.Perm (ms.map Mark.encode))
    (matchProgram : Equivalent (ms.map (Mark.eval a b))
      (distribute (columns ly a b (move small)) (denseRows (child a b) ly))) :
    RepresentsDense s small a b ly := by
  have eq := matchRaw.map (Raw.apply (values a b))
  simp only [List.map_map,Function.comp_def,Mark.correct a b ha hb] at eq
  exact (eq.filter (fun e : EntT => e.c != 0)).trans matchProgram
end Trial.Entry.DynamicMatrix.Child
end
end
section
section
namespace Trial.Entry.DynamicMatrix.Symbolic
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 8192
structure Cache where
  fixedTerms : Array (List EntT)
  edits : Array (List Patch)
  rawTerms : Array (List Raw)
def constantIndex (t : Template) :=
  t.groups.foldr (fun h a =>
    (t.patterns.getD h.pat #[]).foldr (fun tap (b : Array (List EntT)) =>
      let e := combine h tap
      b.modify (visible e).x (e :: ·)) a)
    (Array.replicate 524288 [])
theorem constantIndex_eq (t : Template) :
    constantIndex t = index 524288 visible (constantRows t) := by
  simp only [constantIndex,index,constantRows,← Array.foldr_toList,
    List.foldr_flatMap,List.foldr_map]
def cache (t : Template) (s : Inputs) : Cache :=
  ⟨constantIndex t,
   index 524288 Patch.base t.patches.toList,
   index 524288 Raw.base s.terms⟩
@[inline] def picked {α : Type} (es : List α) (base : α → EntT)
    (term : α → Term) (i : Nat) (k : Fin 4) :=
  es.filterMap fun e =>
    if inOE k.val (base e).o ∧ (base e).x = i then some (term e) else none
theorem picked_eq {α : Type} (es : List α) (base : α → EntT)
    (term : α → Term) (i : Nat) (k : Fin 4) :
    picked es base term i k = select es base term i k := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : inOE k.val (base e).o ∧ (base e).x = i
    · simp [picked,select,h.1,h.2] at ih ⊢
      exact ih
    · simp only [picked,select,List.filterMap_cons,List.filter_cons,
        ite_eq_right h,decide_eq_true_eq] at ih ⊢
      exact ih
def Cache.publicRows (c : Cache) : Rows := fun i k =>
  picked (c.fixedTerms.getD i []) visible (fixed ∘ visible) i k ++
  picked (c.edits.getD i []) Patch.base atom i k
def Cache.source (c : Cache) : Rows := fun i k =>
  picked (c.rawTerms.getD i []) Raw.base Raw.symbol i k
@[noinline] def Cache.run (c : Cache) (s : Inputs) : Bool :=
  checkFinite 524288 c.publicRows c.source s.release s.first s.second
def cached (t : Template) (s : Inputs) : Bool :=
  checked t && s.terms.all Raw.good &&
    (t.patches.toList.all plain && (cache t s).run s)
theorem cached_eq (t : Template) (s : Inputs) : cached t s = s.accepts t := by
  unfold cached Cache.run Cache.publicRows Cache.source
  simp only [picked_eq,cache,constantIndex_eq]
  rfl
end Trial.Entry.DynamicMatrix.Symbolic
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def coeffOf (i : Nat) (h : i < 11137) : Coeff :=
  if _ : i < 44 then .digest ⟨i/4,by omega⟩ ⟨i%4,by omega⟩
  else if _ : i < 757 then
    let j : Fin 31 := ⟨(i-44)/23,by omega⟩
    if _ : (i-44)%23 = 0 then .first j
    else if _ : (i-44)%23 < 16 then .column j ⟨(i-44)%23-1,by omega⟩
    else .high j ⟨(i-44)%23-16,by omega⟩
  else
    let j : Fin 20 := ⟨(i-757)/519,by omega⟩
    if _ : (i-757)%519 = 0 then .second j
    else .final j ⟨(i-757)%519-1,by omega⟩
def offsetOf (i : Nat) (h : i < 1756) : Offset :=
  if _ : i < 1116 then
    .first ⟨i/36,by omega⟩ ⟨i%36/4,by omega⟩ ⟨i%36%4,by omega⟩
  else
    .second ⟨(i-1116)/32,by omega⟩ ⟨(i-1116)%32/4,by omega⟩ ⟨(i-1116)%32%4,by omega⟩
theorem coeffOf_index (i : Nat) (h : i < 11137) : (coeffOf i h).index = i := by
  unfold coeffOf
  split_ifs <;> simp only [Coeff.index] <;> omega
theorem offsetOf_index (i : Nat) (h : i < 1756) : (offsetOf i h).index = i := by
  unfold offsetOf
  split <;> simp only [Offset.index] <;> omega
def markOf : Raw → Mark
  | .constant e => .fixed e
  | .variableWord p =>
    let o : Fin 4 := ⟨p.base.o%4,by omega⟩
    let x : Fin 1048576 := ⟨p.base.x%1048576,by omega⟩
    if p.field = 0 then .route o x p.base.y p.base.c (offsetOf (p.idx%1756) (by omega))
    else if p.field = 1 then .real o x p.base.y (coeffOf (p.idx%11137) (by omega))
    else .imag o x p.base.y (coeffOf (p.idx%11137) (by omega))
theorem markOf_encode (v : Values) (r : Raw) (ok : r.good = true) : (markOf r).encode.apply v = r.apply v := by
  cases r with
  | constant => rfl
  | variableWord p =>
    rcases p with ⟨⟨o,x,y,⟨a,b⟩⟩,field,i⟩
    simp only [Raw.good,Bool.and_eq_true,validPatch,plain,decide_eq_true_eq] at ok
    simp only [markOf,Nat.mod_eq_of_lt (by omega : o < 4),Nat.mod_eq_of_lt (by omega : x < 1048576)]
    have hf : field = 0 ∨ field = 1 ∨ field = 2 := by omega
    rcases hf with rfl | rfl | rfl
    · have h : i < 1756 := ok.1.2
      simp only [ite_true,Mark.encode,offsetOf_index,Nat.mod_eq_of_lt h]
    · have h : i < 11137 := ok.1.2
      have hb : b = 0 := by simpa using ok.2
      subst b
      simp [Mark.encode,coeffOf_index,Nat.mod_eq_of_lt h]
      rfl
    · have h : i < 11137 := ok.1.2
      have ha : a = 0 := by simpa using ok.2
      subst a
      simp [Mark.encode,coeffOf_index,Nat.mod_eq_of_lt h]
      rfl
theorem from_raw (v : Values) {s : Inputs} {t : Template} (ok : s.accepts t = true) :
    (s.terms.map markOf).map (fun m => m.encode.apply v) = s.terms.map (Raw.apply v) := by
  simp only [Inputs.accepts,Bool.and_eq_true] at ok
  rw [List.map_map]
  exact List.map_congr_left fun r hr => markOf_encode v r (List.all_eq_true.mp ok.1.2 r hr)
end Trial.Entry.DynamicMatrix.Child
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def Labeled (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay) : Prop :=
  Equivalent ((s.terms.map markOf).map (Mark.eval a b))
    (distribute (columns ly a b (move small)) (denseRows (child a b) ly))
theorem Labeled.dense {s : Inputs} {small : Bool} {ly : Lay} {a b : Array Nat}
    (h : Labeled s small a b ly) (ha : a.size = 7) (hb : b.size = 4)
    {t : Template} (ok : s.accepts t = true) : RepresentsDense s small a b ly := by
  unfold RepresentsDense
  rw [← from_raw _ ok]
  simp only [Mark.correct a b ha hb]
  exact h
theorem recover_archive (s : Inputs) (t : Template) (ok : cached t s = true)
    (small : Bool) (a b : Array Nat) (ly : {l : Lay // l.Ok (child a b)})
    (ha : a.size = 7) (hb : b.size = 4)
    (rep : Labeled s small a b ly.val) (z : Sparse.Memory)
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val (words (Sparse.lift (inverse (columns ly.val a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  rw [cached_eq] at ok
  exact recover_dense s t ok small a b ly (rep.dense ha hb ok) z sat
end Trial.Entry.DynamicMatrix.Child
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace Gate
def fixed (xs : List Ent) := xs.map (Mark.fixed ∘ dense)
theorem fixed_ok (a b : Array Nat) (xs : List Ent) :
    (fixed xs).map (Mark.eval a b) = xs.map dense := by
  simp [fixed, Function.comp_def, Mark.eval]
def digest (x : Fin 1048576) (one : Nat) (j : Coeff)
    (arg res : List (Nat × FE)) : List Mark :=
  fixed (tagE 2 x arg) ++ [.real 2 x one j] ++ fixed (tagE 3 x res)
def route (x : Fin 1048576) (one y : Nat) (j : Offset)
    (arg res : List (Nat × FE)) : List Mark :=
  fixed (tagE 2 x arg) ++ [.route 2 x y 1 j] ++
    fixed (tagE 2 x [(one,FE.ofK 0)] ++ tagE 3 x res)
def extension (x : Fin 1048576) (one y₀ y₁ : Nat) (j : Coeff)
    (f g res₀ res₁ : List (Nat × FE)) : List Mark :=
  fixed (tagE 2 x f) ++ [.real 2 x y₀ j] ++ fixed (tagE 2 x [(one,FE.ofK 0)] ++ tagE 6 x g) ++
    [.imag 2 x y₁ j] ++ fixed (tagE 6 x [(one,FE.ofK 0)] ++ tagE 3 x res₀ ++ tagE 7 x res₁)
variable (a b : Array Nat) (q : Program) (ly : Lay) (i : Inst) (x : Fin 1048576)
theorem digest_ok (j : Coeff) (op : i.row.op = .lin 0 (j.read a b))
    (slot : ly.slot i.blk i.t i.jf = x.val) :
    (digest x ly.one j (ly.argEnts i 0 1 ++ ly.argEnts i 1 (FE.ofK 0)) (ly.resEnts i)).map
      (Mark.eval a b) = (instEntsX q ly i).map dense := by
  simp only [instEntsX,op,instEnts,slot,digest,List.map_append,fixed_ok]
  simp [tagE,Mark.eval,dense,ofK_mul_xPowT,FE.ofK]
theorem route_ok (j : Offset) (y : Nat) (op : i.row.op = .lin 1 0)
    (slot : ly.slot i.blk i.t i.jf = x.val)
    (target : ly.argEnts i 1 (FE.ofK 1) = [(y + j.read a b, FE.ofK 1)]) :
    (route x ly.one y j (ly.argEnts i 0 1) (ly.resEnts i)).map (Mark.eval a b) =
      (instEntsX q ly i).map dense := by
  simp only [instEntsX,op,instEnts,slot,route,target,List.map_append,fixed_ok]
  simp [tagE,Mark.eval,dense,ofK_mul_xPowT,FE.ofK]
  rfl
theorem extension_ok (j : Coeff) (y₀ y₁ : Nat)
    (op : i.row.op = .e2 (.lin (j.read a b) 0 0) false)
    (slot : ly.slot i.blk i.t i.jf = x.val)
    (re : ly.argEnts i 2 (FE.ofK (j.read a b)) = [(y₀, FE.ofK (j.read a b))])
    (im : ly.argEnts i 3 (FE.ofK (j.read a b)) = [(y₁, FE.ofK (j.read a b))]) :
    (extension x ly.one y₀ y₁ j (ly.argEnts i 0 1) (ly.argEnts i 1 1)
      (ly.resEnts i) (ly.cellEnts .K (i.ck + 1) 1)).map (Mark.eval a b) =
      (instEntsX q ly i).map dense := by
  simp only [instEntsX,op,slot,extension,re,im,List.map_append,fixed_ok]
  simp [tagE,Mark.eval,dense,ofK_mul_xPowT,FE.ofK]
end Gate
end Trial.Entry.DynamicMatrix.Child
end
end
