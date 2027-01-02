import DynamicMatrix76Group
namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def Asm (α : Type) := Ptr → α × List Part
def Asm.bind {α β : Type} (m : Asm α) (f : α → Asm β) : Asm β := fun p =>
  let r := m p
  let t := f r.1 (p.adv (r.2.map (emit blank)))
  (t.1,r.2 ++ t.2)
instance : Monad Asm where
  pure a := fun _ => (a,[])
  bind := Asm.bind
variable {α β : Type}
def lift (m : BM α) : Asm α := fun p => ((m p).1,(m p).2.map static)
def run (s : Pins) (m : Asm α) : BM α := fun p => ((m p).1,(m p).2.map (emit s))
def assemble (nK nE : Nat) (m : Asm α) := batches (m ⟨nK,nE⟩).2
def mapT (f : α → Asm β) : List α → Asm (List β)
  | [] => pure []
  | x :: xs => f x >>= fun y => mapT f xs >>= fun ys => pure (y :: ys)
def repeatT (n : Nat) (f : Nat → Asm α) := mapT f (List.range n)
def digest (x g : Cell) (c : Coeff) : Asm Unit := fun p =>
  ((),[.row (.digest x.addr c),.row (.fixed ⟨.assert0,.K,[(kc p.k).addr,g.addr]⟩)])
def route (x g : Cell) (y : Nat) (j : Offset) : Asm Unit := fun p =>
  ((),[.row (.route x.addr y j),.row (.fixed ⟨.assert0,.K,[(kc p.k).addr,g.addr]⟩)])
def linear (c : Coeff) (x y : C2) : Asm C2 := fun p =>
  let args := e2Args [x,y]
  (⟨kc p.k,kc (p.k+1)⟩,[.row (.linear args c false),.row (.linear args c true)])
variable (s : Pins)
theorem run_pure (x : α) : run s (pure x) = pure x := rfl
theorem run_bind (m : Asm α) (f : α → Asm β) :
    run s (m >>= f) = run s m >>= fun x => run s (f x) := by
  funext p
  change run s (Asm.bind m f) p = BM.bind (run s m) (fun x => run s (f x)) p
  simp only [run,Asm.bind,BM.bind,List.map_append,advance s]
theorem run_lift (m : BM α) : run s (lift m) = m := by
  funext p
  simp [run,lift,List.map_map,Function.comp_def,static_ok]
theorem run_assemble (nK nE : Nat) (m : Asm α) :
    Lvm.VF.toProgramF nK nE (run s m) = program s nK nE (assemble nK nE m) := by
  simp only [Lvm.VF.toProgramF,run,group_ok,program,assemble]
theorem run_mapT (f : α → Asm β) (xs : List α) :
    run s (mapT f xs) = mapB (fun x => run s (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mapT,run_bind,run_pure,ih,mapB]
theorem run_repeatT (n : Nat) (f : Nat → Asm α) :
    run s (repeatT n f) = forN n (fun x => run s (f x)) := by
  rw [repeatT,run_mapT,forN]
  generalize List.range n = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mapB,List.map_cons,seqAll,ih]
theorem run_digest (x : Nat) (g : Cell) (c : Coeff) :
    run s (digest (kc x) g c) = assertEqK (kc x) (s.word c) g := rfl
theorem run_route (x : Nat) (g : Cell) (y : Nat) (j : Offset) :
    run s (route (kc x) g y j) = assertEq (kc x) (kc (y+s.addr j)) g := rfl
theorem run_linear (c : Coeff) (x y : C2) :
    run s (linear c x y) = g2Lin (s.word c) 0 x y := rfl
end Trial.Entry.DynamicMatrix.Child.Shape
