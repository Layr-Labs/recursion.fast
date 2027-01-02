import DynamicMatrix76Specialize
import Child76Guard
section
namespace Trial.Entry.DynamicMatrix.Child.Shape
open RecursionFast LeanVM.Parameters Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build
open Lvm6 Lvm6.Gsp Lvm6.Ty Lvm6.Node.Dep
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
def rowCheck (k e : Nat) (dims : List Nat) (tK tE : Nat) (r : Tag) :=
  match r with
  | .route a y j => j.choices.all fun v =>
      rowOkH k e dims tK tE ⟨.lin 1 0,.K,[a,(kc (y+v)).addr]⟩
  | _ => rowOkH k e dims tK tE (read blank r)
variable (a b : Array Nat)
theorem rowCheck_ok (k e : Nat) (dims : List Nat) (tK tE : Nat) (r : Tag)
    (ok : rowCheck k e dims tK tE r = true) :
    rowOkH k e dims tK tE (read (pins a b) r) = true := by
  cases r with
  | route x y j => exact List.all_eq_true.mp ok _ (Offset.choice a b j)
  | fixed _ => exact ok
  | digest _ _ => exact ok
  | linear _ _ _ => exact ok
def tplCheck (dims : List Nat) (tK tE : Nat) : Nat → Nat → List Tag → Bool
  | _,_,[] => true
  | k,e,r::rs => rowCheck k e dims tK tE r &&
    tplCheck dims tK tE (k+wF .K (read blank r)) (e+wF .E (read blank r)) rs
theorem tplCheck_ok (dims : List Nat) (tK tE k e : Nat) (xs : List Tag)
    (ok : tplCheck dims tK tE k e xs = true) :
    tplOkLH dims tK tE k e (xs.map (read (pins a b))) = true := by
  induction xs generalizing k e with
  | nil => rfl
  | cons r rs ih =>
    simp only [tplCheck,Bool.and_eq_true,wF_eq] at ok
    simp only [List.map_cons,tplOkLH,Bool.and_eq_true,wF_eq,weight (pins a b)]
    exact ⟨rowCheck_ok a b _ _ _ _ _ _ ok.1, ih _ _ ok.2⟩
def wellFormed : Ptr → List Batch → Bool
  | _, [] => true
  | p,u::us =>
    let q := block blank u
    let c := cntF q
    tplCheck u.1 c.1 c.2.1 p.k p.e u.2 &&
      wellFormed ⟨p.k+c.1*q.size,p.e+c.2.1*q.size⟩ us
theorem wellFormed_ok (p : Ptr) (bs : List Batch) (ok : wellFormed p bs = true) :
    blocksOkLH p (bs.map (block (pins a b))) = true := by
  induction bs generalizing p with
  | nil => rfl
  | cons u us ih =>
    have size : (block (pins a b) u).size = (block blank u).size := rfl
    simp only [wellFormed,cntF_eq,Bool.and_eq_true] at ok
    simp only [List.map_cons,blocksOkLH,cntF_eq,tw (pins a b),size,Bool.and_eq_true]
    exact ⟨tplCheck_ok a b _ _ _ _ _ _ ok.1,ih _ ok.2⟩
end Trial.Entry.DynamicMatrix.Child.Shape
end
section
namespace Trial.Entry.DynamicMatrix.Child.Shape
open RecursionFast LeanVM.Parameters Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build
open Lvm6 Lvm6.Gsp Lvm6.Ty Lvm6.Node.Dep
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
deriving instance DecidableEq for Coeff
def simple (r : Tag) :=
  match (read blank r).op with
  | .e2 _ _ => false
  | _ => true
def paired : Tag → Tag → Bool
  | .fixed r, .fixed q => twinsTplH [r,q]
  | .linear xs c false, .linear ys d true => decide (c = d) && (ys == xs)
  | _,_ => false
def pairCheck : List Tag → Bool
  | [] => true
  | [r] => simple r
  | r::q::rs => if simple r then pairCheck (q::rs) else paired r q && pairCheck rs
theorem single_ok (s : Pins) (r : Tag) (h : simple r = true) (rs : List Row)
    (ok : twinsTplH rs = true) : twinsTplH (read s r :: rs) = true := by
  cases r with
  | fixed x =>
    obtain ⟨op,ty,args⟩ := x
    cases rs <;> cases op <;> first | exact ok | contradiction
  | digest => cases rs <;> exact ok
  | route => cases rs <;> exact ok
  | linear => contradiction
theorem double_ok (s : Pins) (r q : Tag) (h : simple r = false) (z : paired r q = true)
    (rs : List Row) (ok : twinsTplH rs = true) :
    twinsTplH (read s r :: read s q :: rs) = true := by
  cases r with
  | fixed x =>
    cases q with
    | fixed y =>
      obtain ⟨op,ty,args⟩ := x
      cases op <;> try contradiction
      rename_i f hi
      cases hi
      · simp only [paired,twinsTplH,Bool.and_eq_true] at z
        simp only [read,twinsTplH,Bool.and_eq_true,ok,and_true]
        exact z.1
      · contradiction
    | _ => contradiction
  | digest => contradiction
  | route => contradiction
  | linear xs c hi =>
    cases hi
    · cases q with
      | linear ys d hi =>
        cases hi
        · contradiction
        · simp only [paired,Bool.and_eq_true,decide_eq_true_eq] at z
          obtain ⟨rfl,z⟩ := z
          simp [read,twinsTplH,ok,z]
      | _ => contradiction
    · contradiction
theorem pairCheck_ok (s : Pins) : ∀ xs, pairCheck xs = true →
    twinsTplH (xs.map (read s)) = true
  | [],_ => rfl
  | [r],ok => single_ok s r ok [] rfl
  | r :: q :: rs,ok => by
    rw [pairCheck] at ok
    split at ok
    · rename_i h
      exact single_ok s r h _ (pairCheck_ok s (q::rs) ok)
    · rename_i h
      rw [Bool.and_eq_true] at ok
      exact double_ok s r q (Bool.eq_false_iff.mpr h) ok.1 _ (pairCheck_ok s rs ok.2)
theorem twins_ok (s : Pins) (k e : Nat) (bs : List Batch)
    (ok : (bs.all fun b => pairCheck b.2) = true) :
    twinsOkBH (program s k e bs) = true := by
  simp only [twinsOkBH,program,List.all_map,List.all_eq_true,Function.comp_def]
  intro b hb
  exact pairCheck_ok s _ (List.all_eq_true.mp ok b hb)
end Trial.Entry.DynamicMatrix.Child.Shape
end
