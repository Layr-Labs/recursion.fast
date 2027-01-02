import DynamicMatrix76Substitute
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace Shape
def argument (i : Step) (xs : List Addr) (k : Nat) := (xs.getD k default).at i.j
def free (ly : Lay) (i : Step) (xs : List Addr) (k : Nat) : Bool :=
  (xs.getD k default).ty == .K && (ly.cst? (argument i xs k)).isNone
def supported (ly : Lay) (i : Step) : Bool :=
  let slot := decide (ly.slot i.blk i.t i.jf < 1048576)
  match i.tag with
  | .fixed r => decide (r.op ≠ .fixmul)
  | .digest .. => slot
  | .route _ y j => slot && j.choices.all fun d =>
      (ly.cst? (y+d)).isNone && ly.wordK (y+d) == ly.wordK y+d
  | .linear xs _ false => slot && free ly i xs 2 && free ly i xs 3
  | .linear _ _ true => true
def dummy : Program := ⟨0,0,[],[]⟩
def chunk (ly : Lay) (i : Step) : List Mark :=
  let z := Step.inst blank i
  let x : Fin 1048576 := ⟨ly.slot i.blk i.t i.jf % 1048576,by omega⟩
  match i.tag with
  | .fixed _ => Gate.fixed (instEntsX dummy ly z)
  | .digest _ c => Gate.digest x ly.one c
      (ly.argEnts z 0 1 ++ ly.argEnts z 1 (FE.ofK 0)) (ly.resEnts z)
  | .route _ y j => Gate.route x ly.one (ly.wordK y) j (ly.argEnts z 0 1) (ly.resEnts z)
  | .linear xs c false => Gate.extension x ly.one
      (ly.wordK (argument i xs 2)) (ly.wordK (argument i xs 3)) c
      (ly.argEnts z 0 1) (ly.argEnts z 1 1) (ly.resEnts z) (ly.cellEnts .K (i.ck+1) 1)
  | .linear _ _ true => []
private theorem fixed (q : Program) (ly : Lay) (i : Inst) (h : i.row.op ≠ .fixmul) :
    instEntsX dummy ly i = instEntsX q ly i := by
  cases e : i.row.op <;> simp only [instEntsX,e,instEnts]; contradiction
private theorem operand (ly : Lay) (i : Step) (s : Pins) (xs : List Addr) (j : Coeff)
    (ht : i.tag = .linear xs j false) (k : Nat) (ok : free ly i xs k = true) (w : FE) :
    ly.argEnts (i.inst s) k w = [(ly.wordK (argument i xs k),w)] := by
  simp only [free,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none,argument] at ok
  simp only [Step.inst,ht,read,Lay.argEnts,Lay.cellEnts,ok.1,argument,ok.2]
private theorem routed (ly : Lay) (i : Step) (a b : Array Nat)
    (u : Addr) (y : Nat) (j : Offset) (ht : i.tag = .route u y j)
    (ok : supported ly i = true) :
    ly.argEnts (i.inst (pins a b)) 1 (FE.ofK 1) =
      [(ly.wordK y + j.read a b, FE.ofK 1)] := by
  simp [supported,ht] at ok
  obtain ⟨h0,h1⟩ := ok.2 _ (j.choice a b)
  simp only [Step.inst,ht,read,pins,Lay.argEnts]
  change ly.cellEnts .K (y+j.read a b) (FE.ofK 1) = _
  rw [Lay.cellEnts,h0,h1]
theorem chunk_ok (q : Program) (ly : Lay) (i : Step) (a b : Array Nat)
    (ok : supported ly i = true) :
    (chunk ly i).map (Mark.eval a b) = (instEntsX q ly (i.inst (pins a b))).map dense := by
  let x : Fin 1048576 := ⟨ly.slot i.blk i.t i.jf % 1048576,by omega⟩
  have slot (h : ly.slot i.blk i.t i.jf < 1048576) :
      ly.slot i.blk i.t i.jf = x.val := (Nat.mod_eq_of_lt h).symm
  rcases i with ⟨bl,jf,js,t,g,k,e⟩
  cases g with
  | fixed r =>
    simp only [supported,decide_eq_true_eq] at ok
    rw [chunk,Gate.fixed_ok,fixed q ly _ ok]
    rfl
  | digest u c =>
    simp only [supported,decide_eq_true_eq] at ok
    exact Gate.digest_ok a b q ly (Step.inst (pins a b) ⟨bl,jf,js,t,.digest u c,k,e⟩) x c rfl (slot ok)
  | route u y j =>
    have target := routed ly ⟨bl,jf,js,t,.route u y j,k,e⟩ a b u y j rfl ok
    simp only [supported,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact Gate.route_ok a b q ly _ x j (ly.wordK y) rfl (slot ok.1) target
  | linear xs c h =>
    cases h with
    | true => rfl
    | false =>
      simp only [supported,Bool.and_eq_true,decide_eq_true_eq] at ok
      let i : Step := ⟨bl,jf,js,t,.linear xs c false,k,e⟩
      exact Gate.extension_ok a b q ly (i.inst (pins a b)) x c _ _ rfl (slot ok.1.1)
        (operand ly i (pins a b) xs c rfl 2 ok.1.2 _) (operand ly i (pins a b) xs c rfl 3 ok.2 _)
theorem source (nK nE : Nat) (bs : List Batch) (ly : Lay)
    (ok : (steps nK nE bs).all (supported ly) = true) (a b : Array Nat) :
    Source (program (pins a b) nK nE bs) ly a b ((steps nK nE bs).map (chunk ly)) := by
  unfold Source
  rw [← steps_ok]
  generalize steps nK nE bs = xs at *
  induction xs with
  | nil => exact .nil
  | cons i is ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .cons (chunk_ok _ _ _ a b ok.1) (ih ok.2)
end Shape
end Trial.Entry.DynamicMatrix.Child
