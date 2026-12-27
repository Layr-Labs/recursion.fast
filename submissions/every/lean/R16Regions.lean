-- Physical H19 openings for register, mini-bus and signature regions.
import R16Weights
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 640000
namespace Lvm6.H19
open LeanVM.Parameters Lvm Lvm.E2V R13 R13.Packing Lvm6.Node.R14
open Lvm.Q2 Lvm.Har Lvm.Loop Lvm.Loop.Build Lvm6.QK Lvm6.QC Lvm6.Node
open LeanVM.Protocol.Verifier

def placeTest (k a b : ℕ) : Bool :=
  decide (k ≤ 24) && tiles.any fun u =>
    let n := 2^k
    let m := n*(a/n) - u.src
    decide (n*(a/n) = u.src+m ∧ n*(b/n) = u.dst+m ∧ m+n ≤ width u)

theorem position {k a b : ℕ} (h : placeTest k a b = true) :
    Moves k (a/2^k) (b/2^k) := by
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  have e := of_decide_eq_true he
  exact in_tile u hu _ e.1 e.2.1 e.2.2

def checkReg (m : ℕ → ℕ) (q : ℕ × ℕ × ℕ) := placeTest q.1 q.2.2 (m q.2.2)
def moveReg (m : ℕ → ℕ) (q : ℕ × ℕ × ℕ) := (q.1,q.2.1,m q.2.2)
def relocate {α : Type} (p : α × LeanVM.Protocol.Verifier.Placement × List α) : α × LeanVM.Protocol.Verifier.Placement × List α :=
  (p.1,⟨p.2.1.variableCount,movedAt p.2.1.index⟩,p.2.2)
def checkTab (t : Lvm.M3.Tab) (s : ℕ) : Bool :=
  (Mb.sideColsG t s).all fun c => match t.cols[c]? with
    | some (.com _ a) => placeTest t.τ a (movedAt a)
    | _ => true

def regionOK (Ti : Ty.TInst6) : Bool :=
  (regQs (regsOf24 Ti.lay .com)).all (checkReg id) &&
  (regQs (regsOf24 Ti.lay .ks)).all (checkReg movedAt) &&
  (List.range 3).all fun s => Ti.mbT.zipIdx.all fun t => checkTab t.1 s

theorem mbMoves {Ti : Ty.TInst6} (h : regionOK Ti = true) (r : Mb.BusResG) {s : ℕ}
    (hs : s ∈ List.range 3) :
    ∀ p ∈ Mb.mbPartsG Ti.mbT r s, placeTest p.2.1.variableCount p.2.1.index (movedAt p.2.1.index) = true := by
  intro p hp
  simp only [Mb.mbPartsG,List.mem_flatMap,List.mem_filterMap] at hp
  obtain ⟨⟨t,j⟩,ht,c,hc,hp⟩ := hp
  have h' := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 s hs) (t,j) ht
  have hc' := List.all_eq_true.mp h' c hc
  split at hp
  · rename_i _ a ha
    cases hp
    simp only [ha] at hc'
    exact hc'
  · cases hp

theorem regMove {m : ℕ → ℕ} (r : List E2) (q : ℕ × ℕ × ℕ) (h : checkReg m q = true) :
    Projects (fun x => regT r x q) (fun x => regT r x (moveReg m q)) := by
  have t : Projects (chunk q.1 (q.2.2/2^q.1) (Lvm.E2V.eqEvalF (r.take q.1)))
      (chunk q.1 (m q.2.2/2^q.1) (Lvm.E2V.eqEvalF (r.take q.1))) :=
    transport (position h) (isMA_eqEvalF _)
  refine Projects.congr (t.scaled (Lvm.E2V.eqAtF (r.drop q.1) (q.2.1 / 2^q.1))) ?_ ?_ <;>
    intros <;> simp only [regT,moveReg,chunk,mul_assoc]

theorem regPhysical {M : Mem} {Ti : Ty.TInst6} {s : Lvm.Typed.YSrc} {w : ℕ → ℕ}
    {regs : List (Lvm.Typed.YReg × ℕ)} (hA : RegAff Ti s w regs) (rc : List C2)
    (r : List E2) (v : E2) (hr : ∀ p ∈ regs, p.1.log ≤ r.length) (he : rc.map (ev2 M) = r)
    (m : ℕ → ℕ) (hm : (regQs regs).all (checkReg m) = true) :
    Ladder.At24 (· = M) (cut (Ty.regClaimE Ti s w r v)) (regClaimG rc ((regQs regs).map (moveReg m))) := by
  refine at_cut (r := (fun x => (((regQs regs).map (moveReg m)).map (regT r x)).sum,v)) ?_ ?_
  · intro c M' hP x gate _
    subst M'
    refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz => hs_bind (hs_g2Const 1 z) fun one hone =>
      hs_mono (hs_regsG hz (ev2_one' hone) rc x _ z) fun o ho => ?_)
    rw [ho,ev2_of_zero hz, zero_add,he]
  · refine Projects.congr (projectList (s := regQs regs) (f := regT r)
      (g := fun x q => regT r x (moveReg m q)) (fun q h => regMove r q (List.all_eq_true.mp hm q h))) ?_ ?_
    · exact fun x _ => regClaimE_eq hA hr v x
    · intro x _
      simp only [List.map_map,Function.comp_def]

theorem partMove (p : E2 × LeanVM.Protocol.Verifier.Placement × List E2)
    (h : placeTest p.2.1.variableCount p.2.1.index (movedAt p.2.1.index) = true) :
    let term := fun (x : List E2) (q : E2 × LeanVM.Protocol.Verifier.Placement × List E2) =>
      q.1 * Mb.eqAboveG q.2.1 x * Lvm.E2V.eqEvalF q.2.2 (x.take q.2.1.variableCount)
    Projects (fun x => term x p) (fun x => term x (relocate p)) := by
  obtain ⟨a,⟨k,j⟩,u⟩ := p
  have t : Projects (chunk k (j/2^k) (Lvm.E2V.eqEvalF u))
      (chunk k (movedAt j/2^k) (Lvm.E2V.eqEvalF u)) := transport (position h) (isMA_eqEvalF _)
  refine Projects.congr (t.scaled a) ?_ ?_ <;> intros <;>
    simp only [Mb.eqAboveG_eq,relocate,chunk,mul_assoc]

theorem sum24 (ps : List (E2 × LeanVM.Protocol.Verifier.Placement × List E2)) (v : E2) (x : List E2) (hx : x.length = 24) :
    (Mb.sumClaimG 24 ps v).onStack.1 x =
      (ps.map fun q => q.1 * Mb.eqAboveG q.2.1 x * Lvm.E2V.eqEvalF q.2.2 (x.take q.2.1.variableCount)).sum := by
  simp only [Mb.sumClaimG,Mb.BClaimG.onStack,Mb.eqAboveG_eq,List.take_of_length_le (le_of_eq hx),
    List.drop_eq_nil_of_le (le_of_eq hx), Lvm.E2V.eqAtF,one_mul,Lvm.E2V.sumF_eq_sum]

theorem mbPhysical {M : Mem} {Ti : Ty.TInst6} (hm : regionOK Ti = true) (r : Mb.BusResG)
    {s : ℕ} (hs : s ∈ List.range 3) (qs : List (C2 × LeanVM.Protocol.Verifier.Placement × List C2))
    (hp : partsV M qs = Mb.mbPartsG Ti.mbT r s) (v : E2) :
    Ladder.At24 (· = M) (cut (Mb.sumClaimG 24 (Mb.mbPartsG Ti.mbT r s) v).onStack)
      (MbS.mbClaimFG 24 (qs.map relocate)) := by
  set ps := Mb.mbPartsG Ti.mbT r s
  refine at_cut (MbS.mbClaimF_ok _ _ _ (ps.map relocate) v r.point ?_ ?_) ?_
  · intro M' hM
    subst M'
    rw [← hp]
    simp only [partsV,List.map_map,Function.comp_def,relocate]
  · intro p h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact MbS.mbPartsG_pt Ti.mbT r s q hq
  · let term := fun (x : List E2) (q : E2 × LeanVM.Protocol.Verifier.Placement × List E2) =>
      q.1 * Mb.eqAboveG q.2.1 x * Lvm.E2V.eqEvalF q.2.2 (x.take q.2.1.variableCount)
    refine Projects.congr (projectList (s := ps) (f := term) (g := fun x q => term x (relocate q))
      (fun q h => partMove _ (mbMoves hm r hs _ h))) (sum24 ps v) ?_
    intro x hx
    rw [sum24 _ _ x hx,List.map_map]
    rfl

#print axioms mbPhysical
#print axioms regPhysical
end Lvm6.H19

namespace Lvm6.H19
open LeanVM.Parameters Lvm Lvm.E2V R13 R13.Packing Lvm6.Node.R14
open Lvm.Q2 Lvm.Har Lvm.Loop Lvm.Loop.Build Lvm6.QK Lvm6.QC Lvm6.Node

private theorem eqAtF_split2 (a b : List E2) {u : ℕ} (hu : u < 2 ^ a.length) (v : ℕ) :
    Lvm.E2V.eqAtF (a ++ b) (u + 2 ^ a.length * v) = Lvm.E2V.eqAtF a u * Lvm.E2V.eqAtF b v := by
  rw [Lvm.E2V.eqAtF_append, Lvm.E2V.eqAtF_mod a (u + _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hu, zero_add]

theorem sigBits (x : List E2) (hx : x.length = 24) :
    Lvm.E2V.eqAtF (x.drop 11) 1856 =
      Lvm.E2V.eqAtF ((x.take 18).drop 11) 64 * Lvm.E2V.eqAtF (x.drop 18) 14 := by
  have ht : ((x.drop 11).take 7).length = 7 := by simp [hx]
  have hh := eqAtF_split2 ((x.drop 11).take 7) ((x.drop 11).drop 7)
    (u := 64) (by rw [ht];decide) 14
  rw [ht,List.take_append_drop,List.drop_drop] at hh
  rw [List.drop_take]
  exact hh

theorem sigMove {Ti : Ty.TInst6} {bg : ℕ} (hA : RegAff Ti .sigma Ti.sigmaW [(⟨bg,11,.sigma⟩,2^17)])
    (r : List E2) (v : E2) (hry : 11 ≤ r.length) :
    Projects (Ty.recClaimG 18 recOff24 (Ty.regClaimE Ti .sigma Ti.sigmaW r v)).1
      (fun x => regT r x (11,bg,15*H14)) := by
  have hw : checkReg (fun _ => 15*H14) (11,bg,29*H14) = true := by
    change placeTest 11 (29*H14) (15*H14) = true
    decide
  refine Projects.congr (regMove r (11,bg,29*H14) hw) ?_ (fun _ _ => rfl)
  intro x hx
  dsimp only [Ty.recClaimG]
  rw [regClaimE_eq hA (by intro p hp; rw [List.mem_singleton] at hp; subst p; exact hry),
    Mb.eqAboveG_eq]
  simp only [regQs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,regT,List.take_take]
  change Lvm.E2V.eqAtF (x.drop 18) 14 *
      (Lvm.E2V.eqAtF (r.drop 11) (bg/2^11) * Lvm.E2V.eqAtF ((x.take 18).drop 11) 64 *
      Lvm.E2V.eqEvalF (r.take 11) (x.take 11)) =
      Lvm.E2V.eqAtF (r.drop 11) (bg/2^11) * Lvm.E2V.eqAtF (x.drop 11) 1856 *
      Lvm.E2V.eqEvalF (r.take 11) (x.take 11)
  rw [sigBits x hx]
  ac_rfl

theorem sigPhysical {M : Mem} {Ti : Ty.TInst6} (hok : Ti.Ok) {bg : ℕ}
    (hf : (Ti.lay.yregs.filter fun r ↦ r.src == .sigma) = [⟨bg,QD.sigLog,.sigma⟩])
    (hw : ∀ j < 2^QD.sigLog, Ti.sigmaW (bg+j) = QD.sB+j)
    (rc : List C2) (r : List E2) (v : E2) (hry : 11 ≤ r.length) (he : rc.map (ev2 M) = r) :
    Ladder.At24 (· = M) (cut (Ty.recClaimG 18 recOff24 (Ty.regClaimE Ti .sigma Ti.sigmaW r v)))
      (regClaimG rc [(QD.sigLog,bg,15*H14)]) := by
  have hmem : (⟨bg,11,.sigma⟩ : Lvm.Typed.YReg) ∈ Ti.lay.yregs := by
    exact (List.mem_filter.mp (show (⟨bg,11,.sigma⟩ : Lvm.Typed.YReg) ∈
      Ti.lay.yregs.filter (fun r => r.src == .sigma) from hf.symm ▸ List.mem_singleton_self _)).1
  have hA : RegAff Ti .sigma Ti.sigmaW [(⟨bg,11,.sigma⟩,2^17)] := by
    refine ⟨by rw [hf];rfl,fun p hp => ?_⟩
    rw [List.mem_singleton] at hp
    subst p
    exact ⟨QD.ok_aligned hok _ hmem,by change (2:ℕ)^17 % 2^11 = 0; decide,hw⟩
  refine at_cut (r := (fun x => regT r x (11,bg,15*H14),v)) ?_ (sigMove hA r v hry)
  intro c M' hP x gate _
  subst M'
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz => hs_bind (hs_g2Const 1 z) fun one hone =>
    hs_mono (hs_regsG hz (ev2_one' hone) rc x _ z) fun o ho => ?_)
  rw [ho,ev2_of_zero hz,zero_add,he,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rfl

theorem outMove : Moves 19 6 6 :=
  position (k := 19) (a := 3145728) (b := 3145728) (by decide)

theorem tiedMove {l : ℕ} (hl : l ∈ List.range 25) :
    Moves 13 (15*32+l) (movedAt (30*H14 + 8192*l) / 8192) := by
  have h : ∀ i ∈ List.range 25, placeTest 13 (30*H14+8192*i) (movedAt (30*H14+8192*i)) = true := by
    decide +kernel
  have e : (30*H14 + 8192*l) / 2^13 = 15*32+l := by unfold H14; omega
  have hm := position (h l hl)
  rw [e] at hm
  exact hm

theorem inMove {l : ℕ} (hl : l ∈ Finset.range 25) : Moves 13 (6*64+l) (6*64+l) := by
  have h := Finset.mem_range.mp hl
  refine in_tile ⟨3145728,3145728,19⟩ (by simp [tiles]) (8192*l) ?_ ?_ ?_ <;>
    norm_num [width] <;> omega

theorem projectIn (lam p : List E2) (hp : p.length = 13) (v : E2) :
    let c := laneSum14 lam p 25 (6*64) 11 v
    Projects c.1 c.1 := by
  dsimp only [laneSum14]
  refine projectSum (s := Finset.range 25) ?_
  intro i hi
  exact (projectBits (inMove hi) hp).scaled _

#print axioms sigPhysical
#print axioms projectIn
end Lvm6.H19
