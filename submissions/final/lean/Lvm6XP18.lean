import Lvm6XLeft
import Lvm6QFormat
import Lvm6P17Memo
namespace Lvm6.X
open RecursionFast Lvm Lvm.X
@[irreducible] def lensD:List ℕ:=((Lvm6.Q.planOf Lvm6.P17).drop 1).map Lvm6.Q.PE6.len
def leafLsD:List ℕ:=[216,256]
def blocksD:List (ℕ × List (ℕ × ℕ)) :=
  [(1,[(1,1056),(1,40),(21,32),(1,88),(16,32),(1,168),(1,376),(4,32)]),
    (24,[(1,792),(14,72),(12,88)]),
    (1,[(8,72),(1,1064),(11,40),(1,440),(7,32),(1,88),(14,72)]),
    (2,[(12,88),(15,72)]),
    (1,[(12,88),(8,72),(1,88),(7,72),(1,1064),(16,40),(12,72),(1,104),(19,40),(20,72),(1,88),(21,72),(1,168),(1,40),(1,744),(1,32),(1,40),(32,32)]),
    (5,[(1,104),(1,32)]),
    (1,[(1,112),(1,544),(1,40),(16,32),(1,56),(13,32)]),
    (74,[(1,216),(15,64)]),
    (4,[(1,104),(1,32)]),
    (1,[(1,96),(1,288),(1,40),(12,32),(1,56),(7,32)]),
    (45,[(1,256),(14,64)]),
    (4,[(1,104),(1,32)]),
    (1,[(1,8288),(1,40),(4,32)]),
    (29,[(1,256),(14,64)]),
    (1,[(9,72)])]
def isLeafB:Lvm6.Q.EK6→Bool
  | .leaf => true
  | _ => false
theorem decide_eq_leaf (k:Lvm6.Q.EK6):decide (k = .leaf)=isLeafB k:=by cases k <;> rfl
theorem decide_mem_leafLsD (n:ℕ):decide (n∈leafLsD)=(n == 216 || n == 256):=by
  rw [Bool.eq_iff_iff,decide_eq_true_iff]
  simp only [Bool.or_eq_true,beq_iff_eq,leafLsD,List.mem_cons,List.not_mem_nil,or_false]
private theorem lane_sum_direct (l:List ℕ) :
    lanesOf l = List.rec (motive:=fun _ => ℕ) 0
      (fun m _ prev => Nat.add (Nat.add 5 (Nat.div m 8)) prev) l := by
  unfold lanesOf
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    rfl
private theorem check_nat_list (l:List ℕ) :
    (l.all fun n => n % 8 == 0 && decide (n < 2 ^ 32)) =
      l.all (fun n => Nat.beq (Nat.mod n 8) 0 && Nat.blt n 4294967296) := by
  simp only [Lvm6.Memo.decide_lt,Lvm6.Memo.beq_nat]
  rfl
private theorem scan_lengths (p:List Lvm6.Q.PE6) (l:List Nat)
    (h:List.rec (motive:=fun _ => List Nat → Bool) List.isEmpty
      (fun e _ step ys => List.casesOn ys false fun y more =>
        Nat.beq e.len y && Nat.beq (Nat.mod y 8) 0 && Nat.blt y 4294967296 && step more)
      p l=true) :
    ((p.map Lvm6.Q.PE6.len).all fun n => n % 8 == 0 && decide (n < 2 ^ 32))=true ∧
      p.map Lvm6.Q.PE6.len=l:=by
  induction p generalizing l with
  | nil => cases l <;> simp_all
  | cons x xs ih =>
    cases l with
    | nil => exact Bool.noConfusion h
    | cons y ys =>
      change (_ && _ && _ && _)=true at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨a,b⟩:=ih ys h.2
      have eq:x.len=y:=beq_iff_eq.mp ((Lvm6.Memo.beq_nat _ _).trans h.1.1.1)
      rw [List.map_cons,eq,List.all_cons,Bool.and_eq_true]
      exact ⟨⟨Bool.and_eq_true_iff.mpr ⟨(Lvm6.Memo.beq_nat _ _).trans h.1.1.2,(Lvm6.Memo.decide_lt _ _).trans h.1.2⟩,a⟩,
        congrArg (List.cons y) b⟩

theorem factsD :
    ((Lvm6.Q.planOf Lvm6.P17).all (fun e => decide (e.len∈leafLsD) == decide (e.k = .leaf)) &&
      lensD.all (fun len => len % 8 == 0 && decide (len < 2 ^ 32)) &&
      lanesOf lensD == 51346 && lensD == 856 :: blkLens blocksD)=true:=by
  have hA:(fun e:Lvm6.Q.PE6 => decide (e.len∈leafLsD) == decide (e.k = .leaf)) =
      fun e => (Nat.beq e.len 216 || Nat.beq e.len 256) == isLeafB e.k:=by
    funext e; rw [decide_eq_leaf,decide_mem_leafLsD,Lvm6.Memo.beq_nat,Lvm6.Memo.beq_nat]
  rw [hA]; unfold lensD; rw [Lvm6.planOf_P17_eq]
  have h:=scan_lengths (Lvm6.planP17.drop 1) (856 :: blkLens blocksD) (by decide +kernel)
  simp only [Bool.and_eq_true]
  have runs (rs:List (Nat × Nat)) :
      lanesOf (runLens rs)=(rs.map fun r => r.1 * (5 + r.2 / 8)).sum:=by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [show runLens (r :: rs)=List.replicate r.1 r.2 ++ runLens rs from rfl,
        lanesOf_append,lanesOf_replicate,ih,List.map_cons,List.sum_cons]
  have blocks (bs:List (Nat × List (Nat × Nat))) :
      lanesOf (blkLens bs)=(bs.map fun b => b.1 * (b.2.map fun r => r.1 * (5 + r.2 / 8)).sum).sum:=by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [show blkLens (b :: bs)=(List.replicate b.1 (runLens b.2)).flatten ++ blkLens bs from rfl,
        lanesOf_append,lanesOf_flatten_replicate,runs,ih,List.map_cons,List.sum_cons]
  have total:(lanesOf (856 :: blkLens blocksD) == 51346)=true:=by
    have hd (n:Nat) (xs:List Nat) : lanesOf (n::xs)=5+n/8+lanesOf xs:=by
      simp only [lanesOf,List.map_cons,List.sum_cons]
    rw [hd,blocks]
    decide +kernel
  exact ⟨⟨⟨by decide +kernel,h.1⟩,by rw [h.2]; exact total⟩,
    beq_iff_eq.mpr h.2⟩
theorem leafLsD_spec : ∀ e∈Lvm6.Q.planOf Lvm6.P17,(e.len∈leafLsD↔e.k = .leaf):=by
  have h:=factsD
  simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_decide] at h
  exact h.1.1.1
theorem lensOK : ∀ len∈lensD,len % 8=0∧len < 2 ^ 32:=by
  have h:=factsD
  simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact h.1.1.2
theorem lanesD:6 + lanesOf lensD=51352:=by
  have h:=factsD
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  rw [h.1.2]
theorem lensD_blocks:lensD=856 :: blkLens blocksD:=by
  have h:=factsD
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact h.2
def leftSegD:Seg:=leftSegB leafLsD 856 blocksD
theorem segOut_leftSegD (W:ℕ→Word):segOut W false 0 leftSegD=segOut W false 0 (leftSeg leafLsD lensD):=by
  rw [leftSegD,segOut_leftSegB,← lensD_blocks]
theorem factsB :
    (okX leftSegD && depthSeg leftSegD == 2 && segCost leftSegD == 3330810 && segOuts leftSegD == 73241 &&
      segSize leftSegD == 9739 && segLen false (pSegB leafLsD 856 blocksD) == 21887)=true:=by
  decide +kernel
theorem okX_left:okX leftSegD=true:=by
  have h:=factsB; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1
theorem depth_left:depthSeg leftSegD=2:=by
  have h:=factsB; simp only [Bool.and_eq_true,beq_iff_eq] at h; exact h.1.1.1.1.2
theorem segCost_left:segCost leftSegD=3330810:=by
  have h:=factsB; simp only [Bool.and_eq_true,beq_iff_eq] at h; exact h.1.1.1.2
theorem segOuts_left:segOuts leftSegD=73241:=by
  have h:=factsB; simp only [Bool.and_eq_true,beq_iff_eq] at h; exact h.1.1.2
theorem segSize_left:segSize leftSegD=9739:=by
  have h:=factsB; simp only [Bool.and_eq_true,beq_iff_eq] at h; exact h.1.2
theorem pLen:segLen false (pSeg6 leafLsD lensD)=21887:=by
  have h:=factsB
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  rw [← h.2,← segOut_length (fun _ => 0) false _ 0,← segOut_length (fun _ => 0) false _ 0,lensD_blocks]
  rw [pSegB,pSeg6,segOut,segOut,segOut_blksF _ (shift_pieceSeg _ leafLsD),pSegs6_eq]
end Lvm6.X
