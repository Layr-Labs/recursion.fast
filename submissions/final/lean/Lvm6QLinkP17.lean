import Lvm6QLink
import Lvm6QFast
import Lvm6QDriveV
import Lvm6P17Memo
set_option autoImplicit false
namespace Lvm6
open Q
noncomputable def opensTabP17:List Open6Q :=
  ([
    ⟨992,74,216,15,20,978,6,2,32⟩,
    ⟨2207,45,256,14,18,2199,7,960,32⟩,
    ⟨2896,29,256,14,17,2891,7,2185,32⟩]:List Open6Q)
private theorem opening_schedule (lv:ℕ→Lv) (n:ℕ) (s:SS) (L:List Item) :
    (sOK lv n s L,opensGo lv s.1 (L.flatMap (itOfs lv))) =
      List.rec (motive:=fun _ => SS → Bool × List Open6Q) (fun _ => (true,[]))
        (fun it _ next s =>
          let a:=sstep lv n s it
          let b:=next a.2
          (a.1 && b.1,
            (match it with
             | .open i =>
               let o:=lv i
               match s.1.caps.find? (·.1 == i) with
               | none => []
               | some (_,ce,co,_) =>
                 [⟨s.1.i,o.t,o.leaf,o.path,o.ht,s.1.i - 1 - o.gap - (o.d - 1),ppa o.ht,ce,co⟩]
             | _ => []) ++ b.2)) L s := by
  induction L generalizing s with
  | nil => rfl
  | cons it its ih =>
    conv_rhs => whnf
    rw [← ih,sOK,List.flatMap_cons]
    cases it <;> simp only [itOfs,List.cons_append,List.nil_append,opensGo,sstep,walk]
    first | rfl | split <;> rfl

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
private theorem schedule_result :
    (sOK (lvOf P17) P17.levels.length (w06,none) (sched6 P17),
      opens6 (lvOf P17) (itsOf P17))=(true,opensTabP17) := by
  rw [opens6,itsOf,sched6_P17_eq,opening_schedule]
  exact Eq.refl (true,opensTabP17)
private theorem paired {α β : Type} {a c:α} {b d:β}
    (h:(a,b)=(c,d)) : a=c ∧ b=d :=
  ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
set_option maxRecDepth 25000 in
theorem opens6_P17:opens6 (lvOf P17) (itsOf P17)=opensTabP17:=
  (paired schedule_result).2
set_option maxRecDepth 25000 in
private theorem schedule_ok:sOK (lvOf P17) P17.levels.length (w06,none) (sched6 P17)=true :=
  (paired schedule_result).1
end Lvm6
namespace Lvm6.Q
open Lvm.QLink
def opensP17:List Open6Q:=opens6 (lvOf Lvm6.P17) (itsOf Lvm6.P17)
theorem opensP17_eq:opensP17=Lvm6.opensTabP17:=Lvm6.opens6_P17
private theorem checked_openings (P:List PE6) (os:List Open6Q)
    (h : ∀ o∈os,(P.drop o.i0).take (o.t * (1 + o.path))=o.plan) :
    opensOKF P os =
      ((os.all fun o => Nat.ble 2 o.i0 && Nat.ble (o.i0 + o.t * (1 + o.path)) P.length) &&
        P.zipIdx.all fun x => !x.1.k.isOpen ||
          os.any fun o => Nat.ble o.i0 x.2 && Nat.blt x.2 (o.i0 + o.t * (1 + o.path))) := by
  rw [opensOKF]
  congr 1
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  constructor
  · intro hall o ho
    exact (Bool.and_eq_true_iff.mp (hall o ho)).1
  · intro hall o ho
    rw [Bool.and_eq_true]
    refine ⟨hall o ho,?_⟩
    rw [Memo.beqBy_eq_decide PE6.beqF_iff,decide_eq_true_eq]
    exact h o ho

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
private theorem plan_windows : ∀ o∈opensTabP17,
    (planP17.drop o.i0).take (o.t * (1 + o.path))=o.plan := by
  simp only [opensTabP17,List.mem_cons,List.not_mem_nil,or_false]
  rintro o (rfl | rfl | rfl) <;> rfl

theorem entry_stream_fold (p:List PE6) (extra:PE6 × Nat → Bool)
    (h:List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
      (fun e _ rest i => (Nat.beq i 0 || Nat.beq (Nat.mod e.len 8) 0) &&
        entryOk6F p e i && extra (e,i) && rest (Nat.add i 1)) p 0=true) :
    streamOkL6F p=true ∧ p.zipIdx.all extra=true:=by
  have step (xs:List PE6) (k:Nat) (hs:
      List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
        (fun e _ rest i => (Nat.beq i 0 || Nat.beq (Nat.mod e.len 8) 0) &&
          entryOk6F p e i && extra (e,i) && rest (Nat.add i 1)) xs k=true) :
      ((if k=0 then xs.tail else xs).all fun e => Nat.beq (e.len % 8) 0)=true ∧
      ((xs.zipIdx k).all fun x => entryOk6F p x.1 x.2)=true ∧
      (xs.zipIdx k).all extra=true:=by
    induction xs generalizing k with
    | nil => simp
    | cons e xs ih =>
      change (_ && _ && _ && _)=true at hs
      simp only [Bool.and_eq_true] at hs
      obtain ⟨aligned,checked,covered⟩:=ih (k+1) hs.2
      simp only [Nat.succ_ne_zero,ite_false] at aligned
      rw [List.zipIdx_cons,List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨?_,⟨hs.1.1.2,checked⟩,hs.1.2,covered⟩
      cases k with
      | zero => exact aligned
      | succ k =>
        exact Bool.and_eq_true_iff.mpr ⟨hs.1.1.1,aligned⟩
  obtain ⟨a,b,c⟩:=step p 0 h
  exact ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,c⟩

theorem qlt_read_count (p:List PE6) (lay:Layout6) :
    (qltEntries6 p lay).length =
      2 + List.rec (motive:=fun _ => Nat) 0
        (fun e _ n => match e.k with | .fs .. | .seed => Nat.succ n | _ => n) p +
        (17 * Lvm.QLink.nBlk (hashedLen6 p) - hashedLen6 p / 8):=by
  have aux (xs:List PE6) (i:Nat) :
      ((xs.zipIdx i).filterMap fun x => match x.1.k with
        | .fs st _ => some (lay.sb + eLane6 p x.2,lay.sb + ansLane6 p st,x.1.len)
        | .seed => some (lay.sb + eLane6 p x.2,lay.sb + ansLane6 p 0,x.1.len)
        | _ => none).length =
        List.rec (motive:=fun _ => Nat) 0
          (fun e _ n => match e.k with | .fs .. | .seed => Nat.succ n | _ => n) xs:=by
    induction xs generalizing i with
    | nil => rfl
    | cons e xs ih =>
      rw [List.zipIdx_cons,List.filterMap_cons]
      conv_rhs => whnf
      cases hk:e.k <;> simp only [List.length_cons,ih]
  simp only [qltEntries6,List.length_append,List.length_map,List.length_range,
    List.length_cons,List.length_nil]
  exact congrArg (fun n => 2+n+(17 * Lvm.QLink.nBlk (hashedLen6 p) - hashedLen6 p / 8)) (aux p 0)

private theorem raw_size_fold (xs:List PE6) :
    hashedLen6 xs=1+List.rec (motive:=fun _ => ℕ) 0
      (fun e _ n => Nat.add (Nat.add 40 e.len) n) xs:=by
  have count (xs:List PE6) :
      (xs.map fun e => 40 + e.len).sum =
        List.rec (motive:=fun _ => ℕ) 0 (fun e _ n => Nat.add (Nat.add 40 e.len) n) xs := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons,List.sum_cons,ih]
      rfl
  exact congrArg (fun n:ℕ => 1+n) (count xs)

private theorem window_test (i:Nat) :
    opensTabP17.any (fun o => Nat.ble o.i0 i && Nat.blt i (o.i0 + o.t * (1+o.path))) =
      ((Nat.ble 992 i && Nat.blt i 2176) ||
        ((Nat.ble 2207 i && Nat.blt i 2882) || (Nat.ble 2896 i && Nat.blt i 3331))) := by
  simp only [opensTabP17,List.any_cons,List.any_nil,Bool.or_false]

private theorem raw_checks (p:List PE6)
    (hw : ∀ o∈opensTabP17,(p.drop o.i0).take (o.t * (1 + o.path))=o.plan)
    (hcap:p.all (fun e => decide (e.len≤RecursionFast.queryCap))=true)
    (h:
      p.length=3340 ∧
      1+List.rec (motive:=fun _ => ℕ) 0 (fun e _ n => Nat.add (Nat.add 40 e.len) n) p=410816 ∧
      List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
        (fun e _ rest i => (Nat.beq i 0 || Nat.beq (Nat.mod e.len 8) 0) &&
          entryOk6F p e i && (!e.k.isOpen ||
            ((Nat.ble 992 i && Nat.blt i 2176) ||
              ((Nat.ble 2207 i && Nat.blt i 2882) || (Nat.ble 2896 i && Nat.blt i 3331)))) &&
          rest (Nat.add i 1)) p 0=true ∧
      Nat.ble (2 + List.rec (motive:=fun _ => Nat) 0
           (fun e _ n => match e.k with | .fs .. | .seed => Nat.succ n | _ => n) p +
           (17 * nBlk 410816 - 410816 / 8)) (2 ^ 11)=true ∧
      opensTabP17.all (fun o => Nat.ble 1 o.path && Nat.blt o.path o.h &&
        (pchunks o.t).all (fun c => Nat.ble c.2 6) &&
        (Nat.ble o.ce 3340 && Nat.ble (410816 / 8 + 1 + o.co / 8 + 4 * 2 ^ (o.h - o.path)) (2 ^ 16)) &&
        Nat.blt o.row (2 ^ 64))=true) :
    streamOkL6F p=true ∧ opensOKF p opensTabP17=true ∧ qOkS6F p opensTabP17 16 6 11=true ∧
    2≤p.length ∧ 17 * nBlk (hashedLen6 p)≤31 * 2 ^ 11 := by
  have hh:hashedLen6 p=410816:=(raw_size_fold p).trans h.2.1
  have bound:p.all (fun e => Nat.blt e.len (2 ^ 64))=true:=by
    rw [List.all_eq_true] at hcap ⊢
    intro e he
    exact Nat.blt_eq.mpr (Nat.lt_of_le_of_lt (of_decide_eq_true (hcap e he)) (by decide))
  obtain ⟨ok,cov⟩:=entry_stream_fold p (fun x => !x.1.k.isOpen ||
      ((Nat.ble 992 x.2 && Nat.blt x.2 2176) ||
        ((Nat.ble 2207 x.2 && Nat.blt x.2 2882) || (Nat.ble 2896 x.2 && Nat.blt x.2 3331)))) h.2.2.1
  refine ⟨ok,?_,?_,?_,?_⟩
  · rw [checked_openings p _ hw,Bool.and_eq_true]
    exact ⟨by rw [h.1];decide,by simp only [window_test];exact cov⟩
  · rw [qOkS6F,qlt_read_count,hh,bound,h.2.2.2.1,Bool.and_eq_true]
    refine ⟨by decide,List.all_eq_true.mpr ?_⟩
    intro o ho
    have cert:=List.all_eq_true.mp h.2.2.2.2 o ho
    simp only [Bool.and_eq_true,Nat.ble_eq] at cert ⊢
    have ce:o.ce≤p.length:=h.1.symm ▸ cert.1.2.1
    have le:=bOff6_mono p ce (Nat.le_refl _)
    rw [bOff6_end,hh] at le
    refine ⟨⟨cert.1.1,?_⟩,cert.2⟩
    rw [← eLane6_eq_F,eLane6]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.div_le_div_right le) _) _) _) cert.1.2.2
  · rw [h.1];decide
  · rw [hh];decide

private theorem linkChecks :
    streamOkL6 (planOf Lvm6.P17)=true ∧
    opensOK (planOf Lvm6.P17) opensP17=true ∧
    qOkS6 (planOf Lvm6.P17) opensP17 16 6 11=true ∧
    (Lvm6.P17.phiVars=43∧Lvm6.hdrLen Lvm6.P17=824∧((planOf Lvm6.P17).getD 0 default).len=7 ∧
      ((planOf Lvm6.P17).getD 1 default).len=856∧2≤(planOf Lvm6.P17).length ∧
      17 * nBlk (hashedLen6 (planOf Lvm6.P17))≤31 * 2 ^ 11∧31 * 2 ^ 11 + 2 * 597≤2 ^ 16) ∧
    simOK Lvm6.P17=true:=by
  have hcap:=planOf_P17.2.2.2.2
  rw [Lvm6.planOf_P17_eq] at hcap
  obtain ⟨h₀,h₁,h₂,hn,hb⟩:=raw_checks planP17 plan_windows hcap (by decide +kernel)
  unfold simOK
  rw [planOf_P17.1,planOf_P17.2.2.2.2,Lvm6.planOf_P17_eq,schedule_ok,opensP17_eq,
    streamOkL6_eq_F,opensOK_eq_F,qOkS6_eq_F]
  exact ⟨h₀,h₁,h₂,⟨by decide,by decide,rfl,rfl,hn,hb,by decide⟩,by decide +kernel⟩
theorem streamOkP17:streamOkL6 (planOf Lvm6.P17)=true:=linkChecks.1
theorem opensOKP17:opensOK (planOf Lvm6.P17) opensP17=true:=linkChecks.2.1
theorem qOkSP17:qOkS6 (planOf Lvm6.P17) opensP17 16 6 11=true:=linkChecks.2.2.1
theorem qOkP17 (lay:Layout6) (hm:16≤lay.m) (hK:6≤lay.K) (haQ:11≤lay.aQ) :
    qOk6 (planOf Lvm6.P17) opensP17 lay=true :=
  qOk6_of_S streamOkP17 (qOkS6_mono qOkSP17 hm hK haQ)
theorem cdConsts_P17 :
    Lvm6.P17.phiVars=43∧Lvm6.hdrLen Lvm6.P17=824∧((planOf Lvm6.P17).getD 0 default).len=7 ∧
      ((planOf Lvm6.P17).getD 1 default).len=856∧2≤(planOf Lvm6.P17).length ∧
      17 * nBlk (hashedLen6 (planOf Lvm6.P17))≤31 * 2 ^ 11∧31 * 2 ^ 11 + 2 * 597≤2 ^ 16:=linkChecks.2.2.2.1
theorem simOK_P17:simOK Lvm6.P17=true:=linkChecks.2.2.2.2
end Lvm6.Q
