import FourCheckpointChild
import FourCheckpointSwitch
import Lvm6VTwBMA

set_option autoImplicit false

namespace Lvm6.KBB.Four
open LeanVM.Parameters Lvm Lvm.E2V Lvm6.FrobK Lvm6.Ty Finset

/-- Block indices have their low eight address bits removed. -/
def xBlock (j : ℕ) := 29*256+4*j
def resultBlock (j : ℕ) := 37*256+4*j
def checkpointBlock (j : ℕ) := 32*(j/2)+16*(j%2)+12

def blockDest (b : ℕ) : ℕ :=
  if 37*256 ≤ b ∧ b < 37*256+136 ∧ b%4=0 then b-8*256
  else if 29*256 ≤ b ∧ b < 29*256+136 ∧ b%4=0 then checkpointBlock ((b-29*256)/4)
  else b

theorem childAddr_block (b i : ℕ) (hi : i<256) :
    childAddr (256*b+i) = 256*blockDest b+i := by
  unfold childAddr messageSource inputAddr freshRow blockDest checkpointBlock
  split_ifs <;> omega

private theorem selectSum (base b : ℕ) (hbase : base%4=0) (f : ℕ → E2) :
    (∑ j ∈ range 34, if b=base+4*j then f j else 0) =
      if base≤b ∧ b<base+136 ∧ b%4=0 then f ((b-base)/4) else 0 := by
  split_ifs with h
  · rw [sum_eq_single ((b-base)/4)]
    · rw [if_pos (by omega)]
    · intro j _ hj
      rw [if_neg (by omega)]
    · intro hn
      exact False.elim (hn (mem_range.mpr (by omega)))
  · exact sum_eq_zero fun j hj => if_neg (by have := mem_range.mp hj; omega)

private theorem summedSelection (base : ℕ) (hb : base+136 ≤ 16384)
    (F : ℕ → ℕ → E2) :
    (∑ b ∈ range 16384, ∑ j ∈ range 34, if b=base+4*j then F b j else 0) =
      ∑ j ∈ range 34, F (base+4*j) j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [sum_ite_eq',if_pos (mem_range.mpr (by omega))]

theorem redirectSum (F : ℕ → ℕ → E2) :
    (∑ b ∈ range 16384, F b (blockDest b)) =
      (∑ b ∈ range 16384, F b b) +
      (∑ j ∈ range 34, (F (xBlock j) (checkpointBlock j) + F (xBlock j) (xBlock j))) +
      (∑ j ∈ range 34, (F (resultBlock j) (xBlock j) + F (resultBlock j) (resultBlock j))) := by
  have atBlock (b : ℕ) : F b (blockDest b) = F b b +
      (∑ j ∈ range 34, if b=29*256+4*j then F b (checkpointBlock j)+F b b else 0) +
      (∑ j ∈ range 34, if b=37*256+4*j then F b (xBlock j)+F b b else 0) := by
    rw [selectSum _ _ (by decide),selectSum _ _ (by decide)]
    unfold blockDest xBlock
    split_ifs <;> try omega
    all_goals try rw [show 29*256+4*((b-37*256)/4)=b-8*256 by omega]
    all_goals try simp only [add_zero,zero_add]
    all_goals linear_combination -(F b b) * two_eq_zero_E2
  rw [sum_congr rfl (fun b _ => atBlock b)]
  rw [sum_add_distrib,sum_add_distrib]
  rw [summedSelection (29*256) (by decide),summedSelection (37*256) (by decide)]
  rfl

/-- A translated 256-word block, with separate low and high coordinates. -/
def blockWeight {F : Type} [Field F] (W : List F → F) (src dst : ℕ) (p : List F) : F :=
  W (p.take 8 ++ bitsF src 14) * eqAtF (p.drop 8) dst

/-- Block correction for the two characteristic-two verifier fields. -/
def pushedWeight {F : Type} [Field F] (W : List F → F) (p : List F) : F :=
  W p + (∑ j ∈ range 34, (blockWeight W (xBlock j) (checkpointBlock j) p +
    blockWeight W (xBlock j) (xBlock j) p)) +
    ∑ j ∈ range 34, (blockWeight W (resultBlock j) (xBlock j) p +
      blockWeight W (resultBlock j) (resultBlock j) p)

private theorem restrictMA {k : ℕ} (b : List E2) (W : List E2 → E2) (h : IsMA (k+b.length) W) :
    IsMA k (fun p => W (p ++ b)) := by
  induction k generalizing W with
  | zero => trivial
  | succ k ih =>
    rw [show k+1+b.length=(k+b.length)+1 by omega] at h
    exact ⟨fun t p hp => h.1 t (p++b) (by simp [hp]),
      ih (fun p => W (0::p)) h.2.1, ih (fun p => W (1::p)) h.2.2⟩

theorem pushedWeight_ma (W : List E2 → E2) (hw : IsMA 22 W) : IsMA 22 (pushedWeight W) := by
  have block (src dst : ℕ) : IsMA 22 (blockWeight W src dst) := by
    unfold blockWeight
    have hw' : IsMA (8+(bitsF src 14 : List E2).length) W := by rw [bitsF_length]; exact hw
    exact IsMA.mul_split (isMA_eqAtF 14 dst) 8 (f := fun p => W (p++bitsF src 14)) (restrictMA (k:=8) _ _ hw')
  exact (hw.add (isMA_finsetSum _ _ fun j _ => (block _ _).add (block _ _))).add
    (isMA_finsetSum _ _ fun j _ => (block _ _).add (block _ _))

private theorem splitBits (b i : ℕ) (hi : i<256) :
    (bitsF (256*b+i) 22 : List E2) = bitsF i 8 ++ bitsF b 14 := by
  rw [← List.take_append_drop 8 (bitsF (256*b+i) 22 : List E2),
    Mb.bitsF_take _ _ _ (by decide),Mb.bitsF_drop _ _ _ (by decide)]
  rw [show (256*b+i)/2^8=b by omega,add_comm (256*b) i]
  exact congrArg (· ++ bitsF b 14) (Ty.bitsF_add_mul 8 i b)

private def blockSum (W : List E2 → E2) (q : Stack) (src dst : ℕ) : E2 :=
  ∑ i ∈ range 256, W (bitsF (256*src+i) 22) * algebraMap K E2 (q (256*dst+i))

private theorem dotSplit (W : List E2 → E2) (q : Stack) :
    dotM 22 W q = ∑ b ∈ range 16384, blockSum W q b b := by
  unfold dotM
  rw [Fin.sum_univ_eq_sum_range (fun x => W (boolPt 22 x) * algebraMap K E2 (q x))]
  simp only [Ty.boolPt_eq_bitsF]
  exact sum_range_mulK 16384 256 _

private theorem dotBlock (W : List E2 → E2) (src dst : ℕ) (hd : dst<16384) (q : Stack) :
    dotM 22 (blockWeight W src dst) q = blockSum W q src dst := by
  rw [dotSplit]
  have term (b i : ℕ) (hb : b<16384) (hi : i<256) :
      blockWeight W src dst (bitsF (256*b+i) 22) =
        if b=dst then W (bitsF (256*src+i) 22) else 0 := by
    unfold blockWeight
    rw [splitBits _ _ hi,splitBits _ _ hi,List.take_left' (bitsF_length ..), List.drop_left' (bitsF_length ..),
      eqAtF_bitsF_lt (m:=14) hb hd]
    by_cases h : b = dst
    · simp [h]
    · simp [h, Ne.symm h]
  rw [sum_eq_single dst]
  · unfold blockSum
    exact sum_congr rfl fun i hi => by rw [term _ _ hd (mem_range.mp hi),if_pos rfl]
  · intro b hb hne
    unfold blockSum
    exact sum_eq_zero fun i hi => by rw [term _ _ (mem_range.mp hb) (mem_range.mp hi),if_neg hne,zero_mul]
  · exact fun hn => False.elim (hn (mem_range.mpr hd))

theorem dot_childStack (W : List E2 → E2) (q : Stack) :
    dotM 22 (pushedWeight W) q = dotM 22 W (childStack q) := by
  have E : dotM 22 W (childStack q) =
      ∑ b ∈ range 16384, blockSum W q b (blockDest b) := by
    rw [dotSplit]
    exact sum_congr rfl fun b _ => sum_congr rfl fun i hi => by
      unfold childStack Function.comp
      rw [childAddr_block b i (mem_range.mp hi)]
  rw [E, redirectSum]
  unfold pushedWeight
  simp only [dotM_add,dotM_sum,dotSplit W q]
  apply congrArg₂ (· + ·)
  · apply congrArg (_ + ·)
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [dotBlock _ _ _ (by unfold checkpointBlock; omega),dotBlock _ _ _ (by unfold xBlock; omega)]
  · refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [dotBlock _ _ _ (by unfold xBlock; omega),dotBlock _ _ _ (by unfold resultBlock; omega)]

def pushedClaim (c : StackClaim6) : StackClaim6 := (pushedWeight c.1, c.2)

theorem pushedClaim_holds (c : StackClaim6) (q : Stack) :
    (pushedClaim c).Holds 22 q ↔ c.Holds 22 (childStack q) := by
  simp only [holds_iff_dotM,pushedClaim,dot_childStack]

open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.PhB Lvm6.SPB Lvm6.ProgB Lvm6.Ride
open scoped ENNReal

theorem childPlane (o : OutB) (q : Stack) :
    (wBitOf o).Holds 22 (childStack q) ↔ (wBitOf o).Holds 22 q := by
  have term (a : Fin (2^22)) (z : ℕ) :
      eqPt (wBitOf o).pt (boolPt 22 a) * bitE (childStack q a) z =
      eqPt (wBitOf o).pt (boolPt 22 a) * bitE (q a) z := by
    by_cases h : a.val / 65536 = 32
    · have e : childStack q a.val = q a.val := by
        unfold childStack Function.comp childAddr messageSource
        rw [if_neg (by omega),if_neg (by omega)]
      rw [e]
    · have hz : eqPt (wBitOf o).pt (boolPt 22 a) = 0 := by
        rw [SP.eqPtN (wBitOf_pt_length o)]
        simp only [wBitOf,eqAtF_append,List.length_ofFn]
        rw [eqAtF_bitsF_lt (by decide : 32<2^6)
            (show a.val/2^16<2^6 by have := a.isLt; omega),if_neg (show a.val/2^16≠32 from h),mul_zero]
      rw [hz,zero_mul,zero_mul]
  unfold BitClaim.Holds
  simp_rw [term]

abbrev FrontOut := (CoreOut × List E2) × OutB

noncomputable def front (Ti : TInst6) (x : Hdr) (y : E2) : VerifierProgram FrontOut := do
  let o ← sponge Ti x.accIn.2 y
  let t ← Six.typed Ti x y o.1.2.1
  pure (o,t)

def eligibleStack (Ti : TInst6) (x : Hdr) (y : E2) (q : Stack) : Prop :=
  spongeGood q ∧ Six.childRelation Ti x y (childStack q)

noncomputable def afterFrob (Ti : TInst6) (p : FrontOut) : List StackClaim6 :=
  [pushedClaim (cLinkD p.1.2),leafClaimB p.1.1.2.2,
    pushedClaim (Six.region Ti p.2.ry2 (sumF p.2.rv))]

def frontHolds (Ti : TInst6) (p : FrontOut) (q : Stack) : Prop :=
  (p.1.1.1.CycleHolds true 0 (logicalStack q) ∧ (wBitOf p.2).Holds 22 q) ∧
    ∀ c ∈ afterFrob Ti p, c.Holds 22 q

set_option maxRecDepth 6000 in
open Classical in
noncomputable def frontSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (stk : β → Stack) (R : β → Prop)
    (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : ComRegOk Ti) (x : Hdr) (y : E2) :
    Spec (front Ti x y) (Doomed C fun q ↦ eligibleStack Ti x y (stk q) ∧ R q)
      (fun p h ↦ p.1.1.1.point.length = 16 ∧ Doomed C (fun q ↦ frontHolds Ti p (stk q) ∧ R q) h)
      εI 0 0 := by
  let st := fun q ↦ childStack (stk q)
  let rd := riderQ2 Ti.Q Ti.lay hok.1 (fun q ↦ Six.childWords Ti x y (st q))
  unfold front
  refine ((spongeSpec hst hcard R Ti rd stk x.accIn.2 y).mono (fun _ hd ↦ Doomed.mono hd fun q hq ↦ ?_)
    (fun _ _ hp ↦ hp) (le_of_eq K.εS_eq_εI) le_rfl le_rfl).bind' fun o ↦ ?_
  · refine ⟨⟨hq.1,fun t ht ↦ wiringRel_of_zeroOnQ2 Ti.Q Ti.lay hok.1 _ hq.2.1 t ht,?_,?_⟩,hq.2.2.2.2⟩
    · simpa only [Six.accValue,childAccPoint] using hq.2.2.1
    · simpa only [Six.accValue,childAccPoint] using hq.2.2.2.1
  by_cases hs : CoreShape o.1 ∧ o.2.length=18
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hs ⟨hp.1,hp.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let extra := fun q ↦ o.1.1.CycleHolds true 0 (logicalStack (stk q)) ∧
    (cLinkB o.2).Holds 22 (logicalStack (stk q)) ∧ (leafClaimB o.1.2.2).Holds 22 (stk q) ∧ R q
  refine ((Six.typedSpec hst st extra Ti hok hlay hc x y o.1.2.1 hs.1.2.2.1).mono
    (fun _ hd ↦ Doomed.mono hd.2.2 fun q hq ↦ ⟨hq.2.1,hq.2.2.1,hq.2.2.2.1,hq.1,hq.2.2.2.2⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  refine (Spec.ret _).mono (fun _ hd ↦ ⟨hs.1.1,Doomed.mono hd fun q hq ↦ ?_⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  rcases hq with ⟨⟨⟨he,hp⟩,rest⟩,hr⟩
  simp only [afterFrob,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at rest
  have hlink := (holds_cLinkD (by simp [hs.2]) (st q)).mp ((pushedClaim_holds _ _).mp rest.1)
  rw [childSponge] at hlink
  exact ⟨⟨(childPlane _ _).mpr hp,(pushedClaim_holds _ _).mp rest.2.2⟩,he,hlink,rest.2.1,hr⟩

abbrev PhaseOutput := StackClaim6 × List StackClaim6

noncomputable def openingPhase (Ti : TInst6) (x : Hdr) (y : E2) : VerifierProgram PhaseOutput := do
  let p ← front Ti x y
  let fin ← frobEndBFour p.1.1.1 (wBitOf p.2)
  pure (fin, afterFrob Ti p)

def phaseHolds (out : PhaseOutput) (q : Stack) : Prop :=
  out.1.Holds 22 q ∧ ∀ c ∈ out.2, c.Holds 22 q

theorem phaseDoom (Ti : TInst6) (hok : Ti.Ok) (hlay : QD.TyLayOk Ti) (hc : ComRegOk Ti)
    (x : Hdr) (y : E2) : DoomSpec (openingPhase Ti x y) (eligibleStack Ti x y) phaseHolds := by
  apply K.doomSpec_of
  intro β _ C hst hcard stk R
  refine ⟨?_⟩
  unfold openingPhase
  refine (frontSpec hst hcard stk R Ti hok hlay hc x y).bind' fun p ↦ ?_
  by_cases hp : p.1.1.1.point.length=16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hp hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let extra := fun q : β ↦ (∀ c ∈ afterFrob Ti p, c.Holds 22 (stk q)) ∧ R q
  refine ((frobEndSpecBFour hst hcard stk extra p.1.1.1 hp (wBitOf p.2)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun _ h ↦ ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
    (fun _ _ h ↦ h) (le_of_eq K.εS_eq_εI) le_rfl le_rfl).bind' fun fin ↦ ?_
  exact (Spec.ret (Post := fun out ↦ Doomed C (fun q ↦ phaseHolds out (stk q) ∧ R q))
    (fin, afterFrob Ti p)).mono (fun _ hd ↦ Doomed.mono hd fun _ h ↦ ⟨h.1.1,h.1.2,h.2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem phaseMA (Ti : TInst6) (x : Hdr) (y : E2) :
    RetAll (fun out : PhaseOutput ↦ out.1.Multiaffine 22 ∧ (∀ c ∈ out.2, c.Multiaffine 22) ∧ out.2.length=3)
      (openingPhase Ti x y) := by
  unfold openingPhase
  refine RetAll.bind (RetAll.of_forall (fun p ↦ ?_) _)
  apply RetAll.bind
  refine (frobEndB_maFour _ _).mono fun _ hm ↦ ⟨hm,?_,rfl⟩
  intro c hc
  simp only [afterFrob,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact (pushedWeight_ma _ (isMA_cLinkD _)).multiaffine
  · exact leafClaimB_multiaffine _
  · exact (pushedWeight_ma _ (Six.isMA_region _ _ _ _)).multiaffine

end Lvm6.KBB.Four

namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V
open Lvm6.KPack Lvm6.QK Lvm6.Ride Lvm6.SPB Lvm6.Ty Lvm6.PhB

section Transcript
variable (L : List V.Lev)

private def firstItems : List Item :=
  [.G 1] ++ ([.G 1] ++ (rep 16 (rnd 2 2) ++ (rep 9 (rnd 2 2) ++ ([.E 7] ++ [.G 3]))))

/-- Layer 2 with the riders (quadratic position rounds): `5 × G(1)` (`τ'`), `G(1)` (`μ`), `G(1)` (`ρ_1`), 16 pack
rounds, two quadratic rounds, the accumulator's end, three quadratic rounds, `E(3)`, `G(2)` (`γ`), `G(1)` (`ρ_w`), a
tree boundary, four quadratic rounds, the pivot `E(5) G(3)`, a tree boundary. -/
private def secondItems : List Item :=
  rep 5 [.G 1] ++ ([.G 1] ++ ([.G 1] ++ (rep 16 (rnd 2 2) ++ (rep 2 (rnd 2 2) ++ (Ride.accEndItems ++
    (rep 3 (rnd 2 2) ++ ([.E 3] ++ ([.G 2] ++ ([.G 1] ++ (Ride.treeEndItems ++ (rep 4 (rnd 2 2) ++
      (([.E 5] ++ [.G 3]) ++ Ride.treeEndItems))))))))))))

private def thirdItems : List Item :=
  [.G 1] ++ (rep 16 (rnd 2 2) ++ (rep 5 (rnd 2 2) ++ (Ride.treeEndItems ++
    (rep 4 (rnd 2 2) ++ ([.E 7] ++ [.G 3])))))

private def lastItems : List Item :=
  [.G 1] ++ (rep 16 (rnd 2 2) ++ (rep 2 (rnd 2 2) ++ (Ride.treeLastItems ++
    (rep 6 (rnd 2 2) ++ ([.E 1] ++ (rep 1 (rnd 2 2) ++ ([.E 4] ++ [.G 3])))))))

private theorem pivotBaseOps (n : ℕ) (total base : E2) : FollowsQ (fun _ ↦ True)
    (pivotWithBase n total base) (opsOf L [.E n] ++ opsOf L [.G 3]) := by
  unfold pivotWithBase
  exact FollowsQ.bind (fq_e2Reads L n) fun _ _ ↦ (fq_e2Sample L 3 3).bind_ret fun _ _ ↦ trivial

private theorem pivotOps (n : ℕ) (total : E2) : FollowsQ (fun _ ↦ True)
    (pivot true n total) (opsOf L [.E (n+1)] ++ opsOf L [.G 3]) := by
  unfold pivot
  simp only [ite_true]
  rw [ops_E,List.replicate_succ,List.cons_append]
  exact FollowsQ.bind (o₁ := [.rd]) fq_e2Read fun base _ ↦
    (pivotBaseOps L n total base).congr (by rw [ops_E]; rfl)

private theorem firstOps (s : Start) (hp : s.point.length=16) (hm : s.mask.length=9) (ya yb : E2) :
    FollowsQ (fun o : FirstOut ↦ o.point.length=16) (firstLayer s ya yb) (opsOf L firstItems) := by
  unfold firstItems firstLayer
  simp only [opsOf_append]
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun _ _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun _ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 s.point _).congr (by rw [hp])) fun vp hv ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 s.mask _).congr (by rw [hm])) fun _ _ ↦ ?_
  exact (pivotOps L 6 _).bind_ret fun _ _ ↦ hv.trans hp

private theorem secondOps (phi : List E2 → E2) (pt : List E2) (hp : pt.length=16)
    (v carry scale lam : E2) (pt25 : List E2) :
    FollowsQ (fun r ↦ r.1.point.length=16) (secondLayer phi pt v carry scale lam pt25)
      (opsOf L secondItems) := by
  unfold secondItems secondLayer
  simp only [opsOf_append]
  refine Six.fq_req_bind _ ?_
  refine FollowsQ.bind (fq_e2Samples L _ 1 5) fun _ _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun _ _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun _ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 pt _).congr (by rw [hp])) fun vp hv ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by decide) 2 _) fun l2 _ ↦ ?_
  refine FollowsQ.bind (Ride.fq_accEnd L _ _ _ _ _) fun _ _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by decide) 3 _) fun l3 _ ↦ ?_
  cases WeightedFamily.warp _ (l2.1 ++ l3.1) with
  | none => trivial
  | some val =>
  obtain ⟨zs, x5⟩ := val
  refine FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 2) fun _ _ ↦ ?_
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun _ _ ↦ ?_
  refine FollowsQ.bind (WeightedFamily.fq_treeEndW L _ _ _ _) fun _ _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by decide) 4 _) fun _ _ ↦ ?_
  refine FollowsQ.bind (pivotOps L 4 _) fun _ _ ↦ ?_
  exact (WeightedFamily.fq_treeEndW L _ _ _ _).bind_ret fun _ _ ↦ hv.trans hp

private theorem thirdOps (pt : List E2) (hp : pt.length=16) (v carry treeMul : E2) (root : List E2) :
    FollowsQ (fun r ↦ r.1.point.length=16) (thirdLayer pt v carry treeMul root) (opsOf L thirdItems) := by
  unfold thirdLayer thirdItems
  simp only [opsOf_append]
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun _ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 pt _).congr (by rw [hp])) fun vp hv ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by decide) 5 _) fun _ _ ↦ ?_
  refine FollowsQ.bind (WeightedFamily.fq_treeEndW L _ _ _ _) fun _ _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by decide) 4 _) fun _ _ ↦ ?_
  exact (pivotOps L 6 _).bind_ret fun _ _ ↦ hv.trans hp

private theorem lastOps (pt : List E2) (hp : pt.length=16) (v carry wireMul treeMul : E2) (root pre : List E2) :
    FollowsQ (fun _ ↦ True) (lastLayer pt v carry wireMul treeMul root pre) (opsOf L lastItems) := by
  unfold lastLayer lastItems
  simp only [opsOf_append]
  refine FollowsQ.bind (fq_e2Sample L _ 1) fun _ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 pt _).congr (by rw [hp])) fun vp _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by decide) 2 _) fun _ _ ↦ ?_
  refine FollowsQ.bind (WeightedFamily.fq_treeLastW L _ _ _ _) fun _ _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by decide) 6 _) fun _ _ ↦ ?_
  refine FollowsQ.bind (fq_e2Read.congr (ops_E L 1).symm) fun _ _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by decide) 1 _) fun _ _ ↦ ?_
  exact (pivotBaseOps L 4 _ _).bind_ret fun _ _ ↦ trivial

private def startItems : List Item := rep 13 [.G 1] ++ [.G 4,.D 7]
private def layerItems : List Item := firstItems ++ (secondItems ++ (thirdItems ++ lastItems))

def phaseItems : List Item := ((startItems ++ layerItems) ++ linkItemsB 13) ++ ([.E 1] ++ subTB.bus)

private theorem starterOps : FollowsQ (fun s : Start ↦ s.point.length=16 ∧ s.mask.length=9)
    starter (opsOf L startItems) := by
  have h : FollowsQ (fun o : List E2 × List E2 ↦ o.1.length=13 ∧ o.2.length=8) head (opsOf L startItems) := by
    unfold head startItems
    rw [opsOf_append]
    exact FollowsQ.bind (fq_e2Samples L _ 1 13) fun r hr ↦ (fq_gPoint L _ 4 7).bind_ret fun _ hs ↦ ⟨hr,hs⟩
  unfold starter
  refine h.bind_nil fun o ho ↦ fq_req_ret _ ?_
  simp [Start.point,Start.mask,Six.rhoPowF_length,ho.1,ho.2]

private theorem layersOps (phi : List E2 → E2) (s : Start) (hp : s.point.length=16) (hm : s.mask.length=9)
    (ya yb : E2) : FollowsQ (fun _ ↦ True) (layers phi s ya yb) (opsOf L layerItems) := by
  unfold layerItems layers
  simp only [opsOf_append]
  refine FollowsQ.bind (firstOps L s hp hm ya yb) fun a ha ↦ ?_
  refine FollowsQ.bind (secondOps L phi a.point ha _ _ _ _ _) fun b hb ↦ ?_
  refine FollowsQ.bind (thirdOps L b.1.point hb _ _ _ _) fun c hc ↦ ?_
  exact (lastOps L c.1.point hc _ _ _ _ _ _).bind_ret fun _ _ ↦ trivial

private theorem callerOps (phi : List E2 → E2) (ya yb : E2) :
    Follows (caller phi ya yb) (opsOf L (startItems ++ layerItems)) := by
  rw [opsOf_append]
  unfold caller
  exact (FollowsQ.bind (starterOps L) fun s h ↦ layersOps L phi s h.1 h.2 ya yb).follows

private theorem spongeOps (Ti : TInst6) (ya yb : E2) :
    Follows (sponge Ti ya yb) (opsOf L ((startItems ++ layerItems) ++ linkItemsB 13)) := by
  unfold sponge
  rw [opsOf_append,← List.append_nil (opsOf L (linkItemsB 13))]
  exact Follows.bind' (callerOps L _ _ _) fun _ ↦ Follows.bind' (ksLinkB_follows L 12) fun _ ↦ rfl

private theorem frontOps (Ti : TInst6) (x : Hdr) (y : E2) : Follows (front Ti x y)
    (opsOf L ((startItems ++ layerItems) ++ linkItemsB 13) ++ [.rd]) := by
  unfold front
  exact Follows.bind' (spongeOps L _ _ _) fun o ↦
    Follows.bind' (o₂ := []) (Six.typed_follows _ _ _ o.1.2.1) fun _ ↦ rfl

theorem phaseFollows (Ti : TInst6) (x : Hdr) (y : E2) :
    Follows (openingPhase Ti x y) (opsOf L phaseItems) := by
  unfold openingPhase phaseItems
  rw [opsOf_append,opsOf_append L [V.Item.E 1] subTB.bus,← List.append_assoc]
  refine Follows.bind' (frontOps L _ _ _) fun p ↦ ?_
  rw [← List.append_nil (opsOf L subTB.bus)]
  exact Follows.bind' (frobEndB_followsFour _ _ L) fun _ ↦ rfl

set_option maxRecDepth 8192 in
theorem phaseNC (Ti : TInst6) (x : Hdr) (y : E2) : Stmt.noCommit (openingPhase Ti x y) :=
  QK.nc_of_follows (phaseFollows [] Ti x y) (QK.ops_nocap [] phaseItems (List.all_eq_true.mp
    (show phaseItems.all simpleB = true by decide)))

end Transcript
end Lvm6.KBB.Four
