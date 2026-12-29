import FourCheckpointPivot
import Lvm6KALayer
import Lvm6Ride
import FourCheckpointRounds
import SixCheckpointCaller

-- FourCheckpointTables.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Finset
section Position
variable {F:Type} [Field F]
def positionTerms {n:ℕ} (a b:Fin n→ℕ→F) (p:List F):F :=
  ∑ i,aMle (a i) 0 p * aMle (b i) 0 p
def positionFamily {n:ℕ} (a b:Fin n→ℕ→F) (acc:List F):F :=
  cubeSumF (positionTerms a b) 9 acc
theorem position_plain {n:ℕ} {β:Type} (a b:β→Fin n→ℕ→F) :
    PlainFamilyF (fun q acc ↦ positionFamily (a q) (b q) acc) 2 9 :=
  cube_plainFamilyF _ 9 fun q pre post ↦ by
    unfold positionTerms aMle
    exact PolyLEF.sum _ fun i _ ↦ polyLEF_mle_mul _ _ 512 512 pre post
theorem position_full {n:ℕ} (a b:Fin n→ℕ→F) {p:List F} (hp:p.length=9) :
    positionFamily a b p=positionTerms a b p:=cubeSumF_full _ hp
theorem position_nil [CharP F 2] {n:ℕ} (a b:Fin n→ℕ→F) :
    positionFamily a b [] = ∑ i,∑ j∈range 512,a i j * b i j:=by
  rw [positionFamily,cubeSumF_nil]
  unfold positionTerms
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j hj
  have em (t:ℕ→F):aMle t 0 (bitsF j 9)=t j:=by
    simpa [aMle] using sum_eqAtF_bitsF (m:=9) (mem_range.mp hj) t
  rw [em,em]
def maskedPositions {n:ℕ} (a:Fin n→ℕ→F) (r:List F) (i:Fin n) (u:ℕ):F :=
  a i u / eqAtF r u
theorem eqAt_ne_zero (r:List E2) (hr:Lvm6.Ride.ne01 r) (u:ℕ):eqAtF r u≠0:=by
  induction r generalizing u with
  | nil => simp [eqAtF_nil]
  | cons x xs ih =>
    have hx:=hr x (by simp)
    have ht:Lvm6.Ride.ne01 xs:=fun t h ↦ hr _ (List.mem_cons_of_mem _ h)
    rw [eqAtF_succ]
    apply mul_ne_zero _ (ih ht _)
    split_ifs
    · exact hx.1
    · intro h
      apply hx.2
      have hh:=addF_eq_zero_iff.mp h
      exact hh.symm
theorem position_eq_family {n:ℕ} {β:Type} (r:List F) (hr:r.length=9)
    (a b:β→Fin n→ℕ→F) :
    EqFamilyF (fun q acc ↦ eqCubeSumF r 9 (positionTerms (maskedPositions (a q) r) (b q)) acc) r 2 :=
  eqCubeSumF_eqFamily r 9 2 hr _ fun q pre post ↦ by
    unfold positionTerms aMle
    exact PolyLEF.sum _ fun i _ ↦ polyLEF_mle_mul _ _ 512 512 pre post
theorem position_eq_nil {n:ℕ} (a b:Fin n→ℕ→E2) (r:List E2) (hr:Lvm6.Ride.ne01 r) :
    eqCubeSumF r 9 (positionTerms (maskedPositions a r) b) [] =
      ∑ i,∑ j∈range 512,a i j * b i j:=by
  rw [eqCubeSumF_nil]
  simp only [positionTerms,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j hj
  have em (t:ℕ→E2):aMle t 0 (bitsF j 9)=t j:=by
    simpa [aMle] using sum_eqAtF_bitsF (m:=9) (mem_range.mp hj) t
  rw [em,em,maskedPositions]
  field_simp [eqAt_ne_zero r hr j]
def cycleB (w:List F) (extra t:ℕ→F) (s:ℕ):F :=
  aTabB w t s + if s=960 then ∑ j∈range 1600,extra j * t j else 0
theorem cycle_sum (w:List F) (extra t:ℕ→F) :
    ∑ s∈range 1024,aTabA t s * cycleB w extra t s =
    ∑ j∈range 1600,(extra j * t j +
      w.getD j 0 * (t j + (1 + t (keccakAlong j 1)) * t (keccakAlong j 2))):=by
  simp only [cycleB,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
    aSlot_sum,mem_range,show 960 < 1024 by decide,ite_true,aTabA_960,one_mul]
  rw [add_comm]
theorem one_slot (p:List F) (h s:ℕ) (d:F) :
    aMle (fun j ↦ if j=s then d else 0) h p =
    if h=s / 512 then eqAtF p (s % 512) * d else 0:=by
  unfold aMle
  dsimp only
  by_cases hit:h=s/512
  · rw [if_pos hit]
    rw [sum_eq_single (s % 512)]
    · rw [if_pos (by omega)]
    · intro j hj hne
      rw [if_neg (by simp only [mem_range] at hj; omega),mul_zero]
    · intro hn
      exact False.elim (hn (mem_range.mpr (Nat.mod_lt _ (by decide))))
  · rw [if_neg hit]
    refine sum_eq_zero fun j hj ↦ ?_
    have hj':=mem_range.mp hj
    rw [if_neg (by omega),mul_zero]
theorem cycle_mle (w p:List F) (extra t:ℕ→F) (h:ℕ) :
    aMle (cycleB w extra t) h p=aMle (aTabB w t) h p +
      if h=1 then aC1 p * (∑ j∈range 1600,extra j * t j) else 0:=by
  have add (a b:ℕ→F):aMle (fun j ↦ a j + b j) h p=aMle a h p + aMle b h p:=by
    simp [aMle,mul_add,sum_add_distrib]
  unfold cycleB
  rw [add,one_slot]
  rfl
private theorem four_blocks (f:ℕ→F) :
    ∑ h∈range 4,∑ u∈range 512,f (512*h+u) = ∑ s∈range 2048,f s:=by
  simpa only [Nat.mul_comm 512] using (sum_range_mulB 4 512 f).symm
theorem cross_halves (w y z:ℕ→F) :
    ∑ h∈range 4,∑ u∈range 512,
      crossA y (512*h+u) * crossB w y z (512*h+u) =
    ∑ j∈range 1600,w j * (y j + (1+y (keccakAlong j 1))*z (keccakAlong j 2)):=by
  exact (four_blocks (fun s ↦ crossA y s * crossB w y z s)).trans (cross_sum w y z)
theorem join_terms {n m:ℕ} (a b:Fin n→ℕ→F) (u v:Fin m→ℕ→F) (p:List F) :
    positionTerms (Fin.addCases a u) (Fin.addCases b v) p =
      positionTerms a b p + positionTerms u v p:=by
  rw [positionTerms,Fin.sum_univ_add]
  simp [positionTerms]
end Position
end Lvm6.KBB.Four
end

-- FourCheckpointPullback.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Finset
variable {F:Type} [Field F]
private theorem shift_sum (d v:ℕ→F) {k l:ℕ} (h:k+l=5) :
    ∑ j∈range 1600,d j * v (keccakAlong j k) =
      ∑ j∈range 1600,d (keccakAlong j l) * v j:=by
  let g:=fun j ↦ d (keccakAlong j l) * v j
  have inv₁ (x:ℕ) (hx:x < 1600):=keccakAlong_along (j:=x) (k:=k) (k':=l) h
  have inv₂ (x:ℕ) (hx:x < 1600):=keccakAlong_along (j:=x) (k:=l) (k':=k) (by omega)
  have hsum:=sum_permF 1600 (fun j ↦ keccakAlong j k) (fun j ↦ keccakAlong j l)
    (fun _ hx ↦ keccakAlong_lt _ hx) (fun _ hx ↦ keccakAlong_lt _ hx)
    inv₂ inv₁ g
  refine Eq.trans (sum_congr rfl fun j hj ↦ ?_) hsum
  simp only [g,inv₁ j (mem_range.mp hj)]
def crossY (a b w:ℕ→F) (j:ℕ):F:=a (keccakAlong j 4) + b 1600 * w j
def crossZ (b w:ℕ→F) (j:ℕ):F :=
  let u:=keccakAlong j 3
  (b u + b 1600) * w u
theorem cross_pullback (a b w y z:ℕ→F) :
    ∑ s∈range 2048,(a s * crossA y s + b s * crossB w y z s) =
      a 1600 + ∑ j∈range 1600,(crossY a b w j * y j + crossZ b w j * z j):=by
  rw [show 2048=1601 + 447 by decide,sum_range_add,sum_range_succ]
  have pad (i:ℕ):crossA y (1601+i)=0∧crossB w y z (1601+i)=0:=by
    simp [crossA,crossB,show ¬1601+i < 1600 by omega,show 1601+i≠1600 by omega]
  simp only [(pad _).1,(pad _).2,mul_zero,add_zero,sum_const_zero]
  have live (j:ℕ) (hj:j∈range 1600) :
      a j * crossA y j + b j * crossB w y z j =
      a j * y (keccakAlong j 1) + (b j * w j) * z (keccakAlong j 2):=by
    simp [crossA,crossB,mem_range.mp hj,mul_assoc]
  rw [sum_congr rfl live]
  simp only [crossA,crossB,lt_irrefl,ite_false,ite_true,mul_one]
  rw [mul_sum]
  have special (j:ℕ):b 1600 * (w j * (y j + z (keccakAlong j 2))) =
      b 1600 * w j * y j + (b 1600 * w j) * z (keccakAlong j 2):=by ring
  simp only [special,sum_add_distrib,crossY,crossZ,add_mul,sum_add_distrib]
  rw [shift_sum a y (k:=1) (l:=4) (by decide),
      shift_sum (fun j ↦ b j * w j) z (k:=2) (l:=3) (by decide),
      shift_sum (fun j ↦ b 1600 * w j) z (k:=2) (l:=3) (by decide)]
  ring
def cycleCoefficient (a b:ℕ→F) (w:List F) (extra:ℕ→F) (x y z:ℕ):F :=
  let linear:=b 960 * ((aW w x y z + aW w ((x+3)%5) y z) + extra (64*(x+5*y)+z))
  let s:=fun i ↦ aSlot i y z
  linear + match x with
    | 0 => a (s 0) + b (s 2) * aW w 3 y z
    | 1 => b (s 0) * aW w 4 y z + b (s 1) * aW w 0 y z
    | 2 => a (s 1)
    | 3 => b (s 1) * aW w 1 y z + b (s 2) * aW w 2 y z
    | _ => a (s 2)
theorem cycle_pullback (a b:ℕ→F) (w:List F) (extra t:ℕ→F) :
    ∑ s∈range 1024,(a s * aTabA t s + b s * cycleB w extra t s) =
      a 960 + ∑ y∈range 5,∑ z∈range 64,∑ x∈range 5,
        cycleCoefficient a b w extra x y z * aT t x y z:=by
  let g (s:ℕ):=a s * aTabA t s + b s * cycleB w extra t s
  change (∑ s∈range 1024,g s)=_
  have gslot (i y z:ℕ) (hi:i < 3) (hy:y < 5) (hz:z < 64) :
      g (aSlot i y z)=a (aSlot i y z) * aT t (2*i) y z +
      b (aSlot i y z) * aRowB w t i y z:=by
    have hh:aSlot i y z≠960:=by unfold aSlot; omega
    simp [g,cycleB,aTabA_slot t hi hy hz,aTabB_slot w t hi hy hz,hh]
  have gpad (i:ℕ):g (961+i)=0:=by
    simp [g,cycleB,aTabA_pad,aTabB_pad,show 961+i≠960 by omega]
  have gs:g 960=a 960 + b 960 * (aLin w t + ∑ j∈range 1600,extra j * t j):=by
    simp [g,cycleB,aTabA_960,aTabB_960]
  rw [sum_slots,gs]
  simp only [gpad,sum_const_zero,add_zero]
  rw [show ∀ u v c:F,u + (v+c)=v + (u+c) by intros; ring,add_right_inj]
  rw [sum1600_xyz,aLin,← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  have hys:=mem_range.mp hy
  have hzs:=mem_range.mp hz
  rw [gslot 0 y z (by decide) hys hzs,gslot 1 y z (by decide) hys hzs,
    gslot 2 y z (by decide) hys hzs]
  simp only [cycleCoefficient,aRowB,aT,sum_range_succ,sum_range_zero,zero_add,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceMul]
  ring
end Lvm6.KBB.Four
end

-- FourCheckpointHead.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Finset
open Lvm.ASM (εS)
open scoped ENNReal
noncomputable def middle (back:Bool) (h:ℕ) (col:ℕ→K) (Y:ℕ→ℕ→K)
    (seg row:ℕ):KeccakState :=
  let m:=seg % 4
  if back then backTwo (6*m) (checkpoint h col Y (m+1) row)
  else roundsFrom (6*m) 4 (checkpoint h col Y m row)
def tableState (h:ℕ) (s:ℕ→ℕ→KeccakState) (u:ℕ) :=
  s (u / 2^h) (u % 2^h)
def headWord (h:ℕ) (s:ℕ→ℕ→KeccakState) (i:ℕ):E2 :=
  let l:=i / 2^(h+3)
  if l < 25 then kF (laneWord (tableState h s (i % 2^(h+3))) l) else 0
def diffTable (h:ℕ) (f b:ℕ→ℕ→KeccakState) (i:ℕ):E2 :=
  headWord h f i + headWord h b i
theorem word_at (h:ℕ) (s:ℕ→ℕ→KeccakState) {u:ℕ} (hu:u < 2^(h+3)) (l:ℕ) :
    headWord h s (u + 2^(h+3)*l) =
      if l < 25 then kF (laneWord (tableState h s u) l) else 0:=by
  simp only [headWord,Lvm.KG.idx_div _ hu,Lvm.KG.idx_mod _ hu]
theorem meet_of_zero (h:ℕ) (col:ℕ→K) (Y:ℕ→ℕ→K)
    (hz:ZeroOnF (diffTable h (middle false h col Y) (middle true h col Y)) [] (h+3+5)) :
    MeetValid h col Y:=by
  rw [zeroOnF_nil] at hz
  intro m hm x hx
  apply Vector.ext
  intro l hl
  let u:=x + 2^h*m
  have hu:u < 2^(h+3):=by
    dsimp [u]; rw [pow_add]; have:=Nat.two_pow_pos h; nlinarith
  have hi:u + 2^(h+3)*l < 2^(h+3+5):=by
    rw [Nat.pow_add 2 (h+3) 5]
    have bound:=Nat.mul_le_mul_left (2^(h+3)) (show l+1≤32 by omega)
    rw [Nat.mul_succ] at bound
    omega
  have e:=hz _ hi
  simp only [diffTable,word_at h _ hu,hl,ite_true] at e
  have he:=(algebraMap K E2).injective (addF_eq_zero_iff.mp e)
  have he':=congrArg K.lane he
  simpa only [u,tableState,Lvm.KG.idx_div h hx,Lvm.KG.idx_mod h hx,middle,
    Nat.mod_eq_of_lt hm,Bool.false_eq_true,ite_false,ite_true,laneWord,
    Lvm.KG.lane_ofLane',lane_eq _ hl] using he'
theorem fold_append (d:ℕ→E2) (a b:List E2) (v:ℕ) :
    foldTF (foldTF d a) b v=foldTF d (a ++ b) v:=by
  unfold foldTF
  simp only [List.length_append]
  rw [col_splitF rfl (fun n ↦ d (n + 2^(a.length+b.length)*v))]
  simp only [pow_add,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
theorem word_fold (h:ℕ) (s:ℕ→ℕ→KeccakState) (a lane:List E2)
    (ha:a.length=h+3) (hl:lane.length=5) :
    foldTF (headWord h s) (a ++ lane) 0 =
      Six.claimSumB (fun m x ↦ sbit (s m x)) h a (firstWeightsF lane):=by
  unfold foldTF
  simp only [List.length_append,Nat.mul_zero,Nat.add_zero]
  rw [ha,col_splitF ha,hl]
  simp only [mul_sum]
  rw [sum_comm]
  unfold Six.claimSumB
  apply sum_congr rfl
  intro u hu
  rw [sum_firstWeightsK hl,mul_sum]
  have uw:=mem_range.mp hu
  simp only [word_at h s uw]
  rw [show (2:ℕ)^5=25+7 by decide,sum_range_add]
  have ztail (v:ℕ) : ¬25+v < 25:=by omega
  simp only [ztail,ite_false,mul_zero,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro l hl'
  simp only [mem_range.mp hl',ite_true,tableState]
  ring
theorem starter_eq (h:ℕ) (f b:ℕ→ℕ→KeccakState) (row seg lane:List E2)
    (hr:row.length=h) (hs:seg.length=3) (hl:lane.length=5) :
    foldTF (foldTF (diffTable h f b) row) (seg ++ lane) 0 =
      Six.claimSumB (fun m x ↦ sbit (f m x)) h (row ++ seg) (firstWeightsF lane) +
      Six.claimSumB (fun m x ↦ sbit (b m x)) h (row ++ seg) (firstWeightsF lane):=by
  rw [fold_append,← List.append_assoc]
  have split (p:List E2):foldTF (diffTable h f b) p 0 =
      foldTF (headWord h f) p 0 + foldTF (headWord h b) p 0:=by
    simp [foldTF,diffTable,mul_add,sum_add_distrib]
  rw [split,word_fold h f _ _ (by simp [hr,hs]) hl,word_fold h b _ _ (by simp [hr,hs]) hl]
def head:VerifierProgram (List E2 × List E2):=do
  let r ← e2Samples gC1 13
  let sl ← gPoint Six.gSegB 7
  pure (r,sl)
open Classical in
noncomputable def headSpec {β:Type} [Finite β] {C:List Ev→Set β}
    (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (R:β→Prop)
    (col:β→ℕ→K) (Y:β→ℕ→ℕ→K) :
    Spec head (Doomed C (fun q ↦ Lvm.KG.OutRel 13 25 (col q) (Y q)∧R q))
      (fun p hist ↦ p.1.length=13∧p.2.length=8 ∧
        Doomed C (fun q ↦ foldTF (foldTF
          (diffTable 13 (middle false 13 (col q) (Y q)) (middle true 13 (col q) (Y q))) p.1) p.2 0=0∧R q) hist)
      εS 0 0:=by
  let d:=fun q ↦ diffTable 13 (middle false 13 (col q) (Y q)) (middle true 13 (col q) (Y q))
  unfold head
  refine ((zeroSpecE2 (T:=0) hst hcard (g:=gC1) (by decide)
    d R (n:=13+3+5) (m:=12) (by decide) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz,hr⟩ ↦
      ⟨meet_out (meet_of_zero 13 (col q) (Y q) hz),hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun r ↦ ?_
  by_cases hr:r.length=13
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let dr:=fun q ↦ foldTF (d q) r
  refine ((gPointSpec (T:=0) hst hcard (g:=Six.gSegB) (by decide) 7 (ZeroAliveF dr R 8) (errG 0 1)
    (fun acc q hq ↦ zeroAliveG_escape (g:=0) (by decide) dr R 8 acc q hq)
    εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨_,hz,hR⟩ ↦ ⟨by
      intro v hv
      apply (zeroOnF_nil _ _).mp hz
      simpa [hr] using hv,hR⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun sl ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦
    ⟨hr,hd.1,Doomed.mono hd.2 fun q ⟨hv,hR⟩ ↦ ⟨hd.1.le,by
      intro v hvb
      have:v=0:=by simpa [hd.1] using hvb
      simpa only [this] using hv,hR⟩⟩) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
end Lvm6.KBB.Four
end

-- FourCheckpointInstances.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Finset
section Algebra
variable {F:Type} [Field F]
def column (n:ℕ) (s:ℕ→ℕ→F) (p:List F) (j:ℕ):F :=
  ∑ v∈range (2^n),eqAtF p v * s v j
def weightedProduct (w u v:ℕ→F):F :=
  ∑ j∈range 1600,w j * (u j + (1+u (keccakAlong j 1))*v (keccakAlong j 2))
def weightedDirect (w u:ℕ→F):F := ∑ j∈range 1600,w j * u j
def instanceValue (n:ℕ) (w v d:ℕ→F) (t y z:ℕ→ℕ→F) (p:List F):F :=
  weightedProduct w (column n t p) (column n t p) +
    weightedProduct v (column n y p) (column n z p) + weightedDirect d (column n y p)
theorem instance_degree (n:ℕ) (w v d:ℕ→F) (t y z:ℕ→ℕ→F) (pre post:List F) :
    PolyLEF 2 fun x ↦ instanceValue n w v d t y z (pre ++ x :: post):=by
  have one (a:ℕ→ℕ→F) (j:ℕ):PolyLEF 1 fun x ↦ column n a (pre ++ x :: post) j :=
    polyLEF_mle pre post _ _
  have product (wt:ℕ→F) (a b:ℕ→ℕ→F):PolyLEF 2 fun x ↦
      weightedProduct wt (column n a (pre ++ x :: post)) (column n b (pre ++ x :: post)):=by
    refine PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ?_ _
    exact PolyLEF.add ((one a j).mono (by decide)) (PolyLEF.mul
      (PolyLEF.add (PolyLEF.const 1 _) (one a _)) (one b _))
  apply PolyLEF.add (PolyLEF.add (product w t t) (product v y z))
  exact PolyLEF.sum _ fun j _ ↦ PolyLEF.const_mul ((one y j).mono (by decide)) _
theorem instance_family {β:Type} (n:ℕ) (r:List F) (hr:r.length=n)
    (w v d:ℕ→F) (t y z:β→ℕ→ℕ→F) :
    EqFamilyF (fun q acc ↦ eqCubeSumF r n (instanceValue n w v d (t q) (y q) (z q)) acc) r 2 :=
  eqCubeSumF_eqFamily r n 2 hr _ fun _ ↦ instance_degree _ _ _ _ _ _ _
theorem instance_start [CharP F 2] (n:ℕ) (r:List F) (w v d:ℕ→F) (t y z:ℕ→ℕ→F) :
    eqCubeSumF r n (instanceValue n w v d t y z) [] =
      ∑ i∈range (2^n),eqAtF r i * (weightedProduct w (t i) (t i) +
        weightedProduct v (y i) (z i) + weightedDirect d (y i)):=by
  rw [eqCubeSumF_nil]
  apply sum_congr rfl
  intro i hi
  have ec (a:ℕ→ℕ→F):column n a (bitsF i n)=a i :=
    funext fun _ ↦ sum_eqAtF_bitsF (mem_range.mp hi) _
  simp only [instanceValue,ec]
theorem cross_exit (w:List F) (v t y z:ℕ→F) :
    weightedProduct (fun j ↦ w.getD j 0) t t + weightedProduct v y z =
      (∑ s∈range 1024,aTabA t s * cycleB w (fun _ ↦ 0) t s) +
      (∑ s∈range 2048,crossA y s * crossB v y z s):=by
  rw [cycle_sum,cross_sum]
  simp [weightedProduct]
theorem cycle_exit (w v:List F) (d t y:ℕ→F) :
    weightedProduct (fun j ↦ w.getD j 0) t t + weightedProduct (fun j ↦ v.getD j 0) y y +
      weightedDirect d y =
      (∑ s∈range 1024,aTabA t s * cycleB w (fun _ ↦ 0) t s) +
      (∑ s∈range 1024,aTabA y s * cycleB v d y s):=by
  rw [cycle_sum,cycle_sum]
  simp only [zero_mul,zero_add,sum_add_distrib,weightedProduct,weightedDirect]
  ring
end Algebra
section Rounds
noncomputable def backStart (s:ℕ) (endState:KeccakState) (last:Bool):KeccakState :=
  if last then (roundPerm (keccakRC.getD (s+5) 0)).symm endState else backTwo s endState
noncomputable def backEnd (s:ℕ) (endState:KeccakState) (last:Bool):KeccakState :=
  if last then endState else backStart s endState true
def backRC (s:ℕ) (last:Bool):UInt64 :=
  keccakRC.getD (if last then s+5 else s+4) 0
theorem back_round (s:ℕ) (endState:KeccakState) (last:Bool) :
    Keccak.round (backStart s endState last) (backRC s last)=backEnd s endState last:=by
  cases last with
  | false => exact (roundPerm (keccakRC.getD (s+4) 0)).apply_symm_apply _
  | true => exact (roundPerm (keccakRC.getD (s+5) 0)).apply_symm_apply _
variable {F:Type} [Field F] [CharP F 2]
theorem back_pre_iota (s:ℕ) (e:KeccakState) (last:Bool) (j:ℕ) (hj:j < 1600) :
    (bitF (sbit (backEnd s e last) j):F) + bitF (iotaB (backRC s last) j) =
      bitF (chiB (Lb (sbit (backStart s e last))) j):=by
  rw [← back_round,sbit_round _ _ hj,roundB,bitF_xor]
  simp [add_assoc,CharTwo.add_self_eq_zero]
theorem back_cross_value [Finite F] (w:ℕ→F) (state:KeccakState) :
    let b:=sbit state
    let y:=chiB (Lb b)
    weightedProduct (fun j ↦ (inverseRoundWeights w).getD j 0) (fun j ↦ bitF (y j))
      (fun j ↦ bitF (chiB y j))=weightedDirect w (fun j ↦ bitF (b j)):=by
  dsimp only
  unfold weightedDirect weightedProduct
  rw [← weighted_bits w (sbit state)]
  refine sum_congr rfl fun j _ ↦ congrArg ((inverseRoundWeights w).getD j 0 * ·) ?_
  simpa only [crossBit,bitF_xor,bitF_not,bitF_and] using
    congrArg (bitF (F:=F)) (cross_chi (Lb (sbit state)) j)
theorem strip_iota (w:ℕ→F) (pre:KeccakState) (rc:UInt64) :
    weightedDirect w (fun j ↦ bitF (sbit (Keccak.round pre rc) j)) =
      weightedProduct w (fun j ↦ bitF (Lb (sbit pre) j)) (fun j ↦ bitF (Lb (sbit pre) j)) +
      weightedDirect w (fun j ↦ bitF (iotaB rc j)):=by
  simp only [weightedDirect,weightedProduct,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [sbit_round _ _ (mem_range.mp hj),roundB,bitF_xor,Six.bitF_chiB,mul_add]
end Rounds
end Lvm6.KBB.Four
end
