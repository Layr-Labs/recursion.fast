import FourCheckpointFirstTables
import SixCheckpointPrograms

-- FourCheckpointFirstRider.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride Lvm6.SPB Finset
open Lvm.ASM (εS)
open scoped ENNReal
structure FirstOut where
  point:List E2
  positions:List E2
  tail:PivotOut
  lam:E2
  scale:E2
def firstLayer (s:Start) (ya yb:E2):VerifierProgram FirstOut:=do
  let lam ← e2Sample gC1
  let scale ← e2Sample gC1
  let v ← packRoundsN gC3 s.point (segmentIota s.point s.weights 3 + scale * (ya + lam * yb))
  let p ← packRoundsN gC3 s.mask v.1
  let t ← pivot true 6 p.1
  pure ⟨v.2,p.2,t,lam,scale⟩
noncomputable def posA (s:Start) (q:Stack) (p z:List E2) (i:Fin 6):E2 :=
  aMle (maskedPositions (firstAs q p) s.mask i) 0 z
noncomputable def posB (s:Start) (q:Stack) (p z:List E2) (i:Fin 6):E2 :=
  aMle (firstBs s q p i) 0 z
noncomputable def FirstOut.holds {β:Type} (o:FirstOut) (s:Start) (stk:β→Stack)
    (ar:E2→AccRider β) (q:β):Prop :=
  PivotHolds o.tail (posA s (stk q) o.point o.positions) (posB s (stk q) o.point o.positions)
    (o.scale * (ar o.lam).P q (s.point.map some ++ s.mask.map some) (o.point ++ o.positions))
open Classical in
noncomputable def firstLayerSpec {β:Type} [Finite β] {C:List Ev→Set β}
    (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop)
    (rd:Rider β) (ar:E2→AccRider β) (SA SB:β→E2)
    (hstart : ∀ l q,(ar l).P q [] []=SA q + l * SB q)
    (s:Start) (hs:s.Shape) (stk:β→Stack) (ya yb:E2) :
    Spec (firstLayer s ya yb)
      (Doomed C (fun q ↦ s.holds (stk q)∧ZeroOnF (rd.δ q) [] 21∧ya=SA q∧yb=SB q∧R q))
      (fun o hist ↦ o.point.length=16∧o.positions.length=9∧o.tail.sent.length=6 ∧
        Doomed C (fun q ↦ o.holds s stk ar q∧ZeroOnF (rd.δ q) o.point 21∧R q) hist) εS 0 0:=by
  obtain ⟨_,_,_,hp,hm,hpne,hmne⟩:=(show s.Shape from hs)
  unfold firstLayer
  refine ((Six.joinSpecK (T:=0) hst hcard (g:=gC1) (by decide) ya yb SA SB
    (fun q ↦ s.holds (stk q)∧ZeroOnF (rd.δ q) [] 21∧R q) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨ha,hb,hc,hz,hr⟩ ↦ ⟨hc,hz,ha,hb,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lam ↦ ?_
  refine ((Six.joinSpecK (T:=0) hst hcard (g:=gC1) (by decide)
    (segmentIota s.point s.weights 3) (ya + lam * yb)
    (fun q ↦ firstCube s (stk q) []) (fun q ↦ (ar lam).P q [] [])
    (fun q ↦ ZeroOnF (rd.δ q) [] 21∧R q) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hr,hz,hR⟩ ↦
      ⟨Six.JoinsTo.of_eq (hr.trans (hstart lam q)),(firstCube_start s (stk q) hp).mp hv.symm,hz,hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun scale ↦ ?_
  refine ((packGNSpecDyn (T:=0) hst hcard R (fun acc q ↦ ZeroOnF (rd.δ q) acc 21)
    ((EqFamilyF.mono (firstCube_family s hp stk) (by decide:2≤3)).addMul
      ((ar lam).toMixRider.eqFamily [] [] s.point rfl (by rw [hp]; decide) hpne) (by decide) scale)
    (by decide) (g:=gC3) (by decide)
    (fun acc q hacc hn ↦ zeroOn_dyn_escape (by decide) rd.δ 21 (by decide) acc q (by omega) hn)
    errG_c3 s.point [] _ rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hz,hr⟩ ↦
      ⟨Six.JoinsTo.of_eq (by rw [hv,MixRider.eq_nil]),hz,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun v ↦ ?_
  by_cases hvp:v.2.length=16
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hvp (hd.1.trans hp)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((packGNSpec (T:=0) hst hcard (fun q ↦ ZeroOnF (rd.δ q) v.2 21∧R q)
    ((EqFamilyF.mono (firstPositions_family s hm stk v.2) (by decide:2≤3)).addMul
      ((ar lam).toMixRider.eqFamily (s.point.map some) v.2 s.mask
        (by rw [List.length_map,hp,hvp]) (by rw [hvp,hm]; decide) hmne) (by decide) scale)
    (by decide) (g:=gC3) (by decide) errG_c3 s.mask [] v.1 rfl).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hz,hr⟩ ↦ ⟨by
      simp only [MixRider.eq_nil,List.nil_append] at hv ⊢
      rw [List.take_of_length_le (by omega:s.point.length≤v.2.length)]
      rw [firstPositions_input s hs (stk q) v.2 hvp] at hv
      exact hv,hz,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun p ↦ ?_
  by_cases hpp:p.2.length=9
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hpp (hd.1.trans hm)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((pivotSpec hst hcard (fun q ↦ ZeroOnF (rd.δ q) v.2 21∧R q) true 5
    (fun q ↦ posA s (stk q) v.2 p.2) (fun q ↦ posB s (stk q) v.2 p.2)
    (fun q ↦ scale * (ar lam).P q (s.point.map some ++ s.mask.map some) (v.2 ++ p.2))
    p.1 (pivot_budget (by decide:6≤6))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv,hr⟩ ↦ ⟨by
      simp only [List.nil_append]
      rw [firstPositions_output s hm _ _ _ hpp,
        (ar lam).toMixRider.eq_full _ _ _ q (hpp.trans hm.symm)]
      exact hv,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun t ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦ ⟨hvp,hpp,hd.1,hd.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Lvm6.KBB.Four
end

-- FourCheckpointTransport.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Finset
section
variable {F:Type} [Field F]
def pivotA (start:ℕ) (p:List F) (mask:ℕ→F) (beta:F) (s:ℕ):F :=
  beta^(start + s/512 + 1) * eqAtF p (s%512) * mask (s%512)
def pivotB (start:ℕ) (p:List F) (m:ℕ→F) (s:ℕ):F :=
  m (start + s/512) * eqAtF p (s%512)
theorem pivot_halves (n start:ℕ) (p:List F) (mask m a b:ℕ→F) (beta:F) :
    (∑ i:Fin n,
      (aMle (fun j ↦ half a i j * mask j) 0 p * beta^(start+i.val+1) +
        m (start+i.val) * aMle (half b i) 0 p)) =
    ∑ s∈range (n*512),
      (pivotA start p mask beta s * a s + pivotB start p m s * b s):=by
  rw [sum_range_mulB]
  rw [← Fin.sum_univ_eq_sum_range _ n]
  apply sum_congr rfl
  intro i _
  simp only [aMle,Nat.mul_zero,zero_add,half,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have t:j < 512:=mem_range.mp hj
  have d:(i.val * 512 + j)/512=i.val:=by omega
  have r:(i.val * 512 + j)%512=j:=by omega
  simp only [pivotA,pivotB,d,r,Nat.mul_comm 512 i.val]
  ring
theorem pivot_blocks (n:ℕ) (p:List F) (mask m fa fb ba bb:ℕ→F) (beta:F) :
    (∑ i:Fin (2+n),
      (aMle (fun j ↦ Fin.addCases (half fa) (half ba) i j * mask j) 0 p * beta^(i.val+1) +
        m i.val * aMle (Fin.addCases (half fb) (half bb) i) 0 p)) =
    (∑ j∈range 1024,(pivotA 0 p mask beta j * fa j + pivotB 0 p m j * fb j)) +
    ∑ j∈range (n*512),(pivotA 2 p mask beta j * ba j + pivotB 2 p m j * bb j):=by
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd]
  exact congrArg₂ (· + ·) (by simpa using pivot_halves 2 0 p mask m fa fb beta)
    (pivot_halves n 2 p mask m ba bb beta)
end
theorem first_transport (s:Start) (physical:Stack) (p z:List E2)
    (t:PivotOut) (rider:E2)
    (h:PivotHolds t (posA s physical p z) (posB s physical p z) rider) :
    let col:=logicalStack physical
    let fw:=column 16 (forwardBits col) p
    let bw:=column 16 (fun u j ↦ bitF (backwardRow col u j)) p
    let bz:=column 16 (fun u j ↦ bitF (chiB (backwardRow col u) j)) p
    let w:=fun j ↦ (inverseRoundWeights (fun j ↦ s.weights.getD j 0)).getD j 0
    let mask:=fun j ↦ (eqAtF s.mask j)⁻¹
    let m:=fun j ↦ t.sent.getD j 0
    t.carry=rider∧t.value =
      (∑ j∈range 1024,(pivotA 0 z mask t.beta j * aTabA fw j +
        pivotB 0 z m j * cycleB s.weights (fun _ ↦ 0) fw j)) +
      ∑ j∈range 2048,(pivotA 2 z mask t.beta j * crossA bw j +
        pivotB 2 z m j * crossB w bw bz j):=by
  dsimp only
  refine ⟨h.1,h.2.trans ?_⟩
  rw [← sum_add_distrib]
  conv_lhs => arg 2; ext i; rw [add_comm]
  let col:=logicalStack physical
  let fw:=column 16 (forwardBits col) p
  let bw:=column 16 (fun u j ↦ bitF (backwardRow col u j)) p
  let bz:=column 16 (fun u j ↦ bitF (chiB (backwardRow col u) j)) p
  let w:=fun j ↦ (inverseRoundWeights (fun j ↦ s.weights.getD j 0)).getD j 0
  let mask:=fun j ↦ (eqAtF s.mask j)⁻¹
  let m:=fun j ↦ t.sent.getD j 0
  have eq:=pivot_blocks 4 z mask m (aTabA fw) (cycleB s.weights (fun _ ↦ 0) fw)
    (crossA bw) (crossB w bw bz) t.beta
  have hm (i:Fin 6):maskedPositions (firstAs physical p) s.mask i =
      fun j ↦ Fin.addCases (m:=2) (n:=4) (half (aTabA fw)) (half (crossA bw)) i j * mask j:=by
    funext j
    simp only [maskedPositions,div_eq_mul_inv]
    rfl
  simp only [posA,posB,hm,firstBs,crossBs,values]
  with_reducible_and_instances exact eq
end Lvm6.KBB.Four
end

-- FourCheckpointSuccessor.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset
section
variable {F:Type} [Field F]
def cycleVector (a b:ℕ→F) (w:List F) (extra:ℕ→F):List F :=
  (List.range 1600).map fun j ↦ cycleCoefficient a b w extra ((j/64)%5) (j/320) (j%64)
theorem cycle_flat (a b:ℕ→F) (w:List F) (extra t:ℕ→F) :
    ∑ j∈range 1024,(a j * aTabA t j + b j * cycleB w extra t j) =
      a 960 + weightedDirect (fun j ↦ (cycleVector a b w extra).getD j 0) t:=by
  rw [cycle_pullback,weightedDirect,sum1600_xyz]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro x hx
  simp only [mem_range] at hx hy hz
  let j:=64*(x+5*y)+z
  have hj:j < 1600:=by dsimp [j]; omega
  have hidx:(j/64%5,j/320,j%64)=(x,y,z):=by
    dsimp [j]
    congr 1 <;> (try congr 1) <;> omega
  change _=(cycleVector a b w extra).getD j 0 * t j
  simp only [cycleVector,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range hj,Option.map_some,Option.getD_some]
  rw [Prod.mk.injEq,Prod.mk.injEq] at hidx
  rw [hidx.1,hidx.2.1,hidx.2.2]
  rfl
theorem weighted_column (n:ℕ) (w:ℕ→F) (v:ℕ→ℕ→F) (p:List F) :
    weightedDirect w (column n v p) =
      ∑ i∈range (2^n),eqAtF p i * weightedDirect w (v i):=by
  simp only [weightedDirect,column,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
theorem cross_flat (a b w y z:ℕ→F) :
    ∑ j∈range 2048,(a j * crossA y j + b j * crossB w y z j) =
      a 1600 + (weightedDirect (crossY a b w) y + weightedDirect (crossZ b w) z):=by
  rw [cross_pullback,sum_add_distrib]
  rfl
variable [CharP F 2]
theorem column_transpose (n:ℕ) (w:List F) (v:ℕ→ℕ→Bool) (p:List F) :
    weightedDirect (fun j ↦ w.getD j 0) (column n (fun u j ↦ bitF (Lb (v u) j)) p) =
    weightedDirect (fun j ↦ (linearTransposeF w).getD j 0) (column n (fun u j ↦ bitF (v u j)) p):=by
  rw [weighted_column,weighted_column]
  exact sum_congr rfl fun u _ ↦ congrArg (_ * ·) (transpose_bitsF w (v u))
end
structure Weights where
  forward:List E2
  backward:List E2
  direct:List E2
def linearValue (w:Weights) (f y z:ℕ→E2):E2 :=
  weightedDirect (fun j ↦ w.forward.getD j 0) f +
  weightedDirect (fun j ↦ w.backward.getD j 0) z +
  weightedDirect (fun j ↦ w.direct.getD j 0) y
def vector (f:ℕ→E2):List E2:=(List.range 1600).map f
theorem weighted_vector (f v:ℕ→E2) :
    weightedDirect (fun j ↦ (vector f).getD j 0) v=weightedDirect f v:=by
  apply sum_congr rfl
  intro j hj
  simp only [vector,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range (mem_range.mp hj),Option.map_some,Option.getD_some]
def crossWeights (f:List E2) (v a b c d:ℕ→E2):Weights :=
  ⟨linearTransposeF (cycleVector a b f (fun _ ↦ 0)),vector (crossZ d v),vector (crossY c d v)⟩
theorem cross_step (f:List E2) (v a b c d:ℕ→E2)
    (state:ℕ→ℕ→Bool) (x y:ℕ→E2) (p:List E2) :
    let l:=column 16 (fun u j ↦ bitF (Lb (state u) j)) p
    (∑ j∈range 1024,(a j * aTabA l j + b j * cycleB f (fun _ ↦ 0) l j)) +
      (∑ j∈range 2048,(c j * crossA x j + d j * crossB v x y j)) =
      (a 960 + c 1600) + linearValue (crossWeights f v a b c d)
        (column 16 (fun u j ↦ bitF (state u j)) p) x y:=by
  dsimp only
  rw [cycle_flat,cross_flat,column_transpose,linearValue,crossWeights]
  dsimp only
  rw [weighted_vector,weighted_vector]
  ring
def firstForward (col:Stack) (u:ℕ):ℕ→Bool :=
  let m:=(u/8192)%4
  sbit (roundsFrom (6*m) 3 (checkpoint 13 col (yOfB col) m (u%8192)))
theorem first_successor (s:Start) (physical:Stack) (p z:List E2)
    (t:PivotOut) (rider:E2)
    (h:PivotHolds t (posA s physical p z) (posB s physical p z) rider) :
    let col:=logicalStack physical
    let mask:=fun j ↦ (eqAtF s.mask j)⁻¹
    let m:=fun j ↦ t.sent.getD j 0
    let a:=pivotA 0 z mask t.beta
    let b:=pivotB 0 z m
    let c:=pivotA 2 z mask t.beta
    let d:=pivotB 2 z m
    let v:=fun j ↦ (inverseRoundWeights (fun j ↦ s.weights.getD j 0)).getD j 0
    t.carry=rider∧t.value + (a 960 + c 1600) =
      linearValue (crossWeights s.weights v a b c d)
        (column 16 (fun u j ↦ bitF (firstForward col u j)) p)
        (column 16 (fun u j ↦ bitF (backwardRow col u j)) p)
        (column 16 (fun u j ↦ bitF (chiB (backwardRow col u) j)) p):=by
  have eq:=first_transport s physical p z t rider h
  refine ⟨eq.1,?_⟩
  rw [eq.2]
  change ((∑ j∈range 1024,_) + ∑ j∈range 2048,_) + _=_
  rw [show forwardBits (logicalStack physical) =
      fun u j ↦ bitF (Lb (firstForward (logicalStack physical) u) j) from rfl,cross_step]
  rw [add_comm _ (linearValue ..),add_assoc,CharTwo.add_self_eq_zero,add_zero]
end Lvm6.KBB.Four
end
