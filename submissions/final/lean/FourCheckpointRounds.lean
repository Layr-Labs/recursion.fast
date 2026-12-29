import FourCheckpointColumns
import LvmE2VGkrBase
import FourCheckpointPivot
import SixCheckpointShape

-- FourCheckpointWeights.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Protocol.KeccakGkr
open Lvm.E2V Finset
def gridPos (x:ZMod 5) (y:Fin 5) (z:ZMod 64):ℕ:=64 * (x.val + 5*y.val) + z.val
def asGrid {F:Type} (w:ℕ→F):LaneGrid F:=fun x y z ↦ w (gridPos x y z)
def flatGrid {F:Type} (v:LaneGrid F) (p:ℕ):F :=
  v (p / 64:ℕ) ⟨p/320 % 5,Nat.mod_lt _ (by decide)⟩ (p:ℕ)
private theorem flat_gridPos {F:Type} (v:LaneGrid F) (x:ZMod 5) (y:Fin 5) (z:ZMod 64) :
    flatGrid v (gridPos x y z)=v x y z:=by
  have hx:=ZMod.val_lt x
  have hz:=ZMod.val_lt z
  have hy:=y.isLt
  unfold flatGrid gridPos
  congr 1
  · apply (ZMod.val_injective 5)
    rw [ZMod.val_natCast]
    omega
  · apply Fin.ext
    dsimp
    omega
  · apply (ZMod.val_injective 64)
    rw [ZMod.val_natCast]
    omega
private theorem gridPos_lt (x:ZMod 5) (y:Fin 5) (z:ZMod 64):gridPos x y z < 1600:=by
  have hx:=ZMod.val_lt x
  have hz:=ZMod.val_lt z
  have hy:=y.isLt
  unfold gridPos
  omega
private theorem flat_asGrid {F:Type} (w:ℕ→F) {p:ℕ} (hp:p < 1600) :
    flatGrid (asGrid w) p=w p:=by
  unfold flatGrid asGrid gridPos
  simp only [ZMod.val_natCast]
  congr 1
  omega
variable {F:Type} [Field F] [CharP F 2]
private theorem col_asGrid (w:ℕ→F) (x:ZMod 5) (z:ZMod 64) :
    colParities (asGrid w) x z=colLF w x.val z.val:=by
  simp only [colParities,asGrid,gridPos,colLF]
  exact Fin.sum_univ_eq_sum_range (fun y ↦ w (64 * (x.val + 5*y) + z.val)) 5
theorem grid_thetaT (w:ℕ→F) :
    asGrid (thetaTF w)=mixPass (-1) (-1) (asGrid w):=by
  funext x y z
  have hx:=ZMod.val_lt x
  have hz:=ZMod.val_lt z
  let p:=gridPos x y z
  have hpx:p/64%5=x.val:=by dsimp [p,gridPos]; omega
  have hpz:p%64=z.val:=by dsimp [p,gridPos]; omega
  have h4:(-1:ZMod 5)=4:=by decide
  have hm:x - 4=x + 1:=by rw [sub_eq_add_neg,show -(4:ZMod 5)=1 by decide]
  change thetaTF w p=_
  simp only [thetaTF,hpx,hpz,mixPass,mixColumns,parityPass,Pi.add_apply,
    sub_neg_eq_add,col_asGrid,h4,hm,ZMod.val_add,show (4:ZMod 5).val=4 by decide,
    show (1:ZMod 5).val=1 by decide,show (1:ZMod 64).val=1 by decide]
  change w p + _ + _=w p + (_ + _ + _ + _)
  have hc:=CharTwo.add_self_eq_zero (colLF w x.val z.val)
  linear_combination -hc
def inverseRoundWeights (w:ℕ→F):List F :=
  let v:=unmixPass recoverWeights (asGrid w)
  (List.range 1600).map fun j ↦ flatGrid v (rhoPiSrc j)
private theorem g_inverseGrid (w:ℕ→F) :
    asGrid (gOfF (inverseRoundWeights w))=unmixPass recoverWeights (asGrid w):=by
  funext x y z
  have hp:=gridPos_lt x y z
  have hd:=rhoPiDst_lt hp
  simp only [asGrid,gOfF,inverseRoundWeights,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_range hd,Option.map_some,Option.getD_some,
    rhoPiSrc_dst hp,flat_gridPos]
theorem transpose_inverse_weights [Finite F] (w:ℕ→F) {p:ℕ} (hp:p < 1600) :
    (linearTransposeF (inverseRoundWeights w)).getD p 0=w p:=by
  let inv:=unmixPass (recoverWeights (F:=F))
  let fw:=mixPass (F:=F) (-1) (-1)
  have left:Function.LeftInverse inv fw :=
    unmix_mix (-1) (-1) _ recover_weights
  obtain ⟨v,hv⟩:=Finite.surjective_of_injective left.injective (asGrid w)
  have right:fw (inv (asGrid w))=asGrid w:=by rw [← hv,left]
  rw [linearTransposeF_getD _ hp,← flat_asGrid (thetaTF (gOfF (inverseRoundWeights w))) hp,grid_thetaT,g_inverseGrid]
  exact (congrArg (fun a ↦ flatGrid a p) right).trans (flat_asGrid _ hp)
theorem weighted_linear [Finite F] (w v:ℕ→F) :
    ∑ j∈range 1600,(inverseRoundWeights w).getD j 0 * LlinF v j =
    ∑ j∈range 1600,w j * v j:=by
  rw [transposeF]
  exact sum_congr rfl fun j hj ↦ by rw [transpose_inverse_weights w (mem_range.mp hj)]
theorem weighted_bits [Finite F] (w:ℕ→F) (v:ℕ→Bool) :
    ∑ j∈range 1600,(inverseRoundWeights w).getD j 0 * bitF (Lb v j) =
    ∑ j∈range 1600,w j * bitF (v j):=by
  simpa only [bitF_Lb] using weighted_linear w (fun p ↦ bitF (v p))
end Lvm6.KBB.Four
namespace Lvm6.KBB.Four
open LeanVM.Protocol.KeccakGkr
open Finset
section
variable {F:Type} [Field F]
abbrev ColumnTable (K:Type):=Array (Array K)
def columnTable (v:Columns F):ColumnTable F :=
  Array.ofFn (n:=5) fun x => Array.ofFn (n:=64) fun z =>
    v (x.val:ZMod 5) (z.val:ZMod 64)
def columnAt (t:ColumnTable F):Columns F:=fun x z => (t.getD x.val #[]).getD z.val 0
theorem columnAt_table (v:Columns F):columnAt (columnTable v)=v:=by
  funext x z
  simp [columnAt,columnTable,Array.getD_eq_getD_getElem?,ZMod.val_lt]
def passTable (a:ZMod 5) (b:ZMod 64) (t:ColumnTable F):ColumnTable F :=
  columnTable (parityPass a b (columnAt t))
def recoveredTable (t:ColumnTable F):ColumnTable F :=
  let p:=columnTable (reflectColumns (columnAt t))
  let q:=passTable 128 128 (passTable 32 32 (passTable 16 16 (passTable 8 8
    (passTable 4 4 (passTable 2 2 (passTable 1 1 p))))))
  columnTable (reflectColumns (columnAt q))
theorem recoveredTable_eq (t:ColumnTable F) :
    columnAt (recoveredTable t)=recoverWeights (columnAt t):=by
  simp only [recoveredTable,passTable,columnAt_table,recoverWeights,recoverColumns]
def inverseWeightsArray (w:Array F):Array F :=
  let g:=asGrid (fun j => w.getD j 0)
  let c:=columnTable (colParities g)
  let recovered:=recoveredTable c
  let d:=columnTable (columnAt recovered + columnAt c)
  ((List.range 1600).map fun j => flatGrid (mixColumns g (columnAt d)) (rhoPiSrc j)).toArray
theorem inverseWeightsArray_eq (w:Array F) :
    (inverseWeightsArray w).toList=inverseRoundWeights (fun j => w.getD j 0):=by
  simp only [inverseWeightsArray,columnAt_table,recoveredTable_eq,List.toList_toArray,
    inverseRoundWeights,unmixPass]
variable {G:Type} [Field G] (f:F →+* G)
private theorem parityMap (a:ZMod 5) (b:ZMod 64) (v:Columns F) :
    (fun x z => f (parityPass a b v x z))=parityPass a b (fun x z => f (v x z)):=by
  funext x z
  simp only [parityPass,map_add]
private theorem recoverMap (v:Columns F) :
    (fun x z => f (recoverWeights v x z))=recoverWeights (fun x z => f (v x z)):=by
  have hc : ∀ a:Columns F,(fun x z => f (recoverColumns a x z)) =
      recoverColumns (fun x z => f (a x z)):=by
    intro a
    unfold recoverColumns
    simp only [parityMap]
  exact congrArg reflectColumns (hc (reflectColumns v))
theorem inverseWeightsArray_map (w:Array F) :
    (inverseWeightsArray w).toList.map f=inverseRoundWeights (fun j => f (w.getD j 0)):=by
  rw [inverseWeightsArray_eq]
  unfold inverseRoundWeights
  simp only [List.map_map]
  apply List.map_congr_left
  intro j _
  let g:=asGrid (fun j => w.getD j 0)
  let v:=colParities g
  have hc:(fun x z => f (v x z))=colParities (asGrid (fun j => f (w.getD j 0))):=by
    funext x z
    simp only [v,g,colParities,asGrid,map_sum]
  have hr:=recoverMap f v
  rw [hc] at hr
  simp only [Function.comp_apply,flatGrid,unmixPass,mixColumns,Pi.add_apply,map_add]
  rw [← hr,← hc]
  rfl
end
end Lvm6.KBB.Four
end

-- FourCheckpointRounds.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open Lvm.E2V Finset
private theorem chi_congr_bounded (a b:ℕ→Bool) (eq : ∀ j < 1600,a j=b j)
    {j:ℕ} (hj:j < 1600):chiB a j=chiB b j:=by
  rw [chiB,chiB,eq j hj,eq _ (keccakAlong_lt 1 hj),eq _ (keccakAlong_lt 2 hj)]
private theorem chi_inj_bounded (a b:ℕ→Bool) (eq : ∀ j < 1600,chiB a j=chiB b j)
    {j:ℕ} (hj:j < 1600):a j=b j:=by
  rw [← cross_chi a j,← cross_chi b j,crossBit,crossBit,eq j hj,
    eq _ (keccakAlong_lt 1 hj),chi_congr_bounded _ _ eq (keccakAlong_lt 2 hj)]
private theorem linear_inj_bounded (a b:ℕ→Bool) (eq : ∀ j < 1600,Lb a j=Lb b j)
    {p:ℕ} (hp:p < 1600):a p=b p:=by
  let w (j:ℕ):E2:=if p=j then 1 else 0
  have ha:=weighted_bits w a
  have hb:=weighted_bits w b
  have eqw : ∀ j∈range 1600,(inverseRoundWeights w).getD j 0 * bitF (Lb a j) =
      (inverseRoundWeights w).getD j 0 * bitF (Lb b j) :=
    fun j hj ↦ by rw [eq j (mem_range.mp hj)]
  have out:=ha.symm.trans ((sum_congr rfl eqw).trans hb)
  simp only [w,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_range,hp,ite_true] at out
  cases h₀:a p <;> cases h₁:b p <;> simp_all [bitF]
theorem round_injective (rc:UInt64):Function.Injective (fun a ↦ Keccak.round a rc):=by
  intro a b eq
  have post (j:ℕ) (hj:j < 1600):chiB (Lb (sbit a)) j=chiB (Lb (sbit b)) j:=by
    have e:=congrArg (fun v ↦ sbit v j) eq
    simp only [sbit_round _ _ hj,roundB] at e
    cases iotaB rc j <;> simpa using e
  have pre (j:ℕ) (hj:j < 1600):sbit a j=sbit b j :=
    linear_inj_bounded _ _ (fun _ hk ↦ chi_inj_bounded _ _ post hk) hj
  apply Vector.ext
  intro l hl
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have e:=pre (64*l+z) (by omega)
  simpa only [sbit_lane _ _ hz,lane_eq _ hl] using e
noncomputable def roundPerm (rc:UInt64):KeccakState ≃ KeccakState :=
  letI:Finite UInt64:=Finite.of_injective UInt64.toFin (fun _ _ h ↦ UInt64.toFin_inj.mp h)
  letI:Finite KeccakState:=Finite.of_injective (fun a:KeccakState ↦ fun i:Fin 25 ↦ a[i])
    (fun _ _ h ↦ Vector.ext fun j hj ↦ congrFun h ⟨j,hj⟩)
  Equiv.ofBijective (fun a ↦ Keccak.round a rc)
    ⟨round_injective rc,Finite.surjective_of_injective (round_injective rc)⟩
noncomputable def backTwo (start:ℕ) (v:KeccakState):KeccakState :=
  (roundPerm (keccakRC.getD (start+4) 0)).symm
    ((roundPerm (keccakRC.getD (start+5) 0)).symm v)
theorem meet_iff (s:ℕ) (hs:s + 6≤24) (a b:KeccakState) :
    roundsFrom s 4 a=backTwo s b↔roundsFrom s 6 a=b:=by
  have h5 := @roundsFrom_succ s 5 (by omega) a
  have h4 := @roundsFrom_succ s 4 (by omega) a
  rw [backTwo,Equiv.eq_symm_apply,Equiv.eq_symm_apply,h5,h4]
  rfl
def checkpoint (h:ℕ) (col:ℕ→K) (Y:ℕ→ℕ→K) (m x:ℕ):KeccakState :=
  if m < 4 then inState h col m x else Vector.ofFn fun l ↦ K.lane (Y l x)
def MeetValid (h:ℕ) (col:ℕ→K) (Y:ℕ→ℕ→K):Prop :=
  ∀ m < 4,∀ x < 2 ^ h,roundsFrom (6*m) 4 (checkpoint h col Y m x) =
    backTwo (6*m) (checkpoint h col Y (m+1) x)
theorem meet_out {h:ℕ} {col:ℕ→K} {Y:ℕ→ℕ→K} (valid:MeetValid h col Y) :
    Lvm.KG.OutRel h 25 col Y:=by
  intro l hl x hx
  have segment : ∀ m≤4,roundsFrom 0 (6*m) (inState h col 0 x)=checkpoint h col Y m x:=by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have step:=(meet_iff (6*m) (by omega) _ _).mp (valid m (by omega) x hx)
      have join:=Six.roundsFrom_add 0 (6*m) 6 (by omega) (inState h col 0 x)
      simp only [Nat.zero_add] at join
      rw [show 6*(m+1)=6*m+6 by omega,← join,ih (by omega),step]
  rw [Six.keccakF_eq_roundsFrom24,← show 6*4=24 by decide,segment 4 (by decide)]
  simp [checkpoint,laneWord,lane_eq _ hl,ofLane_lane]
end Lvm6.KBB.Four
end
