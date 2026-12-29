import ProjectedRecode

-- ProjectedRecodeTransform.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
open Quad.Tasks.OuterSetup.Geometry.EC
variable {j:Stage} {r a i x:ℕ}
theorem params (j:Stage):depth j≤bits j∧bits j≤22∧depth j≤16:=by
  cases j <;> decide
def basePoint (j:Stage) (x:ℕ):=addr (bits j) x • Physical.base
theorem base_order (j:Stage) (x:ℕ):FullOrder (basePoint j x):=by
  have h:=(params j).2.1
  unfold basePoint addr
  rw [show 32-bits j=1+(31-bits j) by omega,pow_add,pow_one,mul_assoc]
  exact odd_order order _
theorem base_period {j:Stage} (hr:r≤bits j) (x t:ℕ) :
    (2^r:ℕ) • basePoint j (x+2^(bits j-r)*t)=(2^r:ℕ) • basePoint j x:=by
  have h:=(params j).2.1
  unfold basePoint addr
  rw [← mul_nsmul,← mul_nsmul,mul_comm _ (2^r),mul_comm (1+_ * x) (2^r),
    show 2^r*(1+2^(32-bits j)*(x+2^(bits j-r)*t)) =
      2^r*(1+2^(32-bits j)*x)+(2^r*2^(32-bits j)*2^(bits j-r))*t by ring,
      ← pow_add,← pow_add,show r+(32-bits j)+(bits j-r)=32 by omega,add_nsmul,
      mul_nsmul Physical.base (2^32) t]
  rw [show (2^32:ℕ) • Physical.base=0 from order.full,smul_zero,add_zero]
def down (j:Stage) (x:ℕ):ℕ→K
  | 0 => curve.x (basePoint j x)
  | r+1 => fold (shifts beta (depth j) (depth j-(r+1))) (down j x r)
theorem down_power (hr:r≤depth j) (x:ℕ) :
    down j x r ^ (2^r)=curve.x ((2^r:ℕ) • basePoint j x):=by
  induction r with
  | zero => simp only [down,pow_zero,pow_one,one_smul]
  | succ r ih =>
    have hd:=(params j).2.2
    rw [down]
    exact fold_power curve tangent (base_order j x) (by omega) (ih (by omega))
      (shift_root (Binary.beta_fixed modulus_zero) (by omega:depth j≤30) (by omega))
theorem down_mod (hr:r≤depth j) (x:ℕ) :
    down j (x % 2^(bits j-r)) r=down j x r:=by
  have h:(2^r:ℕ) • basePoint j (x % 2^(bits j-r))=(2^r:ℕ) • basePoint j x:=by
    simpa only [Nat.mod_add_div] using
      (base_period (hr.trans (params j).1) (x%2^(bits j-r)) (x/2^(bits j-r))).symm
  apply (iterateFrobenius K 2 r).injective
  rw [iterateFrobenius_def,iterateFrobenius_def,down_power hr,down_power hr,h]
def factorAt (j:Stage) (a t:ℕ) :=
  cell (factors (shifts beta (depth j)) (depth j) (curve.x (basePoint j t))) a
theorem factor_intermediate (t:ℕ) (hr:a+r < depth j) :
    factorAt j a t =
      cell (factors (shifts beta (depth j)) (depth j-r) (down j t r)) a:=by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [ih (by omega),show depth j-r=(depth j-(r+1))+1 by omega,SuffixCheckBridge.Matrix.factors,down,cell,
      List.getElem?_append_left (by rw [size_factors];omega)]
    rfl
theorem factor_step (x:ℕ) (hr:a+1+r=depth j) :
    factorAt j a (x % 2^(bits j-r)) =
      down j x r / (down j x r + shifts beta (depth j) a):=by
  rw [factor_intermediate (r:=r) _ (by omega),down_mod (by omega),show depth j-r=a+1 by omega,
      SuffixCheckBridge.Matrix.factors,cell,List.getElem?_append_right (by rw [size_factors]),size_factors,Nat.sub_self]
  rfl
def width (j:Stage) (a:ℕ):=if a=0 then depth j else bits j
def index (j:Stage) (a t k:ℕ):=(t * 2^(depth j-a) + k) % 2^width j a
theorem offset_w (j:Stage) (a:ℕ):depth j≤width j a∧width j a≤bits j:=by
  unfold width;split <;> simp [params]
theorem offset (j:Stage) (a t k b:ℕ) (ha:a < depth j) :
    (2*index j (a+1) t k + b) % 2^width j a=index j a t (2*k + b):=by
  have hw:2^width j a∣(2:ℕ)^width j (a+1) :=
    Nat.pow_dvd_pow _ (by simpa only [width,Nat.succ_ne_zero,↓reduceIte] using (offset_w j a).2)
  unfold index
  let y:=t * 2^(depth j-(a+1)) + k
  have hh:(2*(y % 2^width j (a+1)) + b) % 2^width j a=(2*y + b) % 2^width j a:=by
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod_of_dvd _ hw,← Nat.mul_mod,← Nat.add_mod]
  rw [hh,show depth j-a=depth j-(a+1)+1 by omega,pow_succ]
  unfold y
  congr 1
  ring
theorem site_index (j:Stage) (a t k:ℕ) (hk:k < 2^(depth j-(a+1))) :
    index j (a+1) t k / 2^(depth j-(a+1))=t % 2^(bits j-(depth j-(a+1))):=by
  have hw:width j (a+1)=bits j:=by simp [width]
  have hp:2^width j (a+1)=2^(bits j-(depth j-(a+1))) * 2^(depth j-(a+1)):=by
    rw [hw,←pow_add,Nat.sub_add_cancel (by have:=(params j).1;omega)]
  rw [index,hp,Nat.mod_mul_left_div_self,mul_comm t _,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hk,
      Nat.add_zero]
def values (j:Stage) (v:VectorAt K (depth j)):ℕ→ℕ→K
  | 0,i => if h:i < 2^depth j then v ⟨i,h⟩ else 0
  | a+1,i => values j v a (2*i % 2^width j a) +
     factorAt j a (i/2^(depth j-(a+1))) * values j v a ((2*i + 1) % 2^width j a)
def chunk (j:Stage) (v:VectorAt K (depth j)) (a k:ℕ):VectorAt K a :=
  fun i => values j v 0 (k * 2^a + i.val)
theorem chunk_left (v:VectorAt K (depth j)) (a k:ℕ) :
    left (chunk j v (a+1) k)=chunk j v a (2*k):=by
  funext i
  simp only [left,chunk,pow_succ]
  congr 1
  ring
theorem chunk_right (v:VectorAt K (depth j)) (a k:ℕ) :
    right (chunk j v (a+1) k)=chunk j v a (2*k + 1):=by
  funext i
  simp only [right,chunk,pow_succ]
  congr 1
  ring
theorem values_at (v:VectorAt K (depth j)) (a t k:ℕ) (ha:a≤depth j) (hk:k < 2^(depth j-a)) :
    values j v a (index j a t k) =
      transform (shifts beta (depth j)) a (chunk j v a k) (down j t (depth j-a)):=by
  induction a generalizing k with
  | zero =>
    simp only [index,width,ite_true,Nat.sub_zero,mul_comm t _,Nat.mul_add_mod,
      Nat.mod_eq_of_lt (show k < 2 ^ depth j from hk),transform,chunk,pow_zero,mul_one,Fin.val_zero,
      Nat.add_zero]
  | succ a ih =>
    have ha':a < depth j:=ha
    have hp:depth j-a=depth j-(a+1)+1:=by omega
    have hk':2*k + 1 < 2^(depth j-a):=by rw [hp,pow_succ];omega
    have h0:=offset j a t k 0 ha'
    simp only [Nat.add_zero] at h0
    rw [values,site_index _ _ _ _ hk,factor_step t (by omega),h0,offset _ _ _ _ 1 ha',
       ih _ ha'.le (by omega),ih _ ha'.le hk',transform,chunk_left,chunk_right,hp,down,
       show depth j - (depth j-(a+1)+1)=a by omega]
theorem transformed (v:VectorAt K (depth j)) (i:Fin (2^bits j)) :
    values j v (depth j) i.val=atSite j v i.val:=by
  have hw:width j (depth j)=bits j:=by cases j <;> decide
  have hv:chunk j v (depth j) 0=v:=by
    funext l
    simp only [chunk,zero_mul,zero_add,values,dite_eq_left l.isLt]
  have h:=values_at v (depth j) i.val 0 le_rfl (by positivity)
  simpa only [index,Nat.sub_self,pow_zero,mul_one,add_zero,hw,Nat.mod_eq_of_lt i.isLt,hv,down,atSite,basePoint] using h
end
end ProjectedRow.Recode
end

-- ProjectedRecodeStep.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
variable {j:Stage} {a i l u v:ℕ} {M N:Mem} {s:St}
open SuffixCheckBridge.Matrix.X.Geo (Cell Good)
open Branch (geometryTable)
def beginPass (j:Stage) (a u v:ℕ) :=
  [X.set 12 31,X.set 13 33,X.set 14 0x1a7bf2cb9,X.set 15 0x1d5971e68,
   X.set 101 0,X.set 102 u,X.set 103 v,X.set 104 (2^width j a-1),
   X.set 105 (depth j-(a+1)),X.set 106 (depth j),X.set 107 (allBase+a),X.set 108 (2^bits j)]
def addresses:List Prim :=
  [.op .add 110 101 101,.op .and 110 110 104,.op .add 110 102 110,
   .op .add 111 110 cOne,.op .add 112 103 101,.op .shr 113 101 105,
   .op .mul 113 113 106,.op .add 113 107 113,.op .add 101 101 cOne]
def multiply (j:Stage):Dense.Op :=
  .load 114 110 ;; .load 115 111 ;; .load 116 113 ;;
  .block (times (small j) 117 116 115 ++ [.op .xor 117 114 117]) ;; .store 112 117
def step (j:Stage):Dense.Op := .block addresses ;; multiply j
def pass (j:Stage) (a u v:ℕ):Dense.Op :=
  .block (beginPass j a u v) ;; .repeatK 200 108 (2^bits j) (step j)
structure Cursor (j:Stage) (a u v i:ℕ) (M:Mem):Prop where
  now:rd M 101=toWord i
  src:rd M 102=toWord u
  dst:rd M 103=toWord v
  mask:rd M 104=toWord (2^width j a-1)
  skip:rd M 105=toWord (depth j-(a+1))
  stride:rd M 106=toWord (depth j)
  table:rd M 107=toWord (allBase+a)
theorem Cursor.frame (h:Cursor j a u v i M)
    (hk : ∀ k,101≤k→k≤107→ rd N k=rd M k) :
    Cursor j a u v i N:=by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:=h
  constructor <;> rw [hk _ (by decide) (by decide)] <;> assumption
theorem width_bound (j:Stage) (a:ℕ) :
    1≤width j a∧width j a≤22:=by
  obtain ⟨h,h'⟩:=offset_w j a
  have:=(params j).2.1
  have hp:0 < depth j:=by cases j <;> decide
  omega
theorem small_lt (j:Stage):2^bits j≤2^22 :=
  Nat.pow_le_pow_right (by decide) (params j).2.1
theorem mod_mask (hi:i < 2^bits j) :
    XOp.and.eval (XOp.add.eval (toWord i) (toWord i)) (toWord (2^width j a-1)) =
      toWord (2*i % 2^width j a):=by
  have hw:2^width j a≤2^22:=Nat.pow_le_pow_right (by decide) (width_bound j a).2
  have:=small_lt j
  rw [add_toWord,← two_mul,← BitVec.toNat_inj,XOp.eval,BitVec.toNat_and,
    toNat_toWord (by omega),toNat_toWord (by omega),Nat.and_two_pow_sub_one_eq_mod,
    toNat_toWord (by have:=Nat.mod_le (2*i) (2^width j a);omega)]
theorem site_shift (hi:i < 2^bits j) :
    XOp.shr.eval (toWord i) (toWord (depth j-(a+1)))=toWord (i/2^(depth j-(a+1))):=by
  have:=small_lt j
  have:=(params j).2.2
  rw [← BitVec.toNat_inj,XOp.eval,BitVec.toNat_ushiftRight,toNat_toWord (by omega),
    toNat_toWord (by omega),Nat.mod_eq_of_lt (by omega:depth j-(a+1)<64),
    toNat_toWord (by have:=Nat.div_le_self i (2^(depth j-(a+1)));omega),Nat.shiftRight_eq_div_pow]
def inputAt (j:Stage) (a i:ℕ):=2*i % 2^width j a
def pointAt (j:Stage) (a i:ℕ):=i / 2^(depth j-(a+1))
def tableAt (j:Stage) (a i:ℕ):=allBase + pointAt j a i * depth j + a
theorem address (hi:i < 2^bits j) (h:Good M) (hc:Cursor j a u v i M) :
    let N:=runPrims addresses M
    Good N∧Cursor j a u v (i+1) N ∧
    rd N 110=toWord (u + inputAt j a i)∧rd N 111=toWord (u + inputAt j a i + 1) ∧
    rd N 112=toWord (v+i)∧rd N 113=toWord (tableAt j a i) ∧
    ∀ k,256≤k→ rd N k=rd M k:=by
  have hs:=h.room
  have hk (k:ℕ) (hk:k≠101) (hk':k < 110∨113 < k):rd (runPrims addresses M) k=rd M k:=by
    apply rd_runPrims_of_not_writes
    simp [addresses,Prim.dst];omega
  refine ⟨h.move (inv_runPrims (by decide) h.inv) (size_runPrims ..)
    (fun k h₁ h₂ => hk _ (by omega) (by omega)),?_,?_,?_,?_,?_,fun k h₁ => hk k (by omega) (by omega)⟩
  · refine ⟨?_,(hk _ (by decide) (by decide)).trans hc.src,(hk _ (by decide) (by decide)).trans hc.dst,
      (hk _ (by decide) (by decide)).trans hc.mask,(hk _ (by decide) (by decide)).trans hc.skip,
      (hk _ (by decide) (by decide)).trans hc.stride,(hk _ (by decide) (by decide)).trans hc.table⟩
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [addresses,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hc.now,h.one,add_toWord]
  all_goals have hmod:=mod_mask (a:=a) hi
  all_goals rw [add_toWord] at hmod
  all_goals
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [addresses,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hc.now,hc.src,hc.dst,
       hc.mask,hc.skip,hc.stride,hc.table,h.one,site_shift hi,hmod,add_toWord,mul_toWord,
       inputAt,tableAt,pointAt]
  congr 1;omega
theorem store_cell {x:K} {sm:Bool} (h:Good M) (he:rd M 112=toWord i)
    (hi:256≤ i) (hj:i < 2^34) (hm:2^34≤M.size) (hx:Cell sm M 117 x) :
    Good (storeM M 112 117)∧Cell sm (storeM M 112 117) i x ∧
      ∀ j,20≤j→j≠i→ rd (storeM M 112 117) j=rd M j:=by
  have e (k) (hne:k≠4):=rd_storeM (v:=117) h.inv he hi (by omega) (hj.trans_le hm)
    (by decide) (by decide) (i:=k) hne
  refine ⟨h.move (inv_of_frame h.inv (size_storeM ..) ?_) (size_storeM ..) ?_,
    hx.move ((e i (by omega)).trans (ite_eq_left rfl)),?_⟩
  · intro k hl; exact (e k (by omega)).trans (ite_eq_right (by omega))
  · intro k hl hl';exact (e k (by omega)).trans (ite_eq_right (by omega))
  · intro k hl hne;exact (e k (by omega)).trans (ite_eq_right hne)
theorem multiply_spec {m n r:ℕ} {x y z:K} (I:Array Word)
    (h:Good s.M) (hm:2^34≤s.M.size)
    (au:rd s.M 110=toWord m) (av:rd s.M 111=toWord n)
    (ao:rd s.M 112=toWord i) (aw:rd s.M 113=toWord r)
    (hu:m < 2^64) (hv:n < 2^64) (hw:r < 2^64)
    (ho:256≤ i) (ho':i < 2^34)
    (hx:Cell (small j) s.M m x) (hy:Cell (small j) s.M n y) (hz:Cell (small j) s.M r z)
    (mn:256≤n) (mr:256≤r) :
    let N:=(semXIR I (multiply j).ir s).M
    Good N∧Cell (small j) N i (x+z*y) ∧
      ∀ k,101≤k→(k≤107∨256≤k)→k≠i→ rd N k=rd s.M k:=by
  let A:=s.M.setIfInBounds 114 (rd s.M (rd s.M 110).toNat)
  let B:=A.setIfInBounds 115 (rd A (rd A 111).toNat)
  let C:=B.setIfInBounds 116 (rd B (rd B 113).toNat)
  let D:=runPrims (times (small j) 117 116 115) C
  let E:=D.setIfInBounds 117 (rd D 114 ^^^ rd D 117)
  obtain ⟨ha,hx',ka⟩:=Geo.load h (d:=114) (by decide) (by decide) au hu hx
  obtain ⟨hb,hy',kb⟩:=Geo.load ha (d:=115) (by decide) (by decide) ((ka _ (by decide)).trans av)
    hv (hy.move (ka _ (by omega)))
  obtain ⟨hc,hz',kc⟩:=Geo.load hb (d:=116) (by decide) (by decide)
    ((kb _ (by decide)).trans ((ka _ (by decide)).trans aw)) hw
    (hz.move ((kb _ (by omega)).trans (ka _ (by omega))))
  have hd:Good D:=Geo.times_good hc (by decide)
  have mul:Cell (small j) D 117 (z*y) :=
    hz'.mul (hy'.move (kc _ (by decide))) hc (by decide) (by decide) (by decide) (by decide)
  have kd (k:ℕ) (hk:101≤k) (hk':k≠117):rd D k=rd C k :=
    Geo.times_keep (by omega) (by omega) hk'
  have he:Good E:=Geo.const_good hd (by decide) _
  have hx'':Cell (small j) D 114 x :=
    hx'.move ((kd _ (by decide) (by decide)).trans
      ((kc _ (by decide)).trans (kb _ (by decide))))
  have hout:Cell (small j) E 117 (x + z*y):=Geo.xor_cell hd (by decide) hx'' mul
  have ke (k:ℕ) (hk:101≤k) (hk':k < 114∨117 < k):rd E k=rd s.M k:=by
    unfold E
    rw [rd_set_ne (by omega),kd _ hk (by omega)]
    exact (kc _ (by omega)).trans ((kb _ (by omega)).trans (ka _ (by omega)))
  have hr:2^34≤E.size:=by
    simp only [E,D,C,B,A,size_set,size_runPrims]; exact hm
  obtain ⟨hf,hv',kf⟩:=store_cell he ((ke _ (by decide) (by decide)).trans ao) ho ho' hr hout
  simp only [multiply,Dense.Op.ir,semXIR_seq,semXIR,runPrims_append,runPrims_cons,
    runPrims_nil,Prim.run,XOp.eval]
  refine ⟨hf,hv',?_⟩
  intro k hk hs' hn
  exact (kf _ (by omega) hn).trans (ke _ hk (by omega))
end
end ProjectedRow.Recode
end

-- ProjectedRecodePass.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
variable {j:Stage} {a i u v:ℕ} {M N:Mem} {s:St} {f:VectorAt K (depth j)}
open SuffixCheckBridge.Matrix.X.Geo (Cell Good)
open Branch (geometryTable)
attribute [local irreducible] semXIR rd runPrims
structure Range (j:Stage) (a u v:ℕ):Prop where
  depth:a < X.depth j
  low:2^27≤u
  high:u + 2^width j a≤2^34
  dst:2^27≤v
  end':v + 2^bits j≤2^34
  disjoint:u + 2^width j a≤v∨v + 2^bits j≤u
def StageAt (j:Stage) (f:VectorAt K (depth j)) (a u:ℕ) (M:Mem) :=
  ∀ i,i < 2^width j a→Cell (small j) M (u+i) (values j f a i)
structure Progress (j:Stage) (f:VectorAt K (depth j)) (a u v:ℕ) (M:Mem) (i:ℕ) (s:St):Prop where
  valid:Good s.M
  room:2^34≤s.M.size
  regs:Cursor j a u v i s.M
  done : ∀ k,k < i→Cell (small j) s.M (v+k) (values j f (a+1) k)
  keep : ∀ k,256≤k→(k < v∨v+2^bits j≤k)→ rd s.M k=rd M k
theorem Prog_move {t:St} (h:Progress j f a u v M i s) (hv:Inv t.M)
    (hs:t.M.size=s.M.size) (hw:2^27≤v)
    (hk : ∀ k,12≤k→k≠200→ rd t.M k=rd s.M k) :
    Progress j f a u v M i t:=by
  refine ⟨h.valid.move hv hs (fun k hl hu => hk _ hl (by omega)),hs.symm ▸ h.room,
    h.regs.frame (fun k hl hu => hk _ (by omega) (by omega)),?_,?_⟩
  · intro k hl
    exact (h.done k hl).move (hk _ (by omega) (by omega))
  intro k hl hh
  exact (hk _ (by omega) (by omega)).trans (h.keep k hl hh)
theorem input_bounds (j:Stage) (a i:ℕ) :
    inputAt j a i + 1 < 2^width j a∧inputAt j a i + 1=(2*i+1)%2^width j a:=by
  have hw:=(width_bound j a).1
  obtain ⟨r,h⟩ : ∃ r,2^width j a=2*r:=⟨2^(width j a-1),by rw [← pow_succ',Nat.sub_add_cancel hw]⟩
  have hp:0 < r:=by
    have ht:0 < 2^width j a:=by positivity
    omega
  have hk:2*i % 2^width j a + 1 < 2^width j a:=by
    rw [h,Nat.mul_mod_mul_left]
    have:=Nat.mod_lt i hp
    omega
  exact ⟨hk,((Nat.mod_eq_of_lt hk).symm.trans (Nat.mod_add_mod ..))⟩
theorem point_bound (j:Stage) {i a:ℕ} (hi:i < 2^bits j) (ha:a < depth j) :
    2^21≤tableAt j a i∧tableAt j a i < 2^27:=by
  have hx:pointAt j a i < 2^bits j:=lt_of_le_of_lt (Nat.div_le_self ..) hi
  cases j
  · change pointAt _ _ _ < 4194304 at hx
    change a < 16 at ha
    change 2097152≤2097152 + _*16 + a∧2097152 + _*16 + a < 134217728
    omega
  change pointAt _ _ _ < 1048576 at hx
  change a < 12 at ha
  change 2097152≤2097152 + _*12 + a∧2097152 + _*12 + a < 134217728
  omega
theorem progress_step (I:Array Word) (hb:Range j a u v) (ht:geometryTable j M)
    (hx:StageAt j f a u M) (hi:i < 2^bits j) (h:Progress j f a u v M i s) :
    Progress j f a u v M (i+1) (decS 200 (semXIR I (step j).ir s)):=by
  let t:=semXIR I (.blk addresses) s
  let w:=semXIR I (multiply j).ir t
  obtain ⟨ha,hu,hu',hv,hv',hd⟩:=hb
  have mat:=address hi h.valid h.regs
  have te:t.M=runPrims addresses s.M:=by simp only [t,semXIR]
  dsimp only at mat
  rw [← te] at mat
  obtain ⟨hg,hc,h₁,h₂,h₃,h₄,hk⟩:=mat
  have ht':2^34≤t.M.size:=by unfold t; rw [size_sem]; exact h.room
  have hl (k:ℕ) (he:k < 2^width j a) :
      Cell (small j) t.M (u+k) (values j f a k):=by
    exact (hx _ he).move ((hk (u+k) (by omega)).trans (h.keep _ (by omega) (by omega)))
  obtain ⟨he,hh⟩:=input_bounds j a i
  obtain ⟨htl,hth⟩:=point_bound j hi ha
  have hz:Cell (small j) t.M (tableAt j a i) (factorAt j a (pointAt j a i)) :=
    (ht (pointAt j a i) (lt_of_le_of_lt (Nat.div_le_self ..) hi) _ ha).move
      ((hk (tableAt j a i) (by omega)).trans (h.keep _ (by omega) (.inl (by omega))))
  have hy:=hl _ he
  rw [← Nat.add_assoc] at hy
  obtain ⟨hw,ho,k⟩:=multiply_spec (s:=t) I hg ht' h₁ h₂ h₃ h₄ (by omega) (by omega)
    (by omega) (by omega) (by omega) (hl _ (by omega)) hy hz (by omega) (by omega)
  have hw':2^34≤w.M.size:=by unfold w; rw [size_sem]; exact ht'
  rw [step,Dense.Op.ir,semXIR_seq]
  have hp:Progress j f a u v M (i+1) w:=by
    refine ⟨hw,hw',hc.frame (fun l hl hu => k l hl (.inl hu) (by omega)),?_,?_⟩
    · intro m hm
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with hm|hm
      · subst m
        rw [values,← hh]
        exact ho
      exact (h.done m hm).move ((k _ (by omega) (.inr (by omega)) (by omega)).trans
        (hk _ (by omega)))
    intro l hp hq
    exact (k _ (by omega) (.inr hp) (by omega)).trans ((hk l hp).trans (h.keep l hp hq))
  exact Prog_move hp (inv_decS hw.inv (by decide)) (size_decS ..) hv
    (fun l _ hn => rd_decS hn.symm _)
theorem initialized (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (_hw:Range j a u v) (f:VectorAt K (depth j)) :
    let t:=semXIR I (.blk (beginPass j a u v)) s
    Progress j f a u v s.M 0 t∧rd t.M 108=toWord (2^bits j):=by
  let t:=semXIR I (.blk (beginPass j a u v)) s
  have hs:2^34≤t.M.size:=by unfold t;rw [size_sem]; exact hr
  have hp:Good t.M:=by
    refine ⟨inv_sem I (by simp +decide [WF,beginPass,Prim.dst,X.set]) hi,?_,by omega⟩
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [Dense.Prepared,t,beginPass,X.set,semXIR,runPrims_cons,runPrims_nil,
       Prim.run,rd_set_ne,rd_set_self,size_set]
    exact ⟨by omega,rfl,rfl,rfl,rfl⟩
  refine ⟨⟨hp,hs,?_,fun _ h => by omega,?_⟩,?_⟩
  · constructor <;> simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [beginPass,X.set,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
  · intro k hk _
    simp only [semXIR]
    apply rd_runPrims_of_not_writes
    simp [beginPass,X.set,Prim.dst]
    omega
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [beginPass,X.set,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
theorem pass_spec (I:Array Word) (hw:Range j a u v) (hi:Inv s.M)
    (hr:2^34≤s.M.size) (ht:geometryTable j s.M) (hx:StageAt j f a u s.M) :
    let N:=(semXIR I (pass j a u v).ir s).M
    Inv N∧StageAt j f (a+1) v N ∧
      ∀ k,256≤k→(k < v∨v+2^bits j≤k)→ rd N k=rd s.M k:=by
  let t:=semXIR I (.blk (beginPass j a u v)) s
  let q:St:=⟨entryK 200 108 (toWord (2^bits j)) t.M,t.o⟩
  obtain ⟨tp,tc⟩:=initialized (s:=s) I hi hr hw f
  have hp:Progress j f a u v s.M 0 q :=
    Prog_move tp (inv_entryK tp.valid.inv (by decide)) (size_entryK ..) hw.dst
      (fun k h e => entryK_frame _ e.symm (by unfold cTmp;omega))
  have hn:2^bits j < 2^64:=lt_of_le_of_lt (small_lt j) (by decide)
  have hf:Progress j f a u v s.M (2^bits j) (semXIR I (pass j a u v).ir s):=by
    rw [pass,Dense.Op.ir,semXIR_seq,Dense.Op.ir,Dense.Op.ir]
    change Progress j f a u v s.M _ (semXIR I (.loopK 200 108 (toWord (2^bits j)) (step j).ir) t)
    rw [semXIR,Dense.entry_limit (M:=t.M) (c:=200) (n:=108) (k:=2^bits j) tp.valid.inv
      (by decide) (by unfold regs;decide) (by decide) (by decide) tc hn hn,
      min_self,toNat_toWord hn]
    simpa only [Nat.zero_add] using (iterL_ind (m:=2^bits j)
      (Progress j f a u v s.M) (fun _ _ h g => progress_step I hw ht hx h g)
      (2^bits j) 0 q (by omega) hp)
  refine ⟨hf.valid.inv,?_,hf.keep⟩
  simpa only [StageAt,width,Nat.succ_ne_zero,↓reduceIte] using hf.done
end
end ProjectedRow.Recode
end

-- ProjectedRecodeLayers.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
variable {j:Stage} {l a:ℕ} {M N:Mem} {s:St} {f:VectorAt K (depth j)}
open SuffixCheckBridge.Matrix.X.Geo (Cell)
open Branch (geometryTable)
attribute [local irreducible] semXIR rd runPrims
def bank (j:Stage) (l a:ℕ) :=
  if a=0 then sourceAt j l 0 else if a%2=0 then transAt j l 0 else scratch j
def passes (j:Stage) (l:ℕ):ℕ→Dense.Op
  | 0 => .block []
  | a+1 => passes j l a ;; pass j a (bank j l a) (bank j l (a+1))
def single (j:Stage) (l:ℕ):=passes j l (depth j)
def many (j:Stage):ℕ→Dense.Op
  | 0 => .block []
  | l+1 => many j l ;; single j l
def program (j:Stage):=many j (lanes j)
theorem ranges (hl:l < lanes j) (ha:a < depth j) :
    Range j a (bank j l a) (bank j l (a+1)):=by
  have h:=(offset_w j a).2
  have ht:2^width j a≤2^bits j:=Nat.pow_le_pow_right (by decide) h
  refine ⟨ha,?_,?_,?_,?_,?_⟩
  all_goals cases j <;>
    simp only [bank,sourceAt,source,transAt,scratch,trans,flags,lanes,length,depth,X.bits] at * <;>
    split_ifs <;> first | omega | (subst a; simp_all)
theorem low_trans (j:Stage):2^27≤trans j:=by cases j <;> decide
theorem table_change (h:geometryTable j M)
    (hk : ∀ k,2^21≤k→k < 2^27→ rd N k=rd M k) :
    geometryTable j N:=by
  intro x hx i hi
  refine (h x hx i hi).move (hk _ ?_ ?_)
  · unfold allBase;omega
  cases j <;> simp only [X.bits,depth,allBase] at * <;> omega
def separate (j:Stage) (l k:ℕ) :=
  (k < transAt j l 0∨transAt j l 0 + 2^bits j≤k) ∧
  (k < scratch j∨scratch j + 2^bits j≤k)
theorem separate_low {k:ℕ} (j:Stage) (l:ℕ) (hk:k < trans j):separate j l k:=by
  unfold separate transAt scratch
  exact ⟨.inl (by omega),.inl (by omega)⟩
theorem stages (I:Array Word) (hl:l < lanes j) (ha:a≤depth j) (hi:Inv s.M)
    (hr:2^34≤s.M.size) (ht:geometryTable j s.M) (hx:StageAt j f 0 (bank j l 0) s.M) :
    let N:=(semXIR I (passes j l a).ir s).M
    Inv N∧StageAt j f a (bank j l a) N ∧
      ∀ k,256≤k→separate j l k→ rd N k=rd s.M k:=by
  induction a with
  | zero =>
    simp only [passes,Dense.Op.ir,semXIR,runPrims_nil]
    exact ⟨hi,hx,fun _ _ _ => trivial⟩
  | succ a ih =>
    let t:=semXIR I (passes j l a).ir s
    obtain ⟨h₁,h₂,h₃⟩:=ih (by omega)
    have ht':geometryTable j t.M:=table_change ht (fun k hl' hu =>
      h₃ k (by omega) (separate_low j l (hu.trans_le (low_trans j))))
    have hr':2^34≤t.M.size:=by unfold t;rw [size_sem];exact hr
    obtain ⟨h₄,h₅,h₆⟩:=pass_spec (s:=t) I (ranges hl ha) h₁ hr' ht' h₂
    rw [passes,Dense.Op.ir,semXIR_seq]
    refine ⟨h₄,h₅,?_⟩
    intro k hk hs
    refine (h₆ k hk ?_).trans (h₃ k hk hs)
    rw [bank,ite_eq_right (by omega)]
    split
    · exact hs.1
    exact hs.2
theorem one_lane (I:Array Word) (hl:l < lanes j) (hi:Inv s.M)
    (hr:2^34≤s.M.size) (ht:geometryTable j s.M)
    (hx : ∀ i:Fin (2^depth j),Cell (small j) s.M (sourceAt j l i.val) (f i)) :
    let N:=(semXIR I (single j l).ir s).M
    Inv N∧(∀ i:Fin (2^bits j),Cell (small j) N (transAt j l i.val) (atSite j f i.val)) ∧
      ∀ k,256≤k→separate j l k→ rd N k=rd s.M k:=by
  have hzero:StageAt j f 0 (bank j l 0) s.M:=by
    intro i h
    change i < 2^depth j at h
    have hh:=hx ⟨i,h⟩
    rw [bank,ite_eq_left rfl,sourceAt,Nat.add_zero,values,dite_eq_left h]
    exact hh
  obtain ⟨hv,hw,hk⟩:=stages I hl le_rfl hi hr ht hzero
  refine ⟨hv,?_,hk⟩
  intro i
  rw [← transformed]
  have hb:bank j l (depth j)=trans j + l * 2^bits j:=by
    have he:depth j≠0∧depth j%2=0:=by cases j <;> decide
    simp only [bank,he.1,he.2,ite_false,ite_true,transAt,Nat.add_zero]
  have hu:width j (depth j)=bits j:=by cases j <;> decide
  rw [hb] at hw
  have hh:i.val < 2^width j (depth j):=by rw [hu];exact i.isLt
  exact hw i.val hh
def quiet (j:Stage) (k:ℕ):=k < trans j∨source j≤k
theorem all_lanes (I:Array Word) (hl:l≤lanes j) (hi:Inv s.M)
    (hr:2^34≤s.M.size) (ht:geometryTable j s.M)
    {v:Input j} (hx:Seeds j v s.M) :
    let N:=(semXIR I (many j l).ir s).M
    Inv N∧(∀ (m:Fin (lanes j)),m.val < l → ∀ i:Fin (2^bits j),
      Cell (small j) N (transAt j m.val i.val) (atSite j (v m) i.val)) ∧
      ∀ k,256≤k→quiet j k→ rd N k=rd s.M k:=by
  induction l with
  | zero =>
    simp only [many,Dense.Op.ir,semXIR,runPrims_nil]
    exact ⟨hi,fun m h => by omega,fun _ _ _ => trivial⟩
  | succ l ih =>
    let t:=semXIR I (many j l).ir s
    obtain ⟨h₁,h₂,h₃⟩:=ih (by omega)
    have ht':geometryTable j t.M:=table_change ht (fun k hl' hu =>
      h₃ k (by omega) (.inl (hu.trans_le (low_trans j))))
    have hr':2^34≤t.M.size:=by unfold t;rw [size_sem];exact hr
    have hl':l < lanes j:=hl
    have hv (i:Fin (2^depth j)):Cell (small j) t.M (sourceAt j l i.val) (v ⟨l,hl'⟩ i):=by
      have h:source j≤sourceAt j l i.val:=by unfold sourceAt;omega
      have h':2^27≤source j:=by unfold source;have:=low_trans j;omega
      exact (hx ⟨l,hl'⟩ i).move (h₃ _ (by omega) (.inr h))
    obtain ⟨h₄,h₅,h₆⟩:=one_lane (s:=t) I hl' h₁ hr' ht' hv
    rw [many,Dense.Op.ir,semXIR_seq]
    refine ⟨h₄,?_,?_⟩
    · intro m hm i
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hml|hml
      · apply (h₂ m hml i).move
        apply h₆
        · unfold transAt; have:=low_trans j;omega
        · have ht:=i.isLt
          cases j <;> simp only [lanes,X.bits,separate,scratch,transAt] at hl' ht ⊢ <;> omega
      have:m=⟨l,hl'⟩:=Fin.ext hml
      subst m
      exact h₅ i
    intro k hk hq
    refine (h₆ k hk ?_).trans (h₃ k hk hq)
    cases j <;> simp only [lanes,X.bits,separate,scratch,source,transAt,quiet] at hl' hq ⊢ <;> omega
theorem program_spec (I:Array Word) (hi:Inv s.M)
    (hr:2^34≤s.M.size) (ht:geometryTable j s.M) {v:Input j} (hx:Seeds j v s.M) :
    let N:=(semXIR I (program j).ir s).M
    Inv N∧Transformed j v N ∧
      ∀ k,256≤k→quiet j k→ rd N k=rd s.M k:=by
  obtain ⟨hv,hw,hk⟩:=all_lanes I le_rfl hi hr ht hx
  exact ⟨hv,fun m => hw m m.isLt,hk⟩
end
end ProjectedRow.Recode
end

-- ProjectedRecodeRun.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
def evaluate:Stage→Dense.Op
  | .first => firstGeometry ;; program .first
  | .middle => middleGeometry ;; program .middle
theorem evaluate_spec (I:Array Word) {j:Stage} {v:Input j} {s:St} (hi:Inv s.M)
    (hr:2^34≤s.M.size) (hx:Seeds j v s.M) :
    let N:=(semXIR I (evaluate j).ir s).M
    Inv N∧Transformed j v N ∧
      ∀ k,2^27≤k→quiet j k→ rd N k=rd s.M k:=by
  cases j
  · let t:=semXIR I firstGeometry.ir s
    obtain ⟨hv,hg,hk⟩:=outer_table I s hi (by omega)
    have hs:Seeds .first v t.M :=
      fun l i => (hx l i).move (hk _ (by change 2^27≤2^27 + 48 * 2^22 + 5 * 2^22 + l.val*2^16 + i.val; omega))
    have ht:2^34≤t.M.size:=by unfold t;rw [size_sem];exact hr
    obtain ⟨h₁,h₂,h₃⟩:=program_spec (s:=t) I hv ht (outer_geo hg) hs
    rw [evaluate,Dense.Op.ir,semXIR_seq]
    exact ⟨h₁,h₂,fun k hl hq => (h₃ k (by omega) hq).trans (hk k hl)⟩
  let t:=semXIR I middleGeometry.ir s
  obtain ⟨hv,hg,hk⟩:=middle_table I s hi (by omega)
  have hs:Seeds .middle v t.M :=
    fun l i => (hx l i).move (hk _ (by change 2^27≤2^29 + 48 * 2^21 + 5 * 2^20 + l.val*2^12 + i.val; omega))
  have ht:2^34≤t.M.size:=by unfold t;rw [size_sem];exact hr
  obtain ⟨h₁,h₂,h₃⟩:=program_spec (s:=t) I hv ht (middle_geo hg) hs
  rw [evaluate,Dense.Op.ir,semXIR_seq]
  exact ⟨h₁,h₂,fun k hl hq => (h₃ k (by omega) hq).trans (hk k hl)⟩
private theorem fixed_iterations (p:Nat → Dense.Op) (q:Nat → Dense.Op)
    (zero:p 0=.block []) (succ:∀ i,p (i+1)=.seq (p i) (q i)) {f z:Nat}
    (h:∀ i,Fixed (q i).ir f 0 z) (n:Nat) :
    Fixed (p n).ir (1+n*(f+1)) 0 (1+n*(z+1)) := by
  induction n with
  | zero =>
    rw [zero,Nat.zero_mul,Nat.zero_mul]
    exact Dense.Op.valid (p:=.block []) rfl
  | succ n ih =>
    rw [succ,Dense.Op.ir,Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc,
      ← Nat.add_assoc,← Nat.add_assoc]
    exact ih.seq (h n)
private theorem program_fixed (j:Stage) (f z:Nat)
    (h:∀ a u v,Fixed (pass j a u v).ir f 0 z) :
    Fixed (program j).ir (1+lanes j*((1+depth j*(f+1))+1)) 0
      (1+lanes j*((1+depth j*(z+1))+1)) :=
  fixed_iterations (many j) (single j) rfl (fun _ => rfl)
    (fun l => fixed_iterations (passes j l)
      (fun a => pass j a (bank j l a) (bank j l (a+1))) rfl (fun _ => rfl)
      (fun a => h a _ _) (depth j)) (lanes j)
private theorem combined_fixed {g p:Dense.Op} {f z f' z':Nat}
    (hg:Fixed g.ir f 0 z) (hp:Fixed p.ir f' 0 z') :
    Fixed (Dense.Op.seq g p).ir (f+f'+1) 0 (z+z'+1):=by
  rw [Dense.Op.ir]
  exact hg.seq hp
private theorem begin_fixed (j:Stage) (a u v:Nat) :
    Fixed (Dense.Op.block (beginPass j a u v)).ir 23 0 23 :=
  Dense.Op.valid (p:=.block (beginPass j a u v)) rfl
private theorem first_pass (a u v:Nat) : Fixed (pass .first a u v).ir 188743712 0 78 :=
  combined_fixed (begin_fixed .first a u v)
    (Dense.Op.valid (p:=.repeatK 200 108 (2^bits .first) (step .first)) (by decide +kernel))
private theorem middle_pass (a u v:Nat) : Fixed (pass .middle a u v).ir 49283104 0 80 :=
  combined_fixed (begin_fixed .middle a u v)
    (Dense.Op.valid (p:=.repeatK 200 108 (2^bits .middle) (step .middle)) (by decide +kernel))
theorem outer_fixed:Fixed (evaluate .first).ir 92857706109 0 5701 :=
  combined_fixed outer_geo_fixed (program_fixed .first 188743712 78 first_pass)
theorem middle_fixed:Fixed (evaluate .middle).ir 32114746735 0 2661 :=
  combined_fixed middle_geo_fixed (program_fixed .middle 49283104 80 middle_pass)
end
end ProjectedRow.Recode
end
