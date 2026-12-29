import RowGeometry
import ProjectedStages
import ProjectedSwitchExec
import LvmWiringKC

-- ProjectedExecutableBase.lean
section
namespace Quad.Tasks.V15.Restore
open Lvm
def site (bits pos:Nat):Ratio:=Id.run do
  let x:Ratio:=⟨curveX,1⟩
  let t:=1 + (pos <<< (32-bits))
  if t=1 then return x
  let mut left:=x
  let mut right:=twice x
  for m in [:t.log2 - 1] do
    let mid:=adjacent left right
    if t.testBit (t.log2-1-m) then
      right:=twice right
      left:=mid
    else
      left:=twice left
      right:=mid
  return adjacent left right
end Quad.Tasks.V15.Restore
namespace Lvm6.ProjectedWorker
open Lvm RecursionFast Quad.Tasks.V15 Quad.Tasks.Inner
open SuffixCheckBridge SuffixCheckBridge.Matrix
open Quad.Tasks.Inner.Physical (curve order)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
abbrev Pair:=Restore.Ratio × Restore.Ratio
def advance (t m:Nat) (p:Pair):Id (ForInStep Pair) :=
  let mid:=Restore.adjacent p.1 p.2
  if t.testBit (t.log2 - 1 - m) then
    pure (.yield (mid,Restore.twice p.2))
  else
    pure (.yield (Restore.twice p.1,mid))
def startPoint:Restore.Ratio:=⟨Restore.curveX,1⟩
def run (t:Nat):Pair :=
  (forIn [0:t.log2 - 1] (startPoint,Restore.twice startPoint) (advance t)).run
theorem site_eq (bits pos:Nat) :
    let t:=1 + (pos <<< (32-bits))
    Restore.site bits pos=if t=1 then startPoint else
      Restore.adjacent (run t).1 (run t).2:=by
  dsimp only [Restore.site]
  split <;> rfl
def invariant (t m:Nat) (p:Pair):Prop :=
  let i:=t >>> (t.log2-m)
  represents p.1 i∧represents p.2 (i+1)∧0 < i
theorem initials {t:Nat} (ht:0 < t) :
    invariant t 0 (startPoint,Restore.twice startPoint):=by
  have hl:t >>> t.log2=1:=by
    have ⟨h₁,h₂⟩:=(Nat.log2_eq_iff ht.ne').mp rfl
    rw [Nat.shiftRight_eq_div_pow]
    rw [pow_succ] at h₂
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rwa [mul_comm]))) ((Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa))
  unfold invariant
  simp only [Nat.sub_zero,hl]
  exact ⟨one_point,doubled one_point (by decide) (by decide),by decide⟩
theorem preserves (t:Nat) (ht:t+1 < 4294967296) (m:Nat) (hm:m < t.log2 - 1)
    (p:Pair) (h:invariant t m p) :
    ∃ b,advance t m p=pure (.yield b)∧invariant t (m+1) b:=by
  let j:=t.log2-1-m
  let i:=t >>> (t.log2-m)
  have he:i=(t >>> j)/2:=by
    unfold i
    rw [show t.log2-m=j+1 by unfold j; omega,Nat.shiftRight_succ]
  have hb:(t >>> j).testBit 0=t.testBit j:=by rw [Nat.testBit_shiftRight,Nat.add_zero]
  rw [Nat.testBit_zero] at hb
  have hj:j≥1:=by unfold j; omega
  have hl:(t >>> j)*2≤t:=by
    rw [show j=j-1+1 by omega,Nat.shiftRight_succ]
    have:=Nat.shiftRight_le t (j-1)
    omega
  obtain ⟨ha,hb',hp⟩:=h
  change 0 < i at hp
  have heq:t.log2-(m+1)=j:=by unfold j; omega
  have hh:=joined ha hb' hp (by change 2*i+1 < _; omega)
  unfold advance
  split
  · rename_i hbit
    rw [← hb,decide_eq_true_eq] at hbit
    refine ⟨_,rfl,?_⟩
    simp only [invariant,heq,show t >>> j=2*i+1 by omega]
    rw [show 2*i+1+1=2*(i+1) by omega]
    exact ⟨hh,doubled hb' (by omega) (by omega),by omega⟩
  · rename_i hbit
    rw [← hb,decide_eq_true_eq] at hbit
    refine ⟨_,rfl,?_⟩
    simp only [invariant,heq,show t >>> j=2*i by omega]
    exact ⟨doubled ha hp (by omega),hh,by omega⟩
theorem odd_run {t:Nat} (ht:t≠1) (h:t % 2=1) (hu:t+1 < 4294967296) :
    represents (Restore.adjacent (run t).1 (run t).2) t:=by
  have hp:1 < t:=by omega
  have hj:1≤t.log2:=by
    have:=(Nat.log2_eq_iff (show t≠0 by omega)).mp rfl
    by_contra hn
    rw [show t.log2=0 by omega] at this
    simp at this
    omega
  have hg:invariant t (t.log2-1) (run t) :=
    Lvm.Typed.K.c5b_forIn_range _ (advance t) (invariant t) (preserves t hu)
      _ (initials (by omega))
  unfold invariant at hg
  rw [show t.log2 - (t.log2 - 1)=1 by omega,Nat.shiftRight_eq_div_pow,pow_one] at hg
  have hs:=joined hg.1 hg.2.1 hg.2.2 (by omega)
  rwa [show 2*(t/2)+1=t by omega] at hs
theorem site_represents (bits pos:Nat)
    (h:(1 + (pos <<< (32-bits))) % 2=1)
    (hu:1 + (pos <<< (32-bits)) + 1 < 4294967296) :
    represents (Restore.site bits pos) (1 + (pos <<< (32-bits))):=by
  rw [site_eq]
  split
  · rename_i ht
    rw [ht]
    exact one_point
  · exact odd_run (by assumption) h hu
def localFactors (bits d j:Nat):=Restore.scan (Restore.site bits j) 0 d
theorem localFactors_eq {bits d j:Nat}
    (hb:bits=22∨bits=20) (hd:d≤16) (hj:j < 2^bits) :
    (localFactors bits d j).map SuffixCheckBridge.base =
      factors (Physical.FFT.shifts Physical.beta d) d (abscissa (addr bits j)):=by
  apply X.Geo.scan_eq d hd
  · rw [addr,mul_comm,←Nat.shiftLeft_eq]
    apply site_represents
    all_goals rcases hb with rfl|rfl <;> rw [Nat.shiftLeft_eq] <;> omega
  · exact X.Geo.regular (by omega) hd j
def expand (z:List FK) (a:FK):Array FK :=
  z.foldl (fun v w => v ++ v.map (w * ·)) #[a]
theorem expand_eq (z:List FK) (a:FK) :
    (expand z a).toList.map SuffixCheckBridge.base =
    expandRow (z.map SuffixCheckBridge.base) (SuffixCheckBridge.base a):=by
  induction z using List.reverseRecOn with
  | nil => rfl
  | append_singleton z x ih =>
    unfold expand expandRow at *
    simp only [List.map_append,List.map_singleton,List.foldl_append,
      List.foldl_cons,List.foldl_nil,grow,Array.toList_append,Array.toList_map]
    rw [← ih]
    simp [Function.comp_def]
def gather {n:Nat} (x:Fin n→FK) (z:Fin n→List FK):Nat→FK :=
  let taps:=Array.ofFn (fun j => expand (z j) (x j))
  fun i => taps.foldl (fun v t => v + t[i]?.getD 0) 0
private theorem folded {α:Type} (u:List α) (f:α→FK) (x:FK) :
    u.foldl (fun v a => v + f a) x=x + (u.map f).sum:=by
  induction u generalizing x with
  | nil => simp
  | cons v u ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,add_assoc]
theorem gather_eq {n:Nat} (x:Fin n→FK) (z:Fin n→List FK) (i:Nat)
    (u:Fin n→Physical.K) (s:Nat→Physical.K) (d:Nat) (v:Fin n→Physical.K)
    (hx : ∀ j,base (x j)=u j)
    (hz : ∀ j,(z j).map base=factors s d (v j)) :
    base (gather x z i)=X.subtotal (ProjectedRow.weights u)
      (ProjectedRow.mults d s v) n i:=by
  unfold gather X.subtotal
  rw [← Array.foldl_toList,folded _ (fun t:Array FK => t[i]?.getD 0),
    zero_add,Array.toList_ofFn,List.map_ofFn,map_list_sum,List.map_ofFn,
    List.sum_ofFn,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [ProjectedRow.weights,ProjectedRow.mults,dite_eq_left j.isLt,X.cell]
  rw [← hx,← hz,← expand_eq,List.getElem?_map,Array.getElem?_toList]
  cases he:(expand (z j) (x j))[i]? <;> simp [he]
end Lvm6.ProjectedWorker
end

-- ProjectedTapSplit.lean
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2 FK)
open SuffixCheckBridge.Matrix
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem array_expansion (z:List FK) (a:FK) :
    (expand z a).toList=expandRow z a:=by
  induction z using List.reverseRecOn with
  | nil => rfl
  | append_singleton z b ih =>
    simp only [expand,expandRow] at *
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,grow,Array.toList_append,
      Array.toList_map,ih]
private theorem last (f:List FK) (b:FK) (i:Nat) :
    (grow f b)[i]?.getD 0=if i < f.length then f[i]?.getD 0 else
      b * f[i-f.length]?.getD 0:=by
  unfold grow
  split
  · next h => rw [List.getElem?_append_left h]
  · next h =>
    rw [List.getElem?_append_right (le_of_not_gt h),List.getElem?_map]
    cases f[i-f.length]? <;> simp
private theorem split (A B:List FK) (a:FK) (h:A.length=4) (i:Nat) (u:Fin 16) :
    (expandRow (A ++ B) a)[u.val+16*i]?.getD 0 =
      (expandRow A a)[u.val]?.getD 0 * (expandRow B 1)[i]?.getD 0:=by
  induction B using List.reverseRecOn generalizing i with
  | nil =>
    rw [List.append_nil]
    cases i with
    | zero => simp [expandRow]
    | succ i =>
      rw [List.getElem?_eq_none (by rw [size_expand,h]; omega)]
      simp [expandRow]
  | append_singleton B b ih =>
    have step (v:List FK) (x:FK):expandRow (v ++ [b]) x=grow (expandRow v x) b:=by
      rw [expandRow,List.foldl_append]
      rfl
    rw [←List.append_assoc,step,step,last,last,size_expand,List.length_append,h,
      pow_add,size_expand]
    by_cases hi:i < 2^B.length
    · rw [ite_eq_left (by omega),ite_eq_left hi,ih]
    · rw [ite_eq_right (by omega),ite_eq_right hi,
        show u.val + 16*i - 2^4 * 2^B.length=u.val + 16*(i-2^B.length) by omega,
        ih,mul_left_comm]
theorem split_at (z:List FK) (a:FK) (hz:4≤z.length) (i:Nat) (u:Fin 16) :
    (expand z a)[u.val+16*i]?.getD 0 =
      (expand (z.take 4) a)[u.val]?.getD 0 * (expand (z.drop 4) 1)[i]?.getD 0:=by
  rw [← Array.getElem?_toList,← Array.getElem?_toList (xs:=expand (z.take 4) a),
    ← Array.getElem?_toList (xs:=expand (z.drop 4) 1),
    array_expansion,array_expansion,array_expansion,
    ← split (z.take 4) (z.drop 4) a (by simp [hz]),List.take_append_drop]
theorem gather_sum {n:Nat} (x:Fin n→FK) (z:Fin n→List FK) (i:Nat) :
    gather x z i = ∑ j,(expand (z j) (x j))[i]?.getD 0:=by
  have hl (u:List (Array FK)) (v:FK) :
      u.foldl (fun t a => t + a[i]?.getD 0) v=v + (u.map fun a => a[i]?.getD 0).sum:=by
    induction u generalizing v with
    | nil => simp
    | cons a u ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,add_assoc]
  unfold gather
  rw [← Array.foldl_toList,hl,zero_add,Array.toList_ofFn,List.map_ofFn,List.sum_ofFn]
  rfl
end Lvm6.ProjectedWorker
end

-- ProjectedExecutable.lean
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2 FK)
open RecursionFast Quad Quad.Tasks Quad.Tasks.V15 Quad.Tasks.Inner
open SuffixCheckBridge SuffixCheckBridge.Matrix ProjectedRow
open ProjectedCode ProjectedCode.Outer ProjectedCode.Transport
open ProjectedOuterRecovery.Lanes
set_option maxRecDepth 8192
set_option maxHeartbeats 230000
private theorem ofLE_sum {n:Nat} (f:Fin n→UInt8) :
    ofLE (List.ofFn f) = ∑ i,(f i).toNat * 256^i.val:=by
  induction n with
  | zero => simp [ofLE]
  | succ n ih =>
    rw [List.ofFn_succ,ofLE_cons,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
theorem digest_word (d:Digest):(Pending.word d).val=ofLE d.toList:=by
  have he:=ofLE_sum (fun i:Fin 32 => d[i])
  have hn:List.ofFn (fun i:Fin 32 => d[i])=d.toList:=by
    rw [← Vector.toList_ofFn]
    have hv:Vector.ofFn (fun i:Fin 32 => d[i])=d:=by ext i hi; simp
    rw [hv]
  rw [hn] at he
  exact (Pending.bytes d).trans he.symm
def chunk (d:Digest) (i:Fin 8):UInt32 :=
  ((ofLE d.toList) >>> (32*i.val)).toUInt32
theorem chunk_eq (d:Digest) (i:Fin 8) :
    Physical.lift (chunk d i).toFin=OuterSetup.unpack Physical.lift d i:=by
  change _=Physical.lift ((finFunctionFinEquiv (m:=2^32) (n:=8)).symm
    (finCongr (by decide:2^256=(2^32)^8) (Quad.Pending.word d)) i)
  apply congrArg Physical.lift
  apply Fin.ext
  rw [finFunctionFinEquiv_symm_apply_val]
  change ((ofLE d.toList >>> (32*i.val)) % 2^32) =
    (Quad.Pending.word d).val / ((2^32)^i.val) % 2^32
  rw [digest_word,Nat.shiftRight_eq_div_pow,← pow_mul]
def outerWeight (ds:List Digest):Fin 25→FK :=
  Fin.cases 1 fun i =>
    let a:=(finProdFinEquiv (m:=3) (n:=8)).symm i
    ⟨Restore.short (chunk (ds[a.1.val]?.getD default) a.2)⟩
def outerFactors (j:Index) (i:Fin 25) :=
  localFactors 22 16 ((j.val + i.val) % 2^22)
def middleWeight (b:Digest) (i:Fin 8):FK :=
  let z:FK:=⟨(ofLE b.toList >>> 192).toUInt64⟩
  z ^ (i.val+1)
def middleFactors (b:Digest) (i:Fin 8) :=
  localFactors 20 12 ((ofLE b.toList >>> (20*i.val)) % 2^20)
def outerEval (j:Index) (ds:List Digest) :=
  let v:=gather (outerWeight ds) (outerFactors j)
  fun i:Fin 65536 => FE2.ofK (v i.val)
def middleEval (_j:Fin (2^21)) (ds:List Digest) :=
  let b:=ds.headD default
  let v:=gather (middleWeight b) (middleFactors b)
  fun i:Fin 4096 => FE2.ofK (v i.val)
def config:ProjectedRun.Config:=⟨outerEval,middleEval⟩
theorem outerWeight_eq (ω:Raw) (j:Index) (i:Fin 25) :
    base (outerWeight (List.ofFn fun u => ω (j,u)) i)=bigWeight ω j i:=by
  refine Fin.cases ?_ (fun a => ?_) i
  · rw [outerWeight,bigWeight,Fin.cases_zero,Fin.cases_zero,map_one]
  · obtain ⟨⟨u,l⟩,rfl⟩:=(finProdFinEquiv (m:=3) (n:=8)).surjective a
    simp only [outerWeight,bigWeight,Fin.cases_succ,Equiv.symm_apply_apply,decode_limb]
    rw [base_short,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
    exact congrArg Physical.embed (chunk_eq _ _)
theorem rotate_val (p:Index) (i:Nat) :
    (((finRotate (2^22))^[i]) p).val=(p.val+i)%2^22:=by
  induction i with
  | zero => exact (Nat.mod_eq_of_lt p.isLt).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply',finRotate_apply,Fin.val_add,ih,Fin.val_one]
    omega
theorem outerFactors_eq (j:Index) (i:Fin 25) :
    (outerFactors j i).map base=factors bigShifts 16 (bigPoint j i):=by
  rw [outerFactors,localFactors_eq (.inl rfl) le_rfl (Nat.mod_lt _ (by decide)),shifts_eq]
  refine Fin.cases ?_ (fun a => ?_) i
  · rw [bigPoint,Fin.cases_zero,position,Fin.val_zero,Nat.add_zero,Nat.mod_eq_of_lt j.isLt]
    rfl
  · rw [bigPoint,Fin.cases_succ,position,rotate_val]
    rfl
theorem middleWeight_eq (b:Digest) (i:Fin 8) :
    base (middleWeight b i)=midWeight b i:=by
  rw [middleWeight,map_pow,midWeight,middle_weight,middle_seed,digest_word,
    Physical.val_word,base_word,Nat.shiftRight_eq_div_pow]
  rfl
theorem mid_index (b:Digest) (i:Fin 8) :
    (ofLE b.toList >>> (20*i.val)) % 2^20=((middleBlock Physical.val b).1 i).val:=by
  rw [middle_addr,digest_word,Nat.shiftRight_eq_div_pow]
theorem mid_position (j:Fin (2^20)) :
    abscissa (addr 20 j.val)=Physical.evaluation (Physical.middleSites j) :=
  (Physical.middle_point j).symm
theorem middleFactors_eq (b:Digest) (i:Fin 8) :
    (middleFactors b i).map base =
    factors (Physical.FFT.shifts Physical.beta 12) 12 (midPoint b i):=by
  unfold middleFactors
  rw [mid_index]
  exact (localFactors_eq (.inr rfl) (by decide:12≤16)
    ((middleBlock Physical.val b).1 i).isLt).trans
    (congrArg (factors (Physical.FFT.shifts Physical.beta 12) 12) (mid_position _))
theorem outerProjected (ω:Raw) (j:Index) (i:Fin 65536) :
    base (gather (outerWeight (List.ofFn fun u => ω (j,u))) (outerFactors j) i.val) =
    Physical.embed (outerRows ω j (Pi.single i 1)) :=
  (gather_eq _ _ _ _ _ _ _ (outerWeight_eq ω j) (outerFactors_eq j)).trans
    (outer_cell ω j i)
theorem middleProjected (b:Digest) (i:Fin 4096) :
    base (gather (middleWeight b) (middleFactors b) i.val) =
      middleRow Physical.parameters.middle Physical.val b (Pi.single i 1) :=
  (gather_eq _ _ _ _ _ _ _ (middleWeight_eq b) (middleFactors_eq b)).trans
    (middle_cell b i)
section
open LeanVM.Parameters
theorem liftFK (u:FK) (v:K) (h:base u=whole v) :
    FE2.toE2 (FE2.ofK u)=algebraMap K E2 v:=by
  have hv:FK.toBF64 u=v:=by
    apply whole.injective
    exact (congrArg base (FK.ringEquivBF64.symm_apply_apply u)).trans h
  rw [← hv]
  exact QuadraticAlgebra.ext rfl rfl
private theorem translate_single {A B ι:Type} [DecidableEq ι] [Field A] [Field B]
    (e:A ≃+* B) (i:ι) :
    (fun t => e ((Pi.single i 1:ι→A) t))=(Pi.single i 1:ι→B):=by
  funext t
  by_cases h:t=i <;> simp [h]
theorem toSmall (u:FK) (v:Small) (h:base u=Physical.embed (convert v)) :
    FE2.toE2 (FE2.ofK u)=ProjectedPack.embed v :=
  liftFK u v.val h
private theorem outer_key (r:ProjectedCode.Rows Quad.Tasks.Inner.Physical.H (2^22) (2^16)) (j:Index) (i:Fin 65536) :
    convert (rebase r j (Pi.single i 1)) = r j (Pi.single i 1):=by
  rw [rebase_apply,translate_single]
private theorem outer_specialize (r:ProjectedCode.Rows Quad.Tasks.Inner.Physical.H (2^22) (2^16)) (j:Index) (i:Fin 65536) (u:FK)
    (h:base u=Physical.embed (r j (Pi.single i 1))) :
    FE2.toE2 (FE2.ofK u)=ProjectedSwitch.opening (rebase r) j i:=by
  exact toSmall u _ (h.trans (congrArg Physical.embed (outer_key r j i).symm))
theorem aligned (ω:Raw) (τ:MiddleSetup) :
    ProjectedRun.Aligned config (fun j u => ω (j,u)) τ (outerRows32 ω) (middleRows64 τ):=by
  constructor
  · intro j i
    simp only [config,outerEval,outerRows32]
    exact outer_specialize (outerRows ω) j i
       (gather (outerWeight (List.ofFn fun u => ω (j,u))) (outerFactors j) i.val)
       (outerProjected ω j i)
  · intro j i
    simp only [config,middleEval,List.headD,ProjectedSwitch.coefs]
    apply liftFK
    rw [middleProjected,converted,translate_single]
    rfl
end
end Lvm6.ProjectedWorker
end

-- ProjectedContractRows.lean
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2 FK)
open RecursionFast Finset LeanVM.Parameters
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
theorem scalarMul (x:FE2) (a:FK):FE2.mulK x a=x * FE2.ofK a:=by
  apply FE2.ringEquivE2.injective
  change FE2.toE2 _=FE2.toE2 _
  rw [FE2.toE2_mulK,FE2.fe2_mul_eq,FE2.toE2_ofK]
theorem scalarProd (x a:FK):FE2.ofK (x*a)=FE2.ofK x * FE2.ofK a:=by
  rw [← scalarMul]
  simp [FE2.ofK,FE2.mulK]
theorem scalarSum {n:Nat} (x:Fin n→FK) :
    FE2.ofK (∑ j,x j) = ∑ j,FE2.ofK (x j):=by
  apply FE2.ringEquivE2.injective
  rw [map_sum]
  change FE2.toE2 _ = ∑ j,FE2.toE2 _
  simp only [FE2.toE2_ofK]
  change algebraMap K E2 (FK.ringEquivBF64 _) = ∑ j,algebraMap K E2 (FK.ringEquivBF64 _)
  rw [map_sum,map_sum]
def block (a:FK) (z:List FK) (x:Fin 16→FE2):FE2 × Array FK :=
  let lo:=expand (z.take 4) a
  let hi:=expand (z.drop 4) 1
  ((List.ofFn fun u => FE2.mulK (x u) (lo[u.val]?.getD 0)).sum,hi)
@[noinline] def prep {n:Nat}
    (a:Fin n→FK) (z:Fin n→List FK) (x:Fin 16→FE2) :=
  Array.ofFn (fun j => block (a j) (z j) x)
@[noinline] def merge (p:Array (FE2 × Array FK)) (i:Nat) :=
  p.foldl (fun q t => q + FE2.mulK t.1 (t.2[i]?.getD 0)) 0
private theorem merge_sum (u:List (FE2 × Array FK)) (i:Nat) (v:FE2) :
    u.foldl (fun q t => q + FE2.mulK t.1 (t.2[i]?.getD 0)) v =
      v + (u.map fun t => FE2.mulK t.1 (t.2[i]?.getD 0)).sum:=by
  induction u generalizing v with
  | nil => simp
  | cons a u ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,add_assoc]
theorem prep_eq {n:Nat} (a:Fin n→FK) (z:Fin n→List FK) (x:Fin 16→FE2)
    (hz : ∀ j,4≤(z j).length) (i:Nat) :
    merge (prep a z x) i =
      ∑ u,x u * FE2.ofK (gather a z (u.val + 16*i)):=by
  rw [merge,prep,←Array.foldl_toList,merge_sum,zero_add,Array.toList_ofFn,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,block,List.sum_ofFn,scalarMul,sum_mul,gather_sum,scalarSum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_
  rw [split_at _ _ (hz j),scalarProd,mul_assoc]
def lowContract (j:ProjectedCode.Outer.Index) (ds:List Digest)
    (x:Fin 16→FE2):Fin 4096→FE2 :=
  let p:=prep (outerWeight ds) (outerFactors j) x
  fun i => merge p i.val
private theorem lengthFactors (j:ProjectedCode.Outer.Index) (t:Fin 25) :
    4≤(outerFactors j t).length:=by
  have h:=congrArg List.length (outerFactors_eq j t)
  rw [List.length_map,SuffixCheckBridge.Matrix.size_factors] at h
  omega
theorem lowContract_eq (j:ProjectedCode.Outer.Index) (ds:List Digest)
    (x:Fin 16→FE2) (i:Fin 4096) :
    FE2.toE2 (lowContract j ds x i) =
      ∑ u:Fin 16,FE2.toE2 (x u) * FE2.toE2 (config.outer j ds (finProdFinEquiv (i,u))):=by
  unfold lowContract
  rw [prep_eq _ _ _ (lengthFactors j)]
  change FE2.ringEquivE2 _=_
  rw [map_sum]
  exact sum_congr rfl fun u _ => FE2.fe2_mul_eq _ _
end Lvm6.ProjectedWorker
end
