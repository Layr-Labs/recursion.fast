import PackedStream
import RowGeometry

-- RowStream.lean
section
namespace ProjectedRow
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6.ProjectedCode.Outer Branch Branch.Scan
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
def next (j:Index) (u:Fin 25):Index:=((finRotate (2^22))^[u.val]) j
def firstTap (ω:Raw) (j:Index):TapRow .first :=
  ⟨fun i => (next j i).val,bigWeight ω j,fun i => (next j i).isLt⟩
def midTap (b:Digest):TapRow .middle :=
  ⟨fun i => ((middleBlock val b).1 i).val,midWeight b,fun i => ((middleBlock val b).1 i).isLt⟩
theorem bigPoint_next (j:Index) (i:Fin 25):bigPoint j i=embed (point (next j i)):=by
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl
theorem outer_factors (ω:Raw) (j:Index) :
    Branch.Transform.twiddles (firstTap ω j)=mults 16 bigShifts (bigPoint j):=by
  funext i
  change (if hi:i < 25 then factors (shifts beta 16) 16
    (curve.x (addr 22 (next j ⟨i,hi⟩).val • Physical.base)) else [])=_
  rw [mults,shifts_eq]
  by_cases hi:i < 25
  · rw [dite_eq_left hi,dite_eq_left hi,bigPoint_next,position]
  · rw [dite_eq_right hi,dite_eq_right hi]
theorem middle_site (i:Fin (2^20)) :
    evaluation (middleSites i)=curve.x (addr 20 i.val • Physical.base):=middle_point i
theorem middle_factors (b:Digest) :
    Branch.Transform.twiddles (midTap b)=mults 12 (shifts beta 12) (midPoint b):=by
  funext i
  change (if hi:i < 8 then factors (shifts beta 12) 12
    (curve.x (addr 20 ((middleBlock val b).1 ⟨i,hi⟩).val • Physical.base)) else [])=_
  rw [mults]
  by_cases hi:i < 8
  · rw [dite_eq_left hi,dite_eq_left hi,midPoint,middle_site]
  · rw [dite_eq_right hi,dite_eq_right hi]
theorem outer_geo {s:St} (h:outerGeo s):geometryTable .first s.M:=by
  intro a ha i hi
  have e:=h ⟨a,ha⟩ i hi
  dsimp only at e
  rw [shifts_eq,position] at e
  exact e
theorem middle_geo {s:St} (h:midGeo s):geometryTable .middle s.M:=by
  intro a ha i hi
  have e:=h ⟨a,ha⟩ i hi
  dsimp only at e
  rw [middle_site] at e
  exact e
def expand (j:Stage):Dense.Op :=
  .seq (streamTap j) (generate (small j) (depth j) (taps j))
structure Expanded {j:Stage} (R:TapRow j) (s v:St) (dst:ℕ):Prop where
  ok:Inv v.M
  next:rd v.M 31=toWord (dst + countOut (small j) (depth j))
  value : ∀ i<2^depth j,outValue (small j) v dst i =
    subtotal (Branch.Transform.weights R) (Branch.Transform.twiddles R) (taps j) i
  frame : ∀ k,(k=163∨k=164∨k=169∨(190≤k∧k<200)∨k=255∨2^21≤k) →
    (k < dst∨dst + countOut (small j) (depth j)≤k)→ rd v.M k=rd s.M k
attribute [local irreducible] semXIR Machine.scalar rd
theorem expand_spec (I:Array Word) {s:St} {j:Stage} {R:TapRow j} {dst:ℕ}
    (hi:Inv s.M) (hs:2^34≤s.M.size) (hg:geometryTable j s.M)
    (ht:Loaded R s.M) (hd:rd s.M 31=toWord dst) (hl:stream≤dst)
    (hu:dst + countOut (small j) (depth j)≤2^34) :
    Expanded R s (semXIR I (expand j).ir s) dst:=by
  let t:=semXIR I (streamTap j).ir s
  obtain ⟨ht₁,ht₂,hk⟩:=Branch.Transform.provides I hi hs hg ht
  have hsz:2^34≤t.M.size:=by unfold t; rw [size_sem]; exact hs
  have hdst:rd t.M 31=toWord dst:=(hk _ (.inl rfl)).trans hd
  have hp:=generated (s:=t) I ht₁ (by omega) ht₂
    (by cases j <;> decide) (by cases j <;> decide) (by cases j <;> decide) hdst hl
    (hu.trans hsz) (hu.trans (by decide))
  rw [expand,Dense.Op.ir,semXIR_seq]
  exact ⟨hp.ok.inv,hp.next,hp.value,fun k h g =>
    (hp.keep k (by unfold retained scratch stream;omega) (by omega) g).trans (hk k (.inr h))⟩
theorem from_outer {ω:Raw} {j:Index} {s v:St} {dst:ℕ}
    (h:Expanded (firstTap ω j) s v dst) (l:Fin 65536) :
    Dense.eval32 (Dense.lane v.M dst l.val) =
      embed (rows parent.read (decode ω) j (Pi.single l 1)):=by
  have e:=h.value l.val l.isLt
  rw [outer_factors] at e
  exact e.trans (outer_cell ω j l)
theorem from_middle {b:Digest} {s v:St} {dst:ℕ}
    (h:Expanded (midTap b) s v dst) (l:Fin 4096) :
    Machine.scalar (rd v.M (dst+l.val)) =
      middleRow parameters.middle val b (Pi.single l 1):=by
  have e:=h.value l.val l.isLt
  rw [middle_factors] at e
  exact e.trans (middle_cell b l)
theorem expand_outer_fixed:Fixed (expand .first).ir 60274364 0 1945 :=
  Dense.Op.valid (p:=expand .first) (by decide +kernel)
theorem expand_middle_fixed:Fixed (expand .middle).ir 1339134 0 1130 :=
  Dense.Op.valid (p:=expand .middle) (by decide +kernel)
end
end ProjectedRow
end

-- TapOuter.lean
section
namespace ProjectedRow.Tapping
open RecursionFast Lvm.X Lvm6.X Quad Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical Machine
open SuffixCheckBridge.Matrix.X Lvm6.Hybrid.Decoder.Walk.Dense
open Lvm6.ProjectedCode.Outer Lvm6.Hybrid.Decoder.Walk.Branch.Scan
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
variable {s:St} {I:Array Word} {x y n i k:Nat} {M N:Mem}
variable {b:Raw} {p:Index}
def limbAt (d:Digest) (w:Nat):=toWord (ofLE d.toList / 2^(64*w))
theorem limbAt_nat (d:Digest) (w:Nat) (_hw:w < 4) :
    (limbAt d w).toNat=ofLE d.toList / 2^(64*w) % 2^64:=rfl
theorem prims_succ (f:Nat→List Prim) (n:Nat) :
    prims f (n+1)=prims f n ++ f n:=by simp [prims,List.range_succ]
private theorem ofLE_sum {n:Nat} (f:Fin n→UInt8) :
    ofLE (List.ofFn f) = ∑ i,(f i).toNat * 256^i.val:=by
  induction n with
  | zero => simp [ofLE]
  | succ n ih =>
    rw [List.ofFn_succ,ofLE_cons,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
theorem digest_word (d:Digest):(Pending.word d).val=ofLE d.toList:=by
  have he:=ofLE_sum (fun i:Fin 32 => d[i])
  have hn:List.ofFn (fun i:Fin 32 => d[i])=d.toList:=by
    rw [← Vector.toList_ofFn]
    have hv:Vector.ofFn (fun i:Fin 32 => d[i])=d:=by ext i hi; simp
    rw [hv]
  rw [hn] at he
  exact (Pending.bytes d).trans he.symm
def extractHalf (d off:Nat):List Prim :=
  if off%2=0 then [.op .and d (300+off/2) 171]
  else [.op .shr d (300+off/2) 170]
def weight32 (t:Nat):=extractHalf (351+t) t
def Replies (b:Raw) (p:Index) (M:Mem) :=
    ∀ u:Fin 3,∀ l,l < 4→ rd M (300+u.val*4+l)=limbAt (b (p,u)) l
def half (w:Word) (v:Nat):=if v%2=0 then w &&& 0xffffffff else w >>> (32:Nat)
theorem half_spec (d:Digest) (v:Fin 8) :
    let z:=half (limbAt d (v.val/2)) v.val
    z.toNat < 2^32∧eval32 z=embed (OuterSetup.unpack Physical.lift d v):=by
  have he:(half (limbAt d (v.val/2)) v.val).toNat=ofLE d.toList / 2^(32*v.val) % 2^32:=by
    unfold half
    split
    · rw [BitVec.toNat_and,show (0xffffffff:Word).toNat=2^32-1 from rfl,
       Nat.and_two_pow_sub_one_eq_mod,limbAt_nat d _ (by omega),
       Nat.mod_mod_of_dvd _ (by decide:(2:Nat)^32∣2^64),show 64*(v.val/2)=32*v.val by omega]
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,limbAt_nat d _ (by omega),
      show (2:Nat)^64=2^32*2^32 by decide,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,
      ← pow_add,show 64*(v.val/2)+32=32*v.val by omega]
  refine ⟨by rw [he];exact Nat.mod_lt _ (by decide),?_⟩
  change _=embed (Physical.lift ((finFunctionFinEquiv (m:=2^32) (n:=8)).symm
      (finCongr (by decide:2^256=(2^32)^8) (Pending.word d)) v))
  rw [lift_word,finFunctionFinEquiv_symm_apply_val,eval32,he]
  rw [show (finCongr (by decide:2^256=(2^32)^8) (Pending.word d)).val =
    ofLE d.toList from digest_word d,← pow_mul]
def checked (x:Word) (a:H):=x.toNat < 2^32∧eval32 x=embed a
structure Source (b:Raw) (p:Index) (M:Mem):Prop where
  data:Replies b p M
  big:2^34≤M.size
  w32:rd M 170=32
  mask:rd M 171=0xffffffff
  wrap:rd M 173=toWord (2^22-1)
  one:rd M cOne=1
theorem Source.move (h:Source b p M) (hs:N.size=M.size)
    (hf : ∀ i,i≠172→i < 350→ rd N i=rd M i):Source b p N:=by
  refine ⟨fun u l hl => (hf _ (by omega) (by omega)).trans (h.data u l hl),hs.symm ▸ h.big,
   (hf _ (by decide) (by decide)).trans h.w32,(hf _ (by decide) (by decide)).trans h.mask,
   (hf _ (by decide) (by decide)).trans h.wrap,(hf _ (by decide) (by decide)).trans h.one⟩
def block (b:Raw) (p:Index) (u:Fin 3):=OuterSetup.unpack Physical.lift (b (p,u))
theorem extract (h:Source b p M) (u:Fin 3) (v:Fin 8) {d:Nat} (hd:d < 450) :
    checked (rd (runPrims (extractHalf d (u.val*8+v.val)) M) d) (block b p u v):=by
  have hm:=h.big
  have he:300+(u.val*8+v.val)/2=300+u.val*4+v.val/2:=by omega
  have hn:=half_spec (b (p,u)) v
  change checked (half _ v.val) _ at hn
  have hs:=h.data u (v.val/2) (by omega)
  rw [extractHalf,show (u.val*8+v.val)%2=v.val%2 by omega]
  unfold half at hn
  split <;> (rename_i hh; simp only [hh,ite_true,ite_false] at hn)
  · simp only [runPrims_cons,runPrims_nil,Prim.run,rd_set_self (by omega:d<M.size),
        he,hs,h.mask]
    exact hn
  simp only [runPrims_cons,runPrims_nil,Prim.run,rd_set_self (by omega:d<M.size),
        he,hs,h.w32]
  exact hn
theorem extract_keep {d k i:Nat} (hn:d≠k) :
    rd (runPrims (extractHalf d i) M) k=rd M k:=by
  apply rd_runPrims_of_not_writes
  unfold extractHalf;split <;> simp [Prim.dst,hn]
theorem weight_spec (h:Source b p M) (t:Fin 24) :
    checked (rd (runPrims (weight32 t.val) M) (351+t.val)) (decode b p t):=by
  obtain ⟨⟨u,v⟩,rfl⟩:=(finProdFinEquiv:Fin 3 × Fin 8 ≃ Fin 24).surjective t
  rw [decode_limb]
  have hh:(finProdFinEquiv (u,v)).val=u.val*8+v.val:=by
    change v.val + 8*u.val=_
    omega
  rw [weight32,hh]
  exact extract h u v (by omega)
theorem weight_keep {i:Nat} (_hi:i≠172) (hd:i≠351+n) :
    rd (runPrims (weight32 n) M) i=rd M i:=by
  exact extract_keep hd.symm
def bump (n:Nat):List Prim :=
  [.op .add (401+n) (400+n) cOne,.op .and (401+n) (401+n) 173]
def line (n:Nat):=weight32 n ++ bump n
theorem line_keep (n i:Nat) (hi:i≠172) (hw:i≠351+n) (hj:i≠401+n) :
    rd (runPrims (line n) M) i=rd M i:=by
  simp only [line,bump,runPrims_append,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne hj.symm,
    weight_keep hi hw]
theorem bump_mod (z:Nat) :
    toWord (z%2^22) + 1 &&& toWord (2^22-1)=toWord ((z+1)%2^22):=by
  rw [show (1:Word)=toWord 1 from rfl,toWord_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,toNat_toWord (by omega),toNat_toWord (by decide),toNat_toWord (by omega),
    Nat.and_two_pow_sub_one_eq_mod];omega
theorem line_idx (h:Source b p M) (t:Fin 24) (hi:rd M (400+t.val)=toWord ((p.val+t.val)%2^22)) :
    rd (runPrims (line t.val) M) (401+t.val)=toWord ((p.val+(t.val+1))%2^22):=by
  have hs:=h.big
  simp (disch:=first | decide | ((try simp only [size_set,size_runPrims]);omega)) only
    [line,bump,runPrims_append,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,
     weight_keep (n:=t.val) (i:=173) (by decide) (by omega),
     weight_keep (n:=t.val) (i:=cOne) (by decide) (by unfold cOne;omega),
     weight_keep (n:=t.val) (i:=400+t.val) (by omega) (by omega),h.wrap,h.one,hi]
  rw [← Nat.add_assoc p.val]
  exact bump_mod _
theorem line_wt (h:Source b p M) (t:Fin 24) :
    checked (rd (runPrims (line t.val) M) (351+t.val)) (decode b p t):=by
  simp only [line,bump,runPrims_append,runPrims_cons,runPrims_nil,Prim.run,
    rd_set_ne (by omega:401+t.val≠351+t.val)]
  exact weight_spec h t
def start:List Prim :=
   [set 350 1,set 170 32,set 171 0xffffffff,set 173 (2^22-1),cp 400 143]
structure Progress (b:Raw) (p:Index) (n:Nat) (M:Mem):Prop where
  input:Source b p M
  constant:rd M 350=1
  index : ∀ i,i≤n→ rd M (400+i)=toWord ((p.val+i)%2^22)
  weight : ∀ t:Fin 24,t.val<n→checked (rd M (351+t.val)) (decode b p t)
theorem progress_start (h:Inv M) (hr:2^34≤M.size) (hp:rd M 143=toWord p.val)
    (hs:Replies b p M):Progress b p 0 (runPrims start M):=by
  have h1:rd M cOne=1:=h.2 cOne (by decide)
  have hlo:p.val < 2^22:=p.isLt
  refine ⟨⟨?_,by rw [size_runPrims];exact hr,?_,?_,?_,?_⟩,?_,?_,fun _ hh =>
      (Nat.not_lt_zero _ hh).elim⟩
  · intro u l hl
    exact (rd_runPrims_of_not_writes (ps:=start) (by
      simp [start,SuffixCheckBridge.Matrix.X.set,cp,Prim.dst];omega) M).trans (hs u l hl)
  all_goals
    try (intro ii hh; obtain rfl:=Nat.eq_zero_of_le_zero hh)
    simp (disch:=first | decide | ((try simp only [size_set]);omega))
     only [start,SuffixCheckBridge.Matrix.X.set,cp,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,XOp.eval,
        BitVec.or_self,hp,h1,Nat.add_zero,Nat.mod_eq_of_lt hlo]
    <;> rfl
theorem more (h:Progress b p n M) (hn:n < 24) :
    Progress b p (n+1) (runPrims (line n) M):=by
  refine ⟨h.input.move (size_runPrims ..)
      (fun _ h hi => line_keep _ _ h (by omega) (by omega)),
     (line_keep _ _ (by decide) (by omega) (by omega)).trans h.constant,?_,?_⟩
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl|hi
    · rw [show 400+(n+1)=401+n by omega]
      exact line_idx h.input ⟨n,hn⟩ (h.index _ le_rfl)
    exact (line_keep _ _ (by omega) (by omega) (by omega)).trans (h.index i (by omega))
  intro t ht
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with he|he
  · subst n
    exact line_wt h.input t
  rw [line_keep n _ (by omega) (by omega) (by omega)]
  exact h.weight t he
theorem progress (h:Progress b p 0 M) (n:Nat) (hn:n≤24) :
    Progress b p n (runPrims (prims line n) M):=by
  induction n with
  | zero => exact h
  | succ n ih => rw [prims_succ,runPrims_append];exact more (ih (by omega)) hn
theorem rotate_val (p:Index) (i:Nat) :
    (((finRotate (2^22))^[i]) p).val=(p.val+i)%2^22:=by
  induction i with
  | zero => exact (Nat.mod_eq_of_lt p.isLt).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply',finRotate_apply,Fin.val_add,ih,Fin.val_one]
    omega
theorem loaded (h:Progress b p 24 M):Loaded (firstTap b p) M:=by
  have hp:p.val < 2^22:=p.isLt
  constructor
  · intro i
    have hi:i.val≤24:=Nat.le_of_lt_succ i.isLt
    exact (h.index _ hi).trans (congrArg toWord (rotate_val p i.val).symm)
  · intro i
    change Fin 25 at i
    cases i using Fin.cases with
    | zero =>
      change eval32 (rd M 350)=1
      rw [h.constant];exact OuterSetup.Geometry.EC.Binary.word_one generator
    | succ t =>
      rw [show 350+t.succ.val=351+t.val by rw [Fin.val_succ];omega]
      exact (h.weight t t.isLt).2
  intro i _
  change Fin 25 at i
  cases i using Fin.cases with
  | zero => change (rd M 350).toNat < 2^32;rw [h.constant];decide
  | succ t =>
    rw [show 350+t.succ.val=351+t.val by rw [Fin.val_succ];omega]
    exact (h.weight t t.isLt).1
def firstTaps:=start ++ prims line 24
theorem reads_outer (h:Inv M) (hr:2^34≤M.size)
    (hp:rd M 143=toWord p.val) (hs:Replies b p M) :
    Loaded (firstTap b p) (runPrims firstTaps M):=by
  rw [firstTaps,runPrims_append]
  exact loaded (progress (progress_start h hr hp hs) _ le_rfl)
end
end ProjectedRow.Tapping
end

-- TapMiddle.lean
section
namespace ProjectedRow.Tapping
open RecursionFast Lvm.X Lvm6.X Quad Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical Machine
open SuffixCheckBridge.Matrix.X Lvm6.Hybrid.Decoder.Walk.Dense
open Lvm6.ProjectedCode.Outer Lvm6.Hybrid.Decoder.Walk.Branch.Scan
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
variable {s:St} {I:Array Word} {x y n i k:Nat} {M N:Mem}
set_option maxHeartbeats 3500000
def limb (d:Digest) (i:Nat):UInt64:=(ofLE d.toList / 2^(64*i)).toUInt64
theorem limb_nat (d:Digest) (i:Nat) :
    (limb d i).toNat=ofLE d.toList / 2^(64*i) % 2^64:=rfl
theorem limbAt_eq (d:Digest) (w:Nat) (hw:w<4) :
    scalar (limbAt d w)=Physical.lanes (limb d w):=by
  rw [scalar_eq,limbAt_nat d w hw];rfl
def middleBits (d:Digest):Fin 8→UInt64 :=
  let a:=limb d 0
  let b:=limb d 1
  let c:=limb d 2
  ![a,a >>> 20,a >>> 40,(a >>> 60) ||| (b <<< 4),
    b >>> 16,b >>> 36,(b >>> 56) ||| (c <<< 8),c >>> 12]
private theorem cross4 (a b:UInt64) :
    ((a >>> 60) ||| (b <<< 4)).toNat % 2^20=(a.toNat/2^60 + 16*b.toNat) % 2^20:=by
  rw [UInt64.toNat_or,UInt64.toNat_shiftRight,UInt64.toNat_shiftLeft,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  change (a.toNat/2^60 ||| b.toNat*2^4%2^64) % 2^20=_
  have h:a.toNat / 2^60 < 2^4:=by have:=a.toNat_lt; omega
  rw [Nat.or_comm,show b.toNat*2^4%2^64=2^4*(b.toNat%2^60) by omega,
    ← Nat.two_pow_add_eq_or_of_lt h]
  omega
private theorem cross8 (a b:UInt64) :
    ((a >>> 56) ||| (b <<< 8)).toNat % 2^20=(a.toNat/2^56 + 256*b.toNat) % 2^20:=by
  rw [UInt64.toNat_or,UInt64.toNat_shiftRight,UInt64.toNat_shiftLeft,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  change (a.toNat/2^56 ||| b.toNat*2^8%2^64) % 2^20=_
  have h:a.toNat / 2^56 < 2^8:=by have:=a.toNat_lt; omega
  rw [Nat.or_comm,show b.toNat*2^8%2^64=2^8*(b.toNat%2^56) by omega,
    ← Nat.two_pow_add_eq_or_of_lt h]
  omega
private theorem limb_slice (x a b c:Nat) (h:2^64=b*c) (hdiv:2^20∣c) :
    (x / a % 2^64 / b) % 2^20 = x / (a*b) % 2^20 := by
  rw [h,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hdiv,Nat.div_div_eq_div_mul]
private theorem limb_join (x a b c:Nat) (h:2^64=b*c) :
    (x / a % 2^64 / b + c*(x / (a*2^64) % 2^64)) % 2^20 = x / (a*b) % 2^20 := by
  have lift (y z:Nat) : (y + c*(z%2^64))%2^20 = (y+c*z)%2^20 := by
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod_of_dvd _ (by decide:2^20∣2^64),
      ← Nat.mul_mod,← Nat.add_mod]
  rw [lift,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul x a b,
    h,Nat.mod_mul_right_div_self,← Nat.div_div_eq_div_mul,Nat.mod_add_div]
theorem middle_bits (d:Digest) (i:Fin 8) :
    (middleBits d i).toNat % 2^20=((middleBlock val d).1 i).val:=by
  rw [middle_addr,digest_word]
  fin_cases i
  · exact Nat.mod_mod_of_dvd (ofLE d.toList / 2^0) (by decide:2^20∣2^64)
  · change (limb d 0 >>> 20).toNat % 2^20 = _
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact limb_slice (ofLE d.toList) (2^0) (2^20) (2^44) rfl (by decide)
  · change (limb d 0 >>> 40).toNat % 2^20 = _
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact limb_slice (ofLE d.toList) (2^0) (2^40) (2^24) rfl (by decide)
  · refine (cross4 (limb d 0) (limb d 1)).trans ?_
    exact limb_join (ofLE d.toList) (2^0) (2^60) (2^4) rfl
  · change (limb d 1 >>> 16).toNat % 2^20 = _
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact limb_slice (ofLE d.toList) (2^64) (2^16) (2^48) rfl (by decide)
  · change (limb d 1 >>> 36).toNat % 2^20 = _
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact limb_slice (ofLE d.toList) (2^64) (2^36) (2^28) rfl (by decide)
  · refine (cross8 (limb d 1) (limb d 2)).trans ?_
    exact limb_join (ofLE d.toList) (2^64) (2^56) (2^8) rfl
  · change (limb d 2 >>> 12).toNat % 2^20 = _
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact limb_slice (ofLE d.toList) (2^128) (2^12) (2^52) rfl (by decide)
theorem middle_seed_word (d:Digest):(middleBlock val d).2.1 0=lanes (limb d 3):=by
  rw [middle_seed,digest_word]
  rfl
def chunkAt (b i:Nat):List Prim :=
  let w:=(i*b)/64
  let l:=(i*b)%64
  [set 174 l,.op .shr (400+i) (300+w) 174] ++
  (if l+b>64 then [set 175 (64-l),.op .shl 176 (301+w) 175,
     .op .xor (400+i) (400+i) 176] else []) ++ [.op .and (400+i) (400+i) 173]
def beginChunks (a:Nat):=[SuffixCheckBridge.Matrix.X.set 173 (2^a-1)]
def grab (a n:Nat):=beginChunks a ++ prims (chunkAt a) n
def chunks (d:Digest) (M:Mem) := ∀ w,w<4→ rd M (300+w)=limbAt d w
def bitsRaw (x y:Word) (l a:Nat) :=
    if l+a>64 then (x >>> l) ^^^ (y <<< (64-l)) else x >>> l
def loc (d:Digest) (a i:Nat) :=
    let w:=i*a/64
    let l:=i*a%64
    bitsRaw (limbAt d w) (limbAt d (w+1)) l a &&& toWord (2^a-1)
theorem chunk_eval (a i:Nat) (ha:a≤20) (hi:i < 8) {d:Digest}
    (hs:2^34≤M.size) (hx:chunks d M) (hm:rd M 173=toWord (2^a-1)) :
    rd (runPrims (chunkAt a i) M) (400+i)=loc d a i:=by
  have hw':i*a < 192:=by have:=Nat.mul_le_mul hi.le ha;omega
  let w:=i*a/64
  let l:=i*a%64
  have hw:w < 3:=by unfold w;omega
  have hl:l < 64:=by unfold l;omega
  have he:(toWord l).toNat%64=l:=by rw [toNat_toWord (by omega),Nat.mod_eq_of_lt hl]
  simp only [chunkAt,loc,bitsRaw]
  change rd (runPrims ([SuffixCheckBridge.Matrix.X.set 174 l,.op .shr (400+i) (300+w) 174] ++
      (if l+a>64 then [SuffixCheckBridge.Matrix.X.set 175 (64-l),.op .shl 176 (301+w) 175,.op .xor (400+i) (400+i) 176] else []) ++ [.op .and (400+i) (400+i) 173]) M) (400+i) =
      (if l+a>64 then ((limbAt d w) >>> l) ^^^ ((limbAt d (w+1)) <<< (64-l)) else (limbAt d w) >>> l) &&& toWord (2^a-1)
  split
  · have hg:(toWord (64-l)).toNat%64=64-l:=by
      unfold l at *;rw [toNat_toWord (by omega),Nat.mod_eq_of_lt (by omega)]
    simp (disch:=first | decide | ((try simp only [size_set]);omega))
      only [List.nil_append,List.cons_append,List.append_nil,runPrims_cons,
      runPrims_nil,Prim.run,rd_set_self,rd_set_ne,SuffixCheckBridge.Matrix.X.set,hm,XOp.eval,
      show 301+w=300+(w+1) by omega,hx w (by omega),hx (w+1) (by omega),he,hg]
  · simp (disch:=first | decide | ((try simp only [size_set]);omega))
      only [List.nil_append,List.cons_append,List.append_nil,runPrims_cons,
      runPrims_nil,Prim.run,rd_set_self,rd_set_ne,SuffixCheckBridge.Matrix.X.set,hm,XOp.eval,
      hx w (by omega),he]
theorem bits_nat (x y:Word) (l:Nat) (hl:l < 64) :
    ((x >>> l) ^^^ (y <<< (64-l))).toNat =
    (x.toNat >>> l) ||| ((y.toNat <<< (64-l)) % 2^64):=by
  rw [BitVec.toNat_xor,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_or]
  by_cases h:i < 64-l
  · rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    simp [show ¬i≥64-l by omega]
  simp [Nat.testBit_shiftRight,Nat.testBit_lt_two_pow (x.isLt.trans_le (Nat.pow_le_pow_right
       (show 0 < (2:Nat) by decide) (show 64≤l+i by omega)))]
theorem locNat (d:Digest) (a i:Nat) (ha:a≤20) :
    (loc d a i).toNat =
      (bitsRaw (limbAt d (i*a/64)) (limbAt d (i*a/64+1)) (i*a%64) a).toNat % 2^a:=by
  have hh:=Nat.pow_le_pow_right (by decide:0 < (2:Nat)) ha
  simp only [loc,BitVec.toNat_and,toNat_toWord (by omega:2^a - 1 < 2^64),
    Nat.and_two_pow_sub_one_eq_mod]
theorem locMiddle (d:Digest) (i:Fin 8) :
    loc d 20 i.val=toWord ((middleBlock val d).1 i).val:=by
  apply BitVec.eq_of_toNat_eq
  rw [locNat _ _ _ (by decide),toNat_toWord (Nat.lt_trans (Fin.isLt _) (by decide:2^20 < (2:Nat)^64)),
    ←middle_bits]
  fin_cases i
  · change (limbAt d 0 >>> (0:Nat)).toNat % 2^20=(limb d 0).toNat % 2^20
    rw [BitVec.toNat_ushiftRight,limbAt_nat d 0 (by decide),limb_nat]
    rfl
  · change (limbAt d 0 >>> (20:Nat)).toNat % 2^20=(limb d 0 >>> 20).toNat % 2^20
    rw [BitVec.toNat_ushiftRight,limbAt_nat d 0 (by decide),UInt64.toNat_shiftRight,limb_nat]
    rfl
  · change (limbAt d 0 >>> (40:Nat)).toNat % 2^20=(limb d 0 >>> 40).toNat % 2^20
    rw [BitVec.toNat_ushiftRight,limbAt_nat d 0 (by decide),UInt64.toNat_shiftRight,limb_nat]
    rfl
  · change ((limbAt d 0 >>> (60:Nat)) ^^^ (limbAt d 1 <<< (4:Nat))).toNat % 2^20=((limb d 0 >>> 60) ||| (limb d 1 <<< 4)).toNat % 2^20
    rw [bits_nat _ _ _ (by decide),limbAt_nat d 0 (by decide),limbAt_nat d 1 (by decide),UInt64.toNat_or,UInt64.toNat_shiftLeft,UInt64.toNat_shiftRight,limb_nat,limb_nat]
    rfl
  · change (limbAt d 1 >>> (16:Nat)).toNat % 2^20=(limb d 1 >>> 16).toNat % 2^20
    rw [BitVec.toNat_ushiftRight,limbAt_nat d 1 (by decide),UInt64.toNat_shiftRight,limb_nat]
    rfl
  · change (limbAt d 1 >>> (36:Nat)).toNat % 2^20=(limb d 1 >>> 36).toNat % 2^20
    rw [BitVec.toNat_ushiftRight,limbAt_nat d 1 (by decide),UInt64.toNat_shiftRight,limb_nat]
    rfl
  · change ((limbAt d 1 >>> (56:Nat)) ^^^ (limbAt d 2 <<< (8:Nat))).toNat % 2^20=((limb d 1 >>> 56) ||| (limb d 2 <<< 8)).toNat % 2^20
    rw [bits_nat _ _ _ (by decide),limbAt_nat d 1 (by decide),limbAt_nat d 2 (by decide),UInt64.toNat_or,UInt64.toNat_shiftLeft,UInt64.toNat_shiftRight,limb_nat,limb_nat]
    rfl
  · change (limbAt d 2 >>> (12:Nat)).toNat % 2^20=(limb d 2 >>> 12).toNat % 2^20
    rw [BitVec.toNat_ushiftRight,limbAt_nat d 2 (by decide),UInt64.toNat_shiftRight,limb_nat]
    rfl
variable {d:Digest} {a:Nat}
structure State (a:Nat) (d:Digest) (n:Nat) (M:Mem):Prop where
  source:chunks d M
  large:2^34≤M.size
  mask:rd M 173=toWord (2^a-1)
  places : ∀ i,i<n→ rd M (400+i)=loc d a i
theorem chunk_keep (a i:Nat) (hk:k<174∨k>176) (hn:k≠400+i) :
    rd (runPrims (chunkAt a i) M) k=rd M k:=by
  apply rd_runPrims_of_not_writes
  simp only [chunkAt]
  split <;> simp [SuffixCheckBridge.Matrix.X.set,Prim.dst] <;> omega
theorem grab_spec (ha:a≤20) (hs:2^34≤M.size) (hx:chunks d M) (hn:n≤8) :
    State a d n (runPrims (grab a n) M):=by
  induction n with
  | zero =>
    rw [show grab a 0=beginChunks a from rfl]
    refine ⟨?_,by rw [size_runPrims];exact hs,?_,by simp⟩
    · intro i hi;rw [beginChunks,SuffixCheckBridge.Matrix.X.set,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (by omega)];exact hx i hi
    rw [beginChunks,SuffixCheckBridge.Matrix.X.set,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (by omega)]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩:=ih (by omega)
    rw [show grab a (n+1)=grab a n ++ chunkAt a n by rw [grab,grab,prims_succ,List.append_assoc],
      runPrims_append]
    refine ⟨?_,by rw [size_runPrims];exact h₂,
      (chunk_keep _ _ (by omega) (by omega)).trans h₃,?_⟩
    · intro i hi
      exact (chunk_keep _ _ (by omega) (by omega)).trans (h₁ i hi)
    intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hv
    · exact chunk_eval _ _ ha hn h₂ h₁ h₃
    exact (chunk_keep _ _ (by omega) (by omega)).trans (h₄ i hv)
def initMiddle:=[cp 350 303]
def power (i:Nat):=mul (351+i) (350+i) 350
def genMiddle:=initMiddle ++ prims power 7
theorem wt_keep (i:Nat) :
    rd (runPrims genMiddle M) (400+i)=rd M (400+i):=by
  have h : ∀ p∈genMiddle,p.dst < 400:=by decide +kernel
  apply rd_runPrims_of_not_writes
  intro p hp
  have:=h p hp; omega
theorem grab_inv (ha:a=20∨a=16) (h:Inv M):Inv (runPrims (grab a 8) M):=by
  apply inv_runPrims _ h
  rcases ha with rfl|rfl <;> decide +kernel
theorem mul_add (hm:Inv M) (hs:2^34≤M.size) {z:Nat} (hz:z<400)
    (hx:x≠5) (hy:y≠5) (hl:4≤z) :
    let N:=runPrims (mul z x y) M
    Inv N∧2^34≤N.size ∧
    scalar (rd N z)=scalar (rd M x) * scalar (rd M y) ∧
    ∀ i,350≤ i→i < z→ rd N i=rd M i:=by
  exact ⟨inv_runPrims (mul_wf hl) hm,by rw [size_runPrims];exact hs,
    mul_spec hm (by omega) hx hy,fun _ hi hd => mul_keep (by omega) (by omega)⟩
theorem power_spec (hm:Inv M) (hs:2^34≤M.size) (hx:chunks d M) (hn:n≤7) :
    let N:=runPrims (initMiddle ++ prims power n) M
    Inv N ∧ ∀ i,i≤n→scalar (rd N (350+i))=Physical.lanes (limb d 3) ^ (i+1):=by
  induction n with
  | zero =>
    refine ⟨inv_runPrims (by decide +kernel) hm,?_⟩
    intro i hi
    obtain rfl:=Nat.eq_zero_of_le_zero hi
    rw [show initMiddle ++ prims power 0=[cp 350 303] by rfl]
    simp only [cp,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (by omega:350 < M.size),
      XOp.eval,BitVec.or_self,Nat.add_zero,show (0:Nat)+1=1 by rfl,pow_one]
    exact (congrArg scalar (hx 3 (by decide))).trans (limbAt_eq d 3 (by decide))
  | succ n ih =>
    obtain ⟨hi,hq⟩:=ih (by omega)
    rw [prims_succ,← List.append_assoc,runPrims_append]
    obtain ⟨hv,_,ht,hf⟩:=mul_add (z:=351+n) (x:=350+n) (y:=350) hi
      (by rw [size_runPrims];exact hs) (by omega) (by omega) (by decide) (by omega)
    refine ⟨hv,?_⟩
    intro i he
    rcases eq_or_lt_of_le he with rfl|he
    · rw [show 350+(n+1)=351+n by omega,power,ht,hq n le_rfl,
        show 350=350+0 by rfl,hq 0 (by omega),pow_succ _ (n+1),pow_one]
    rw [power,hf _ (by omega) (by omega),hq _ (by omega)]
def middleTapsIR:=grab 20 8 ++ genMiddle
attribute [local irreducible] runPrims scalar
theorem middle_loaded (h:Inv M) (hr:2^34≤M.size) (hx:chunks d M) :
    Loaded (midTap d) (runPrims (middleTapsIR) M):=by
  have g:=grab_spec (a:=20) (by decide) hr hx (le_refl 8)
  have h₁:=grab_inv (.inl rfl) h
  have hh:=power_spec h₁ g.large g.source (le_refl 7)
  rw [show middleTapsIR=grab 20 8 ++ genMiddle from rfl,runPrims_append]
  constructor
  · intro i
    change Fin 8 at i
    rw [wt_keep,g.places i.val i.isLt,locMiddle d i]
    rfl
  · intro i
    change Fin 8 at i
    change scalar (rd (runPrims genMiddle (runPrims (grab 20 8) M)) (350+i.val))=middleTaps.weight (middleBlock val d).2.1 i
    rw [middle_weight,middle_seed_word]
    exact hh.2 i.val (Nat.le_of_lt_succ i.isLt)
  · intro i h;exact (Bool.false_ne_true h).elim
end
end ProjectedRow.Tapping
end

-- TapRead.lean
section
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder.Walk.Dense RecursionFast Lvm.X Lvm6.X
def tapWords:Stage→Nat | .first => 12 | .middle => 4
def readSeed (j:Stage):Op :=
  .block [cp 169 160] ;;
  each (fun i => .load (300+i) 169 ;; .block [.op .add 169 169 cOne]) (tapWords j)
end SuffixCheckBridge.Matrix.X
namespace Lvm6.Hybrid.Decoder.Walk.Branch.Scan
open RecursionFast Lvm.X Lvm6.X
open SuffixCheckBridge.Matrix.X Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 480000
variable {s:St} {I:Array Word} {a b m n x d r:Nat} {M N:Mem} {j:Stage}
def loadOne (r d:Nat):XIR := .seq (.load d r) (.blk [.op .add r r cOne])
theorem loadNext (hi:Inv s.M) (hr:2^34≤s.M.size) (ha:rd s.M r=toWord x)
    (hr₀:20≤r) (hr₁:r≤199) (hd:20≤d) (hd':d < 512) (hne:d≠r)
    (hx:x < 2^34) :
    let M:=(semXIR I (loadOne r d) s).M
    Inv M∧rd M r=toWord (x+1)∧rd M d=rd s.M x ∧
      ∀ k,k≠r→k≠d→ rd M k=rd s.M k:=by
  have ho:rd s.M cOne=toWord 1:=hi.2 _ (by decide)
  have hw:WF (loadOne r d):=by simp [loadOne,WF,Prim.dst];omega
  refine ⟨inv_sem _ hw hi,?_,?_,?_⟩
  all_goals
    try intro k h₁ h₂
    simp (disch:=first | omega | (unfold cOne;omega) | (simp only [size_set];omega)) only
      [loadOne,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,ha,ho,toNat_toWord,add_toWord]
def fetchSeed (i:Nat):Dense.Op := .load (300+i) 169 ;; .block [.op .add 169 169 cOne]
structure Seed (a n:Nat) (M N:Mem):Prop where
  inv:Inv N
  room:2^34≤N.size
  addr:rd N 169=toWord (a+n)
  data : ∀ i,i < n→ rd N (300+i)=rd M (a+i)
  frame : ∀ k,k≠169→(k < 300∨300+n≤k)→ rd N k=rd M k
theorem seedZero (hi:Inv s.M) (hr:2^34≤s.M.size) (ha:rd s.M 160=toWord a) :
    Seed a 0 s.M (semXIR I (.blk [cp 169 160]) s).M:=by
  refine ⟨inv_sem I (by simp +decide [WF]) hi,by rw [size_sem];exact hr,?_,fun _ h => by omega,?_⟩
  · simp only [cp,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (by omega:169 < s.M.size),
      XOp.eval,BitVec.or_self,ha,Nat.add_zero]
  · intro k h _
    exact rd_set_ne h.symm
attribute [local irreducible] semXIR
theorem seedMore (h:Seed a n M s.M) (ha:512≤a) (hb:a+n < 2^34) (hn:n < 20) :
    Seed a (n+1) M (semXIR I (fetchSeed n).ir s).M:=by
  obtain ⟨hv,hd,hx,hk⟩:=loadNext (I:=I) h.inv h.room h.addr (by decide) (by decide)
    (d:=300+n) (by omega) (by omega) (by omega) hb
  rw [show (fetchSeed n).ir=loadOne 169 (300+n) by rfl]
  refine ⟨hv,by rw [size_sem];exact h.room,by rw [← Nat.add_assoc];exact hd,?_,?_⟩
  · intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · exact hx.trans (h.frame _ (by omega) (by omega))
    exact (hk _ (by omega) (by omega)).trans (h.data i hl)
  intro k h₁ h₂
  exact (hk k h₁ (by omega)).trans (h.frame k h₁ (by omega))
theorem read_seed (hi:Inv s.M) (hr:2^34≤s.M.size) (ha:rd s.M 160=toWord a)
    (hl:512≤a) (hu:a+20≤2^34) (j:Stage) :
    Seed a (tapWords j) s.M (semXIR I (readSeed j).ir s).M:=by
  let t:=semXIR I (.blk [cp 169 160]) s
  have h (n:Nat) (hn:n≤20) :
      Seed a n s.M (semXIR I (each fetchSeed n).ir t).M:=by
    induction n with
    | zero =>
      rw [each,Op.ir,semXIR]
      exact seedZero hi hr ha
    | succ n ih =>
      rw [each,Op.ir,semXIR_seq]
      exact seedMore (ih (by omega)) hl (by omega) hn
  rw [readSeed,Op.ir,semXIR_seq]
  exact h (tapWords j) (by cases j <;> decide)
end
end Lvm6.Hybrid.Decoder.Walk.Branch.Scan
end

-- RowDispatch.lean
section
namespace ProjectedRow
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6.ProjectedCode.Outer Branch Branch.Scan Tapping
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
inductive Answer:Stage→Type
  | large (ω:Raw) (p:Index):Answer .first
  | small (b:Digest):Answer .middle
def Answer.tap:{j:Stage}→Answer j→TapRow j
  | _,.large ω p => firstTap ω p
  | _,.small b => midTap b
def Answer.stored (M:Mem) (a:ℕ):{j:Stage}→Answer j→Prop
  | _,.large ω p => rd M 143=toWord p.val ∧
      ∀ u:Fin 3,∀ l,l < 4→ rd M (a+(u.val*4+l))=limbAt (ω (p,u)) l
  | _,.small b => ∀ l,l < 4→ rd M (a+l)=limbAt b l
def prepare:Stage→List Prim
  | .first => firstTaps
  | .middle => middleTapsIR
def dispatch (j:Stage):Dense.Op:=readSeed j ;; .block (prepare j) ;; expand j
def spare (k:ℕ):=k=163∨k=164∨(190≤k∧k<200)∨k=255∨2^21≤k
theorem prep_frame {j:Stage} {M:Mem} {k:Nat} (h:k=31∨k=169∨spare k) :
    rd (runPrims (prepare j) M) k=rd M k:=by
  have hp : ∀ e∈prepare j,e.dst < 31∨169 < e.dst∧e.dst≤176∨350≤e.dst∧e.dst < 450:=by
    cases j <;> decide +kernel
  apply rd_runPrims_of_not_writes
  intro p g
  have:=hp p g
  unfold spare at h
  omega
theorem prep_inv {j:Stage} {M:Mem} (h:Inv M):Inv (runPrims (prepare j) M):=by
  apply inv_runPrims _ h
  cases j <;> decide +kernel
theorem seeded {j:Stage} {M N:Mem} {a:ℕ} {e:Answer j}
    (h:e.stored M a) (g:Seed a (tapWords j) M N) :
    Loaded e.tap (runPrims (prepare j) N):=by
  cases e with
  | large ω p =>
    obtain ⟨hd,hw⟩:=h
    apply reads_outer g.inv g.room ((g.frame 143 (by decide) (by decide)).trans hd)
    intro u l hl
    rw [Nat.add_assoc]
    exact (g.data _ (show u.val*4+l < 12 by omega)).trans (hw u l hl)
  | small b =>
    apply middle_loaded g.inv g.room
    intro l hl
    exact (g.data _ hl).trans (h l hl)
theorem table_transfer {j:Stage} {M N:Mem} (hg:geometryTable j M)
    (h : ∀ k,2^21≤k→k < 2^27→ rd N k=rd M k) :
    geometryTable j N:=by
  intro a ha i hi
  have h₁:a*depth j < 2^(X.bits j)*depth j :=
    Nat.mul_lt_mul_of_pos_right ha (by omega)
  have h₂:allBase+2^(X.bits j)*depth j≤2^27:=by cases j <;> decide
  have h₃:=Nat.mul_le_mul_right (depth j) ha
  rw [Nat.succ_mul] at h₃
  unfold Geo.Cell
  rw [h _ (by unfold allBase;omega) (by omega)]
  exact hg a ha i hi
structure Filled {j:Stage} (e:Answer j) (M N:Mem) (a dst:ℕ):Prop where
  ok:Inv N
  next:rd N 31=toWord (dst + countOut (small j) (depth j))
  reply:rd N 169=toWord (a + tapWords j)
  value : ∀ i<2^depth j,∀ u:St,u.M=N→ outValue (small j) u dst i =
    subtotal (Branch.Transform.weights e.tap) (Branch.Transform.twiddles e.tap) (taps j) i
  frame : ∀ k,spare k→(k < dst∨dst + countOut (small j) (depth j)≤k)→ rd N k=rd M k
attribute [local irreducible] semXIR Machine.scalar rd runPrims
theorem dispatch_spec (I:Array Word) {s:St} {j:Stage} {e:Answer j} {a dst:ℕ}
    (hi:Inv s.M) (hs:2^34≤s.M.size) (hg:geometryTable j s.M)
    (ht:e.stored s.M a) (ha:rd s.M 160=toWord a) (hl:512≤a) (hu:a+20≤2^34)
    (hd:rd s.M 31=toWord dst) (hlo:2^27≤dst)
    (hhi:dst + countOut (small j) (depth j)≤2^34) :
    Filled e s.M (semXIR I (dispatch j).ir s).M a dst:=by
  let r:=semXIR I (readSeed j).ir s
  let t:=semXIR I (.blk (prepare j)) r
  have hr:Seed a (tapWords j) s.M r.M:=read_seed hi hs ha hl hu j
  have hw:tapWords j≤12:=by cases j <;> decide
  have htM:t.M=runPrims (prepare j) r.M:=by unfold t; rw [semXIR]
  have hf (k) (hk:k=31∨spare k):rd t.M k=rd s.M k:=by
    rw [htM,prep_frame (by unfold spare at *;omega)]
    exact hr.frame k (by unfold spare at *;omega) (by unfold spare at *;omega)
  have htG:geometryTable j t.M:=table_transfer hg (fun k hk _ => hf k (by unfold spare;omega))
  have hp:=expand_spec (s:=t) I (j:=j) (by rw [htM];exact prep_inv hr.inv)
    (by unfold t;rw [size_sem];exact hr.room) htG
    (R:=e.tap) (by rw [htM];exact seeded ht hr) ((hf _ (.inl rfl)).trans hd)
    (by unfold stream;omega) hhi
  rw [dispatch,Dense.Op.ir,semXIR_seq,Dense.Op.ir,semXIR_seq]
  refine ⟨hp.ok,hp.next,?_,?_,?_⟩
  · have he:=hp.frame 169 (by decide) (by omega)
    rw [htM,prep_frame (by right;left;rfl),hr.addr] at he
    exact he
  · intro i hi u hu
    unfold outValue
    rw [hu]
    exact hp.value i hi
  intro k hk hsep
  exact (hp.frame k (by unfold spare at hk;omega) hsep).trans (hf k (.inr hk))
theorem dispatch_first_fixed:Fixed (dispatch .first).ir 60274570 0 2151 :=
  Dense.Op.valid (p:=dispatch .first) (by decide +kernel)
theorem dispatch_middle_fixed:Fixed (dispatch .middle).ir 1339316 0 1312 :=
  Dense.Op.valid (p:=dispatch .middle) (by decide +kernel)
end
end ProjectedRow
end
