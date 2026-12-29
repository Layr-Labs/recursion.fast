import PackedRoots
import PackedRow
section SourceSuffixCheckGeometry
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk Lvm6.Hybrid.Decoder.Walk.Dense
open Quad.Tasks.Inner.Physical.Machine RecursionFast Lvm.X Lvm6.X
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1800000
infixr:70 " ;; " => Op.seq
def set (d v:Nat):Prim := .const d (toWord v)
def cp (d a:Nat):Prim := .op .or d a a
def times (small:Bool) (d a b:Nat):List Prim :=
  if small then [.op .clmul d a b] ++ Dense.reduction d else mul d a b
def inverse (small:Bool) (d a:Nat):Op :=
  let n:=if small then 30 else 62
  .block [cp d a,set 80 n] ;;
  .repeatK 205 80 n (.block (times small d d d ++ times small d d a)) ;;
  .block (times small d d d)
def tw (sm:Bool) (x y a b:Nat):List Prim :=
  times sm 61 a a ++ times sm 62 b b ++ times sm y 61 62 ++
  times sm 61 61 61 ++ times sm 62 62 62 ++ times sm 62 62 51 ++
  [.op .xor x 61 62]
def mid (sm:Bool) (x y a b c d:Nat):List Prim :=
  times sm 63 a d ++ times sm 64 c b ++ [.op .xor y 63 64] ++
  times sm y y y ++ times sm 63 63 64 ++ times sm 64 50 y ++ [.op .xor x 63 64]
def ladder (sm:Bool):Op :=
  .block [.op .shr 47 45 46,.op .and 47 47 cOne,.op .sub 46 46 cOne] ;;
  .branch 48
    (.block (mid sm 56 57 52 53 54 55) ;;
     .branch 47
      (.block (tw sm 54 55 54 55 ++ [cp 52 56,cp 53 57]))
      (.block (tw sm 52 53 52 53 ++ [cp 54 56,cp 55 57])))
    (.block [cp 48 47])
def position (sm:Bool):Op :=
  .block ([.op .shl 45 43 44,set 46 31,set 48 0,set 49 31,cp 52 50,set 53 1] ++
    tw sm 54 55 52 53) ;;
  .repeatK 202 49 31 (ladder sm) ;;
  .branch 48 (.block (mid sm 52 53 52 53 54 55)) (.block [])
def rootBase:=2^17
def allBase:=2^21
def roots (sm:Bool):Op :=
  .block [cp 76 51,set 77 rootBase,set 78 17,set 79 31] ;;
  .repeatK 201 78 17
    (.repeatK 202 79 31 (.block (times sm 76 76 76)) ;;
     .store 77 76 ;; .block [.op .add 77 77 cOne])
def factor (sm:Bool):Op :=
  .load 69 66 ;; .block [.op .add 66 66 cOne] ;; .load 70 66 ;;
  .block (times sm 71 53 70 ++ [.op .xor 71 71 52]) ;;
  inverse sm 72 71 ;;
  .block (times sm 73 72 52 ++ times sm 74 52 53 ++ times sm 52 52 52 ++
    times sm 53 53 53 ++ times sm 53 53 69 ++ [.op .xor 52 52 53,cp 53 74,
      .op .sub 67 67 cOne]) ;;
  .store 67 73
def geometry (sm:Bool) (M d:Nat):Op :=
  .block [set 12 31,set 13 33,set 14 0x1a7bf2cb9,set 15 0x1d5971e68,
    set 43 0,set 44 (32-M),set 50 (if sm then 0x15723f5b else 0x1900b9493c6ad44c),
    set 51 (if sm then 0x4d8194c9 else 0xb796ef58ba7fca5c),
    set 81 (2^M),set 82 d,set 83 allBase] ;;
  roots sm ;;
  .repeatK 201 81 (2^M)
   (position sm ;; .block [set 66 rootBase,.op .add 83 83 82,cp 67 83] ;;
    .repeatK 202 82 d (factor sm) ;; .block [.op .add 43 43 cOne])
def firstGeometry:=geometry true 22 16
def middleGeometry:=geometry false 20 12
def lastGeometry:=geometry false 16 8
theorem geometry_checked :
    firstGeometry.check 200∧middleGeometry.check 200∧lastGeometry.check 200:=by
  decide +kernel
end SuffixCheckBridge.Matrix.X
end SourceSuffixCheckGeometry
section SourceSuffixCheckPeriodic
namespace SuffixCheckBridge.Matrix
open Quad.Tasks Quad.Tasks.OuterSetup.Geometry.EC Quad.Tasks.Inner.Physical
open Quad.Tasks.Inner.Physical.FFT
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000
def addr (M j:Nat):=1 + 2^(32-M)*j
end
end SuffixCheckBridge.Matrix
end SourceSuffixCheckPeriodic
namespace SuffixCheckBridge
def startPoint:Quad.Tasks.V15.Restore.Ratio:=⟨Quad.Tasks.V15.Restore.curveX,1⟩
end SuffixCheckBridge
section SourceV15RestoreGeo
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 650000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b d i:Nat} {p:List Prim} {x y:K}
def Cell (sm:Bool) (M:Mem) (i:Nat) (x:K) :=
  fits sm (rd M i)∧valK sm (rd M i)=x
structure Good (M:Mem):Prop where
  inv:Inv M
  prep:Prepared M
  room:2^27≤M.size
theorem Good.move (h:Good M) (hi:Inv N) (hs:N.size=M.size)
    (hk : ∀ i,12≤ i→i≤15→ rd N i=rd M i):Good N:=by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩:=h.prep
  exact ⟨hi,⟨by lia,(hk 12 (by decide) (by decide)).trans h₁,
    (hk 13 (by decide) (by decide)).trans h₂,(hk 14 (by decide) (by decide)).trans h₃,
    (hk 15 (by decide) (by decide)).trans h₄⟩,hs.symm ▸ h.room⟩
theorem Cell.move (h:Cell sm M a x) (e:rd N b=rd M a):Cell sm N b x:=by
  unfold Cell; rw [e]; exact h
theorem times_keep (hi:9≤ i) (hne:i≠19) (hd:i≠d) :
    rd (runPrims (times sm d a b) M) i=rd M i:=by
  cases sm
  · exact mul_keep (.inr hi) hd.symm
  · apply rd_runPrims_of_not_writes
    simp [times,Lvm6.Hybrid.Decoder.Walk.Dense.reduction,Prim.dst];lia
theorem times_good (h:Good M) (hd:20≤d) :
    Good (runPrims (times sm d a b) M):=by
  apply h.move _ (size_runPrims ..) (fun i hi hj => times_keep (by lia) (by lia) (by lia))
  apply inv_runPrims _ h.inv
  cases sm
  · exact mul_wf (by lia)
  · simp [WF,times,Lvm6.Hybrid.Decoder.Walk.Dense.reduction,Prim.dst];lia
theorem times_run (h:Good M) (hd:20≤d) (hd':d < 256)
    (ha:20≤a) (hb:20≤b) :
    rd (runPrims (times sm d a b) M) d=mulOp sm (rd M a) (rd M b):=by
  have hs:=h.room
  cases sm
  · exact mul_run h.inv (by lia) (by lia) (by lia)
  · obtain ⟨_,h₁,h₂,h₃,h₄⟩:=h.prep
    simp only [times,ite_true,List.cons_append,List.nil_append,
      Lvm6.Hybrid.Decoder.Walk.Dense.reduction,runPrims_cons,runPrims_nil,Prim.run]
    simp (disch:=first | decide | ((try simp only [size_set]);lia)) only
      [rd_set_self,rd_set_ne,h₁,h₂,h₃,h₄]
    rfl
theorem times_cell (h:Good M) (hd:20≤d) (hd':d < 256)
    (ha:20≤a) (hb:20≤b) (hx:Cell sm M a x) (hy:Cell sm M b y) :
    Cell sm (runPrims (times sm d a b) M) d (x*y):=by
  unfold Cell
  rw [times_run h hd hd' ha hb,← hx.2,← hy.2]
  exact mulOp_spec sm hx.1 hy.1
theorem const_good (h:Good M) (hd:20≤d) (x:Word) :
    Good (M.setIfInBounds d x) :=
  h.move (inv_of_frame h.inv (size_set ..) fun i hi => rd_set_ne (by lia))
    (size_set ..) fun i hi hj => rd_set_ne (by lia)
theorem value_add (x y:Word) (hx:fits sm x) (hy:fits sm y) :
    valK sm (x ^^^ y)=valK sm x + valK sm y:=(xor_spec _ hx hy).2
theorem xor_cell (h:Good M) (hd:d < 256)
    (hx:Cell sm M a x) (hy:Cell sm M b y) :
    Cell sm (M.setIfInBounds d (rd M a ^^^ rd M b)) d (x+y):=by
  have hs:=h.room
  unfold Cell
  rw [rd_set_self (by omega:d < M.size),← hx.2,← hy.2]
  exact xor_spec _ hx.1 hy.1
theorem encode_add {a b:Word} (ha:fits sm a) (hb:fits sm b) :
    fits sm (a ^^^ b):=(xor_spec sm ha hb).1
theorem encode_mul {a b:Word} (ha:fits sm a) (hb:fits sm b) :
    fits sm (mulOp sm a b):=(mulOp_spec sm ha hb).1
theorem value_mul {a b:Word} (ha:fits sm a) (hb:fits sm b) :
    valK sm (mulOp sm a b)=valK sm a * valK sm b:=(mulOp_spec sm ha hb).2
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeo
section SourceV15RestoreGeoPoints
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b d i:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
def XY (sm:Bool) (M:Mem) (i:Nat) (u:Restore.Ratio) :=
  Cell sm M i (base u.n)∧Cell sm M (i+1) (base u.d)
theorem XY.move (h:XY sm M a u) (e:rd N b=rd M a) (f:rd N (b+1)=rd M (a+1)) :
    XY sm N b u:=⟨h.1.move e,h.2.move f⟩
theorem Cell.mul (hx:Cell sm M a x) (hy:Cell sm M b y) (h:Good M)
    (hd:20≤d) (he:d < 256) (ha:20≤a) (hb:20≤b) :
    Cell sm (runPrims (times sm d a b) M) d (x*y):=times_cell h hd he ha hb hx hy
theorem Cell.xor (hx:Cell sm M a x) (hy:Cell sm M b y) (h:Good M) (hd:d < 256) :
    Cell sm (M.setIfInBounds d (rd M a ^^^ rd M b)) d (x+y):=xor_cell h hd hx hy
theorem Cell.keep (hx:Cell sm M i x) (hi:20≤ i) (hd:i≠d) :
    Cell sm (runPrims (times sm d a b) M) i x:=hx.move (times_keep (by lia) (by lia) hd)
theorem Cell.stay {w:Word} (hx:Cell sm M i x) (hd:i≠d) :
    Cell sm (M.setIfInBounds d w) i x:=hx.move (rd_set_ne hd.symm)
theorem tw_spec (h:Good M) (ha:52≤a) (hb:a≤54) (hd:52≤d) (he:d≤54)
    (hu:XY sm M a u) (hc:Cell sm M 51 (base Restore.beta)) :
    let N:=runPrims (tw sm d (d+1) a (a+1)) M
    Good N∧XY sm N d (Restore.twice u) ∧
      ∀ i,20≤ i→i≠61→i≠62→i≠d→i≠d+1→ rd N i=rd M i:=by
  have h1:=hu.1.mul hu.1 h (d:=61) (by decide) (by decide) (by lia) (by lia)
  have g1:=times_good (sm:=sm) (a:=a) (b:=a) (d:=61) h (by decide)
  have h2:=(hu.2.keep (by lia) (by omega:a+1≠61)).mul (hu.2.keep (by lia) (by lia)) g1
    (d:=62) (by decide) (by decide) (by lia) (by lia)
  have g2:=times_good (sm:=sm) (a:=a+1) (b:=a+1) (d:=62) g1 (by decide)
  have h3:=(h1.keep (by decide) (by decide)).mul h2 g2 (d:=d+1) (by lia) (by lia) (by decide) (by decide)
  have g3:=times_good (sm:=sm) (a:=61) (b:=62) (d:=d+1) g2 (by lia)
  have k1:=(h1.keep (a:=a+1) (b:=a+1) (d:=62) (by decide) (by decide)).keep
    (a:=61) (b:=62) (d:=d+1) (by decide) (by lia)
  have h4:=k1.mul k1 g3 (d:=61) (by decide) (by decide) (by decide) (by decide)
  have g4:=times_good (sm:=sm) (a:=61) (b:=61) (d:=61) g3 (by decide)
  have k2:=(h2.keep (a:=61) (b:=62) (d:=d+1) (by decide) (by lia)).keep
    (a:=61) (b:=61) (d:=61) (by decide) (by decide)
  have h5:=k2.mul k2 g4 (d:=62) (by decide) (by decide) (by decide) (by decide)
  have g5:=times_good (sm:=sm) (a:=62) (b:=62) (d:=62) g4 (by decide)
  have h6:=h5.mul (hc.move (by simp (disch:=first | decide | lia) only [times_keep]))
    g5 (d:=62) (by decide) (by decide) (by decide) (b:=51) (by decide)
  have g6:=times_good (sm:=sm) (a:=62) (b:=51) (d:=62) g5 (by decide)
  have h7:=(h4.move (b:=61) (by simp (disch:=decide) only [times_keep])).xor h6 g6 (d:=d) (by lia)
  simp only [tw,runPrims_append,runPrims_cons,runPrims_nil,Prim.run,XOp.eval]
  refine ⟨const_good g6 (by lia) _,⟨?_,?_⟩,?_⟩
  · simp only [Restore.twice,map_add,map_mul,base_sq,pow_two,mul_comm (base Restore.beta)]
    exact h7
  · simp only [Restore.twice,map_mul,base_sq,pow_two]
    apply h3.move
    simp (disch:=first | decide | lia) only [rd_set_ne,times_keep]
  · intro i hi hi' hi'' hd' he'
    simp (disch:=lia) only [rd_set_ne,times_keep]
theorem mid_spec (h:Good M) (hd:52≤d) (he:d≤56)
    (hu:XY sm M 52 u) (hv:XY sm M 54 v) (hc:Cell sm M 50 (base Restore.curveX)) :
    let N:=runPrims (mid sm d (d+1) 52 53 54 55) M
    Good N∧XY sm N d (Restore.adjacent u v) ∧
      ∀ i,20≤ i→i≠63→i≠64→i≠d→i≠d+1→ rd N i=rd M i:=by
  have h1:=hu.1.mul hv.2 h (d:=63) (by decide) (by decide) (by decide) (by decide)
  have g1:=times_good (sm:=sm) (a:=52) (b:=55) (d:=63) h (by decide)
  have h2:=(hv.1.keep (by decide) (by decide)).mul (hu.2.keep (by decide) (by decide)) g1
    (d:=64) (by decide) (by decide) (by decide) (by decide)
  have g2:=times_good (sm:=sm) (a:=54) (b:=53) (d:=64) g1 (by decide)
  have h3:=(h1.keep (by decide) (by decide)).xor h2 g2 (d:=d+1) (by lia)
  have g3:=const_good g2 (d:=d+1) (by lia)
    (rd (runPrims (times sm 64 54 53) (runPrims (times sm 63 52 55) M)) 63 ^^^
     rd (runPrims (times sm 64 54 53) (runPrims (times sm 63 52 55) M)) 64)
  have h4:=h3.mul h3 g3 (d:=d+1) (by lia) (by lia) (by lia) (by lia)
  have g4:=times_good (sm:=sm) (a:=d+1) (b:=d+1) (d:=d+1) g3 (by lia)
  have h5:=(h1.move (b:=63) (by simp (disch:=first | decide | lia) only [times_keep,rd_set_ne])).mul
    (h2.move (b:=64) (by simp (disch:=first | decide | lia) only [times_keep,rd_set_ne])) g4
    (d:=63) (by decide) (by decide) (by decide) (by decide)
  have g5:=times_good (sm:=sm) (a:=63) (b:=64) (d:=63) g4 (by decide)
  have h6:=(hc.move (b:=50) (by simp (disch:=first | decide | lia) only [times_keep,rd_set_ne])).mul
    (h4.keep (by lia) (by lia)) g5 (d:=64) (by decide) (by decide) (by decide) (by lia)
  have g6:=times_good (sm:=sm) (a:=50) (b:=d+1) (d:=64) g5 (by decide)
  have h7:=(h5.keep (by decide) (by decide)).xor h6 g6 (d:=d) (by lia)
  simp only [mid,runPrims_append,runPrims_cons,runPrims_nil,Prim.run,XOp.eval]
  refine ⟨const_good g6 (by lia) _,⟨?_,?_⟩,?_⟩
  · simp only [Restore.adjacent,map_add,map_mul,base_sq,pow_two,mul_comm (base u.d) (base v.n),
      add_comm (base Restore.curveX * _)]
    exact h7
  · simp only [Restore.adjacent,map_add,map_mul,base_sq,pow_two,mul_comm (base u.d) (base v.n)]
    apply h4.move
    simp (disch:=first | decide | lia) only [rd_set_ne,times_keep]
  · intro i hi hi' hi'' hd' he'
    simp (disch:=lia) only [rd_set_ne,times_keep]
theorem pairs (h:Good M) (hd:52≤d) (he:d≤54)
    (hu:XY sm M 56 u) :
    let N:=runPrims [cp d 56,cp (d+1) 57] M
    Good N∧XY sm N d u ∧ ∀ i,i≠d→i≠d+1→ rd N i=rd M i:=by
  have hs:=h.room
  simp only [cp,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,BitVec.or_self]
  refine ⟨const_good (const_good h (by lia) _) (by lia) _,?_,?_⟩
  · apply hu.move <;> simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
      [rd_set_ne,rd_set_self]
  · intro i hi hi';simp (disch:=lia) only [rd_set_ne]
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoPoints
section SourceV15RestoreGeoLoop
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
def agree (c:Nat) (M N:Mem) := ∀ i,20≤ i→i≠c→ rd N i=rd M i
theorem count (h:Good M) (hc:200≤c) (hc':c < 230) (ha:a < 200)
    (hn:n < 2^64) (he:rd M a=toWord n) :
    (rd (entryK c a (toWord n) M) c).toNat=n:=by
  have hs:=h.room
  have hl:XOp.ltu.eval (toWord n) (toWord n)=0:=by simp [XOp.eval]
  simp (disch:=first | decide | omega | (simp only [size_set,cTmp];lia)) only
    [entryK,rd_set_self,rd_set_ne,he,hl,ite_true,toNat_toWord hn]
theorem loop {op:Op} (P:Nat→Mem→Prop)
    (h:Good s.M) (hc:200≤c) (hc':c < 230) (ha:a < 200)
    (hn:n < 2^64) (he:rd s.M a=toWord n) (h0:P 0 s.M)
    (hm : ∀ j M N,P j M→agree c M N→P j N)
    (hf : ∀ (j:Nat) (s:St),j < n→Good s.M→P j s.M →
      Good (semXIR I op.ir s).M∧P (j+1) (semXIR I op.ir s).M) :
    Good (semXIR I (Op.repeatK c a n op).ir s).M∧P n (semXIR I (Op.repeatK c a n op).ir s).M:=by
  have aux (k j:Nat) (s:St) (heq:j+k=n) (hs:Good s.M) (hp:P j s.M) :
      let t:=iterL (semXIR I op.ir) c k s
      Good t.M∧P n t.M:=by
    induction k generalizing j s with
    | zero => exact ⟨hs,heq ▸ hp⟩
    | succ k ih =>
      have ⟨hg,hr⟩:=hf j s (by lia) hs hp
      exact ih (j+1) _ (by lia) (const_good hg (by lia) _)
        (hm _ _ _ hr fun i _ hi => rd_set_ne hi.symm)
  rw [Op.ir,semXIR,count h hc hc' ha hn he]
  apply aux n 0 _ (by lia)
  · exact h.move (inv_entryK h.inv (by lia)) (size_entryK ..)
      fun i hi hi' => entryK_frame _ (by lia) (by unfold cTmp;lia)
  · exact hm _ _ _ h0 fun i hi hne => entryK_frame _ hne.symm (by unfold cTmp;lia)
theorem Good.one (h:Good M):rd M cOne=toWord 1:=h.inv.2 _ (by decide)
theorem sub_one (a:Nat) (he:1≤a):toWord a - toWord 1=toWord (a-1):=by
  have hx:toWord a=toWord (a-1) + toWord 1:=by rw [toWord_add,Nat.sub_add_cancel he]
  exact (congrArg (· - toWord 1) hx).trans (BitVec.add_sub_cancel _ _)
theorem shr_bit (t i:Nat) (ht:t < 4294967296) (hi:i < 32) :
    XOp.and.eval (XOp.shr.eval (toWord t) (toWord i)) (toWord 1)=0↔(t >>> i) % 2=0:=by
  change _↔((t >>> i) % 2=0)
  have h:(toWord 1).toNat=2^1-1:=rfl
  rw [← BitVec.toNat_inj,XOp.eval,XOp.eval,BitVec.toNat_and,h,Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight,toNat_toWord (by lia),toNat_toWord (by lia),
    Nat.mod_eq_of_lt (by omega:i < 64)]
  rfl
theorem shl' (a i:Nat) (ht:a < 4294967296) (hi:i≤32) :
    XOp.shl.eval (toWord a) (toWord i)=toWord (a <<< i):=by
  rw [← BitVec.toNat_inj,XOp.eval,BitVec.toNat_shiftLeft,
    toNat_toWord (by lia),toNat_toWord (by lia),Nat.mod_eq_of_lt (by omega:i < 64)]
  rfl
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoLoop
section SourceV15RestoreGeoInv
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
open Quad.Tasks.OuterSetup.Geometry.EC
def powSteps (sm:Bool):Nat:=if sm then 30 else 62
theorem Cell.fermat (h:Cell sm M a x):x ^ (2^(powSteps sm+2))=x:=by
  rw [← h.2]
  cases sm
  · rw [show 2^(powSteps false+2)=Fintype.card K by rw [card]; decide]
    exact Quad.Tasks.OuterSetup.Geometry.EC.fermat _
  · exact (Quad.Tasks.Inner.Physical.lift ⟨_,h.1 rfl⟩).property
def expn (j:Nat):=2^(j+1)-1
theorem expn_next (x:K) (j:Nat) :
    x ^ expn j * x ^ expn j * x=x ^ expn (j+1):=by
  rw [← pow_add,← pow_succ]
  congr 1
  unfold expn
  have:=Nat.two_pow_pos (j+1)
  rw [pow_succ 2 (j+1)]
  lia
theorem Cell.expinv (h:Cell sm M a x) :
    x ^ expn (powSteps sm) * x ^ expn (powSteps sm)=x⁻¹:=by
  by_cases hz:x=0
  · rw [hz,zero_pow (by cases sm <;> decide),zero_mul,inv_zero]
  apply mul_right_cancel₀ hz
  rw [inv_mul_cancel₀ hz,←pow_add,←pow_succ]
  apply mul_right_cancel₀ hz
  rw [←pow_succ,one_mul,show expn (powSteps sm) + expn (powSteps sm)+1+1=2^(powSteps sm+2) by
    cases sm <;> decide]
  exact h.fermat
def InvKeep (i:Nat):=20≤ i∧i≠72∧i≠80∧i≠205
def InvState (sm:Bool) (x:K) (M:Mem) (j:Nat) (N:Mem) :=
  Cell sm N 72 (x ^ expn j) ∧ ∀ i,InvKeep i→ rd N i=rd M i
def power (sm:Bool):Op := .block (times sm 72 72 72 ++ times sm 72 72 71)
theorem inv_step (h:Good s.M) (hx:Cell sm M 71 x) (hv:InvState sm x M j s.M) :
    Good (semXIR I (power sm).ir s).M∧InvState sm x M (j+1) (semXIR I (power sm).ir s).M:=by
  have h1:=hv.1.mul hv.1 h (d:=72) (by decide) (by decide) (by decide) (by decide)
  have g1:=times_good (sm:=sm) (a:=72) (b:=72) (d:=72) h (by decide)
  have h2:=h1.mul ((hx.move (hv.2 71 (by unfold InvKeep; decide))).keep (by decide) (by decide))
    g1 (d:=72) (by decide) (by decide) (by decide) (by decide)
  rw [expn_next] at h2
  simp only [power,Op.ir,semXIR,runPrims_append]
  refine ⟨times_good g1 (by decide),h2,?_⟩
  intro i hi
  have h0:=hv.2 i hi
  unfold InvKeep at hi
  simpa (disch:=lia) only [times_keep] using h0
theorem inverse_spec (h:Good s.M) (hx:Cell sm s.M 71 x) :
    let t:=semXIR I (X.inverse sm 72 71).ir s
    Good t.M∧Cell sm t.M 72 x⁻¹ ∧ ∀ i,InvKeep i→ rd t.M i=rd s.M i:=by
  let a:St:=⟨runPrims [cp 72 71,set 80 (powSteps sm)] s.M,s.o⟩
  have hs:=h.room
  have g:Good a.M:=const_good (const_good h (by decide) _) (by decide) _
  have hn:rd a.M 80=toWord (powSteps sm):=by
    simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
      [a,cp,set,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
  have h0:InvState sm x s.M 0 a.M:=by
    constructor
    · rw [show expn 0=1 by decide,pow_one]
      apply hx.move
      simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
        [a,cp,set,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,XOp.eval,BitVec.or_self]
    · intro i hi
      unfold InvKeep at hi
      simp (disch:=lia) only [a,cp,set,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hl:=loop (I:=I) (op:=power sm) (InvState sm x s.M) g
    (by decide:200≤205) (by decide) (by decide) (by cases sm <;> decide) hn h0
    (fun j R S hv he => ⟨hv.1.move (he _ (by decide) (by decide)),
      fun i hi => (he _ hi.1 hi.2.2.2).trans (hv.2 i hi)⟩)
    (fun j t _ hg hv => inv_step hg hx hv)
  let b:=semXIR I (Op.repeatK 205 80 (powSteps sm) (power sm)).ir a
  change Good b.M∧InvState sm x s.M _ b.M at hl
  change Good (runPrims (times sm 72 72 72) b.M)∧Cell sm (runPrims (times sm 72 72 72) b.M) 72 _∧_
  refine ⟨times_good hl.1 (by decide),?_,?_⟩
  · rw [← hx.expinv]
    exact hl.2.1.mul hl.2.1 hl.1 (by decide) (by decide) (by decide) (by decide)
  · intro i hi
    change rd (runPrims (times sm 72 72 72) b.M) i=_
    exact (times_keep (by have:=hi.1;lia) (by have:=hi.1;lia) hi.2.1).trans (hl.2.2 _ hi)
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoInv
section SourceV15RestoreGeoStore
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
theorem store (h:Good M) (ha:20≤a) (hb:20≤b) (he:rd M a=toWord i)
    (hi:256≤ i) (hj:i < 2^27) (hx:Cell sm M b x) :
    Good (storeM M a b)∧Cell sm (storeM M a b) i x ∧
      ∀ j,20≤j→j≠i→ rd (storeM M a b) j=rd M j:=by
  have e (j) (hne:j≠4):=rd_storeM (v:=b) h.inv he hi (by lia) (hj.trans_le h.room)
    (by unfold cTmp;lia) (by unfold cTmp;lia) (i:=j) hne
  refine ⟨h.move (inv_of_frame h.inv (size_storeM ..) ?_) (size_storeM ..) ?_,
    hx.move ((e i (by lia)).trans (ite_eq_left rfl)),?_⟩
  · intro j hl; exact (e j (by lia)).trans (ite_eq_right (by lia))
  · intro j hl hl';exact (e j (by lia)).trans (ite_eq_right (by lia))
  · intro j hl hne;exact (e j (by lia)).trans (ite_eq_right hne)
theorem load (h:Good M) (hd:20≤d) (he:d < 256) (ha:rd M a=toWord i)
    (hi:i < 2^64) (hx:Cell sm M i x) :
    let N:=M.setIfInBounds d (rd M (rd M a).toNat)
    Good N∧Cell sm N d x ∧ ∀ j,j≠d→ rd N j=rd M j:=by
  refine ⟨const_good h hd _,hx.move ?_,fun j h' => rd_set_ne h'.symm⟩
  rw [rd_set_self (he.trans_le h.inv.1),ha,toNat_toWord hi]
theorem addOne (h:Good M) (hd:20≤d) (he:d < 256) (hx:rd M d=toWord i) :
    let N:=runPrims [.op .add d d cOne] M
    Good N∧rd N d=toWord (i+1) ∧ ∀ j,j≠d→ rd N j=rd M j:=by
  simp only [runPrims_cons,runPrims_nil,Prim.run,XOp.eval,h.one,hx,toWord_add]
  exact ⟨const_good h hd _,rd_set_self (he.trans_le h.inv.1),fun j h' => rd_set_ne h'.symm⟩
def Squares (sm:Bool) (M:Mem) (x:K) (j:Nat) (N:Mem) :=
  Cell sm N 76 (x ^ (2^j)) ∧ ∀ i,20≤ i→i≠76→i≠202→ rd N i=rd M i
def square31 (sm:Bool):=Op.repeatK 202 79 31 (.block (times sm 76 76 76))
theorem square_spec (h:Good s.M) (hx:Cell sm s.M 76 (base (Restore.chain j)))
    (h79:rd s.M 79=toWord 31) :
    let t:=semXIR I (square31 sm).ir s
    Good t.M∧Cell sm t.M 76 (base (Restore.chain (j+1))) ∧
      ∀ i,20≤ i→i≠76→i≠202→ rd t.M i=rd s.M i:=by
  have hv:=loop (I:=I) (op:=.block (times sm 76 76 76)) (Squares sm s.M (base (Restore.chain j)))
    h (by decide:200≤202) (by decide) (by decide) (by decide) h79
    ⟨by rw [pow_zero,pow_one];exact hx,fun _ _ _ _ => rfl⟩
    (fun _ _ _ hv he => ⟨hv.1.move (he _ (by decide) (by decide)),fun i hi hj hk =>
      (he _ hi hk).trans (hv.2 i hi hj hk)⟩)
    (by
      intro l R hl g hp
      rw [Op.ir,semXIR]
      refine ⟨times_good g (by decide),?_,?_⟩
      · rw [pow_succ 2 l,pow_mul,pow_two]
        exact hp.1.mul hp.1 g (by decide) (by decide) (by decide) (by decide)
      · intro i hi hj hk
        exact (times_keep (by lia) (by lia) hj).trans (hp.2 i hi hj hk))
  rw [Restore.chain,Lvm.FK.frob_eq_pow,map_pow]
  exact hv
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoStore
section SourceV15RestoreGeoRoots
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
def RootKeep (i:Nat):=20≤ i∧(i < 76∨79 < i)∧i≠201∧i≠202 ∧
  (i < rootBase∨rootBase + 17≤ i)
def Roots (sm:Bool) (M:Mem) (n:Nat) :=
  ∀ i,i < n→Cell sm M (rootBase + i) (base (Restore.chain (i+1)))
structure Root (sm:Bool) (M:Mem) (n:Nat) (N:Mem):Prop where
  current:Cell sm N 76 (base (Restore.chain n))
  addr:rd N 77=toWord (rootBase+n)
  count:rd N 79=toWord 31
  table:Roots sm N n
  keep : ∀ i,RootKeep i→ rd N i=rd M i
theorem root_move (hv:Root sm M n N) {R:Mem} (he:agree 201 N R):Root sm M n R :=
  ⟨hv.current.move (he _ (by decide) (by decide)),(he _ (by decide) (by decide)).trans hv.addr,
   (he _ (by decide) (by decide)).trans hv.count,fun i hi => (hv.table i hi).move
     (he _ (by unfold rootBase;lia) (by unfold rootBase;lia)),
   fun i hi => (he _ hi.1 hi.2.2.1).trans (hv.keep i hi)⟩
def rootOp (sm:Bool):Op:=square31 sm ;; .store 77 76 ;; .block [.op .add 77 77 cOne]
theorem seq_mem (p q:Op) (I:Array Word) (s:St) :
    semXIR I (p ;; q).ir s=semXIR I q.ir (semXIR I p.ir s):=by
  rw [Op.ir,semXIR]
theorem store_inc (s:St) (I:Array Word) :
    (semXIR I (Op.store 77 76 ;; Op.block [.op .add 77 77 cOne]).ir s).M =
      runPrims [.op .add 77 77 cOne] (storeM s.M 77 76):=by
  simp only [Op.ir,semXIR]
theorem root_eq (sm:Bool) (I:Array Word) (s:St) :
    (semXIR I (rootOp sm).ir s).M=runPrims [.op .add 77 77 cOne]
      (storeM (semXIR I (square31 sm).ir s).M 77 76):=by
  rw [rootOp,seq_mem,store_inc]
theorem root_step (h:Good s.M) (hn:n < 17) (hv:Root sm M n s.M) :
    Good (semXIR I (rootOp sm).ir s).M∧Root sm M (n+1) (semXIR I (rootOp sm).ir s).M:=by
  have ⟨g0,h0,k0⟩:=square_spec (I:=I) h hv.current hv.count
  have ha:=(k0 77 (by decide) (by decide) (by decide)).trans hv.addr
  have ⟨g1,h1,k1⟩:=store g0 (by decide) (by decide) ha
    (by unfold rootBase;lia) (by unfold rootBase;lia) h0
  have ⟨g2,h2,k2⟩:=addOne g1 (d:=77) (by decide) (by decide)
    ((k1 _ (by decide) (by unfold rootBase;lia)).trans ha)
  rw [root_eq]
  refine ⟨g2,h0.move ((k2 _ (by decide)).trans (k1 _ (by decide)
    (by unfold rootBase;lia))),h2,?_,?_,?_⟩
  · exact (k2 _ (by decide)).trans ((k1 _ (by decide) (by unfold rootBase;lia)).trans
      ((k0 _ (by decide) (by decide) (by decide)).trans hv.count))
  · intro i hi
    by_cases he:i=n
    · subst i
      exact h1.move (k2 _ (by unfold rootBase;lia))
    · exact (hv.table i (by lia)).move ((k2 _ (by unfold rootBase;lia)).trans
        ((k1 _ (by unfold rootBase;lia) (by lia)).trans
        (k0 _ (by unfold rootBase;lia) (by unfold rootBase;lia) (by unfold rootBase;lia))))
  · intro i hi
    have he:=hv.keep _ hi
    unfold RootKeep at hi
    exact (k2 _ (by lia)).trans ((k1 _ hi.1 (by lia)).trans
      ((k0 _ hi.1 (by lia) (by lia)).trans he))
theorem roots_spec (h:Good s.M) (hb:Cell sm s.M 51 (base Restore.beta)) :
    let R:=semXIR I (roots sm).ir s
    Good R.M∧Roots sm R.M 17 ∧ ∀ i,RootKeep i→ rd R.M i=rd s.M i:=by
  let t:St:=⟨runPrims [cp 76 51,set 77 rootBase,set 78 17,set 79 31] s.M,s.o⟩
  have hs:=h.room
  have g:Good t.M:=by
    simp only [t,runPrims_cons,runPrims_nil,Prim.run,cp,set]
    repeat' first | assumption | apply const_good | decide
  have he:rd t.M 78=toWord 17:=by
    simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
      [t,cp,set,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  have h0:Root sm s.M 0 t.M:=by
    refine ⟨hb.move ?_,?_,?_,fun _ hi => (by lia),?_⟩
    · simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
        [t,cp,set,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,XOp.eval,BitVec.or_self]
    · simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
        [t,cp,set,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,Nat.add_zero]
    · simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
        [t,cp,set,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
    · intro i hi
      unfold RootKeep at hi
      simp (disch:=lia) only [t,cp,set,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hl:=loop (I:=I) (op:=rootOp sm) (Root sm s.M) g (by decide:200≤201)
    (by decide) (by decide) (by decide) he h0 (fun _ _ _ v e => root_move v e)
    (fun j t hj g => root_step g hj)
  exact ⟨hl.1,hl.2.table,hl.2.keep⟩
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoRoots
section SourceV15RestoreGeoFactor
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
def grab (sm:Bool):Op :=
  .load 69 66 ;; .block [.op .add 66 66 cOne] ;; .load 70 66 ;;
  .block (times sm 71 53 70 ++ [.op .xor 71 71 52])
def denom (u:Restore.Ratio) (j:Nat):=base (u.n + u.d*(Restore.rootAt j).2)
theorem grab_spec (h:Good s.M) (ht:Roots sm s.M 17)
    (hj:j < 16) (hr:rd s.M 66=toWord (rootBase+j)) (hs:XY sm s.M 52 u) :
    let t:=semXIR I (grab sm).ir s
    Good t.M∧rd t.M 66=toWord (rootBase+(j+1)) ∧
    Cell sm t.M 69 (base (Restore.rootAt j).1)∧Cell sm t.M 71 (denom u j) ∧
      ∀ i,20≤ i→i≠66→(i < 69∨71 < i)→ rd t.M i=rd s.M i:=by
  obtain ⟨g₁,h₁,k₁⟩:=load (d:=69) h (by decide) (by decide) hr
    (by unfold rootBase;lia) (ht j (by lia))
  obtain ⟨g₂,h₂,k₂⟩:=addOne (d:=66) g₁ (by decide) (by decide) ((k₁ _ (by decide)).trans hr)
  obtain ⟨g₃,h₃,k₃⟩:=load (d:=70) g₂ (by decide) (by decide) h₂
    (by unfold rootBase;lia) ((ht (j+1) (by lia)).move
      ((k₂ _ (by unfold rootBase;lia)).trans (k₁ _ (by unfold rootBase;lia))))
  have h₄:=(hs.2.move (b:=53) ((k₃ _ (by decide)).trans ((k₂ _ (by decide)).trans
    (k₁ _ (by decide))))).mul h₃ g₃ (d:=71) (by decide) (by decide) (by decide) (by decide)
  have g₄:=times_good (sm:=sm) (d:=71) (a:=53) (b:=70) g₃ (by decide)
  have h₅:=h₄.xor ((hs.1.move (b:=52) ((k₃ _ (by decide)).trans ((k₂ _ (by decide)).trans
    (k₁ _ (by decide))))).keep (by decide) (by decide)) g₄ (d:=71) (by decide)
  simp only [grab,Op.ir,semXIR,runPrims_append,runPrims_cons,runPrims_nil,Prim.run,XOp.eval]
  refine ⟨const_good g₄ (by decide) _,?_,?_,?_,?_⟩
  · exact (rd_set_ne (by decide:71≠66)).trans ((times_keep (by decide) (by decide) (by decide)).trans
      ((k₃ _ (by decide)).trans h₂))
  · rw [Restore.rootAt_spec _ hj]
    exact h₁.move ((rd_set_ne (by decide:71≠69)).trans ((times_keep (by decide) (by decide) (by decide)).trans
      ((k₃ _ (by decide)).trans (k₂ _ (by decide)))))
  · simp only [denom,Restore.rootAt_spec _ hj,map_add,map_mul,add_comm (base u.n)]
    exact h₅
  · intro i hi hi' hi''
    exact (rd_set_ne (by omega:71≠i)).trans ((times_keep (by lia) (by lia) (by lia)).trans
      ((k₃ _ (by lia)).trans ((k₂ _ (by lia)).trans (k₁ _ (by lia)))))
def submitFactors (sm:Bool):List Prim :=
  times sm 73 72 52 ++ times sm 74 52 53 ++ times sm 52 52 52 ++
    times sm 53 53 53 ++ times sm 53 53 69 ++ [.op .xor 52 52 53,cp 53 74,
      .op .sub 67 67 cOne]
theorem submit_spec (h:Good M) (hs:XY sm M 52 u)
    (ht:Cell sm M 69 (base (Restore.rootAt j).1))
    (hv:Cell sm M 72 (denom u j)⁻¹)
    (ha:rd M 67=toWord a) (ha':1≤a) :
    let N:=runPrims (submitFactors sm) M
    Good N∧XY sm N 52 (Restore.forward u j)∧Cell sm N 73 (base (Restore.gain u j)) ∧
    rd N 67=toWord (a-1) ∧
      ∀ i,20≤ i→i≠52→i≠53→i≠67→i≠73→i≠74→ rd N i=rd M i:=by
  have h1:=hv.mul hs.1 h (d:=73) (by decide) (by decide) (by decide) (by decide)
  have g1:=times_good (sm:=sm) (d:=73) (a:=72) (b:=52) h (by decide)
  have h2:=(hs.1.keep (by decide) (by decide)).mul (hs.2.keep (by decide) (by decide)) g1
    (d:=74) (by decide) (by decide) (by decide) (by decide)
  have g2:=times_good (sm:=sm) (d:=74) (a:=52) (b:=53) g1 (by decide)
  have h3:=(hs.1.move (b:=52) (by simp (disch:=decide) only [times_keep])).mul
    (hs.1.move (b:=52) (by simp (disch:=decide) only [times_keep])) g2
    (d:=52) (by decide) (by decide) (by decide) (by decide)
  have g3:=times_good (sm:=sm) (d:=52) (a:=52) (b:=52) g2 (by decide)
  have h4:=(hs.2.move (b:=53) (by simp (disch:=decide) only [times_keep])).mul
    (hs.2.move (b:=53) (by simp (disch:=decide) only [times_keep])) g3
    (d:=53) (by decide) (by decide) (by decide) (by decide)
  have g4:=times_good (sm:=sm) (d:=53) (a:=53) (b:=53) g3 (by decide)
  have h5:=h4.mul (ht.move (b:=69) (by simp (disch:=decide) only [times_keep])) g4
    (d:=53) (by decide) (by decide) (by decide) (by decide)
  have g5:=times_good (sm:=sm) (d:=53) (a:=53) (b:=69) g4 (by decide)
  have h6:=(h3.move (b:=52) (by simp (disch:=decide) only [times_keep])).xor h5 g5
    (d:=52) (by decide)
  have hg:256≤M.size:=h.inv.1
  have ho:rd (runPrims (times sm 53 53 69)
    (runPrims (times sm 53 53 53) (runPrims (times sm 52 52 52)
    (runPrims (times sm 74 52 53) (runPrims (times sm 73 72 52) M))))) cOne=toWord 1:=g5.one
  simp only [submitFactors,runPrims_append,cp,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,BitVec.or_self]
  refine ⟨const_good (const_good (const_good g5 (by decide) _) (by decide) _) (by decide) _,
    ⟨?_,?_⟩,?_,?_,?_⟩
  · simp only [Restore.forward,map_add,map_mul,base_sq,pow_two,mul_comm (base (Restore.rootAt j).1)]
    exact h6.move ((rd_set_ne (by decide:67≠52)).trans (rd_set_ne (by decide)))
  · simp only [Restore.forward,map_mul]
    apply h2.move
    simp (disch:=first | decide | (simp only [size_set,size_runPrims];lia)) only
      [rd_set_ne,rd_set_self,times_keep]
  · rw [Restore.gain,map_mul,map_inv₀,mul_comm]
    apply h1.move
    simp (disch:=decide) only [rd_set_ne,times_keep]
  · simp (disch:=first | decide | (simp only [size_set,size_runPrims];lia)) only
      [rd_set_self,rd_set_ne,times_keep,ho,ha,sub_one a ha']
  · intro i hi hi₁ hi₂ hi₃ hi₄ hi₅
    simp (disch:=lia) only [rd_set_ne,times_keep]
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoFactor
section SourceV15RestoreGeoGain
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
def StageKeep (i:Nat):=20≤ i∧(i < 52∨53 < i)∧(i < 66∨80 < i)∧i≠205
def piece (sm:Bool) (M N:Mem) (a j:Nat) (u:Restore.Ratio) :=
  Good N∧XY sm N 52 (Restore.forward u j)∧Cell sm N 73 (base (Restore.gain u j)) ∧
    rd N 67=toWord (a-1)∧rd N 66=toWord (rootBase+(j+1)) ∧
    ∀ i,StageKeep i→ rd N i=rd M i
theorem piece_spec (h:Good s.M) (ht:Roots sm s.M 17) (hj:j < 16)
    (hr:rd s.M 66=toWord (rootBase+j)) (hs:XY sm s.M 52 u)
    (ha:rd s.M 67=toWord a) (ha':1≤a) :
    piece sm s.M (runPrims (submitFactors sm)
      (semXIR I (X.inverse sm 72 71).ir (semXIR I (grab sm).ir s)).M) a j u:=by
  obtain ⟨g1,h1,hv,hx,k1⟩:=grab_spec (I:=I) h ht hj hr hs
  obtain ⟨g2,h2,k2⟩:=inverse_spec (I:=I) g1 hx
  have kp (i) (hi:20≤ i) (hj:i < 66) :
      rd (semXIR I (X.inverse sm 72 71).ir (semXIR I (grab sm).ir s)).M i=rd s.M i :=
    (k2 _ (by unfold InvKeep;lia)).trans (k1 _ hi (by lia) (by lia))
  have ha₂:=(k2 67 (by unfold InvKeep;decide)).trans
    ((k1 67 (by decide) (by decide) (by lia)).trans ha)
  obtain ⟨g3,h3,h4,h5,k3⟩:=submit_spec g2 (hs.move (kp _ (by decide) (by decide))
    (kp _ (by decide) (by decide))) (hv.move (k2 _ (by unfold InvKeep;decide))) h2 ha₂ ha'
  refine ⟨g3,h3,h4,h5,?_,?_⟩
  · exact (k3 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((k2 66 (by unfold InvKeep;decide)).trans h1)
  · intro i hi
    unfold StageKeep at hi
    exact (k3 i hi.1 (by lia) (by lia) (by lia) (by lia) (by lia)).trans
      ((k2 i (by unfold InvKeep;lia)).trans (k1 i hi.1 (by lia) (by lia)))
def factory (sm:Bool):Op:=grab sm ;; X.inverse sm 72 71 ;;
  .block (submitFactors sm) ;; .store 67 73
theorem post_eq (s:St) (I:Array Word) (ps:List Prim) :
    (semXIR I (Op.block ps ;; Op.store 67 73).ir s).M=storeM (runPrims ps s.M) 67 73:=by
  simp only [Op.ir,semXIR]
theorem factor_eq (sm:Bool) (I:Array Word) (s:St) :
   (semXIR I (factor sm).ir s).M=storeM
     (runPrims (submitFactors sm) (semXIR I (X.inverse sm 72 71).ir
       (semXIR I (grab sm).ir s)).M) 67 73:=by
  rw [factor,grab]
  simp only [seq_mem,submitFactors]
  exact post_eq _ _ _
theorem gain_spec (h:Good s.M) (ht:Roots sm s.M 17) (hj:j < 16)
    (hr:rd s.M 66=toWord (rootBase+j)) (hs:XY sm s.M 52 u)
    (ha:rd s.M 67=toWord (a+1)) (ha':256≤a) (ha'':a < 2^27) :
    let N:=(semXIR I (factor sm).ir s).M
    Good N∧XY sm N 52 (Restore.forward u j)∧Cell sm N a (base (Restore.gain u j)) ∧
      rd N 67=toWord a∧rd N 66=toWord (rootBase+(j+1)) ∧
      ∀ i,StageKeep i→i≠a→ rd N i=rd s.M i:=by
  obtain ⟨g1,h1,hv,h2,h3,k1⟩:=piece_spec (I:=I) h ht hj hr hs ha (by lia)
  have e:_=toWord a:=h2
  obtain ⟨g2,h4,k2⟩:=store g1 (by decide) (by decide) e ha' ha'' hv
  rw [factor_eq]
  refine ⟨g2,h1.move (k2 _ (by decide) (by lia)) (k2 _ (by decide) (by lia)),h4,
    (k2 _ (by decide) (by lia)).trans e,(k2 _ (by decide) (by lia)).trans h3,
    fun i hi ne => (k2 i hi.1 ne).trans (k1 i hi)⟩
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoGain
section SourceV15RestoreGeoLadder
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2200000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
structure Ladder (sm:Bool) (M:Mem) (i:Nat):Prop where
  flag:rd M 48=0↔i=0
  vals : ∃ u v,XY sm M 52 u∧XY sm M 54 v∧represents u (max 1 i)∧represents v (max 1 i + 1)
def climb (sm:Bool):Op :=
  .branch 48
    (.block (mid sm 56 57 52 53 54 55) ;;
     .branch 47
      (.block (tw sm 54 55 54 55 ++ [cp 52 56,cp 53 57]))
      (.block (tw sm 52 53 52 53 ++ [cp 54 56,cp 55 57])))
    (.block [cp 48 47])
def CKeep (M N:Mem) := ∀ j,20≤j→j≠48→(j < 52∨64 < j)→ rd N j=rd M j
theorem climb_spec (h:Good s.M)
    (hc:Cell sm s.M 50 (base Restore.curveX)) (hb:Cell sm s.M 51 (base Restore.beta))
    (hL:Ladder sm s.M i) (hi:i=n/2) (hn:n+1 < 4294967296)
    (hk:rd s.M 47=0↔n%2=0) :
    let t:=semXIR I (climb sm).ir s
    Good t.M∧Ladder sm t.M n∧CKeep s.M t.M:=by
  obtain ⟨u,v,hu,hv,ha,hd⟩:=hL.vals
  by_cases hz:i=0
  · have hh:=hL.flag.mpr hz
    have hs:=h.room
    rw [climb,Op.ir,semXIR,ite_eq_left hh,Op.ir,semXIR]
    simp only [cp,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,BitVec.or_self]
    refine ⟨const_good h (by decide) _,⟨?_,u,v,?_,?_,?_,?_⟩,?_⟩
    · rw [rd_set_self (by omega:48 < s.M.size),hk];lia
    · exact hu.move (rd_set_ne (by decide)) (rd_set_ne (by decide))
    · exact hv.move (rd_set_ne (by decide)) (rd_set_ne (by decide))
    · rwa [show max 1 n=max 1 i by lia]
    · rwa [show max 1 n=max 1 i by lia]
    · exact fun j _ hne _ => rd_set_ne hne.symm
  have hh:=mt hL.flag.mp hz
  rw [show max 1 i=i by lia] at ha hd
  let R:=runPrims (mid sm 56 57 52 53 54 55) s.M
  obtain ⟨gr,hm,kr⟩:=mid_spec (d:=56) h (by decide) (by decide) hu hv hc
  have hr:=SuffixCheckBridge.joined ha hd (by lia) (by lia)
  have hr₁:rd R 47=0↔n%2=0:=by
    rw [show rd R 47=_ from kr 47 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hk
  have hr₂:Cell sm R 51 (base Restore.beta) :=
    hb.move (kr 51 (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [climb,Op.ir,semXIR,ite_eq_right hh,Op.ir,semXIR,Op.ir,semXIR,Op.ir,semXIR]
  change let t:St:=if rd R 47=0 then _ else _
         Good t.M∧Ladder sm t.M n∧CKeep s.M t.M
  split
  · rename_i he
    have hn':n=2*i:=by have:=hr₁.mp he; lia
    have hu':XY sm R 52 u:=hu.move
      (kr _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (kr _ (by decide) (by decide) (by decide) (by decide) (by decide))
    obtain ⟨g₁,h₁,k₁⟩:=tw_spec (d:=52) gr (by decide) (by decide) (by decide) (by decide) hu' hr₂
    obtain ⟨g₂,h₂,k₂⟩:=pairs (d:=54) g₁ (by decide) (by decide) (hm.move
      (k₁ _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (k₁ _ (by decide) (by decide) (by decide) (by decide) (by decide)))
    rw [Op.ir,semXIR,runPrims_append]
    refine ⟨g₂,⟨?_,_,_,h₁.move (k₂ _ (by decide) (by decide)) (k₂ _ (by decide) (by decide)),h₂,?_,?_⟩,?_⟩
    · let hs : ¬ n=0:=by lia
      rw [k₂ 48 (by decide) (by decide),k₁ 48 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact iff_of_false (fun h0 => hh ((kr 48 (by decide) (by decide) (by decide) (by decide) (by decide)).symm.trans h0)) hs
    · rw [show max 1 n=2*i by lia]; exact doubled ha (by lia) (by lia)
    · rwa [show max 1 n=2*i by lia]
    · intro j hj hd he'
      exact (k₂ _ (by lia) (by lia)).trans ((k₁ _ hj (by lia) (by lia) (by lia) (by lia)).trans
        (kr _ hj (by lia) (by lia) (by lia) (by lia)))
  · rename_i he
    have hn':n=2*i+1:=by have:=mt hr₁.mpr he; lia
    have hv':XY sm R 54 v:=hv.move
      (kr _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (kr _ (by decide) (by decide) (by decide) (by decide) (by decide))
    obtain ⟨g₁,h₁,k₁⟩:=tw_spec (d:=54) gr (by decide) (by decide) (by decide) (by decide) hv' hr₂
    obtain ⟨g₂,h₂,k₂⟩:=pairs (d:=52) g₁ (by decide) (by decide) (hm.move
      (k₁ _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (k₁ _ (by decide) (by decide) (by decide) (by decide) (by decide)))
    rw [Op.ir,semXIR,runPrims_append]
    refine ⟨g₂,⟨?_,_,_,h₂,h₁.move (k₂ _ (by decide) (by decide)) (k₂ _ (by decide) (by decide)),?_,?_⟩,?_⟩
    · let hs : ¬ n=0:=by lia
      rw [k₂ 48 (by decide) (by decide),k₁ 48 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact iff_of_false (fun h0 => hh ((kr 48 (by decide) (by decide) (by decide) (by decide) (by decide)).symm.trans h0)) hs
    · rwa [show max 1 n=2*i+1 by lia]
    · rw [show max 1 n + 1=2*(i+1) by lia]; exact doubled hd (by lia) (by lia)
    · intro j hj hd he'
      exact (k₂ _ (by lia) (by lia)).trans ((k₁ _ hj (by lia) (by lia) (by lia) (by lia)).trans
        (kr _ hj (by lia) (by lia) (by lia) (by lia)))
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoLadder
section SourceV15RestoreGeoStep
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
theorem Ladder.move (h:Ladder sm M n) (he : ∀ j,48≤j→j≤55→ rd N j=rd M j) :
    Ladder sm N n:=by
  obtain ⟨u,v,hu,hv,ha,hb⟩:=h.vals
  exact ⟨by rw [he 48 (by decide) (by decide)]; exact h.flag,u,v,hu.move (he _ (by decide)
    (by decide)) (he _ (by decide) (by decide)),hv.move (he _ (by decide)
    (by decide)) (he _ (by decide) (by decide)),ha,hb⟩
def untouched (j:Nat):=20≤j∧(j≤44∨j=50∨j=51∨j≥65)∧j≠202
structure Pos (sm:Bool) (t:Nat) (M:Mem) (j:Nat) (N:Mem):Prop where
  val:rd N 45=toWord t
  dec:rd N 46=toWord (31-j)
  ladder:Ladder sm N (t >>> (32-j))
  x:Cell sm N 50 (base Restore.curveX)
  y:Cell sm N 51 (base Restore.beta)
  frame : ∀ i,untouched i→ rd N i=rd M i
variable {t:Nat}
theorem pos_move (h:Pos sm t M j N) {R:Mem} (he:agree 202 N R) :
    Pos sm t M j R :=
  ⟨(he 45 (by decide) (by decide)).trans h.val,(he 46 (by decide) (by decide)).trans h.dec,
   h.ladder.move (fun i hi hi' => he i (by lia) (by lia)),h.x.move (he _ (by decide) (by decide)),
   h.y.move (he _ (by decide) (by decide)),fun i hi => (he i hi.1 hi.2.2).trans (h.frame i hi)⟩
def chop:List Prim:=[.op .shr 47 45 46,.op .and 47 47 cOne,.op .sub 46 46 cOne]
theorem chop_spec (h:Good N) (ht:t < 4294967296) (hj:j < 31) (hp:Pos sm t M j N) :
    let R:=runPrims chop N
    Good R∧(rd R 47=0↔(t >>> (31-j)) % 2=0) ∧
      rd R 46=toWord (31-(j+1)) ∧ ∀ i,i≠46→i≠47→ rd R i=rd N i:=by
  have hsize:=h.room
  simp only [chop,runPrims_cons,runPrims_nil,Prim.run]
  refine ⟨const_good (const_good (const_good h (by decide) _) (by decide) _) (by decide) _,?_,?_,?_⟩
  · simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
      [rd_set_self,rd_set_ne,h.one,hp.val,hp.dec,shr_bit t _ ht (by omega:31-j < 32)]
  · simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
      [rd_set_self,rd_set_ne,h.one,hp.dec]
    exact (sub_one _ (by omega:1≤31-j)).trans (congrArg toWord (by lia))
  · intro i hi hj; simp (disch:=lia) only [rd_set_ne]
theorem ladder_step (ht:t < 4294967296) (hj:j < 31) (h:Good s.M) (hp:Pos sm t M j s.M) :
    Good (semXIR I (ladder sm).ir s).M∧Pos sm t M (j+1) (semXIR I (ladder sm).ir s).M:=by
  let a:=31-j
  let N:St:=⟨runPrims chop s.M,s.o⟩
  have eq:t >>> (32-j)=(t >>> a) / 2:=by
    rw [show 32-j=a+1 by unfold a;lia,Nat.shiftRight_succ]
  have bound:(t >>> a)+1 < 4294967296:=by
    rw [show a=a-1+1 by unfold a;lia,Nat.shiftRight_succ]
    have:=Nat.shiftRight_le t (a-1)
    lia
  obtain ⟨hg,hb,hd,hk⟩:=chop_spec h ht hj hp
  have ⟨h',hL,he⟩:=climb_spec (I:=I) (s:=N) hg (hp.x.move (hk _ (by decide) (by decide)))
    (hp.y.move (hk _ (by decide) (by decide))) (hp.ladder.move (fun i hi hi' => hk i (by lia)
      (by lia))) eq bound hb
  change Good (semXIR I (climb sm).ir N).M∧Pos sm t M (j+1) (semXIR I (climb sm).ir N).M
  refine ⟨h',⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact (he _ (by decide) (by decide) (by decide)).trans ((hk _ (by decide) (by decide)).trans hp.val)
  · exact (he _ (by decide) (by decide) (by decide)).trans hd
  · rwa [show 32-(j+1)=a by unfold a;lia]
  · exact hp.x.move ((he _ (by decide) (by decide) (by decide)).trans (hk _ (by decide) (by decide)))
  · exact hp.y.move ((he _ (by decide) (by decide) (by decide)).trans (hk _ (by decide) (by decide)))
  · intro i hi
    unfold untouched at hi
    exact (he i hi.1 (by lia) (by lia)).trans ((hk i (by lia) (by lia)).trans (hp.frame i hi))
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoStep
section SourceV15RestoreGeoPosition
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
open Quad.Tasks.OuterSetup.Geometry.EC Binary
theorem one_val (sm:Bool):valK sm (toWord 1)=1:=by
  cases sm
  · exact scalar_one
  · exact word_one _
def posStart:List Prim:=[.op .shl 45 43 44,set 46 31,set 48 0,set 49 31,cp 52 50,set 53 1]
def firstStep (sm:Bool):Op := .block (posStart ++ tw sm 54 55 52 53)
theorem pos_start (h:Good s.M) (hc:Cell sm s.M 50 (base Restore.curveX))
    (hb:Cell sm s.M 51 (base Restore.beta))
    (hp:rd s.M 43=toWord n) (hq:rd s.M 44=toWord a)
    (ha:a≤32) (hn:n < 4294967296) (ht:n <<< a < 4294967296) :
    let t:=semXIR I (firstStep sm).ir s
    Good t.M∧Pos sm (n <<< a) s.M 0 t.M∧rd t.M 49=toWord 31:=by
  let R:=runPrims posStart s.M
  have hs:=h.room
  have hr:Good R:=by
    simp only [R,posStart,runPrims_cons,runPrims_nil,Prim.run,cp,set]
    repeat' first | assumption | apply const_good | decide
  have hr' (i) (hi:i≤44∨i=50∨i=51∨65≤ i):rd R i=rd s.M i:=by
    simp (disch:=lia) only [R,posStart,runPrims_cons,runPrims_nil,Prim.run,cp,set,rd_set_ne]
  have ha':XY sm R 52 startPoint:=by
    constructor
    · apply hc.move
      simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
        [R,posStart,runPrims_cons,runPrims_nil,Prim.run,cp,set,rd_set_ne,rd_set_self,XOp.eval,BitVec.or_self]
    · have he:rd R 53=toWord 1:=by
        simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
          [R,posStart,runPrims_cons,runPrims_nil,Prim.run,cp,set,rd_set_self]
      change Cell sm R 53 (base 1)
      rw [Cell,he,map_one]
      exact ⟨fun _ => by decide,one_val sm⟩
  obtain ⟨g,v,hk⟩:=tw_spec (d:=54) hr (by decide) (by decide) (by decide) (by decide)
    ha' (hb.move (hr' 51 (by lia)))
  rw [firstStep,Op.ir,semXIR,runPrims_append]
  have pass (i) (hi:20≤ i) (he:i≤53∨65≤ i) :
      rd (runPrims (tw sm 54 55 52 53) R) i=rd R i :=
    hk i hi (by lia) (by lia) (by lia) (by lia)
  refine ⟨g,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · apply (pass 45 (by decide) (by lia)).trans
    simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
      [R,posStart,runPrims_cons,runPrims_nil,Prim.run,cp,set,rd_set_self,rd_set_ne,hp,hq,shl' _ _ hn ha]
  · apply (pass 46 (by decide) (by lia)).trans
    simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
      [R,posStart,runPrims_cons,runPrims_nil,Prim.run,cp,set,rd_set_self,rd_set_ne,Nat.sub_zero]
  · rw [Nat.sub_zero,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt ht]
    refine ⟨?_,_,_,ha'.move (pass _ (by decide) (by lia)) (pass _ (by decide) (by lia)),
      v,one_point,doubled one_point (by decide) (by decide)⟩
    have h48:rd R 48=0:=by
      simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
        [R,posStart,runPrims_cons,runPrims_nil,Prim.run,cp,set,rd_set_self,rd_set_ne]
      rfl
    exact iff_of_true ((pass 48 (by decide) (by lia)).trans h48) rfl
  · exact hc.move ((pass _ (by decide) (by lia)).trans (hr' _ (by lia)))
  · exact hb.move ((pass _ (by decide) (by lia)).trans (hr' _ (by lia)))
  · intro i hi;unfold untouched at hi
    exact (pass _ hi.1 (by lia)).trans (hr' _ (by lia))
  · apply (pass 49 (by decide) (by lia)).trans
    simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
      [R,posStart,runPrims_cons,runPrims_nil,Prim.run,cp,set,rd_set_self,rd_set_ne]
def posEnd (sm:Bool):Op := .branch 48 (.block (mid sm 52 53 52 53 54 55)) (.block [])
def positioned (sm:Bool) (M N:Mem) (n:Nat) :=
  Good N∧(∃ u,XY sm N 52 u∧represents u n) ∧
     ∀ i,untouched i→ rd N i=rd M i
theorem pos_end {t:Nat} (h:Good s.M) (hp:Pos sm t M 31 s.M)
    (ht:t+1 < 4294967296) (he:t%2=0) :
    positioned sm M (semXIR I (posEnd sm).ir s).M (1+t):=by
  let i:=t / 2
  have h0:t >>> (32-31)=i:=by rw [Nat.shiftRight_eq_div_pow]
  have hl:=hp.ladder
  rw [h0] at hl
  obtain ⟨u,v,hu,hv,ha,hb⟩:=hl.vals
  rw [posEnd,Op.ir,semXIR]
  split
  · rename_i hh
    have hi:=hl.flag.mp hh
    rw [show t=0 by unfold i at hi;lia,Nat.add_zero]
    rw [show max 1 i=1 by lia] at ha
    refine ⟨h,⟨_,hu,ha⟩,?_⟩
    intro k hk
    exact hp.frame k hk
  · rename_i hh
    have hi:=mt hl.flag.mpr hh
    rw [show max 1 i=i by lia] at ha hb
    obtain ⟨hg,hm,hk⟩:=mid_spec (d:=52) h (by decide) (by decide) hu hv hp.x
    have ht':1+t=2*i+1:=by unfold i;lia
    rw [ht']
    refine ⟨hg,⟨_,hm,SuffixCheckBridge.joined ha hb (by lia) (by lia)⟩,?_⟩
    intro k hk'
    have h':untouched k:=hk'
    unfold untouched at h'
    exact (hk k h'.1 (by lia) (by lia) (by lia) (by lia)).trans (hp.frame k h')
theorem twiceSeq (p q r:Op) (I:Array Word) (s:St) :
    semXIR I (p ;; q ;; r).ir s=semXIR I r.ir (semXIR I q.ir (semXIR I p.ir s)):=rfl
theorem position_match (sm:Bool):position sm =
    (firstStep sm ;; Op.repeatK 202 49 31 (ladder sm) ;; posEnd sm):=rfl
theorem position_spec (h:Good s.M) (hc:Cell sm s.M 50 (base Restore.curveX))
    (hb:Cell sm s.M 51 (base Restore.beta))
    (hp:rd s.M 43=toWord n) (hq:rd s.M 44=toWord (32-a))
    (ha:a≤30) (hn:n < 2^a) :
    positioned sm s.M (semXIR I (position sm).ir s).M (addr a n):=by
  have hl:n < 4294967296 :=
    hn.trans_le (Nat.pow_le_pow_right (by decide:0 < 2) (show a≤32 by lia))
  have hw:(n <<< (32-a)) + 1 < 4294967296∧(n <<< (32-a))%2=0:=by
    rw [Nat.shiftLeft_eq]
    have hb':n * 2^(32-a) + 2^(32-a)≤4294967296:=by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ hn).trans (by rw [← pow_add,Nat.add_sub_of_le (by omega:a≤32)];decide)
    rw [show 32-a=31-a+1 by lia,pow_succ] at hb' ⊢
    have ht:=Nat.two_pow_pos (31-a)
    rw [← Nat.mul_assoc] at hb' ⊢
    lia
  obtain ⟨hg,hv,he⟩:=pos_start (I:=I) h hc hb hp hq (by lia) hl (by lia)
  have hh:=loop (I:=I) (op:=ladder sm) (Pos sm (n <<< (32-a)) s.M) hg (by decide:200≤202)
    (by decide) (by decide) (by decide) he hv (fun _ _ _ v e => pos_move v e)
    (fun j s h' => ladder_step (by lia) h')
  rw [position_match,twiceSeq,addr,mul_comm,← Nat.shiftLeft_eq]
  exact pos_end (I:=I) hh.1 hh.2 hw.1 hw.2
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoPosition
section SourceV15RestoreGeoWindow
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
open Quad.Tasks.Inner.Physical.FFT
variable {z:List K}
def stable (a d i:Nat):=StageKeep i∧i≠202∧(i < a∨a+d≤ i)
structure Window (sm:Bool) (M:Mem) (a d:Nat) (z:List K) (j:Nat) (N:Mem):Prop where
  roots:Roots sm N 17
  start:rd N 66=toWord (rootBase+j)
  stop:rd N 67=toWord (a+(d-j))
  remain : ∃ u,XY sm N 52 u ∧ ∀ i < d-j,z[i]? = ((Restore.scan u j (d-j)).map base)[i]?
  wrote : ∀ i,d-j≤ i→i < d→Cell sm N (a+i) (z[i]?.getD 0)
  frame : ∀ i,stable a d i→ rd N i=rd M i
theorem window_move (h:Window sm M a d z j N) (ha:allBase≤a) {R:Mem} (he:agree 202 N R) :
    Window sm M a d z j R:=by
  obtain ⟨u,hu,hx⟩:=h.remain
  unfold allBase at ha
  exact ⟨fun i hi => (h.roots _ hi).move (he _ (by unfold rootBase;lia) (by unfold rootBase;lia)),
    (he _ (by decide) (by decide)).trans h.start,(he _ (by decide) (by decide)).trans h.stop,
    ⟨u,hu.move (he _ (by decide) (by decide)) (he _ (by decide) (by decide)),hx⟩,
    fun i hi hi' => (h.wrote i hi hi').move (he _ (by lia) (by lia)),
    fun i hi => (he i hi.1.1 hi.2.1).trans (h.frame _ hi)⟩
theorem scan_length (u:Restore.Ratio) (j d:Nat):(Restore.scan u j d).length=d:=by
  induction d generalizing u j <;> simp_all [Restore.scan]
theorem window_step (ha:allBase≤a) (hd:d≤16) (hs:a+d≤2^27)
    (hj:j < d) (h:Good s.M) (hv:Window sm M a d z j s.M) :
    Good (semXIR I (factor sm).ir s).M∧Window sm M a d z (j+1) (semXIR I (factor sm).ir s).M:=by
  let k:=d-(j+1)
  have he:d-j=k+1:=by unfold k;lia
  obtain ⟨u,hu,hx⟩:=hv.remain
  have hz:=hv.stop
  rw [he,← Nat.add_assoc] at hz
  unfold allBase at ha
  obtain ⟨g',hu',hv',h1,h2,keep⟩:=gain_spec (I:=I) h hv.roots (by lia)
    hv.start hu hz (by lia) (by lia)
  rw [he] at hx
  simp only [Restore.scan,List.map_append,List.map_singleton] at hx
  have len:((Restore.scan (Restore.forward u j) (j+1) k).map base).length=k :=
    (List.length_map ..).trans (scan_length ..)
  refine ⟨g',⟨?_,h2,h1,⟨_,hu',?_⟩,?_,?_⟩⟩
  · intro i hi
    exact (hv.roots i hi).move (keep _ (by unfold StageKeep rootBase;lia) (by unfold rootBase;lia))
  · intro i hi
    rw [hx _ (by lia),List.getElem?_append_left (by lia)]
  · intro i hi hi'
    by_cases e:i=k
    · subst i
      rw [hx _ (by lia),List.getElem?_append_right len.le,len,Nat.sub_self]
      exact hv'
    · exact (hv.wrote i (by lia) hi').move (keep _ (by unfold StageKeep;lia) (by lia))
  · intro i hi
    exact (keep i hi.1 (by have:=hi.2.2;lia)).trans (hv.frame i hi)
theorem scan_eq (d:Nat) (hd:d≤16) (u:Restore.Ratio) (n:Nat) (hr:represents u n)
    (hz:Regular (shifts beta d) d (abscissa n)) :
    (Restore.scan u 0 d).map base=factors (shifts beta d) d (abscissa n):=by
  rw [Restore.scan_image d hd u _ 0 d (Nat.zero_add d) hz hr.1 hr.2]
  have eq (s:Nat→K) (t:Nat) (x:K):Restore.twiddles s t x=factors s t x:=by
    induction t generalizing x <;> simp_all only [Restore.twiddles,factors]
  exact eq _ _ _
def table (n d:Nat):=factors (shifts beta d) d (abscissa n)
theorem window_spec (ha:allBase≤a) (hd:d≤16) (hs:a+d≤2^27) (h:Good s.M)
    (ht:Roots sm s.M 17) (hstart:rd s.M 66=toWord rootBase) (hstop:rd s.M 67=toWord (a+d))
    (hcount:rd s.M 82=toWord d) (hu:XY sm s.M 52 u) (hr:represents u n)
    (hz:Regular (shifts beta d) d (abscissa n)) :
    let t:=semXIR I (Op.repeatK 202 82 d (factor sm)).ir s
    Good t.M∧(∀ i,i < d→Cell sm t.M (a+i) ((table n d)[i]?.getD 0)) ∧
    ∀ i,stable a d i→ rd t.M i=rd s.M i:=by
  have h0:Window sm s.M a d (table n d) 0 s.M :=
    ⟨ht,hstart,hstop,⟨_,hu,fun i _ => by rw [Nat.sub_zero,scan_eq d hd u n hr hz];rfl⟩,
     fun i hi hi' => (by lia),fun _ _ => rfl⟩
  have hl:=loop (I:=I) (op:=factor sm) (Window sm s.M a d (table n d)) h
    (by decide:200≤202) (by decide) (by decide) (by lia) hcount h0
    (fun _ _ _ v e => window_move v ha e) (fun j t hj g v => window_step ha hd hs hj g v)
  exact ⟨hl.1,fun i hi => hl.2.wrote i (by lia) hi,hl.2.frame⟩
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoWindow
section SourceV15RestoreGeoInit
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
def startX (sm:Bool):Nat:=if sm then 0x15723f5b else 0x1900b9493c6ad44c
def startB (sm:Bool):Nat:=if sm then 0x4d8194c9 else 0xb796ef58ba7fca5c
theorem validatedX (sm:Bool) :
    fits sm (toWord (startX sm))∧valK sm (toWord (startX sm))=base Restore.curveX:=by
  cases sm
  · refine ⟨fun h => by contradiction,?_⟩
    rw [base_word];rfl
  · refine ⟨fun _ => by decide,?_⟩
    have e:Restore.curveX=(⟨Restore.short 0x15723f5b⟩:Lvm.FK):=by decide +kernel
    rw [e,base_short];rfl
theorem validatedB (sm:Bool) :
    fits sm (toWord (startB sm))∧valK sm (toWord (startB sm))=base Restore.beta:=by
  cases sm
  · refine ⟨fun h => by contradiction,?_⟩
    rw [base_word,show Restore.beta.val.toNat=0xb796ef58ba7fca5c by decide +kernel];rfl
  · refine ⟨fun _ => by decide,?_⟩
    have e:Restore.beta=(⟨Restore.short 0x4d8194c9⟩:Lvm.FK):=by decide +kernel
    rw [e,base_short];rfl
def setup (sm:Bool) (a d:Nat):Op :=
  .block [set 12 31,set 13 33,set 14 0x1a7bf2cb9,set 15 0x1d5971e68,
    set 43 0,set 44 (32-a),set 50 (startX sm),set 51 (startB sm),
    set 81 (2^a),set 82 d,set 83 allBase]
structure Start (sm:Bool) (a d:Nat) (M N:Mem):Prop where
  good:Good N
  pos:rd N 43=toWord 0
  shift:rd N 44=toWord (32-a)
  x:Cell sm N 50 (base Restore.curveX)
  y:Cell sm N 51 (base Restore.beta)
  rows:rd N 81=toWord (2^a)
  depth:rd N 82=toWord d
  dst:rd N 83=toWord allBase
  frame : ∀ i,2^27≤ i→ rd N i=rd M i
theorem setup_spec (sm:Bool) (a d:Nat) (h:Inv s.M) (hs:2^27≤s.M.size) :
    Start sm a d s.M (semXIR I (setup sm a d).ir s).M:=by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply inv_of_frame h (size_sem ..)
    intro i hi
    simp (disch:=lia) only [setup,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,set,rd_set_ne]
  · simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
      [setup,Op.ir,semXIR,runPrims_cons,runPrims_nil,set,Prim.run,Prepared,size_set,rd_set_self,
        rd_set_ne]
    exact ⟨by lia,rfl,rfl,rfl,rfl⟩
  · rw [size_sem];exact hs
  all_goals
    try intro i hi
    simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
      [setup,Op.ir,semXIR,runPrims_cons,runPrims_nil,set,Prim.run,Cell,rd_set_self,rd_set_ne]
  · exact validatedX sm
  · exact validatedB sm
theorem regular {a d:Nat} (ha:a≤30) (hd:d≤16) (j:Nat) :
    FFT.Regular (FFT.shifts beta d) d (abscissa (addr a j)):=by
  have hh:Quad.Tasks.OuterSetup.Geometry.EC.FullOrder
      (addr a j • Quad.Tasks.Inner.Physical.base):=by
    rw [addr,show 32-a=31-a+1 by lia,pow_succ',mul_assoc]
    exact FFT.odd_order order _
  exact FFT.regular curve tangent hh
    (Quad.Tasks.OuterSetup.Geometry.EC.Binary.beta_fixed modulus_zero) (by lia)
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoInit
section SourceV15RestoreGeoRows
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
def baseRow (d j:Nat):=allBase+j*d
theorem nextRow (d j:Nat):baseRow d (j+1)=baseRow d j+d:=by
  simp [baseRow,add_mul,Nat.add_assoc]
structure Rows (sm:Bool) (a d:Nat) (M:Mem) (j:Nat) (N:Mem):Prop where
  roots:Roots sm N 17
  pos:rd N 43=toWord j
  shift:rd N 44=toWord (32-a)
  x:Cell sm N 50 (base Restore.curveX)
  y:Cell sm N 51 (base Restore.beta)
  depth:rd N 82=toWord d
  dst:rd N 83=toWord (baseRow d j)
  haveRows : ∀ b,b < j → ∀ i,i < d →
    Cell sm N (baseRow d b+i) ((table (addr a b) d)[i]?.getD 0)
  frame : ∀ i,2^27≤ i→ rd N i=rd M i
theorem row_move (h:Rows sm a d M j N) {R:Mem} (he:agree 201 N R) :
    Rows sm a d M j R :=
  ⟨fun i hi => (h.roots _ hi).move (he _ (by unfold rootBase;lia) (by unfold rootBase;lia)),
    (he _ (by decide) (by decide)).trans h.pos,(he _ (by decide) (by decide)).trans h.shift,
    h.x.move (he _ (by decide) (by decide)),h.y.move (he _ (by decide) (by decide)),
    (he _ (by decide) (by decide)).trans h.depth,(he _ (by decide) (by decide)).trans h.dst,
    fun b hb i hi => (h.haveRows b hb i hi).move (he _ (by unfold baseRow allBase;lia)
      (by unfold baseRow allBase;lia)),
    fun i hi => (he _ (by lia) (by lia)).trans (h.frame i hi)⟩
def prep:Op := .block [set 66 rootBase,.op .add 83 83 82,cp 67 83]
theorem prep_spec (h:Good s.M) (hb:rd s.M 82=toWord d)
    (hp:rd s.M 83=toWord n) :
    let N:=(semXIR I prep.ir s).M
    Good N∧rd N 66=toWord rootBase∧rd N 67=toWord (n+d)∧rd N 83=toWord (n+d) ∧
      ∀ i,i≠66→i≠67→i≠83→ rd N i=rd s.M i:=by
  have hs:=h.room
  simp only [prep,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,cp,set,XOp.eval,BitVec.or_self]
  refine ⟨const_good (const_good (const_good h (by decide) _) (by decide) _) (by decide) _,
    ?_,?_,?_,?_⟩
  · simp (disch:=first | decide | lia) only [rd_set_ne,rd_set_self]
  · simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
      [rd_set_ne,rd_set_self,hb,hp,toWord_add]
  · simp (disch:=first | decide | omega | (simp only [size_set];lia)) only
      [rd_set_ne,rd_set_self,hb,hp,toWord_add]
  · intro i hi hi' hi'';simp (disch:=lia) only [rd_set_ne]
def rowOp (sm:Bool) (d:Nat):=position sm ;; prep ;;
  Op.repeatK 202 82 d (factor sm) ;; Op.block [.op .add 43 43 cOne]
theorem row_eq (sm:Bool) (d:Nat) (I:Array Word) (s:St) :
    (semXIR I (rowOp sm d).ir s).M=runPrims [.op .add 43 43 cOne]
      (semXIR I (Op.repeatK 202 82 d (factor sm)).ir
        (semXIR I prep.ir (semXIR I (position sm).ir s))).M:=by
  rw [rowOp,seq_mem,seq_mem,seq_mem]
  exact (show ∀ t:St,(semXIR I (Op.block [.op .add 43 43 cOne]).ir t).M =
    runPrims [.op .add 43 43 cOne] t.M from fun _ => rfl) _
theorem row_step (ha:a≤30) (hd:d≤16) (ht:allBase + 2^a*d≤2^27)
    (hj:j < 2^a) (h:Good s.M) (hv:Rows sm a d M j s.M) :
    Good (semXIR I (rowOp sm d).ir s).M∧Rows sm a d M (j+1) (semXIR I (rowOp sm d).ir s).M:=by
  have hs:baseRow d j + d≤2^27:=by
    rw [← nextRow]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right d hj) _).trans ht
  have low:allBase≤baseRow d j:=Nat.le_add_right _ _
  obtain ⟨g1,⟨u,hu,hr⟩,k1⟩:=position_spec (I:=I) h hv.x hv.y hv.pos hv.shift ha hj
  obtain ⟨g2,h66,h67,h83,k2⟩:=prep_spec (I:=I) g1
    ((k1 82 (by unfold untouched;decide)).trans hv.depth)
    ((k1 83 (by unfold untouched;decide)).trans hv.dst)
  have k12 (i) (hi:untouched i) (h1:i≠66) (h2:i≠67) (h3:i≠83) :=
    (k2 i h1 h2 h3).trans (k1 i hi)
  obtain ⟨g3,h3,k3⟩:=window_spec (I:=I) low hd hs g2
    (fun i hi => (hv.roots _ hi).move (k12 _ (by unfold untouched rootBase;lia)
      (by unfold rootBase;lia) (by unfold rootBase;lia) (by unfold rootBase;lia)))
    h66 h67 ((k12 _ (by unfold untouched;decide) (by decide) (by decide) (by decide)).trans hv.depth)
    (hu.move (k2 _ (by decide) (by decide) (by decide)) (k2 _ (by decide) (by decide) (by decide))) hr
    (regular ha hd j)
  unfold allBase at low
  have keep (i) (hi:i=43∨i=44∨i=50∨i=51∨i=82∨256≤ i)
      (hj:i < baseRow d j∨baseRow d j + d≤ i) :=
    (k3 i (by unfold stable StageKeep;lia)).trans
      (k12 _ (by unfold untouched;lia) (by lia) (by lia) (by lia))
  obtain ⟨g4,h4,k4⟩:=addOne g3 (d:=43) (by decide) (by decide)
    ((keep 43 (by lia) (by lia)).trans hv.pos)
  rw [row_eq]
  refine ⟨g4,?_,h4,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (hv.roots i hi).move ((k4 _ (by unfold rootBase;lia)).trans
      (keep _ (by unfold rootBase;lia) (by unfold rootBase;lia)))
  · exact (k4 44 (by decide)).trans ((keep 44 (by lia) (by lia)).trans hv.shift)
  · exact hv.x.move ((k4 _ (by decide)).trans (keep _ (by lia) (by lia)))
  · exact hv.y.move ((k4 _ (by decide)).trans (keep _ (by lia) (by lia)))
  · exact (k4 82 (by decide)).trans ((keep 82 (by lia) (by lia)).trans hv.depth)
  · rw [nextRow]
    exact (k4 83 (by decide)).trans ((k3 83 (by unfold stable StageKeep;lia)).trans h83)
  · intro b hb i hi
    by_cases e:b=j
    · subst b;exact (h3 i hi).move (k4 _ (by lia))
    · have e:baseRow d b + d≤baseRow d j:=by
        rw [← nextRow]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega:b+1≤j)) _
      have:2097152≤baseRow d b:=Nat.le_add_right _ _
      exact (hv.haveRows b (by lia) i hi).move ((k4 _ (by lia)).trans
        (keep _ (by lia) (by lia)))
  · intro i hi
    exact (k4 i (by lia)).trans ((keep i (by lia) (by lia)).trans (hv.frame i hi))
end
end SuffixCheckBridge.Matrix.X.Geo
end SourceV15RestoreGeoRows
section SourceV15RestoreGeoFinal
namespace SuffixCheckBridge.Matrix.X.Geo
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine Quad.Tasks.V15
open Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
variable {sm:Bool} {M N:Mem} {s:St} {I:Array Word}
variable {a b c d i j n:Nat} {p:List Prim} {x y:K} {u v:Restore.Ratio}
theorem geometry_eq (sm:Bool) (a d:Nat) :
    geometry sm a d=(setup sm a d ;; roots sm ;; Op.repeatK 201 81 (2^a) (rowOp sm d)):=rfl
theorem rows_start (sm:Bool) (a d:Nat) (I:Array Word)
    (h:Inv s.M) (hs:2^27≤s.M.size) :
    let t:=semXIR I (roots sm).ir (semXIR I (setup sm a d).ir s)
    Good t.M∧rd t.M 81=toWord (2^a)∧Rows sm a d s.M 0 t.M:=by
  have hx:=setup_spec (I:=I) sm a d h hs
  obtain ⟨g,r,k⟩:=roots_spec (I:=I) hx.good hx.y
  have ks (i:Nat) (hi:20≤ i) (hj:i≤75∨80≤ i∧i≤84) :=
    k i (by unfold RootKeep rootBase;lia)
  refine ⟨g,(ks _ (by decide) (by lia)).trans hx.rows,r,
    (ks _ (by decide) (by lia)).trans hx.pos,(ks _ (by decide) (by lia)).trans hx.shift,
    hx.x.move (ks _ (by decide) (by lia)),hx.y.move (ks _ (by decide) (by lia)),
    (ks _ (by decide) (by lia)).trans hx.depth,?_,fun b hb => (by lia),?_⟩
  · rw [baseRow,Nat.zero_mul,Nat.add_zero]
    exact (ks _ (by decide) (by lia)).trans hx.dst
  · intro i hi
    exact (k _ (by unfold RootKeep rootBase;lia)).trans (hx.frame i hi)
theorem geometry_spec (I:Array Word) (sm:Bool) {a d:Nat} {s:St}
    (h:Inv s.M) (hs:2^27≤s.M.size) (ha:a≤30) (hd:d≤16)
    (ht:allBase+2^a*d≤2^27) :
    let t:=semXIR I (geometry sm a d).ir s
    Inv t.M∧(∀ j,j < 2^a → ∀ i,i < d→At sm t (allBase+j*d+i)
      ((factors (FFT.shifts beta d) d (curve.x (addr a j • Quad.Tasks.Inner.Physical.base)))[i]?.getD 0)) ∧
      ∀ i,2^27≤ i→ rd t.M i=rd s.M i:=by
  obtain ⟨g,r,k⟩:=rows_start sm a d I h hs
  have hl:=loop (I:=I) (op:=rowOp sm d) (Rows sm a d s.M) g (by decide:200≤201)
    (by decide) (by decide) (Nat.pow_lt_pow_right (by decide) (by lia)) r k
    (fun _ _ _ v e => row_move v e) (fun _ _ hj h v => row_step ha hd ht hj h v)
  rw [geometry_eq,twiceSeq]
  exact ⟨hl.1.inv,hl.2.haveRows,hl.2.frame⟩
end
end SuffixCheckBridge.Matrix.X.Geo
#print axioms SuffixCheckBridge.Matrix.X.Geo.geometry_spec
end SourceV15RestoreGeoFinal
