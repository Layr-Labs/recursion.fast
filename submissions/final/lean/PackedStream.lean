import PackedGeometry
namespace SuffixCheckBridge.Matrix.X
open Lvm6.Hybrid.Decoder.Walk.Dense RecursionFast Lvm.X Lvm6.X
inductive Stage | first | middle deriving DecidableEq
def depth:Stage→Nat | .first => 16 | .middle => 12
def bits:Stage→Nat | .first => 22 | .middle => 20
def taps:Stage→Nat | .first => 25 | .middle => 8
def small (j:Stage):Bool:=decide (j = .first)
def each (f:Nat→Op):Nat→Op
  | 0 => .block []
  | n+1 => each f n ;; f n
def prims (f:Nat→List Prim) (n:Nat):=(List.range n).flatMap f
def saveTap (i:Nat):Op :=
  .block [.op .mul 47 (400+i) 48,.op .add 47 47 49] ;;
  .store 45 (350+i) ;; .block [.op .add 45 45 cOne] ;;
  .repeatK 204 48 16
    (.load 46 47 ;; .store 45 46 ;; .block [.op .add 45 45 cOne,.op .add 47 47 cOne])
def streamTap (j:Stage):Op :=
  .block [set 45 stream,set 48 (depth j),set 49 allBase] ;; each saveTap (taps j)
end SuffixCheckBridge.Matrix.X
namespace Lvm6.Hybrid.Decoder.Walk.Branch
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Machine
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X Lvm6.Hybrid.Decoder.Walk.Dense
noncomputable section
def geometryTable (j:Stage) (M:Mem) := ∀ a,a < 2^bits j → ∀ i,i < depth j →
  Geo.Cell (decide (j = .first)) M (allBase+a*depth j+i)
    ((factors (FFT.shifts beta (depth j)) (depth j) (curve.x (addr (bits j) a •
      Quad.Tasks.Inner.Physical.base)))[i]?.getD 0)
namespace Scan
structure TapRow (j:Stage) where
  index:Fin (taps j)→Nat
  wt:Fin (taps j)→K
  bound : ∀ i:Fin (taps j),index i < 2^bits j
structure Loaded {j:Stage} (R:TapRow j) (N:Mem):Prop where
  idx : ∀ i:Fin (taps j),rd N (400+i.val)=toWord (R.index i)
  wt : ∀ i:Fin (taps j),valK (small j) (rd N (350+i.val))=R.wt i
  fit : ∀ i:Fin (taps j),SuffixCheckBridge.Matrix.X.fits (small j) (rd N (350+i.val))
namespace Copy
def outside (a b w k:Nat):=k≠cTmp∧k≠a∧k≠b∧k≠w
structure Regs (a b w:Nat):Prop where
  alo:20≤a
  ahi:a < 200
  blo:20≤b
  bhi:b < 200
  wlo:20≤w
  whi:w < 200
  ab:a≠b
  aw:a≠w
  bw:b≠w
structure Pointers (a b x y:Nat) (M:Mem):Prop where
  inv:Inv M
  size:2^34≤M.size
  left:rd M a=toWord x
  right:rd M b=toWord y
structure Block (M:Mem) (x y a b w c n:Nat) (s:St):Prop where
  ptr:Pointers a b (x+n) (y+n) s.M
  copied : ∀ i,i < n→ rd s.M (y+i)=rd M (x+i)
  frame : ∀ i,outside a b w i→i≠c→(i < y∨y+n≤ i)→ rd s.M i=rd M i
end Copy
variable {s:St} {I:Array Word} {a b x y i k r d:Nat} {M N:Mem}
def saveOne (r d:Nat):XIR := .seq (.store r d) (.blk [.op .add r r cOne])
theorem saveNext (hi:Inv s.M) (hr:2^34≤s.M.size) (ha:rd s.M r=toWord x)
    (hr₀:20≤r) (hr₁:r≤199) (hd:20≤d)
    (hx:512≤x) (hu:x < 2^34) :
    let M:=(semXIR I (saveOne r d) s).M
    Inv M∧rd M r=toWord (x+1)∧rd M x=rd s.M d ∧
      ∀ k,k≠cTmp→k≠r→k≠x→ rd M k=rd s.M k:=by
  let t:=semXIR I (.store r d) s
  let op:=XIR.blk [.op .add r r cOne]
  have ht:Inv t.M:=inv_sem I (by simp only [WF,cTmp];omega) hi
  have hn:2^34≤t.M.size:=by unfold t;rw [size_sem];exact hr
  have he (k:Nat) (hk:k≠cTmp):rd t.M k=if k=x then rd s.M d else rd s.M k :=
    rd_storeM hi ha (by unfold regs;omega) (by omega) (by omega)
      (by unfold cTmp;omega) (by unfold cTmp;omega) hk
  have hv:=(he r (by unfold cTmp;omega)).trans ((ite_eq_right (by omega:r≠x)).trans ha)
  have ho:rd t.M cOne=toWord 1:=ht.2 _ (by decide)
  have hf (k) (hk:k≠r):rd (semXIR I op t).M k=rd t.M k:=rd_set_ne hk.symm
  rw [saveOne,semXIR_seq]
  refine ⟨inv_sem _ (by simp [WF,Prim.dst];omega) ht,?_,
    (hf _ (by omega)).trans ((he x (by unfold cTmp;omega)).trans (ite_eq_left rfl)),
    fun k h h₁ h₂ => (hf k h₁).trans ((he k h).trans (ite_eq_right h₂))⟩
  change rd (semXIR I op t).M r=_
  simp only [op,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (by omega:r < t.M.size),
    hv,ho,add_toWord]
end Scan
end
end Lvm6.Hybrid.Decoder.Walk.Branch
section SourceTransFeed
namespace Lvm6.Hybrid.Decoder.Walk.Branch.Transform
open RecursionFast Lvm.X Lvm6.X Quad Quad.Tasks.Inner.Physical Machine
open SuffixCheckBridge.Matrix.X Lvm6.Hybrid.Decoder.Walk.Dense
open SuffixCheckBridge.Matrix Quad.Tasks.Inner.Physical.FFT
open Scan
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 520000
variable {s:St} {I:Array Word} {x y n i k:Nat} {M N:Mem} {j:Stage}
variable {t g a l q m d:Nat}
variable (R:TapRow j)
def weights (i:Nat):=if hi:i < taps j then R.wt ⟨i,hi⟩ else (0:K)
def twiddles (i:Nat):=if hi:i < taps j then
    factors (shifts beta (depth j)) (depth j) (curve.x (addr (bits j) (R.index ⟨i,hi⟩) •
      Quad.Tasks.Inner.Physical.base)) else []
def Provides := ∀ {j:Stage} {s:St} {R:TapRow j} (I:Array Word),
    Inv s.M→2^34≤s.M.size→geometryTable j s.M→Scan.Loaded R s.M →
    let u:=semXIR I (streamTap j).ir s
    Inv u.M∧Feed (small j) u (depth j) (taps j) (weights R) (twiddles R) ∧
    ∀ k,(k=31∨k=163∨k=164∨k=169∨(190≤k∧k<200)∨k=255∨2^21≤k) →
      rd u.M k=rd s.M k
end
end Lvm6.Hybrid.Decoder.Walk.Branch.Transform
end SourceTransFeed
section SourceTransProvided
namespace Lvm6.Hybrid.Decoder.Walk.Branch.Transform
open RecursionFast Lvm.X Lvm6.X Quad Quad.Tasks.Inner.Physical Machine
open SuffixCheckBridge.Matrix.X Lvm6.Hybrid.Decoder.Walk.Dense
open SuffixCheckBridge.Matrix Quad.Tasks.Inner.Physical.FFT
open Scan
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 900000
variable {s u v:St} {I:Array Word} {x y n i k:Nat} {M N:Mem} {j:Stage}
variable {t g a l q m d:Nat}
namespace Copying
open Scan.Copy
variable {w b c:Nat}
def cellCopy (a b w:Nat):XIR :=
  .seq (.load w a) (.seq (.store b w)
    (.blk [.op .add b b cOne,.op .add a a cOne]))
def copyBound (a b w c d:Nat):=XIR.loopK c d (toWord 16) (cellCopy a b w)
theorem singleCopy (h:Pointers a b x y s.M) (p:Regs a b w)
    (hx:x < 2^34) (hy:256≤y) (he:y < 2^34) :
    let N:=(semXIR I (cellCopy a b w) s).M
    Pointers a b (x+1) (y+1) N∧rd N y=rd s.M x ∧
      ∀ k,outside a b w k→k≠y→ rd N k=rd s.M k:=by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩:=p
  let t:=semXIR I (.load w a) s
  let u:=semXIR I (.store b w) t
  let post:=XIR.blk [.op .add b b cOne,.op .add a a cOne]
  let v:=semXIR I post u
  have ht:Inv t.M:=inv_sem I (by change 4≤w;omega) h.inv
  have hu:Inv u.M:=inv_sem I (by simp only [WF,cTmp];omega) ht
  have hv:Inv v.M:=inv_sem I (by simp [WF,post,Prim.dst];omega) hu
  have hr:=h.size
  have hs:2^34≤t.M.size:=by unfold t;rw [size_sem];exact hr
  have hm:2^34≤u.M.size:=by unfold u;rw [size_sem];exact hs
  have hf (k:Nat) (hne:k≠w):rd t.M k=rd s.M k:=rd_set_ne hne.symm
  have hl:rd t.M w=rd s.M x:=by
    simp only [t,semXIR,h.left,toNat_toWord (by omega:x < 2^64),rd_set_self (by omega:w < s.M.size)]
  have hg (k:Nat) (hk:k≠cTmp):rd u.M k=if k=y then rd t.M w else rd t.M k :=
    rd_storeM ht ((hf b h₉).trans h.right) hy (by omega) (by omega)
      (by unfold cTmp;omega) (by unfold cTmp;omega) hk
  have keep' (k:Nat) (hl:k≠cTmp) (hw:k≠w) (hy:k≠y):rd u.M k=rd s.M k :=
    (hg k hl).trans ((ite_eq_right hy).trans (hf k hw))
  have ha:=(keep' a (by unfold cTmp;omega) h₈ (by omega)).trans h.left
  have hb:=(keep' b (by unfold cTmp;omega) h₉ (by omega)).trans h.right
  have hc:a≠cOne:=by unfold cOne;omega
  have hcb:b≠cOne:=by unfold cOne;omega
  have ho:rd u.M cOne=toWord 1:=hu.2 _ (by decide)
  have hk (k:Nat) (hi:k≠a) (hj:k≠b):rd v.M k=rd u.M k:=by
    simp (disch:=omega) only [v,post,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  change Pointers _ _ _ _ v.M∧rd v.M y=_ ∧ ∀ k,_→_→ rd v.M k=_
  refine ⟨⟨hv,?_,?_,?_⟩,(hk _ (by omega) (by omega)).trans
    ((hg y (by unfold cTmp;omega)).trans ((ite_eq_left rfl).trans hl)),?_⟩
  · unfold v;rw [size_sem];exact hm
  · simp (disch:=first | omega | (simp only [size_set];omega))
      only [v,post,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,ha,ho,add_toWord]
  · simp (disch:=first | omega | (simp only [size_set];omega))
      only [v,post,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hb,ho,add_toWord]
  · rintro k ⟨ht,ha,hb,hw⟩ hn
    exact (hk k ha hb).trans (keep' k ht hw hn)
theorem copy16 (h:Pointers a b x y s.M) (p:Regs a b w)
    (hx:256≤x) (hy:256≤y) (hu:x+n≤2^34) (hv:y+n≤2^34)
    (hsep:x+n≤y∨y+n≤x) (hc:200≤c) (hc':c < 230)
    (hd:d < 200) (hd₁:d≠4) (hr:rd s.M d=toWord n) (hn:n≤16) :
    Block s.M x y a b w c n (semXIR I (copyBound a b w c d) s):=by
  have ha:=p.ahi
  have hb:=p.bhi
  have hw:=p.whi
  have ha':=p.alo
  have hb':=p.blo
  let u:St:=⟨entryK c d (toWord 16) s.M,s.o⟩
  have hi:Block s.M x y a b w c 0 u:=by
    refine ⟨⟨inv_entryK h.inv (by omega),?_,?_,?_⟩,fun _ hi => by omega,?_⟩
    · unfold u;rw [size_entryK];exact h.size
    · exact (entryK_frame _ (by omega) (by unfold cTmp;omega)).trans h.left
    · exact (entryK_frame _ (by omega) (by unfold cTmp;omega)).trans h.right
    · intro i h₁ h₂ _;exact entryK_frame _ h₂.symm h₁.1.symm
  rw [copyBound,semXIR,entry_limit h.inv (by omega) (by unfold regs;omega) (by omega) hd₁ hr
    (by omega) (by decide),min_eq_left hn,toNat_toWord (by omega:n < 2^64)]
  have step (i) (t:St) (hi:i < n) (ht:Block s.M x y a b w c i t) :
      Block s.M x y a b w c (i+1) (decS c (semXIR I (cellCopy a b w) t)):=by
    obtain ⟨hp,he,hf⟩:=singleCopy (I:=I) ht.ptr p (by omega) (by omega) (by omega)
    refine ⟨⟨inv_decS hp.inv (by omega),?_,?_,?_⟩,?_,?_⟩
    · rw [size_decS];exact hp.size
    · rw [rd_decS (by omega:c≠a),← Nat.add_assoc];exact hp.left
    · rw [rd_decS (by omega:c≠b),← Nat.add_assoc];exact hp.right
    · intro k hk
      rw [rd_decS (by omega:c≠y+k)]
      rcases eq_or_ne k i with rfl | hn
      · exact he.trans (ht.frame _ (by unfold outside cTmp;omega) (by omega) (by omega))
      · exact (hf _ (by unfold outside cTmp;omega) (by omega)).trans (ht.copied k (by omega))
    · intro k hk hl hu
      exact (rd_decS hl.symm _).trans ((hf _ hk (by omega)).trans (ht.frame k hk hl (by omega)))
  simpa only [Nat.zero_add] using
    (iterL_ind (m:=n) (Block s.M x y a b w c) step n 0 u (by omega) hi)
end Copying
namespace Stream
variable {R:TapRow j}
def fixed (k:Nat):=k=31∨k=163∨k=164∨k=169∨(190≤k∧k<200)∨k=255∨2^21≤k
def keep (k:Nat):=fixed k∨(350≤k∧k < 450)
structure Next (M:Mem) (R:TapRow j) (i:Nat) (s:St):Prop where
  inv:Inv s.M
  room:2^34≤s.M.size
  ptr:rd s.M 45=toWord (tapAddr (depth j) i)
  amount:rd s.M 48=toWord (depth j)
  base:rd s.M 49=toWord allBase
  fresh:Feed (small j) s (depth j) i (weights R) (twiddles R)
  frame : ∀ k,keep k→ rd s.M k=rd M k
def firstBlock (j:Stage):=XIR.blk [SuffixCheckBridge.Matrix.X.set 45 stream,
  SuffixCheckBridge.Matrix.X.set 48 (depth j),SuffixCheckBridge.Matrix.X.set 49 allBase]
theorem beginStream (I:Array Word) (R:TapRow j) (hi:Inv s.M) (hr:2^34≤s.M.size) :
    Next s.M R 0 (semXIR I (firstBlock j) s):=by
  refine ⟨inv_sem _ (by simp +decide [firstBlock,SuffixCheckBridge.Matrix.X.set,WF,Prim.dst]) hi,
    by rw [size_sem];exact hr,?_,?_,?_,⟨by intros;omega,by intros;omega,by intros;omega⟩,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [firstBlock,SuffixCheckBridge.Matrix.X.set,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,
        rd_set_self,tapAddr,Nat.zero_mul,Nat.add_zero]
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [firstBlock,SuffixCheckBridge.Matrix.X.set,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [firstBlock,SuffixCheckBridge.Matrix.X.set,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
  intro k hk
  unfold keep fixed at hk
  simp (disch:=omega) only [firstBlock,SuffixCheckBridge.Matrix.X.set,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
def mulBlock (i:Nat):=XIR.blk [.op .mul 47 (400+i) 48,.op .add 47 47 49]
structure Weight (M N:Mem) (x y d:Nat):Prop where
  inv:Inv N
  room:2^34≤N.size
  src:rd N 47=toWord x
  dst:rd N 45=toWord (y+1)
  val:rd N y=rd M (350+d)
  frame : ∀ k,k=31∨50≤k∨k=48∨k=49→k≠y→ rd N k=rd M k
def writeTap (I:Array Word) (i:Nat) (s:St) :=
  semXIR I (saveOne 45 (350+i)) (semXIR I (mulBlock i) s)
theorem weight (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (hx:rd s.M (400+i)=toWord x) (hy:rd s.M 45=toWord y)
    (hd:rd s.M 48=toWord d) (he:rd s.M 49=toWord allBase)
    (ht:512≤y) (hb:y < 2^34) :
    Weight s.M (writeTap I i s).M (allBase+x*d) y i:=by
  let u:=semXIR I (mulBlock i) s
  have hu:Inv u.M:=inv_sem _ (by simp +decide [mulBlock,WF,Prim.dst]) hi
  have hv:2^34≤u.M.size:=by unfold u;rw [size_sem];exact hr
  have hf (k) (hk:k≠47):rd u.M k=rd s.M k:=by
    simp only [u,mulBlock,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne hk.symm]
  have hs:rd u.M 47=toWord (allBase+x*d):=by
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [u,mulBlock,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hx,hd,he,
       add_toWord,mul_toWord]
    rw [Nat.add_comm]
  obtain ⟨hw,hm,hn,hg⟩:=saveNext (I:=I) (s:=u) (d:=350+i) hu hv
    ((hf 45 (by decide)).trans hy) (by decide) (by decide) (by omega) ht hb
  refine ⟨hw,?_,(hg _ (by unfold cTmp;decide) (by decide) (by omega)).trans hs,hm,
    hn.trans (hf _ (by omega)),?_⟩
  · unfold writeTap;rw [size_sem,size_sem];exact hr
  intro k hk hne
  exact (hg _ (by unfold cTmp;omega) (by omega) hne).trans (hf _ (by omega))
end Stream
namespace Stream
variable {R:TapRow j}
open Copying
def untouched (k:Nat):=k=48∨k=49∨keep k
structure Move (M N:Mem) (x y d i:Nat):Prop where
  inv:Inv N
  room:2^34≤N.size
  ptr:rd N 45=toWord (y+1+d)
  wt:rd N y=rd M (350+i)
  rest : ∀ k<d,rd N (y+1+k)=rd M (x+k)
  frame : ∀ k,untouched k→ rd N k=rd M k
  done : ∀ k,stream≤k→k < y→ rd N k=rd M k
theorem copy_eq (I:Array Word) (s:St) (i:Nat) :
    semXIR I (saveTap i).ir s =
    semXIR I (copyBound 47 45 46 204 48) (writeTap I i s):=by
  simp only [saveTap,Op.ir,semXIR_seq,writeTap,saveOne]
  rfl
attribute [local irreducible] semXIR
theorem move (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (hx:rd s.M (400+i)=toWord x) (hy:rd s.M 45=toWord y)
    (hd:rd s.M 48=toWord d) (he:rd s.M 49=toWord allBase)
    (ht:stream≤y) (hb:y+1+d≤2^21)
    (hn:d≤16) (hl:allBase+x*d+d≤2^34) :
    Move s.M (semXIR I (saveTap i).ir s).M (allBase+x*d) y d i:=by
  unfold stream at ht
  have ha:2^21≤allBase+x*d:=by unfold allBase;omega
  let u:=writeTap I i s
  have h:Weight s.M u.M (allBase+x*d) y i:=weight I hi hr hx hy hd he (by omega) (by omega)
  have hp:Copy.Pointers 47 45 (allBase+x*d) (y+1) u.M:=⟨h.inv,h.room,h.src,h.dst⟩
  have hc:=copy16 (I:=I) (c:=204) (d:=48) (w:=46) hp (by constructor <;> decide)
    (by omega) (by omega) hl (by omega) (.inr (by omega)) (by decide) (by decide)
    (by decide) (by decide) ((h.frame 48 (by omega) (by omega)).trans hd) hn
  rw [copy_eq]
  refine ⟨hc.ptr.inv,hc.ptr.size,hc.ptr.right,
    (hc.frame _ (by unfold Copy.outside cTmp;omega) (by omega) (.inl (by omega))).trans h.val,?_,?_,?_⟩
  · intro k hk
    exact (hc.copied k hk).trans (h.frame _ (by omega) (by omega))
  · intro k hk
    unfold untouched keep fixed at hk
    exact (hc.frame _ (by unfold Copy.outside cTmp;omega) (by omega) (by omega)).trans
      (h.frame _ (by omega) (by omega))
  · intro k hk hu
    unfold stream at hk
    exact (hc.frame _ (by unfold Copy.outside cTmp;omega) (by omega) (by omega)).trans
      (h.frame _ (by omega) (by omega))
theorem bounds (j:Stage) (h:i<taps j) :
    i<25∧depth j≤16∧2^bits j≤2^22 ∧
      stream≤tapAddr (depth j) i∧tapAddr (depth j) i+1+depth j≤2^21:=by
  have h₁:taps j≤25:=by cases j <;> decide
  have h₂:depth j≤16:=by cases j <;> decide
  have h₃:i*(depth j+1)≤25*17:=Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by omega,h₂,by cases j <;> decide,?_,?_⟩ <;> unfold tapAddr stream <;> omega
theorem ptr_succ (d i:Nat):tapAddr d (i+1)=tapAddr d i+1+d:=by
  unfold tapAddr;rw [Nat.succ_mul];omega
theorem ptr_prev (h:i<k) (d:Nat):stream≤tapAddr d i∧tapAddr d i+1+d≤tapAddr d k:=by
  have hh:=Nat.mul_le_mul_right (d+1) h
  rw [Nat.succ_mul] at hh
  unfold tapAddr;omega
end Stream
namespace Stream
variable {R:TapRow j}
attribute [local irreducible] semXIR
theorem advance (I:Array Word) (h:Next M R i s) (hg:geometryTable j M)
    (hr:Scan.Loaded R M) (hi:i<taps j):Next M R (i+1) (semXIR I (saveTap i).ir s):=by
  let p:Fin (taps j):=⟨i,hi⟩
  obtain ⟨hw,hd,hb,hlo,hhi⟩:=bounds j hi
  have hx:rd s.M (400+i)=toWord (R.index p) :=
    (h.frame _ (by right;omega)).trans (hr.idx p)
  have ha:=R.bound p
  have hm:R.index p*depth j≤2^22*16:=Nat.mul_le_mul (by omega) hd
  have hh:=move I h.inv h.room hx h.ptr h.amount h.base hlo hhi hd (by unfold allBase;omega)
  refine ⟨hh.inv,hh.room,?_,(hh.frame 48 (by left;rfl)).trans h.amount,
    (hh.frame 49 (by right;left;rfl)).trans h.base,⟨?_,?_,?_⟩,
    fun k hk => (hh.frame _ (.inr (.inr hk))).trans (h.frame _ hk)⟩
  · rw [ptr_succ];exact hh.ptr
  · intro k hk
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hn
    · unfold SuffixCheckBridge.Matrix.X.At
      rw [hh.wt,h.frame _ (by right;omega),weights,dite_eq_left hi]
      exact ⟨hr.fit p,hr.wt p⟩
    have hp:=ptr_prev hn (depth j)
    unfold SuffixCheckBridge.Matrix.X.At
    rw [hh.done _ hp.1 (by omega)]
    exact h.fresh.weight k hn
  · intro k hk
    rw [twiddles,dite_eq_left (by omega),size_factors]
  · intro k hk t ht
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hn
    · unfold SuffixCheckBridge.Matrix.X.At
      rw [hh.rest _ ht,h.frame _ (by left;unfold fixed allBase;omega),twiddles,dite_eq_left hi]
      exact hg _ ha _ ht
    have hp:=ptr_prev hn (depth j)
    unfold SuffixCheckBridge.Matrix.X.At
    rw [hh.done _ (by omega) (by omega)]
    exact h.fresh.rest k hn t ht
theorem many (I:Array Word) (h:Next M R 0 s) (hg:geometryTable j M)
    (hr:Scan.Loaded R M) (n) (hn:n≤taps j):Next M R n (semXIR I (each saveTap n).ir s):=by
  induction n with
  | zero =>
    rw [each,Op.ir,semXIR,runPrims_nil]
    exact h
  | succ n ih =>
    rw [each,Op.ir,semXIR_seq]
    exact advance I (ih (by omega)) hg hr hn
end Stream
theorem provides:Provides:=by
  intro j s R I hi hs hg hr
  have hh:=Stream.many I (Stream.beginStream (s:=s) I R hi hs) hg hr (taps j) le_rfl
  dsimp only
  rw [streamTap,Op.ir,semXIR_seq]
  exact ⟨hh.inv,hh.fresh,fun k hk => hh.frame k (.inl hk)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Branch.Transform
end SourceTransProvided
