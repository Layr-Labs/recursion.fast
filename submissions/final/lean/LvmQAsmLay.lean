import LvmQLinkMain
import LvmQSigLeaf
set_option autoImplicit false
namespace Lvm.QAsm
open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm.QSig Lvm.Bits Lvm.BitsTab
structure QCfg where
  p:Params
  rl:Nat
  ln:Nat
  aQ:Nat
  K:Nat
  m:Nat
  pa:Nat
  aQT:Nat
  bo:Nat
def cfg20:QCfg:=⟨P20,14,20,11,8,18,10,13,15⟩
def cfg8:QCfg:=⟨P8,14,9,11,5,17,8,13,16⟩
section Regions
variable (C:QCfg)
def nStream:Nat:=17 * 2 ^ C.rl
def sgB:Nat:=nStream C
def sgLog:Nat:=if C.p.leafOut then 11 else 10
def xsB:Nat:=sgB C + 2 ^ sgLog C
def ysB:Nat:=xsB C + 17 * 2 ^ 9
def ysLog:Nat:=if C.p.leafOut then 10 else 9
def ysRow0:Nat:=if C.p.leafOut then ksSplit C.p - 2 ^ 9 else ksSplit C.p
def ysQ:Nat:=ysB C + 4 * (ksSplit C.p - ysRow0 C)
def mdB:Nat:=ysB C + 4 * 2 ^ ysLog C
def pbB:Nat:=mdB C + 4
def qtB:Nat:=pbB C + 2 ^ 10
def obB:Nat:=qtB C + 2 ^ C.aQT
def nK:Nat:=obB C + 2 ^ C.bo
def biB:Nat:=obB C
def bdB:Nat:=biB C + 18
def bcB:Nat:=bdB C + 256
def bxB:Nat:=bcB C + 10
def beB:Nat:=bxB C + 3192
def bpB:Nat:=beB C + 1064
def bhB:Nat:=bpB C + 256
def bclB:Nat:=bhB C + 8
def blsB:Nat:=bclB C + 8
def bnB:Nat:=blsB C + 8
def bbB:Nat:=bnB C + C.ln + 5
def bbN:Nat:=((opens C.p).map fun o => padT o.L.t * o.L.height).sum
def flB:Nat:=bbB C + bbN C
def spB:Nat:=flB C + 2 * 2 ^ C.pa
def lay:Layout:=⟨0,pbB C,qtB C,bbB C,C.m,C.K,C.aQ,flB C,C.pa⟩
def sigIn:SigIn where
  flag:=pbB C
  vk:=pbB C + 1
  cL:=pbB C + 5
  sl:=pbB C + 18
  hd:=11
  sg:=sgB C
  md:=mdB C
  ys:=ysQ C
  yc:=ysQ C + 4 * 430
  yls:=ysQ C + 4 * 447
  yns:=ysQ C + 4 * 448
  bi:=biB C
  bd:=bdB C
  bc:=bcB C
  bx:=bxB C
  be:=beB C
  bp:=bpB C
  bn:=bnB C
  bh:=bhB C
  bcl:=bclB C
  bls:=blsB C
  xs:=xsB C
  ln:=C.ln
def lbB:Nat:=obB C + 2 ^ (C.bo - 1)
def w2Row:Nat:=ksSplit C.p - 447
def sigInL:SigIn :=
  { sigIn C with
    sg:=sgB C + 2 ^ 10
    md:=0
    ys:=ysB C + 4 * (w2Row C - ysRow0 C)
    yc:=ysB C + 4 * (w2Row C - ysRow0 C) + 4 * 430
    bi:=lbB C
    bd:=lbB C + 18
    bc:=lbB C + 274
    bx:=lbB C + 284
    be:=lbB C + 3476
    bp:=lbB C + 4540
    xs:=17 * w2Row C }
def w2RowC:Nat:=ksSplit C.p - (nStepRowsC + 48)
def sigInLC:SigIn :=
  { sigInL C with
    ys:=ysB C + 4 * (w2RowC C - ysRow0 C)
    yc:=ysB C + 4 * (w2RowC C - ysRow0 C) + 4 * (nStepRowsC + 31)
    bx:=lbB C + 18
    be:=lbB C + 18 + gBxC 3
    bp:=lbB C + 18 + gBxC 3 + 1064
    xs:=17 * w2RowC C }
end Regions
def nAns (o:OpenInfo):Nat:=(o.L.t + 7) / 8
def nRows (o:OpenInfo):Nat:=(padT o.L.t + 7) / 8
def fields (H i:Nat):(Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) :=
  let s:=i * H
  let m₁:=if s / 64=(s + H - 1) / 64 then H - 1 else 64 - s % 64
  ((s / 64,s % 64,m₁,0),((s + m₁) / 64,(s + m₁) % 64,H - m₁,m₁))
def laneFlds (H l:Nat):List (BOut × Nat × Nat) :=
  (List.range 8).flatMap fun i =>
    let f:=fields H i
    (if f.1.1=l then [(.fld f.1.2.1 f.1.2.2.1 f.1.2.2.2,1,i)] else []) ++
    (if f.2.1=l then [(.fld f.2.2.1 f.2.2.2.1 f.2.2.2.2,2,i)] else [])
def laneOuts (H l:Nat):List (BOut × Nat × Nat) :=
  ((List.range 64).filter (fun z => 64 * l + z < 8 * H)).map (fun z => (.bit z,0,64 * l + z)) ++
    laneFlds H l
def laneBits (H l:Nat):Nat:=min 64 (8 * H - 64 * l)
def nLanes (H:Nat):Nat:=(8 * H + 63) / 64
def spOf (o:OpenInfo):Nat:=2 * (8 * nRows o - o.L.t) + o.L.height * (8 * nRows o - padT o.L.t)
def spBefore (p:Params) (k:Nat):Nat:=(((opens p).take k).map spOf).sum
def posCell (C:QCfg) (k:Nat) (o:OpenInfo) (x:Nat):BOut × Nat × Nat→Nat
  | (_,0,n) =>
    let j:=8 * x + n / o.L.height
    if j < padT o.L.t then bitBase C.p (lay C) k + o.L.height * j + n % o.L.height
    else spB C + spBefore C.p k + 2 * (8 * nRows o - o.L.t) + o.L.height * (j - padT o.L.t) + n % o.L.height
  | (_,kind,i) =>
    let j:=8 * x + i
    if j < o.L.t then flB C + (if kind=1 then 0 else 2 ^ C.pa) + posIdx C.p k j
    else spB C + spBefore C.p k + 2 * (j - o.L.t) + (kind - 1)
def clog2 (n:Nat):Nat:=if n≤1 then 0 else (n - 1).log2 + 1
def bsB (C:QCfg):Nat:=spB C + spBefore C.p (opens C.p).length
def sSpec (C:QCfg) (pl:Nat→Bool × Nat):BSpec :=
  ⟨2,4,(List.range 64).map BOut.bit,true,fun x => (sigIn C).hd + 9 + x,fun j x => bsB C + 64 * x + j,pl,
    64,by intros; omega⟩
def pwB (C:QCfg):Nat:=bsB C + 256
def powSpec (C:QCfg) (pl:Nat→Bool × Nat):BSpec :=
  ⟨clog2 (opens C.p).length,(opens C.p).length,[BOut.fld 0 (64 - C.p.grind) 0],true,
    fun x => ansLane C.p (((opens C.p).getD x default).pe - 1) + 2,fun _ x => pwB C + x,pl,0,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩
def lnOps (p:Params) (l:Nat):List (Nat × OpenInfo) :=
  ((List.range (opens p).length).map fun k => (k,(opens p).getD k default)).filter
    fun ko => decide (l < nLanes ko.2.L.height)
def nPosCls (C:QCfg):Nat:=((opens C.p).map fun o => nLanes o.L.height).foldl max 0
def addNew (a:List BOut) (u:BOut):List BOut:=if u∈a then a else a ++ [u]
def lnBits (p:Params) (l:Nat):Nat:=((lnOps p l).map fun ko => laneBits ko.2.L.height l).foldl max 0
def lnOuts (p:Params) (l:Nat):List BOut :=
  (List.range (lnBits p l)).map BOut.bit ++
    (lnOps p l).foldl (fun a ko => (laneFlds ko.2.L.height l).foldl (fun a e => addNew a e.1) a) []
def posRowsAux (u l:Nat):Nat→List (Nat × OpenInfo)→List (Nat × OpenInfo × Nat × Nat)
  | _,[] => []
  | b,(k,o) :: r =>
    (List.range (nRows o)).map (fun x => (k,o,x,b + x * (u - laneBits o.L.height l))) ++
      posRowsAux u l (b + nRows o * (u - laneBits o.L.height l)) r
def spTot (u l:Nat) (ops:List (Nat × OpenInfo)):Nat :=
  (ops.map fun ko => nRows ko.2 * (u - laneBits ko.2.L.height l)).sum
def nsB (C:QCfg):Nat:=pwB C + (opens C.p).length
def spBase (C:QCfg):Nat→Nat
  | 0 => nsB C
  | l + 1 => spBase C l + spTot (lnOuts C.p l).length l (lnOps C.p l)
def posRows (C:QCfg) (l:Nat):List (Nat × OpenInfo × Nat × Nat) :=
  posRowsAux (lnOuts C.p l).length l (spBase C l) (lnOps C.p l)
def posOc (C:QCfg) (l:Nat) (U:List BOut) (r:Nat × OpenInfo × Nat × Nat) (j:Nat):Nat :=
  match (laneOuts r.2.1.L.height l).find? (fun e => e.1 == U.getD j (.bit 0)) with
  | some e => posCell C r.1 r.2.1 r.2.2.1 e
  | none => r.2.2.2 + (j - laneBits r.2.1.L.height l)
theorem filter_range_lt : ∀ (n m:Nat),
    (List.range n).filter (fun z => decide (z < m))=List.range (min n m)
  | 0,m => by simp
  | n + 1,m => by
    rw [List.range_succ,List.filter_append,filter_range_lt n m]
    by_cases h:n < m
    · rw [show min (n + 1) m=min n m + 1 by (clear * - n m h; omega),List.range_succ,show min n m=n by (clear * - n m h; omega)]
      simp [h]
    · rw [show min (n + 1) m=min n m by (clear * - n m h; omega)]; simp [h]
theorem laneOuts_bits (H l:Nat) :
    ((List.range 64).filter (fun z => decide (64 * l + z < 8 * H))).map
      (fun z => ((BOut.bit z,0,64 * l + z):BOut × Nat × Nat)) =
      (List.range (laneBits H l)).map (fun z => ((BOut.bit z,0,64 * l + z):BOut × Nat × Nat)):=by
  have hf:(List.range 64).filter (fun z => decide (64 * l + z < 8 * H))=List.range (min 64 (8 * H - 64 * l)):=by
    rw [← filter_range_lt]
    congr 1; funext y; exact decide_eq_decide.mpr (by (clear * - l y H; omega))
  rw [hf]; rfl
theorem mem_posRowsAux (u l:Nat) :
    ∀ (b:Nat) (ops:List (Nat × OpenInfo)) {r:Nat × OpenInfo × Nat × Nat},r∈posRowsAux u l b ops →
      (r.1,r.2.1)∈ops∧r.2.2.1 < nRows r.2.1∧b≤r.2.2.2 ∧
        r.2.2.2 + (u - laneBits r.2.1.L.height l)≤b + spTot u l ops
  | b,[],r,h => by cases h
  | b,(k,o) :: ops,r,h => by
    simp only [posRowsAux,List.mem_append,List.mem_map,List.mem_range] at h
    simp only [spTot,List.map_cons,List.sum_cons] at *
    rcases h with ⟨x,hx,rfl⟩ | h
    · dsimp only
      refine ⟨List.mem_cons_self ..,hx,by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - b x u o l; omega)),?_⟩
      have:x * (u - laneBits o.L.height l) + (u - laneBits o.L.height l) ≤
          nRows o * (u - laneBits o.L.height l):=by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hx
      (clear * - this; omega)
    · obtain ⟨h1,h2,h3,h4⟩:=mem_posRowsAux u l _ ops h
      exact ⟨List.mem_cons_of_mem _ h1,h2,by (clear * - h3; omega),by unfold spTot at h4; (clear * - h4; omega)⟩
def lnShB (p:Params) (l:Nat):Bool:=(lnOps p l).all fun ko => padT ko.2.L.t % 8 == 0
def lnMin (p:Params) (l:Nat):Nat:=((lnOps p l).map fun ko => laneBits ko.2.L.height l).foldl min 64
def lnSh (p:Params) (l:Nat):Nat:=if lnShB p l then min (lnMin p l) (lnBits p l) else 0
theorem foldl_min_le_init : ∀ (L:List Nat) (a:Nat),L.foldl min a≤a
  | [],_ => le_refl _
  | b :: L,a => le_trans (foldl_min_le_init L (min a b)) (min_le_left a b)
theorem foldl_min_le : ∀ {L:List Nat} {x:Nat} (a:Nat),x∈L→L.foldl min a≤x
  | b :: L,x,a,h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_trans (foldl_min_le_init L _) (min_le_right a x)
    · exact foldl_min_le (L:=L) (min a b) h
theorem find?_bit {H l j:Nat} (hj:j < laneBits H l) :
    (laneOuts H l).find? (fun e => e.1 == BOut.bit j)=some (.bit j,0,64 * l + j):=by
  have hm:((BOut.bit j,0,64 * l + j):BOut × Nat × Nat)∈laneOuts H l:=by
    unfold laneOuts; rw [laneOuts_bits]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  cases hf:(laneOuts H l).find? (fun e => e.1 == BOut.bit j) with
  | none => exact absurd (List.find?_eq_none.mp hf _ hm) (by simp)
  | some e =>
    have he:=List.mem_of_find?_eq_some hf
    have hp:=List.find?_some hf
    simp only [beq_iff_eq] at hp
    unfold laneOuts at he; rw [laneOuts_bits,List.mem_append] at he
    rcases he with he | he
    · obtain ⟨z,-,rfl⟩:=List.mem_map.mp he
      simp only [BOut.bit.injEq] at hp; subst hp; rfl
    · exfalso
      obtain ⟨i,-,he⟩:=List.mem_flatMap.mp he
      rw [List.mem_append] at he
      rcases he with he | he <;> split at he <;> simp only [List.mem_singleton,List.not_mem_nil] at he <;>
        (subst he; simp at hp)
theorem posOc_bit (C:QCfg) (l:Nat) {r:Nat × OpenInfo × Nat × Nat} (hx:r.2.2.1 < nRows r.2.1)
    (hpad:padT r.2.1.L.t % 8=0) {j:Nat} (hj:j < laneBits r.2.1.L.height l)
    (hU:(lnOuts C.p l).getD j (.bit 0) = .bit j) :
    posOc C l (lnOuts C.p l) r j=bitBase C.p (lay C) r.1 + r.2.1.L.height * (8 * r.2.2.1) + 64 * l + j:=by
  unfold posOc
  rw [hU,find?_bit hj]
  have hn:64 * l + j < 8 * r.2.1.L.height:=by unfold laneBits at hj; (clear * - hj; omega)
  have hH:0 < r.2.1.L.height:=by (clear * - hn; omega)
  have hq:(64 * l + j) / r.2.1.L.height < 8:=(Nat.div_lt_iff_lt_mul hH).mpr (by (clear * - hn; omega))
  have hr:=Nat.div_add_mod (64 * l + j) r.2.1.L.height
  unfold nRows at hx
  simp only [posCell]
  rw [if_pos (by (clear * - hx hpad hq; omega)),Nat.mul_add]
  (clear * - hr; omega)
theorem lnOuts_bit {p:Params} {l j:Nat} (hj:j < lnBits p l):(lnOuts p l).getD j (.bit 0) = .bit j:=by
  unfold lnOuts
  rw [List.getD_append _ _ _ _ (by simpa using hj)]
  simp [hj]
attribute [local irreducible] Lvm.schedule in
theorem posOc_sh (C:QCfg) (l:Nat) : ∀ j < lnSh C.p l,∀ y < (posRows C l).length,
    posOc C l (lnOuts C.p l) ((posRows C l).getD y default) j =
      posOc C l (lnOuts C.p l) ((posRows C l).getD y default) 0 + j:=by
  intro j hj y hy
  unfold lnSh at hj
  split at hj
  · rename_i hB
    have hr:(posRows C l).getD y default∈posRows C l:=by
      rw [List.getD_eq_getElem _ _ hy]; exact List.getElem_mem hy
    obtain ⟨hko,hx,-,-⟩:=mem_posRowsAux _ l _ _ (show _∈posRowsAux _ l _ _ from hr)
    have h:=List.all_eq_true.mp hB _ hko
    simp only [beq_iff_eq] at h
    have hm:lnMin C.p l≤laneBits ((posRows C l).getD y default).2.1.L.height l :=
      foldl_min_le 64 (List.mem_map.mpr ⟨_,hko,rfl⟩)
    rw [posOc_bit C l hx h (by (clear * - hj hm; omega)) (lnOuts_bit (by (clear * - hj; omega))),posOc_bit C l hx h (by (clear * - hj hm; omega)) (lnOuts_bit (by (clear * - hj; omega)))]
    (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)
  · (clear * - hj; omega)
def posSpec (C:QCfg) (bpl:Nat→Nat→Bool × Nat) (l:Nat):BSpec :=
  let U:=lnOuts C.p l
  let R:=posRows C l
  ⟨clog2 R.length,R.length,U,true,fun y => ansLane C.p ((R.getD y default).2.1.pe + (R.getD y default).2.2.1) + l,
    fun j y => posOc C l U (R.getD y default) j,bpl l,lnSh C.p l,posOc_sh C l⟩
def posSpecs (C:QCfg) (bpl:Nat→Nat→Bool × Nat):List BSpec :=
  (List.range (nPosCls C)).map (posSpec C bpl)
section
variable (C:QCfg) (bpl:Nat→Nat→Bool × Nat) (l:Nat)
attribute [local irreducible] Lvm.schedule in
theorem posSpec_τ:(posSpec C bpl l).τ=clog2 (posRows C l).length:=rfl
attribute [local irreducible] Lvm.schedule in
theorem posSpec_n:(posSpec C bpl l).n=(posRows C l).length:=rfl
theorem posSpec_outs:(posSpec C bpl l).outs=lnOuts C.p l:=rfl
theorem posSpec_rd:(posSpec C bpl l).rd=true:=rfl
theorem posSpec_wc (y:Nat):(posSpec C bpl l).wc y =
    ansLane C.p (((posRows C l).getD y default).2.1.pe + ((posRows C l).getD y default).2.2.1) + l:=rfl
theorem posSpec_oc (j y:Nat):(posSpec C bpl l).oc j y=posOc C l (lnOuts C.p l) ((posRows C l).getD y default) j:=by
  dsimp only [posSpec]
theorem posSpec_pl:(posSpec C bpl l).pl=bpl l:=rfl
end
def spEnd (C:QCfg):Nat:=spBase C (nPosCls C)
end Lvm.QAsm
