import SpeedLanes3

namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
open private Packed674.Columns14.runCarryTables from SpeedLanes2
open private Packed674.Columns14.compactTile Packed674.Columns14.compactWeight
  Packed674.Columns14.compactTiles Packed674.Columns14.compactWeights
  Packed674.Columns14.pairedGather Packed674.Columns14.pairedTailWeight
  Packed674.Columns14.tileCache Packed674.Columns14.pairsOK from SpeedLanes3
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

-- Store a whole lane in one slot. Both triples of coefficient factors are
-- shared by all 150 reads of a conjugate, with only the lane parity varying.
private structure Triple where
  are : UInt64
  aim : UInt64
  amix : UInt64
  areversedRe : UInt64
  areversedIm : UInt64
  areversedMix : UInt64
  bre : UInt64
  bim : UInt64
  bmix : UInt64
  breversedRe : UInt64
  breversedIm : UInt64
  breversedMix : UInt64
  cre : UInt64
  cim : UInt64
  cmix : UInt64
  creversedRe : UInt64
  creversedIm : UInt64
  creversedMix : UInt64

@[inline] private def Triple.a (x : Triple) : GatherFactor :=
  ⟨x.are, x.aim, x.amix, x.areversedRe, x.areversedIm, x.areversedMix⟩

@[inline] private def Triple.b (x : Triple) : GatherFactor :=
  ⟨x.bre, x.bim, x.bmix, x.breversedRe, x.breversedIm, x.breversedMix⟩

@[inline] private def Triple.c (x : Triple) : GatherFactor :=
  ⟨x.cre, x.cim, x.cmix, x.creversedRe, x.creversedIm, x.creversedMix⟩

private def prepareTriple (row : Pages) : Triple :=
  let a := prepareGatherFactor (row 0)
  let b := prepareGatherFactor (row 1)
  let c := prepareGatherFactor (row 2)
  ⟨a.re, a.im, a.mix, a.reversedRe, a.reversedIm, a.reversedMix,
   b.re, b.im, b.mix, b.reversedRe, b.reversedIm, b.reversedMix,
   c.re, c.im, c.mix, c.reversedRe, c.reversedIm, c.reversedMix⟩

-- Only the four residue classes of the sum are required. Delay the
-- masks until all three products in a lane have been accumulated.
@[inline] private def merge (a b c d : UInt64) : UInt64 :=
  ((a &&& 0x1111111111111111) ||| (b &&& 0x2222222222222222) |||
   (c &&& 0x4444444444444444) ||| (d &&& 0x8888888888888888))

private theorem merge_add (a b c d e f g h : UInt64) :
    merge (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) =
      merge a b c d ^^^ merge e f g h := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let m := fun (x : UInt64) (n : Nat) => x.toBitVec.getLsbD n
  have one : ∀ j : Fin 64,
    (m 0x2222222222222222 j.val = false ∧ m 0x4444444444444444 j.val = false ∧ m 0x8888888888888888 j.val = false) ∨
    (m 0x1111111111111111 j.val = false ∧ m 0x4444444444444444 j.val = false ∧ m 0x8888888888888888 j.val = false) ∨
    (m 0x1111111111111111 j.val = false ∧ m 0x2222222222222222 j.val = false ∧ m 0x8888888888888888 j.val = false) ∨
    (m 0x1111111111111111 j.val = false ∧ m 0x2222222222222222 j.val = false ∧ m 0x4444444444444444 j.val = false) := by decide +kernel
  simp only [merge,UInt64.toBitVec_and,UInt64.toBitVec_or,UInt64.toBitVec_xor,
    BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_xor]
  specialize one ⟨i,hi⟩
  dsimp only [m] at one
  rcases one with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
    simp only [h₁,h₂,h₃,Bool.and_false,Bool.or_false,Bool.false_or] <;>
    grind

@[inline] private def residue0 (x y : UInt64) :=
  ((x &&& 0x1111111111111111) * (y &&& 0x1111111111111111)) ^^^
  ((x &&& 0x2222222222222222) * (y &&& 0x8888888888888888)) ^^^
  ((x &&& 0x4444444444444444) * (y &&& 0x4444444444444444)) ^^^
  ((x &&& 0x8888888888888888) * (y &&& 0x2222222222222222))

@[inline] private def residue1 (x y : UInt64) :=
  ((x &&& 0x1111111111111111) * (y &&& 0x2222222222222222)) ^^^
  ((x &&& 0x2222222222222222) * (y &&& 0x1111111111111111)) ^^^
  ((x &&& 0x4444444444444444) * (y &&& 0x8888888888888888)) ^^^
  ((x &&& 0x8888888888888888) * (y &&& 0x4444444444444444))

@[inline] private def residue2 (x y : UInt64) :=
  ((x &&& 0x1111111111111111) * (y &&& 0x4444444444444444)) ^^^
  ((x &&& 0x2222222222222222) * (y &&& 0x2222222222222222)) ^^^
  ((x &&& 0x4444444444444444) * (y &&& 0x1111111111111111)) ^^^
  ((x &&& 0x8888888888888888) * (y &&& 0x8888888888888888))

@[inline] private def residue3 (x y : UInt64) :=
  ((x &&& 0x1111111111111111) * (y &&& 0x8888888888888888)) ^^^
  ((x &&& 0x2222222222222222) * (y &&& 0x4444444444444444)) ^^^
  ((x &&& 0x4444444444444444) * (y &&& 0x2222222222222222)) ^^^
  ((x &&& 0x8888888888888888) * (y &&& 0x1111111111111111))

@[inline] private def groupedMul (a b c d e f : UInt64) :=
  merge
    (residue0 a b ^^^ residue0 c d ^^^ residue0 e f)
    (residue1 a b ^^^ residue1 c d ^^^ residue1 e f)
    (residue2 a b ^^^ residue2 c d ^^^ residue2 e f)
    (residue3 a b ^^^ residue3 c d ^^^ residue3 e f)

@[inline] private def tripleDot (x y : @& Triple) : FE2 :=
  U6.fin ⟨groupedMul x.are y.are x.bre y.bre x.cre y.cre,
    groupedMul x.aim y.aim x.bim y.bim x.cim y.cim,
    groupedMul x.amix y.amix x.bmix y.bmix x.cmix y.cmix,
    groupedMul x.areversedRe y.areversedRe x.breversedRe y.breversedRe x.creversedRe y.creversedRe,
    groupedMul x.areversedIm y.areversedIm x.breversedIm y.breversedIm x.creversedIm y.creversedIm,
    groupedMul x.areversedMix y.areversedMix x.breversedMix y.breversedMix x.creversedMix y.creversedMix⟩

private theorem tripleDot_eq (x y : Pages) :
    tripleDot (prepareTriple x) (prepareTriple y) = ∑ i ∈ range 3, x i * y i := by
  simp only [tripleDot,groupedMul,merge_add]
  change ((multiplyGatherFactors (prepareGatherFactor (x 0)) (prepareGatherFactor (y 0))).add
    (multiplyGatherFactors (prepareGatherFactor (x 1)) (prepareGatherFactor (y 1))) |>.add
    (multiplyGatherFactors (prepareGatherFactor (x 2)) (prepareGatherFactor (y 2)))).fin = _
  simp [fin_add,multiplyGatherFactors_eq,fin_m2U_eq,sum_range_succ]

private def rows3 (tile : Pages) : Array Triple :=
  Array.ofFn fun l : Fin 150 => prepareTriple (Packed674.Columns14.compactTile tile l.val)

private def w3 (w : Pages) (f : FE2) (parity : Nat) : Triple :=
  prepareTriple (Packed674.Columns14.compactWeight w f parity)

attribute [local irreducible] tripleDot prepareTriple dotGFArr rows3 w3

private theorem grouped_eq (tile w : Pages) (f : FE2) (l : Nat) (hl : l < 150) :
    tripleDot (if l%2 = 0 then w3 w f 0 else w3 w f 1)
      ((rows3 tile)[l]'(by simpa only [rows3,Array.size_ofFn] using hl)) =
    dotGFArr (Packed674.Columns14.compactWeights w f) (Packed674.Columns14.compactTiles tile)
      (3*(l%2)) (3*l) 3 := by
  have hw : (if l%2 = 0 then w3 w f 0 else w3 w f 1) = w3 w f (l%2) := by
    rcases Nat.mod_two_eq_zero_or_one l with h|h <;> simp [h]
  rw [hw]
  simp only [w3,rows3,Array.getElem_ofFn,tripleDot_eq]
  rw [Packed674.Columns14.compactWeights,
    Packed674.Columns14.compactTiles,gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [show (3*(l%2)+i)/3=l%2 by omega,show (3*(l%2)+i)%3=i by omega,
      show (3*l+i)/3=l by omega,show (3*l+i)%3=i by omega]

-- These two tiny equality kernels occur at every endpoint. The lower half
-- of each split equals the old weight plus its upper-half contribution.
private def tinyKernel (p : List FE2) : Array FE2 :=
  match p with
  | [x,y] =>
    let z := m2B x y
    #[1+x+y+z,x+z,y+z,z]
  | [x,y,t] =>
    let z := m2B x y
    let a := 1+x+y+z
    let b := x+z
    let c := y+z
    let a' := m2B a t
    let b' := m2B b t
    let c' := m2B c t
    let d' := m2B z t
    #[a+a',b+b',c+c',z+d',a',b',c',d']
  | _ => eqKernelAFB p

private theorem tinyKernel_eq (p : List FE2) : tinyKernel p = eqKernelAFB p := by
  match p with
  | [x,y] =>
    simp [tinyKernel,eqKernelAFB_eq,eqKernelAF,m2B_mul]
    ring_nf
    simp
  | [x,y,t] =>
    simp [tinyKernel,eqKernelAFB_eq,eqKernelAF,m2B_mul]
    ring_nf
    simp
  | [] | [_] | _::_::_::_::_ => rfl

private def smallTable (p : List FE2) : Built Pages :=
  if p.length ≤ 7 then
    let a := tinyKernel p
    let n := 2^p.length
    ⟨fun i => a.getD (i%n) 0⟩
  else ⟨eqAtFB p⟩

private theorem smallTable_eq (p : List FE2) : smallTable p = eqTable p := by
  simp only [smallTable,tinyKernel_eq,eqTable]

private def groupedGather (f : FE2) (top : Pages) (tiles : Array Triple)
    (r lo : List FE2) (ctx : DotContext) : Built Pages :=
  let p := r.drop 7
  if 2 ≤ p.length then
    let u := (smallTable (p.take 2)).read
    let v := (smallTable (p.drop 2)).read
    let common := m2B (digitPair 7 r lo) (sumRangeFE2 4 fun j => m2B (u j) (top j))
    let rep := Packed674.Columns14.pairedTailWeight u v
    let last := m2B (m2B rep (ctx.low 127)) (top 3)
    let w := fun j =>
      let z := m2B common (v j)
      if j = 4 then z + last else z
    let even := w3 w f 0
    let odd := w3 w f 1
    ⟨fun l => if h : l < tiles.size then
      tripleDot (if l%2 = 0 then even else odd) tiles[l]
      else stateRuns r lo ctx l⟩
  else gather14 r lo ctx (prepareGather 3000 ctx.page)

open private Packed674.Unified.Terminal.Grid.Tables.blend
  Packed674.Unified.Terminal.Grid.Tables.laneContract from SparsePack023

/-- Keep the two parity weights and table as data until the consumer reads
a lane. The general evaluator is retained for all exceptional positions. -/
private inductive LaneState where
  | plain (read : Pages)
  | rows (tiles : Array Triple) (even odd : Triple) (rest : Pages)

private def stagedRead (s : LaneState) (i : Nat) : FE2 :=
  match s with
  | .plain read => read i
  | .rows tiles even odd rest =>
    if h : i < tiles.size then
      tripleDot (if i%2 = 0 then even else odd) tiles[i]
    else rest i

private def stagedGather (f : FE2) (top : Pages) (tiles : Array Triple)
    (r lo : List FE2) (ctx : DotContext) : LaneState :=
  let p := r.drop 7
  if 2 ≤ p.length then
    let u := (smallTable (p.take 2)).read
    let v := (smallTable (p.drop 2)).read
    let common := m2B (digitPair 7 r lo) (sumRangeFE2 4 fun j => m2B (u j) (top j))
    let rep := Packed674.Columns14.pairedTailWeight u v
    let last := m2B (m2B rep (ctx.low 127)) (top 3)
    let w := fun j =>
      let z := m2B common (v j)
      if j = 4 then z + last else z
    let even := w3 w f 0
    let odd := w3 w f 1
    .rows tiles even odd (stateRuns r lo ctx)
  else .plain (gather14 r lo ctx (prepareGather 3000 ctx.page)).read

private theorem stagedRead_eq (f : FE2) (top : Pages) (tiles : Array Triple)
    (r lo : List FE2) (ctx : DotContext) :
    stagedRead (stagedGather f top tiles r lo ctx) = (groupedGather f top tiles r lo ctx).read := by
  unfold stagedGather groupedGather
  dsimp only
  split <;> rfl

private def segmentTerm (s : LaneState) (first : Option Pages) (w : Array GatherFactor)
    (base : Nat) : Nat → U6 := fun j =>
  let eval := match first with
    | none => stagedRead s
    | some bottom => fun l => if l < 25 then bottom l else stagedRead s (l-25)
  multiplyGatherFactors (w.getD j gf0) (prepareGatherFactor (eval (j+base)))

/-- With both ranges validated, consume the stored pair and its triple in
the same loop. Keep all six original unreduced accumulators in registers. -/
private def rowLoop (w : @& Array GatherFactor) (ts : @& Array Triple) (even odd : @& Triple)
    (i j n : USize) (hw : i.toNat+n.toNat ≤ w.size) (ht : j.toNat+n.toNat ≤ ts.size)
    (lw : w.size < 1073741824) (lt : ts.size < 1073741824)
    (l0 l1 lm h0 h1 hm : UInt64) : FE2 :=
  if hz : n == 0 then U6.fin ⟨l0,l1,lm,h0,h1,hm⟩
  else
    have hn : 1 ≤ n.toNat := by
      by_contra hn; exact hz (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have hi : (i+1).toNat = i.toNat+1 := usize_toNat_add_one i (by omega)
    have hj : (j+1).toNat = j.toNat+1 := usize_toNat_add_one j (by omega)
    have hr : (n-1).toNat = n.toNat-1 := usize_toNat_sub_one n hn
    let a := w.uget i (by omega)
    let t := ts.uget j (by omega)
    let z := tripleDot (if j % (USize.ofNat 2) == 0 then even else odd) t
    let u := multiplyGatherFactors a (prepareGatherFactor z)
    rowLoop w ts even odd (i+1) (j+1) (n-1) (by omega) (by omega) lw lt
      (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
termination_by n.toNat

private theorem rowLoop_eq (w : Array GatherFactor) (ts : Array Triple) (even odd : Triple)
    (lw : w.size < 1073741824) (lt : ts.size < 1073741824)
    (f : Nat → U6) (stop : Nat) :
    ∀ (d : Nat) (i j n : USize)
      (hw : i.toNat+n.toNat ≤ w.size) (ht : j.toNat+n.toNat ≤ ts.size)
      (hs : i.toNat+n.toNat = stop)
      (_valid : ∀ e (_he : e < n.toNat), f (i.toNat+e) =
        multiplyGatherFactors (w[i.toNat+e]'(by omega)) (prepareGatherFactor
          (tripleDot (if (j.toNat+e)%2 = 0 then even else odd) (ts[j.toNat+e]'(by omega)))))
      (l0 l1 lm h0 h1 hm : UInt64), n.toNat = d →
      rowLoop w ts even odd i j n hw ht lw lt l0 l1 lm h0 h1 hm =
        (goSumU f i.toNat stop l0 l1 lm h0 h1 hm).fin := by
  intro d
  induction d with
  | zero =>
    intro i j n hw ht hs _ l0 l1 lm h0 h1 hm hd
    have hz : (n == 0) = true := beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero,hd]))
    rw [rowLoop, dite_eq_left hz, goSumU, ite_eq_right (by omega)]
  | succ d ih =>
    intro i j n hw ht hs valid l0 l1 lm h0 h1 hm hd
    have hz : ¬(n == 0) = true := by
      intro h
      have he := USize.toNat_inj.mpr (beq_iff_eq.mp h)
      rw [USize.toNat_zero] at he
      omega
    have hi : (i+1).toNat = i.toNat+1 := usize_toNat_add_one i (by omega)
    have hj : (j+1).toNat = j.toNat+1 := usize_toNat_add_one j (by omega)
    have hr : (n-1).toNat = n.toNat-1 := usize_toNat_sub_one n (by omega)
    have hp : (j % (USize.ofNat 2) == 0) = true ↔ j.toNat%2 = 0 := by
      rw [beq_iff_eq,← USize.toNat_inj,USize.toNat_mod,USize.toNat_zero,
        usize_toNat_ofNat_lt 2 (by decide)]
    have now := valid 0 (by omega)
    simp only [Nat.add_zero] at now
    rw [rowLoop,dite_eq_right hz,goSumU,ite_eq_left (show i.toNat < stop by omega)]
    dsimp only [Array.uget]
    simp only [hp,now]
    rw [ih (i+1) (j+1) (n-1) (by omega) (by omega) (by omega) (by
      intro e he
      simpa only [hi,hj,Nat.add_assoc] using valid (1+e) (by omega)) _ _ _ _ _ _ (by omega), hi]

private def rowStart (w : @& Array GatherFactor) (ts : @& Array Triple) (even odd : @& Triple)
    (off : Nat) (hw : 25 ≤ w.size) (ht : off+25 ≤ ts.size)
    (lw : w.size < 1073741824) (lt : ts.size < 1073741824) : FE2 :=
  let j := USize.ofNat off
  let n := USize.ofNat 25
  have hj : j.toNat = off := usize_toNat_ofNat_lt off (by omega)
  have hn : n.toNat = 25 := usize_toNat_ofNat_lt 25 (by decide)
  rowLoop w ts even odd 0 j n (by rw [USize.toNat_zero]; omega) (by omega) lw lt 0 0 0 0 0 0

private theorem rowStart_eq (w : Array GatherFactor) (ts : Array Triple) (even odd : Triple)
    (off : Nat) (hw : 25 ≤ w.size) (ht : off+25 ≤ ts.size)
    (lw : w.size < 1073741824) (lt : ts.size < 1073741824) (f : Nat → U6)
    (valid : ∀ e (_he : e < 25), f e =
      multiplyGatherFactors (w[e]'(by omega)) (prepareGatherFactor
        (tripleDot (if (off+e)%2 = 0 then even else odd) (ts[off+e]'(by omega))))) :
    rowStart w ts even odd off hw ht lw lt = sumU f 0 25 := by
  have hj : (USize.ofNat off).toNat = off := usize_toNat_ofNat_lt off (by omega)
  have hn : (USize.ofNat 25).toNat = 25 := usize_toNat_ofNat_lt 25 (by decide)
  unfold rowStart sumU
  dsimp only
  rw [rowLoop_eq w ts even odd lw lt f 25 25 0 (USize.ofNat off) (USize.ofNat 25)
    (by rw [USize.toNat_zero,hn]; omega) (by omega) (by rw [USize.toNat_zero,hn])
    (by intro e he; simpa only [USize.toNat_zero,Nat.zero_add,hj] using valid e (by omega))
    0 0 0 0 0 0 hn,USize.toNat_zero]

private def segment (state : @& LaneState) (first : @& Option Pages) (w : @& Array GatherFactor)
    (base : Nat) : FE2 :=
  match state with
  | .plain _ => sumU (segmentTerm state first w base) 0 25
  | .rows ts even odd _ =>
    let off := if first.isSome then base-25 else base
    if h : (first.isSome = false ∨ 25 ≤ base) ∧ 25 ≤ w.size ∧ off+25 ≤ ts.size ∧
        w.size < 1073741824 ∧ ts.size < 1073741824 then
      rowStart w ts even odd off h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    else sumU (segmentTerm state first w base) 0 25

private theorem segment_eq (state : LaneState) (first : Option Pages) (w : Array GatherFactor)
    (base : Nat) : segment state first w base = sumU (segmentTerm state first w base) 0 25 := by
  cases state with
  | plain => rfl
  | rows ts even odd rest =>
    cases first with
    | none =>
      simp only [segment,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      split
      · rename_i h
        apply rowStart_eq
        intro e he
        have hw : e < w.size := by omega
        have read : w.getD e gf0 = w[e] := by simp [Array.getD_eq_getD_getElem?,hw]
        simp only [segmentTerm,read,stagedRead,show e+base = base+e by omega,
          dite_eq_left (show base+e < ts.size by omega)]
      · rfl
    | some bottom =>
      simp only [segment,Option.isSome_some,Bool.true_eq_false,false_or,↓reduceIte]
      split
      · rename_i h
        apply rowStart_eq
        intro e he
        have hw : e < w.size := by omega
        have read : w.getD e gf0 = w[e] := by simp [Array.getD_eq_getD_getElem?,hw]
        simp only [segmentTerm,read,ite_eq_right (show ¬e+base < 25 by omega),stagedRead,
          show e+base-25 = base-25+e by omega,dite_eq_left (show base-25+e < ts.size by omega)]
      · rfl

private def stagedLanes (col : LaneRow) (lo : List FE2) (state : LaneState)
    (first : Option Pages) : FE2 :=
  let a := eqAtFB (lo.take 1) 0
  let b := eqAtFB (lo.take 1) 1
  let complement := decide (a = 1+b)
  let w := prepareGather 25 fun l => Packed674.Unified.Terminal.Grid.Tables.blend complement a b (col.left.getD l 0) (col.right.getD l 0)
  sumRangeFE2 6 fun seg => m2B (col.seg.getD seg 0)
    (segment state first w (25*seg))

private theorem stagedLanes_eq (col : LaneRow) (lo : List FE2) (state : LaneState)
    (first : Option Pages) :
    stagedLanes col lo state first = Tables.lanes col lo (stagedRead state) first := by
  cases first <;> simp only [stagedLanes,segment_eq] <;> rfl

private theorem groupedGather_eq (f : FE2) (top tile : Pages) (r lo : List FE2) (ctx : DotContext) :
    groupedGather f top (rows3 tile) r lo ctx =
      Packed674.Columns14.pairedGather f top (Packed674.Columns14.compactTiles tile) r lo ctx := by
  unfold groupedGather Packed674.Columns14.pairedGather
  simp only [smallTable_eq]
  split
  · refine congrArg (fun q : Pages => (⟨q⟩ : Built Pages)) ?_
    funext l
    have size : (rows3 tile).size = 150 := by rw [rows3, Array.size_ofFn]
    by_cases h : l < 150
    · rw [dite_eq_left (show l < (rows3 tile).size by omega),ite_eq_left h]
      exact grouped_eq tile _ f l h
    · rw [dite_eq_right (show ¬ l < (rows3 tile).size by omega),ite_eq_right h]
  · rfl

def fastFactorWith4 (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals p : Array FE2) : FE2 :=
  let tile := (Packed674.Columns14.tileCache (tileWeight ls vals)).read
  let f := sumRangeFE2 8 (fun j => ls (2*j))
  if Packed674.Columns14.pairsOK tile f then
    let ctx : DotContext := ⟨(eqTable lo.tail).read,fun j => p.getD (j%8192) 0⟩
    if (List.range 150).all (fun l => ctx.page (20*l+19) == m2B (top 3) (tile (5*l+4))) then
      let tiles := rows3 tile
      Packed674.Columns14.runCarryTables r t lo ctx fun u v =>
        ((groupedGather f top tiles u lo.tail ctx).read, (groupedGather f top tiles v lo.tail ctx).read)
    else factorWith r t lo ls top vals p
  else fastFactorWith2 r t lo ls top vals p

theorem fastFactorWith4_eq (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals p : Array FE2) :
    fastFactorWith4 r t lo ls top vals p = factorWith r t lo ls top vals p := by
  rw [← fastFactorWith3_eq]
  simp only [fastFactorWith4,fastFactorWith3,groupedGather_eq]

end Packed674.Columns14
