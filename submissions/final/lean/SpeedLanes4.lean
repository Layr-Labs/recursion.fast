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

@[inline] private def prepareTriple (row : Pages) : Triple :=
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

private def tripleDot (x y : @& Triple) : FE2 :=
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
    let n := 1 <<< p.length
    ⟨fun i => a.getD (i%n) 0⟩
  else ⟨eqAtFB p⟩

private theorem smallTable_eq (p : List FE2) : smallTable p = eqTable p := by
  simp only [smallTable,tinyKernel_eq,eqTable,Nat.one_shiftLeft]

-- Adjacent parity classes reuse the same five inputs. Keep each product
-- in a local binding rather than calling the weight function twice.
@[inline] private def weightPair (w : Pages) (f : FE2) : Triple × Triple :=
  let a := w 0
  let b := w 1
  let c := w 2
  let d := w 3
  let e := w 4
  let blend := fun x y => y + m2B (x-y) f
  let even := prepareTriple (fun i => if i = 0 then blend a b else if i = 1 then blend c d else e)
  let odd := prepareTriple (fun i => if i = 0 then blend b c else if i = 1 then blend d e else a)
  (even,odd)

private theorem weightPair_eq (w : Pages) (f : FE2) :
    weightPair w f = (w3 w f 0, w3 w f 1) := by
  unfold weightPair w3 prepareTriple
  rfl

-- Keep the compiled block table outside the closure called for each
-- weight. Otherwise the compiler recomputes the whole table five times.
@[noinline] private def blockWeights (v : Pages) (common last f : FE2) :=
  weightPair (fun j =>
    let z := m2B common (v j)
    if j = 4 then z + last else z) f

private def groupedGather (f : FE2) (top : Pages) (tiles : Array Triple)
    (r lo : List FE2) (ctx : DotContext) : Built Pages :=
  let p := r.drop 7
  if 2 ≤ p.length then
    let u := (smallTable (p.take 2)).read
    let v := (smallTable (p.drop 2)).read
    let common := m2B (digitPair 7 r lo) (sumRangeFE2 4 fun j => m2B (u j) (top j))
    let rep := Packed674.Columns14.pairedTailWeight u v
    let last := m2B (m2B rep (ctx.low 127)) (top 3)
    let weights := blockWeights v common last f
    ⟨fun l => if h : l < tiles.size then
      tripleDot (if l%2 = 0 then weights.1 else weights.2) tiles[l]
      else stateRuns r lo ctx l⟩
  else gather14 r lo ctx (prepareGather 3000 ctx.page)

private theorem groupedGather_eq (f : FE2) (top tile : Pages) (r lo : List FE2) (ctx : DotContext) :
    groupedGather f top (rows3 tile) r lo ctx =
      Packed674.Columns14.pairedGather f top (Packed674.Columns14.compactTiles tile) r lo ctx := by
  unfold groupedGather Packed674.Columns14.pairedGather
  simp only [smallTable_eq,blockWeights,weightPair_eq]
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
