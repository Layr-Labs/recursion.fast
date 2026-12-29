import SpeedLanes2

namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
open private Packed674.Columns14.mergedGather from SpeedLanes
open private Packed674.Columns14.runCarryTables from SpeedLanes2
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

-- The two adjacent members of a tile pair share every digit except the
-- lowest one. Test the common coefficient once, before the conjugate loop.
private def pairedAt (tile : Pages) (f : FE2) (j : Nat) :=
  tile j == m2B f (tile j + tile (j+1))

private def pairsOK (tile : Pages) (f : FE2) :=
  (List.range 150).all fun l =>
    let j := 5*l+l%2
    pairedAt tile f j && pairedAt tile f (j+2)

private def compactTile (tile : Pages) (l i : Nat) :=
  if i = 2 then tile (5*l+(if l%2 = 0 then 4 else 0))
  else
    let j := 5*l+l%2+2*i
    tile j + tile (j+1)

private def compactWeight (w : Pages) (f : FE2) (b i : Nat) :=
  if i = 2 then w (if b = 0 then 4 else 0)
  else
    let j := b+2*i
    let y := w (j+1)
    y + m2B (w j - y) f

private theorem combine (x y a b f : FE2) (hx : x = f * (x+y)) :
    (b+(a-b)*f)*(x+y) = a*x + b*y := by
  rw [add_mul, mul_assoc (a-b), ← hx]
  ring

private theorem compact_sum (w tile : Pages) (f : FE2) (l : Nat)
    (h : (pairedAt tile f (5*l+l%2) && pairedAt tile f (5*l+l%2+2)) = true) :
    (∑ i ∈ range 3, compactWeight w f (l%2) i * compactTile tile l i) =
      ∑ i ∈ range 5, w i * tile (5*l+i) := by
  simp only [Bool.and_eq_true,pairedAt,beq_iff_eq,m2B_mul] at h
  rcases Nat.mod_two_eq_zero_or_one l with e|e
  · simp [sum_range_succ, compactWeight, compactTile, e, m2B_mul] at h ⊢
    rw [combine _ _ _ _ _ h.1,combine _ _ _ _ _ h.2]
    abel
  · simp [sum_range_succ, compactWeight, compactTile, e, m2B_mul,Nat.add_assoc] at h ⊢
    rw [combine _ _ _ _ _ h.1,combine _ _ _ _ _ h.2]
    abel

private def compactTiles (tile : Pages) :=
  prepareGather 450 (fun j => compactTile tile (j/3) (j%3))

private def compactWeights (w : Pages) (f : FE2) :=
  prepareGather 6 (fun j => compactWeight w f (j/3) (j%3))

private theorem compact_dot (w tile : Pages) (f : FE2) (l : Nat) (hl : l < 150)
    (h : pairsOK tile f = true) :
    dotGFArr (compactWeights w f) (compactTiles tile) (3*(l%2)) (3*l) 3 =
      dotGFArr (prepareGather 5 w) (prepareGather 750 tile) 0 (5*l) 5 := by
  rw [compactWeights,compactTiles,gather_sum _ _ _ _ _ _ _ (by omega) (by omega),
    gather_sum _ _ _ _ _ _ _ (by decide) (by omega)]
  simp only [pairsOK,List.all_eq_true,List.mem_range] at h
  simp only [Nat.zero_add]
  rw [← compact_sum w tile f l (h l hl)]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [show (3*(l%2)+i)/3=l%2 by omega,show (3*(l%2)+i)%3=i by omega,
      show (3*l+i)/3=l by omega,show (3*l+i)%3=i by omega]

private def pairedTailWeight (u v : Pages) :=
  m2B (u 0 + u 1 + u 2 + u 3) (v 5 + v 6) + m2B (u 0) (v 7)

private theorem pairedTailWeight_eq (u v : Pages) :
    pairedTailWeight u v = sumRangeFE2 9 (fun j => m2B (u (j%4)) (v (5+j/4))) := by
  norm_num [pairedTailWeight, sumRangeFE2_eq, sum_range_succ, m2B_mul]
  ring

private def pairedGather (f : FE2) (top : Pages) (tiles : Array GatherFactor)
    (r lo : List FE2) (ctx : DotContext) : Built Pages :=
  let p := r.drop 7
  if 2 ≤ p.length then
    let u := (eqTable (p.take 2)).read
    let v := (eqTable (p.drop 2)).read
    let common := m2B (digitPair 7 r lo) (sumRangeFE2 4 fun j => m2B (u j) (top j))
    let rep := pairedTailWeight u v
    let last := m2B (m2B rep (ctx.low 127)) (top 3)
    let weights := compactWeights (fun j =>
      let w := m2B common (v j)
      if j = 4 then w + last else w) f
    ⟨fun l => if l < 150 then dotGFArr weights tiles (3*(l%2)) (3*l) 3 else stateRuns r lo ctx l⟩
  else gather14 r lo ctx (prepareGather 3000 ctx.page)

private theorem pairedGather_eq (f : FE2) (top tile : Pages) (r lo : List FE2)
    (ctx : DotContext) (h : pairsOK tile f = true) :
    pairedGather f top (compactTiles tile) r lo ctx =
      Packed674.Columns14.mergedGather top (prepareGather 750 tile) r lo ctx := by
  unfold pairedGather Packed674.Columns14.mergedGather
  dsimp only
  split
  · rw [digitPair_eq,pairedTailWeight_eq]
    congr 1
    funext l
    split
    · exact compact_dot _ tile f l (by assumption) h
    · rfl
  · rfl

private def tileCache (tile : Pages) : Built Pages :=
  let a := Array.ofFn fun i : Fin 750 => tile i.val
  ⟨fun i => if h : i < 750 then a[i]'(by simpa only [a,Array.size_ofFn] using h)
    else tile i⟩

private theorem tileCache_eq (tile : Pages) :
    (tileCache tile).read = tile := by
  funext i
  simp only [tileCache,Array.getElem_ofFn,dite_eq_ite,ite_self]

-- Summing the even entries marginalizes the other three lane digits.
-- If an arbitrary input lacks that structure, preserve the original path.
def fastFactorWith3 (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals p : Array FE2) : FE2 :=
  let tile := (tileCache (tileWeight ls vals)).read
  let f := sumRangeFE2 8 (fun j => ls (2*j))
  if pairsOK tile f then
    let ctx : DotContext := ⟨(eqTable lo.tail).read,fun j => p.getD (j%8192) 0⟩
    if (List.range 150).all (fun l => ctx.page (20*l+19) == m2B (top 3) (tile (5*l+4))) then
      let tiles := compactTiles tile
      Packed674.Columns14.runCarryTables r t lo ctx fun u v =>
        ((pairedGather f top tiles u lo.tail ctx).read, (pairedGather f top tiles v lo.tail ctx).read)
    else factorWith r t lo ls top vals p
  else fastFactorWith2 r t lo ls top vals p

theorem fastFactorWith3_eq (r : Packed674.Compact.Result) (t : Tables.Ready)
    (lo : List FE2) (ls top : Pages) (vals p : Array FE2) :
    fastFactorWith3 r t lo ls top vals p = factorWith r t lo ls top vals p := by
  rw [← fastFactorWith2_eq]
  simp only [fastFactorWith3,tileCache_eq]
  split
  · rename_i h
    simp only [fastFactorWith2,pairedGather_eq _ _ _ _ _ _ h]
  · rfl

end Packed674.Columns14
