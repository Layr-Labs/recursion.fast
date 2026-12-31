import LoweredDot

namespace Packed674.Columns14.Internal.Lowered
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement ScalarRank
set_option autoImplicit false
set_option maxHeartbeats 500000

-- Lower the fixed permutation to a pair of operand indices per live tile.
private def tileCode (r : Array (Option Nat)) := r.map fun o =>
  o.map fun t => (lane t,band t)

private def readTile (ops : Array (Option (Nat × Nat))) (ls : Pages) (vals : Array FE2) (j : Nat) :=
  match ops.getD j none with
  | none => 0
  | some (l,b) => m2B (ls l) (vals.getD b 0)

def tileAt := readTile (tileCode routes)

private theorem readTile_eq (r : Array (Option Nat)) (ls : Pages) (vals : Array FE2) :
    readTile (tileCode r) ls vals = tileWeightAt r ls vals := by
  funext j
  simp only [readTile,tileCode,tileWeightAt,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases r[j]? with
  | none => rfl
  | some o => cases o <;> simp [m2B_mul]

theorem tileAt_eq (ls : Pages) (vals : Array FE2) : tileAt ls vals = tileWeight ls vals :=
  readTile_eq routes ls vals

-- Keep only one weight per tile. The same three high windows serve
-- all four conjugate passes.
def pack (p : Pages) : Built Window :=
  let x := raw p 0 544
  let y := raw p 1536 160
  let z := raw p 2048 68
  ⟨fun a n =>
    if a = 0 ∧ n = 544 then x
    else if a = 1536 ∧ n = 160 then y
    else if a = 2048 ∧ n = 68 then z
    else raw p a n⟩

theorem pack_eq (p : Pages) : (pack p).read = raw p := by
  funext a n
  simp only [pack]
  split_ifs with h h h <;> first | rw [h.1,h.2] | rfl

def windows4 (cache : Window) (q : List FE2) (ls top : Pages) (vals : Array FE2)
    (pageAt : Pages) : Built (Nat → Nat → Nat → FE2) :=
  let u := (eqTable (q.take 2)).read
  let common := sumRangeFE2 4 (fun i => m2B (u i) (top i))
  ⟨fun a b n =>
    if 2 ≤ q.length ∧ a%4 = 0 ∧ b%4 = 0 ∧ n%4 = 0 ∧ b+n ≤ 8192 then
      ScalarRank.dot cache (tileAt ls vals) (a/4) (b/4) (n/4) * common
    else
      let v := (eqTable (q.take 7)).read
      let t := (eqTable (q.drop 7)).read
      ScalarRank.dot (raw (fun i => m2B (v i) (t (i/2^(q.take 7).length)))) pageAt a b n⟩

theorem windows4_eq (q : List FE2) (ls top : Pages) (vals : Array FE2) :
    (windows4 (pack (high q).read).read q ls top vals
      (fun i => (routedProducts routes ls top vals).getD (i%8192) 0)).read =
    ScalarRank.dot (raw (fun i => m2B ((eqTable (q.take 7)).read i)
      ((eqTable (q.drop 7)).read (i/2^(q.take 7).length))))
      (fun i => (routedProducts routes ls top vals).getD (i%8192) 0) := by
  funext a b n
  simp only [windows4,pack_eq,tileAt_eq]
  split
  · rename_i h
    have e := collapse q h.1 ls top vals (a/4) (b/4) (n/4) (by omega)
    rw [show 4*(a/4)=a by omega,show 4*(b/4)=b by omega,show 4*(n/4)=n by omega] at e
    exact e
  · rfl

def wireEval (window : Nat → Nat → Nat → FE2) (r lo : List FE2) (ctx : DotContext) (u v t : Pages) : FE2 :=
  let n := 2^(r.take 7).length
  let m := 2^((r.drop 7).take 7).length
  let upper := fun i => m2B (v i) (t (i/m))
  let w := fun i => m2B (u i) (upper (i/n))
  let low := digitPair 7 r lo
  let cell := fun a b => m2B (w a) (m2B (ctx.low b) (ctx.page (b/128)))
  let run := fun a b len =>
    if a%128 = 0 ∧ b%128 = 0 then
      m2B low (window (a/128) (b/128) (len/128)) +
        sumRangeFE2 (len%128) (fun j => cell (a+(128*(len/128)+j)) (b+(128*(len/128)+j)))
    else sumRangeFE2 len fun i => cell (a+i) (b+i)
  let slot := fun i => eqAtFB r i * (Placement.address i).elim 0 (fun j => ctx.low j * ctx.page (j/128))
  run 0 (24*page) (17*page) +
  (run (48*page) (41*page) (5*page) +
  (run trY streamBase 34875 +
  (run sigY sigBase 597 +
  (Stripes.reads u ctx.low upper ctx.page n lo.length
    (sumRangeFE2 4 (fun i => slot (mdY+i)))))))

def wire (window : Nat → Nat → Nat → FE2) (o : Wire.FastResult) (ctx : DotContext) (lo : List FE2) :=
  if o.coeff = 0 then 0 else
    (1+betaFE2+lo.headD 0) * wireEval window o.ry lo.tail ctx (eqTable (o.ry.take 7)).read
      (eqTable ((o.ry.drop 7).take 7)).read (eqTable ((o.ry.drop 7).drop 7)).read

private theorem wire_raw (o : Wire.FastResult) (low p : Pages) (lo : List FE2) :
    wire (ScalarRank.dot (raw (fun i => m2B ((eqTable ((o.ry.drop 7).take 7)).read i)
      ((eqTable ((o.ry.drop 7).drop 7)).read (i/2^((o.ry.drop 7).take 7).length)))) p)
      o ⟨low,p⟩ lo = ScalarRank.scalar (ScalarRank.plan o).read o ⟨low,p⟩ lo := by
  simp only [ScalarRank.plan,ScalarRank.compose,ScalarRank.windows_eq]
  unfold wire ScalarRank.scalar wireEval ScalarRank.eval
  rfl

theorem wire_eq (o : Wire.FastResult) (ls top low : Pages) (vals : Array FE2) (lo : List FE2)
    (p : Pages) (hp : p = fun i => (routedProducts routes ls top vals).getD (i%8192) 0) :
    wire (windows4 (pack (high (o.ry.drop 7)).read).read (o.ry.drop 7) ls top vals p).read
      o ⟨low,p⟩ lo = ScalarRank.scalar (ScalarRank.plan o).read o ⟨low,p⟩ lo := by
  subst p
  rw [windows4_eq,wire_raw]

end Packed674.Columns14.Internal.Lowered
