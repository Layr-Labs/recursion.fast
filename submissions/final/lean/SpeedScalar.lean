import ColumnProjection

namespace Packed674.Columns14
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

namespace ScalarRank

abbrev Window := Nat → Nat → Array GatherFactor

def raw (upper : Pages) (a n : Nat) := prepareGather n (fun i => upper (a+i))

-- The wire point is fixed for all four conjugate passes. Prepare its
-- coefficients once, and reduce each aligned inner product just once.
def windows (upper : Pages) : Built Window :=
  let x := raw upper 0 (17*128)
  let y := raw upper (48*128) (5*128)
  let z := raw upper (trY/128) (34875/128)
  ⟨fun a n =>
    if a = 0 ∧ n = 17*128 then x
    else if a = 48*128 ∧ n = 5*128 then y
    else if a = trY/128 ∧ n = 34875/128 then z
    else raw upper a n⟩

theorem windows_eq (upper : Pages) : (windows upper).read = raw upper := by
  funext a n
  simp only [windows]
  split_ifs with h h h <;> first | rw [h.1,h.2] | rfl

def dot (w : Window) (p : Pages) (a b n : Nat) :=
  let arr := w a n
  sumU (fun i => multiplyGatherFactors (arr.getD i gf0) (prepareGatherFactor (p (b+i)))) 0 n

theorem dot_eq (upper p : Pages) (a b n : Nat) :
    dot (raw upper) p a b n = sumRangeFE2 n (fun i => m2B (upper (a+i)) (p (b+i))) := by
  have help (f : Nat → FE2) (m : Nat) : ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
  rw [dot,sumU_eq,Nat.sub_zero,← List.range_eq_range',help,sumRangeFE2_eq]
  refine sum_congr rfl fun i hi => ?_
  rw [raw,prepareGather_eq_ofFn,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
      dite_eq_left (mem_range.mp hi),Option.getD_some,multiplyGatherFactors_eq,fin_m2U_eq,m2B_mul]

-- Take the two prepared tables as explicit arguments so that the loop
-- cannot reconstruct them at each address.
def compose (v t : Pages) (m : Nat) :=
  windows (fun i => m2B (v i) (t (i/m)))

def plan (o : Wire.FastResult) :=
  let r := o.ry
  let m := 2^((r.drop 7).take 7).length
  let v := (eqTable ((r.drop 7).take 7)).read
  let t := (eqTable ((r.drop 7).drop 7)).read
  compose v t m

def eval (cache : Window) (r lo : List FE2) (ctx : DotContext) (u v t : Pages) : FE2 :=
  let n := 2^(r.take 7).length
  let m := 2^((r.drop 7).take 7).length
  let upper := fun i => m2B (v i) (t (i/m))
  let w := fun i => m2B (u i) (upper (i/n))
  let low := digitPair 7 r lo
  let cell := fun a b => m2B (w a) (m2B (ctx.low b) (ctx.page (b/128)))
  let run := fun a b len =>
    if a%128 = 0 ∧ b%128 = 0 then
      m2B low (dot cache ctx.page (a/128) (b/128) (len/128)) +
        sumRangeFE2 (len%128) (fun j => cell (a+(128*(len/128)+j)) (b+(128*(len/128)+j)))
    else sumRangeFE2 len fun i => cell (a+i) (b+i)
  let slot := fun i => eqAtFB r i * (Placement.address i).elim 0 (fun j => ctx.low j * ctx.page (j/128))
  run 0 (24*page) (17*page) +
  (run (48*page) (41*page) (5*page) +
  (run trY streamBase 34875 +
  (run sigY sigBase 597 +
  (Stripes.reads u ctx.low upper ctx.page n lo.length
    (sumRangeFE2 4 (fun i => slot (mdY+i)))))))

def scalar (cache : Window) (o : Wire.FastResult) (ctx : DotContext) (lo : List FE2) :=
  if o.coeff = 0 then 0 else
    (1+betaFE2+lo.headD 0) * eval cache o.ry lo.tail ctx (eqTable (o.ry.take 7)).read
      (eqTable ((o.ry.drop 7).take 7)).read (eqTable ((o.ry.drop 7).drop 7)).read


theorem scalar_eq (o : Wire.FastResult) (ctx : DotContext) (lo : List FE2) :
    scalar (plan o).read o ctx lo = Tables.scalar o ctx lo := by
  simp only [plan,compose,windows_eq,scalar,eval,Tables.scalar,Tables.typed,dot_eq]

end ScalarRank
end Packed674.Columns14
