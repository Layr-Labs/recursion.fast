import PrivateVerifier

namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm Lvm.E2V Lvm.E2T Lvm6 Lvm6.V Lvm6.KBB Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Unified.Terminal
open Lvm6.Subfield32.Fast Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
attribute [local irreducible] liveCache liveLay program liveOk checkedData Grid.localCache

namespace MatrixSpeed

/-- Many low patterns combine a unit tap at i with an X tap at i+1.
Build that pair once per point and reuse it across all matching patterns. -/
def pairs (w : Array FE2) := Array.ofFn fun i : Fin 8192 =>
  w.getD i.val 0 + KT.mX (w.getD (i.val+1) 0)

def paired (p : LoPat2L) : Bool :=
  p.coeffGrps.size == 1 && p.unitIdx.all (· < 8192) &&
    decide (p.coeffGrps = #[(⟨0,1⟩,p.unitIdx.map (· + 1))])

theorem pair_sum (w : Array FE2) (p : LoPat2L) (h : paired p = true) :
    sumXorIdx (pairs w) p.unitIdx 0 0 0 = evalLoPat w p := by
  simp only [paired,Bool.and_eq_true,decide_eq_true_eq,Array.all_eq_true] at h
  have hg : p.coeffGrps.toList = [(⟨0,1⟩,p.unitIdx.map (· + 1))] := by rw [h.2]
  rw [sumXorIdx_eq,evalLoPat_eq,LoPat2L.ents,hg]
  simp only [Array.toList_map,List.map_append,List.map_map,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.sum_append]
  rw [← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have lt : j < 8192 := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hj
    rw [← e,Array.getElem_toList]
    exact h.1.2 i (by simpa using hi)
  simp [pairs,Array.getD_eq_getD_getElem?,lt,KT.mX_eq]

/-- Rebuild the static index arrays in evaluation order for cache locality. -/
def copyIdx (is : Array Nat) := is.map (fun x => x)

def flatten (p : LoPat2L) : Bool × LoPat2L :=
  let hit := paired p
  let ks := if hit then #[] else p.coeffGrps.map (fun g => (g.1,copyIdx g.2))
  (hit,⟨copyIdx p.unitIdx,ks⟩)

def flags (ps : Array LoPat2L) := ps.map flatten

def fastLow (w : Array FE2) (ps : Array (Bool × LoPat2L)) :=
  let v := pairs w
  ps.map fun (hit,p) => evalLoPatGF (if hit then v else w) p

theorem fastLow_eq (w : Array FE2) (ps : Array LoPat2L) : fastLow w (flags ps) = buildLoVals w ps := by
  rw [buildLoVals_eq]
  unfold fastLow flags
  dsimp only
  rw [Array.map_map]
  apply Array.ext (by simp)
  intro i hi hj
  rw [Array.getElem_map,Array.getElem_ofFn]
  simp only [Function.comp_apply,flatten,copyIdx,evalLoPatGF_eq]
  split
  · rename_i h
    simp only [h,↓reduceIte]
    rw [← pair_sum _ _ h]
    simp [evalLoPat]
  · rename_i h
    simp [h]

private def high (r : List FE2) :=
  let p := r.drop 11
  (p, eqKernelAFB p)

def lowFlags := flags Grid.localCache.plan.loPats

def direct (f : Nat → FE2) (m b : List FE2) :=
  let x := m.take 11
  let y := b.take 11
  let x7 := eqKernelAFB (x.take 7)
  let lo := mkWLo (prepareGather 128 (fun i => x7.getD i 0)) (eqKernelAFB (y.take 6))
  let mid := mkWMidP (eqKernelAFB (x.drop 7)) (eqKernelAFB (y.drop 6))
  let mx := high m
  let bys := high b
  let cache := Grid.localCache
  Products.evaluate (cache.plain.gk.getD 0 default) cache.plan Grid.productBank f
    (cubeAt mx.1 mx.2) (cubeAt bys.1 bys.2) mid (fastLow lo lowFlags)

def base (g : FE2) (p : List FE2) :=
  if p.length = 41 ∧ Grid.localCache.plainOnly = true then
    let at4 : Array FE2 := #[1, g, g*g, g*g]
    direct (fun i => at4.getD (i%4) 0) (p.take 20) (p.drop 20)
  else Grid.localCache.oneLookup g p

theorem base_eq (g : FE2) (p : List FE2) : base g p = Packed674.Compact.eval g p := by
  simp only [base,direct,lowFlags,fastLow_eq,Packed674.Compact.eval,Matrix.Cache.direct,Matrix.directGK]
  rfl

structure Cell where
  o : Nat
  c : FE2
  i : Nat
  j : Nat
  k : Nat
  l : Nat

def cell (e : EntT) : Cell :=
  let n := e.x + 2^xVars * e.y
  ⟨e.o, e.c, n%1024, n/1024%1024, n/1024/1024%1024, n/1024/1024/1024%2048⟩

abbrev Key := Nat × FE2 × Nat × Nat
abbrev Low := Nat × Nat
abbrev Bucket := Key × List Low

def key (e : Cell) : Key := (e.o,e.c,e.j,e.l)

/-- Entries sharing the selector, coefficient and both high indices have
the same multiplier. Only the two low indices vary inside a bucket. -/
def insertCell (e : Cell) : List Bucket → List Bucket
  | [] => [(key e,[(e.i,e.k)])]
  | (u,us)::bs =>
    if key e = u then (u,(e.i,e.k)::us)::bs else (u,us)::insertCell e bs

def buckets (es : List EntT) := es.foldr (fun e => insertCell (cell e)) []

def packed := ((buckets checkedData.2).map fun b => (b.1,b.2.toArray)).toArray

def lowTerm (a c : Array FE2) (u : Low) := m2U (a.getD u.1 0) (c.getD u.2 0)

def multiplier (b d : Array FE2) (g gg : FE2) (u : Key) :=
  let w := if u.1 = 0 then 1 else if u.1 = 1 then g else gg
  mulE (mulE w u.2.1) (mulE (b.getD u.2.2.1 0) (d.getD u.2.2.2 0))

/-- On 41 coordinates the chunk lengths are 10/10/10/11. Accumulate
each bucket of low products with a single reduction. -/
def changesFast (g : FE2) (p : List FE2) :=
  if p.length = 41 then
    let a := eqKernelAFB (p.take 10)
    let q := p.drop 10
    let b := eqKernelAFB (q.take 10)
    let r := q.drop 10
    let c := eqKernelAFB (r.take 10)
    let d := eqKernelAFB (r.drop 10)
    let gg := mulE g g
    sumArrU packed fun item =>
      m2U (multiplier b d g gg item.1) (sumArrU item.2 (lowTerm a c))
  else changeEval checkedData.2 g p

def total (x : Key → FE2) (y : Low → FE2) (bs : List Bucket) :=
  (bs.map fun u => x u.1 * (u.2.map y).sum).sum

theorem insertCell_eq (e : Cell) (x : Key → FE2) (y : Low → FE2) (bs : List Bucket) :
    total x y (insertCell e bs) = x (key e) * y (e.i,e.k) + total x y bs := by
  induction bs with
  | nil => simp [total,insertCell]
  | cons u us ih =>
    obtain ⟨k,vs⟩ := u
    rw [insertCell]
    split
    · rename_i h; simp [total,h,mul_add,add_assoc]
    · simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih,add_left_comm]

theorem changesFast_eq (g : FE2) (p : List FE2) :
    changesFast g p = changeEval checkedData.2 g p := by
  unfold changesFast
  split
  · rename_i h
    let a := eqKernelAFB (p.take 10)
    let b := eqKernelAFB ((p.drop 10).take 10)
    let c := eqKernelAFB (((p.drop 10).drop 10).take 10)
    let d := eqKernelAFB (((p.drop 10).drop 10).drop 10)
    let x := multiplier b d g (mulE g g)
    let y := fun u => (lowTerm a c u).fin
    rw [changeEval_eq,sumArrU_eq]
    simp only [packed,List.toList_toArray,List.map_map,Function.comp_def,fin_m2U_eq,sumArrU_eq]
    change total x y (buckets checkedData.2) = _
    generalize checkedData.2 = es
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [show buckets (e::es) = insertCell (cell e) (buckets es) from rfl,insertCell_eq,ih]
      simp only [Grid.Compact.coefficient,List.foldr_cons]
      apply congrArg (· + _)
      rw [← prepare_ok 3 p]
      simp only [x,y,a,b,c,d,cell,key,multiplier,lowTerm,fin_m2U_eq,mulE_eq,
        prepare,applyChunks,chunk,List.length_take,List.length_drop,h,mul_one]
      ac_rfl
  · rfl

end MatrixSpeed

def fastMatrix (g : FE2) (p : List FE2) :=
  MatrixSpeed.base g p + MatrixSpeed.changesFast g p

theorem fastMatrix_eq (g : FE2) (p : List FE2) :
    fastMatrix g p = checkedMatrix g p := by rw [fastMatrix,MatrixSpeed.base_eq,MatrixSpeed.changesFast_eq,checkedMatrix]

end Packed674.Columns14.Internal
