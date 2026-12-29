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

/-- Cancel a matching unit tap against the extra term in each pair.
Without a match we keep the extra unit tap to cancel it at evaluation. -/
private def combine (xs : List Nat) : List Nat → List Nat
  | [] => xs.map (· + 8192)
  | j :: js =>
    let k := j-1
    if k ∈ xs then k :: combine (xs.erase k) js
    else k :: (k+8192) :: combine xs js

private def flatten (p : LoPat2L) : LoPat2L :=
  let ys := (p.coeffGrps.getD 0 (0,#[])).2
  if p.coeffGrps.size == 1 && decide (p.coeffGrps = #[(⟨0,1⟩,ys)]) &&
      ys.all (fun j => 0 < j && j ≤ 8192) then
    ⟨(combine p.unitIdx.toList ys.toList).toArray,#[]⟩
  else ⟨p.unitIdx.map (· + 8192),p.coeffGrps.map fun g => (g.1,g.2.map (· + 8192))⟩

open private Lvm6.V.sumMulGrpsGF Lvm6.V.sumMulGrpsGFU Lvm6.V.sumMulGrpsGFU_eq
  Lvm6.V.sumPow2GrpsGF Lvm6.V.sumPow2GrpsGF_go Lvm6.V.ctz64 Lvm6.V.prepGF2 from Lvm6VPhi2L

private abbrev Groups := Array (FE2 × Array Nat)

/-- The original checked general loop at the first non-shift coefficient. -/
private def suffix (w : @& Array FE2) (gs : @& Groups) (i : Nat) (a b : UInt64) :=
  if h : i ≤ gs.size ∧ gs.size < 1073741824 ∧ w.size < 1073741824 then
    have bounds : (USize.ofNat i).toNat + (USize.ofNat (gs.size-i)).toNat ≤ gs.size := by
      rw [usize_toNat_ofNat_lt _ (by omega),usize_toNat_ofNat_lt _ (by omega)]
      omega
    Lvm6.V.sumMulGrpsGFU w gs (USize.ofNat i) (USize.ofNat (gs.size-i)) bounds h.2.1 h.2.2 a b 0 0 0 0 0 0
  else Lvm6.V.sumMulGrpsGF w gs i a b 0 0 0 0 0 0

private theorem suffix_eq (w : Array FE2) (gs : Groups) (i : Nat) (a b : UInt64) :
    suffix w gs i a b = Lvm6.V.sumMulGrpsGF w gs i a b 0 0 0 0 0 0 := by
  unfold suffix
  split
  · rename_i h
    have hi : (USize.ofNat i).toNat = i := usize_toNat_ofNat_lt _ (by omega)
    have hs : (USize.ofNat i).toNat + (USize.ofNat (gs.size-i)).toNat = gs.size := by
      rw [hi,usize_toNat_ofNat_lt _ (by omega)]
      omega
    rw [Lvm6.V.sumMulGrpsGFU_eq w gs h.2.1 h.2.2 _ _ _ hs a b 0 0 0 0 0 0 rfl,hi]
  · rfl

/-- Compact the constant coefficient prefix at plan construction. All coefficient-group
reads, XORs, word shifts and final reductions retain their original order. -/
private inductive Taps where
  | done
  | unit (j : Nat) (next : Taps)
  | shifted (j : Nat) (k : UInt64) (next : Taps)
  | units (js : Array Nat) (next : Taps)
  | shifts (js : Array Nat) (k : UInt64) (next : Taps)
  | rest (gs : Groups) (i : Nat)

private def taps (gs : Groups) (i : Nat) : Taps :=
  if h : i < gs.size then
    let cg := gs[i]
    let c := cg.1
    if (c.im.val == 0) && (c.re.val != 0) && ((c.re.val &&& (c.re.val - 1)) == 0) then
      let next := taps gs (i+1)
      if h1 : cg.2.size = 1 then
        let j := cg.2[0]'(by omega)
        if c.re.val == 1 then .unit j next else .shifted j (Lvm6.V.ctz64 c.re.val) next
      else if c.re.val == 1 then .units cg.2 next else .shifts cg.2 (Lvm6.V.ctz64 c.re.val) next
    else .rest gs i
  else .done
termination_by gs.size - i

private def consume (w : @& Array FE2) (code : @& Taps) (a b x y : UInt64) : GatherFactor :=
  match code with
  | .done => Lvm6.V.prepGF2 (FK.reduce a x) (FK.reduce b y)
  | .unit j next =>
    if h : j < w.size then
      let s := w[j]
      consume w next (a ^^^ s.re.val) (b ^^^ s.im.val) x y
    else consume w next a b x y
  | .shifted j k next =>
    if h : j < w.size then
      let s := w[j]
      consume w next (a ^^^ (s.re.val <<< k)) (b ^^^ (s.im.val <<< k))
        (x ^^^ (s.re.val >>> (64-k))) (y ^^^ (s.im.val >>> (64-k)))
    else consume w next a b x y
  | .units js next =>
    let s := sumXorIdx w js 0 0 0
    consume w next (a ^^^ s.re.val) (b ^^^ s.im.val) x y
  | .shifts js k next =>
    let s := sumXorIdx w js 0 0 0
    consume w next (a ^^^ (s.re.val <<< k)) (b ^^^ (s.im.val <<< k))
      (x ^^^ (s.re.val >>> (64-k))) (y ^^^ (s.im.val >>> (64-k)))
  | .rest gs i => suffix w gs i (FK.reduce a x) (FK.reduce b y)

private theorem consume_eq (w : Array FE2) (gs : Groups) (i : Nat) (a b x y : UInt64) :
    consume w (taps gs i) a b x y = Lvm6.V.sumPow2GrpsGF w gs i a b x y := by
  rw [taps,Lvm6.V.sumPow2GrpsGF]
  split
  · rename_i hi
    have step : ∀ a b x y, consume w (taps gs (i+1)) a b x y =
        Lvm6.V.sumPow2GrpsGF w gs (i+1) a b x y :=
      fun a b x y => consume_eq w gs (i+1) a b x y
    dsimp only
    split
    · split
      · rename_i h1
        by_cases hc : (gs[i].1.re.val == 1) = true <;>
          simp only [hc,Bool.false_eq_true,↓reduceIte,consume,step]
      · by_cases hc : (gs[i].1.re.val == 1) = true <;>
          simp only [hc,Bool.false_eq_true,↓reduceIte,consume,step]
    · exact suffix_eq w gs i _ _
  · rfl
termination_by gs.size - i

/-- Validate low indices once when constructing the static plan. -/
private inductive Pattern where
  | unit (is : Array Nat) (ok : is.size < 1073741824 ∧ ∀ i (h : i < is.size), is[i] < 16384)
  | planned (is : Array Nat) (code : Taps)
      (ok : is.size < 1073741824 ∧ ∀ i (h : i < is.size), is[i] < 16384)
  | full (p : LoPat2L)

private def compilePattern (p : LoPat2L) : Pattern :=
  if h : p.coeffGrps.size = 0 ∧ p.unitIdx.size < 1073741824 ∧ p.unitIdx.all (· < 16384) = true then
    .unit p.unitIdx ⟨h.2.1,fun i hi => of_decide_eq_true (Array.all_eq_true.mp h.2.2 i hi)⟩
  else if b : p.coeffGrps.size ≠ 0 ∧ p.unitIdx.size < 1073741824 ∧ p.unitIdx.all (· < 16384) = true then
    .planned p.unitIdx (taps p.coeffGrps 0)
      ⟨b.2.1,fun i hi => of_decide_eq_true (Array.all_eq_true.mp b.2.2 i hi)⟩
  else .full p

private def xorLoop (w : @& Array FE2) (hw : 16384 ≤ w.size)
    (is : @& Array Nat) (ok : ∀ i (h : i < is.size), is[i] < 16384)
    (i : USize) (hi : i.toNat ≤ is.size) (r im : UInt64) : GatherFactor :=
  if h : i = 0 then prepareGatherFactor ⟨⟨r⟩,⟨im⟩⟩
  else
    have pos : 1 ≤ i.toNat := Nat.pos_of_ne_zero (by
      intro hx; exact h (USize.toNat_inj.mp (by simpa using hx)))
    have eq := usize_toNat_sub_one i pos
    let j := is.uget (i-1) (by omega)
    let x := w[j]'(Nat.lt_of_lt_of_le (ok _ _) hw)
    xorLoop w hw is ok (i-1) (by omega) (r ^^^ x.re.val) (im ^^^ x.im.val)
termination_by i.toNat

private theorem loop_eq (w : Array FE2) (hw : 16384 ≤ w.size)
    (is : Array Nat) (ok : ∀ i (h : i < is.size), is[i] < 16384)
    (i : USize) (hi : i.toNat ≤ is.size) (r im : UInt64) :
    xorLoop w hw is ok i hi r im = prepareGatherFactor
      (⟨⟨r⟩,⟨im⟩⟩ + ((is.toList.take i.toNat).map fun j => w.getD j 0).sum) := by
  rw [xorLoop]
  split
  · subst i; simp
  · rename_i h
    have pos : 1 ≤ i.toNat := Nat.pos_of_ne_zero (by
      intro hx; exact h (USize.toNat_inj.mp (by simpa using hx)))
    have eq := usize_toNat_sub_one i pos
    dsimp only
    rw [loop_eq]
    have ht : is.toList.take i.toNat =
        is.toList.take (i-1).toNat ++ [is[(i-1).toNat]] := by
      conv_lhs => rw [show i.toNat = (i-1).toNat + 1 by omega]
      rw [List.take_succ_eq_append_getElem (by simp; omega),Array.getElem_toList]
    rw [ht,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    have lt := Nat.lt_of_lt_of_le (ok (i-1).toNat (by omega)) hw
    rw [show w.getD is[(i-1).toNat] 0 = w[is[(i-1).toNat]] by
      simp [Array.getD_eq_getD_getElem?,lt],add_comm _ w[is[(i-1).toNat]],← add_assoc]
    rfl
termination_by i.toNat

private def readUnits (code : @& Taps) (w : @& Array FE2) (hw : 16384 ≤ w.size)
    (is : @& Array Nat) (ok : ∀ i (h : i < is.size), is[i] < 16384)
    (i : USize) (hi : i.toNat ≤ is.size) (r im : UInt64) : GatherFactor :=
  if h : i = 0 then consume w code r im 0 0
  else
    have pos : 1 ≤ i.toNat := Nat.pos_of_ne_zero (by
      intro hx; exact h (USize.toNat_inj.mp (by simpa using hx)))
    have eq := usize_toNat_sub_one i pos
    let j := is.uget (i-1) (by omega)
    let x := w[j]'(Nat.lt_of_lt_of_le (ok _ _) hw)
    readUnits code w hw is ok (i-1) (by omega) (r ^^^ x.re.val) (im ^^^ x.im.val)
termination_by i.toNat

private theorem readUnits_eq (code : Taps) (w : Array FE2) (hw : 16384 ≤ w.size)
    (is : Array Nat) (ok : ∀ i (h : i < is.size), is[i] < 16384)
    (i : USize) (hi : i.toNat ≤ is.size) (r im : UInt64) :
    readUnits code w hw is ok i hi r im =
      let v : FE2 := ⟨⟨r⟩,⟨im⟩⟩ + ((is.toList.take i.toNat).map fun j => w.getD j 0).sum
      consume w code v.re.val v.im.val 0 0 := by
  rw [readUnits]
  split
  · subst i; simp
  · rename_i h
    have pos : 1 ≤ i.toNat := Nat.pos_of_ne_zero (by
      intro hx; exact h (USize.toNat_inj.mp (by simpa using hx)))
    have eq := usize_toNat_sub_one i pos
    dsimp only
    rw [readUnits_eq]
    have ht : is.toList.take i.toNat =
        is.toList.take (i-1).toNat ++ [is[(i-1).toNat]] := by
      conv_lhs => rw [show i.toNat = (i-1).toNat + 1 by omega]
      rw [List.take_succ_eq_append_getElem (by simp; omega),Array.getElem_toList]
    rw [ht,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    have lt := Nat.lt_of_lt_of_le (ok (i-1).toNat (by omega)) hw
    rw [show w.getD is[(i-1).toNat] 0 = w[is[(i-1).toNat]] by
      simp [Array.getD_eq_getD_getElem?,lt],add_comm _ w[is[(i-1).toNat]],← add_assoc]
    rfl
termination_by i.toNat

private def execute (w : @& Array FE2) (hw : 16384 ≤ w.size) (p : @& Pattern) : GatherFactor :=
  match p with
  | .unit is ok =>
    xorLoop w hw is ok.2 (USize.ofNat is.size) (by rw [usize_toNat_ofNat_lt _ (by have := ok.1; omega)]) 0 0
  | .planned is code ok =>
    readUnits code w hw is ok.2 (USize.ofNat is.size) (by rw [usize_toNat_ofNat_lt _ (by have := ok.1; omega)]) 0 0
  | .full a => evalLoPatGF w a

private theorem consumePattern (w : Array FE2) (p : LoPat2L) (hn : p.coeffGrps.size ≠ 0) :
    let v := sumXorIdx w p.unitIdx 0 0 0
    consume w (taps p.coeffGrps 0) v.re.val v.im.val 0 0 = prepareGatherFactor (evalLoPat w p) := by
  have heval : sumXorIdx w p.unitIdx 0 0 0 +
      (if p.coeffGrps.size = 0 then (0 : FE2)
       else (p.coeffGrps.toList.map fun cg => cg.1 * sumXorIdx w cg.2 0 0 0).sum) =
      evalLoPat w p := by
    unfold evalLoPat; dsimp only
    by_cases hg : p.coeffGrps.size = 0
    · simp [hg]
    · rw [ite_eq_right hg, ite_eq_right hg, sumArrU_eq]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun cg _ => ?_)
      obtain ⟨⟨r, im⟩, idxs⟩ := cg
      obtain ⟨rv⟩ := r; obtain ⟨iv⟩ := im
      dsimp only
      split
      · rename_i hi; subst hi
        split
        · rename_i hr; subst hr; rw [fin_ofE]; exact one_mul _
        · exact (fin_m2UK_eq rv _).symm
      · split
        · rename_i hx; obtain ⟨rfl, rfl⟩ := hx; rw [fin_ofE]; exact (KT.mX_eq _).symm
        · exact (fin_m2U_eq _ _).symm
  rw [ite_eq_right hn] at heval
  dsimp only
  rw [consume_eq, Lvm6.V.sumPow2GrpsGF_go w p.coeffGrps _ 0 _ _ _ _ rfl, List.drop_zero, reduce_lo, reduce_lo]
  exact congrArg prepareGatherFactor heval

private theorem execute_eq (w : Array FE2) (hw : 16384 ≤ w.size) (p : LoPat2L) :
    execute w hw (compilePattern p) = prepareGatherFactor (evalLoPat w p) := by
  unfold compilePattern
  split
  · rename_i h
    simp only [execute,loop_eq,usize_toNat_ofNat_lt _ (by have := h.2.1; omega : p.unitIdx.size < 4294967296),
      evalLoPat,h.1,↓reduceIte,sumXorIdx_eq]
    simp [show (⟨⟨0⟩,⟨0⟩⟩ : FE2) = 0 from rfl]
    rw [List.take_of_length_le (by simp)]
  · split
    · rename_i b
      have he := consumePattern w p b.1
      simp only [execute,readUnits_eq,usize_toNat_ofNat_lt _ (by have := b.2.1; omega : p.unitIdx.size < 4294967296)]
      rw [List.take_of_length_le (by simp),show (⟨⟨0⟩,⟨0⟩⟩ : FE2) = 0 from rfl,zero_add]
      rw [sumXorIdx_eq] at he
      exact he
    · exact evalLoPatGF_eq _ _

private def flags (ps : Array LoPat2L) := ps.map (compilePattern ∘ flatten)
private def fastLow (w : Array FE2) (ps : Array Pattern) (orig : Array LoPat2L) :=
  let t := pairs w ++ w
  if h : 16384 ≤ t.size then ps.map (execute t h)
  else buildLoVals w orig

private theorem shifted (w : Array FE2) (i : Nat) :
    (pairs w ++ w).getD (i+8192) 0 = w.getD i 0 := by
  have sz : (pairs w).size = 8192 := by simp [pairs]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by omega),sz]
  simp [Array.getD_eq_getD_getElem?]

private theorem combine_eq (w : Array FE2) (xs ys : List Nat)
    (hy : ∀ j ∈ ys, 0 < j ∧ j ≤ 8192) :
    ((combine xs ys).map fun i => (pairs w ++ w).getD i 0).sum =
      (xs.map fun i => w.getD i 0).sum +
      (ys.map fun i => (⟨0,1⟩ : FE2) * w.getD i 0).sum := by
  induction ys generalizing xs with
  | nil => simp only [combine,List.map_map,Function.comp_def,shifted,List.map_nil,List.sum_nil,add_zero]
  | cons j js ih =>
    have hj := hy j (by simp)
    have hjs := fun i (h : i ∈ js) => hy i (by simp [h])
    have hp : (pairs w ++ w).getD (j-1) 0 =
        w.getD (j-1) 0 + (⟨0,1⟩ : FE2) * w.getD j 0 := by
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_append_left (by simp [pairs]; omega)]
      simp [pairs,Array.getD_eq_getD_getElem?,show j-1 < 8192 by omega,
        show j-1+1=j by omega,KT.mX_eq]
    rw [combine]
    split
    · rename_i h
      have es := ((List.perm_cons_erase h).map (fun i => w.getD i 0)).sum_eq
      simp only [List.map_cons,List.sum_cons,ih _ hjs,hp,es]
      rw [add_assoc,add_assoc,add_left_comm ((⟨0,1⟩ : FE2) * w.getD j 0)]
    · simp only [List.map_cons,List.sum_cons,ih _ hjs,hp,shifted]
      rw [add_comm (w.getD (j-1) 0),add_assoc,← add_assoc (w.getD (j-1) 0),
        CharTwo.add_self_eq_zero,zero_add]
      ac_rfl

private theorem flatten_eq (w : Array FE2) (p : LoPat2L) :
    evalLoPat (pairs w ++ w) (flatten p) = evalLoPat w p := by
  unfold flatten
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq,Array.all_eq_true] at h
    rw [evalLoPat_eq,evalLoPat_eq]
    unfold LoPat2L.ents
    rw [h.1.2]
    simp only [List.flatMap_nil,
      List.append_nil,List.flatMap_cons,List.map_append,List.map_map,
      List.sum_append,Function.comp_def,one_mul]
    apply combine_eq
    intro j hj
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hj
    rw [← e,Array.getElem_toList]
    exact h.2 i (by simpa using hi)
  · simp only [evalLoPat_eq,LoPat2L.ents,Array.toList_map,List.map_append,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,shifted]

private theorem fastLow_eq (w : Array FE2) (ps : Array LoPat2L) :
    fastLow w (flags ps) ps = buildLoVals w ps := by
  unfold fastLow flags
  dsimp only
  split
  · rw [Array.map_map,buildLoVals_eq]
    apply Array.ext (by simp)
    intro i hi hj
    rw [Array.getElem_map,Array.getElem_ofFn]
    simp only [Function.comp_apply,execute_eq,flatten_eq]
  · rfl

private def high (r : List FE2) :=
  let p := r.drop 11
  (p, eqKernelAFB p)

private def lowFlags := flags Grid.localCache.plan.loPats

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
    (cubeAt mx.1 mx.2) (cubeAt bys.1 bys.2) mid (fastLow lo lowFlags Grid.localCache.plan.loPats)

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
