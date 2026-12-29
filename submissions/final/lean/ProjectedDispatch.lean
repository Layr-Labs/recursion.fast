import ProjectedFastAccept
import ProjectedWorkerSecurity
import ProjectedMagic
import HPQ2VS
import Lvm6VS1W

/- Restrict the claim to one row -/
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2)
open LeanVM.Parameters Finset ProjectedRun
open Lvm6.V (FClaim eqBitsF prodLF_snoc' eqBitsF_two_pow_add)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
def affineOn (g:List FE2→FE2) (n:Nat):Prop :=
  ∀ (p t:List FE2) (x:FE2),p.length + 1 + t.length=n →
    g (p ++ x::t)=g (p ++ 0::t) + x * (g (p ++ 1::t) - g (p ++ 0::t))
theorem eqPt_affine (a p t:List E2) (x:E2) :
    eqPt a (p ++ x::t) =
      eqPt a (p ++ 0::t) + x * (eqPt a (p ++ 1::t) - eqPt a (p ++ 0::t)):=by
  induction p generalizing a with
  | nil => cases a <;> simp [eqPt]; ring
  | cons c p ih =>
    cases a with
    | nil => simp [eqPt]
    | cons d a =>
      simp only [List.cons_append,eqPt,List.zipWith_cons_cons,List.prod_cons]
      unfold eqPt at ih
      rw [ih a]
      ring
theorem of_ma (c:V.FClaim) {n:Nat} (hc:c.dec.Multiaffine n) :
    affineOn c.f n:=by
  intro p t x h
  have exp (v:FE2) :
      FE2.toE2 (c.f (p ++ v::t)) =
        ∑ i:Fin (2 ^ n),c.dec.1 (boolPt n i) *
          eqPt (boolPt n i) (p.map FE2.toE2 ++ FE2.toE2 v :: t.map FE2.toE2):=by
    rw [← hc _ (by simp; omega)]
    simp [V.FClaim.dec,List.map_map,Function.comp_def]
  apply FE2.toE2_injective
  rw [FE2.toE2_add,FE2.fe2_mul_eq,FE2.toE2_sub,exp,exp,exp,FE2.toE2_zero,FE2.toE2_one]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [eqPt_affine]
  ring
def cube (n j:Nat):List FE2 :=
  (List.range n).map fun t => if j.testBit t then 1 else 0
def pad (n:Nat) (y:List FE2) :=
  (List.range n).map fun t => y.getD t 0
theorem cube_split {a:Nat} (b i j:Nat) (h:i < 2 ^ a) :
    cube (a+b) (i+2^a*j)=cube a i ++ cube b j:=by
  rw [cube,List.range_add,List.map_append,List.map_map,Nat.add_comm i]
  congr 1
  · apply List.map_congr_left
    intro t ht
    rw [Nat.testBit_two_pow_mul_add j h,ite_eq_left (List.mem_range.mp ht)]
  · apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply,Nat.testBit_two_pow_mul_add j h,
      ite_eq_right (show ¬ a+t < a by omega),Nat.add_sub_cancel_left]
theorem slice (c:FClaim) (hc:c.dec.Multiaffine 22)
    (a:List FE2) (n:ℕ) (b y:List FE2) (h:a.length+n+b.length=22) :
    c.f (a ++ pad n y ++ b) =
    ∑ j∈range (2^n),c.f (a ++ cube n j ++ b) * eqBitsF n j y:=by
  induction n generalizing b with
  | zero => simp [cube,pad,eqBitsF,V.prodLF]
  | succ n ih =>
    have he (v:FE2):=ih (v :: b) (by simp; omega)
    have ha:=of_ma c hc (a ++ pad n y) b (y.getD n 0) (by simp [pad]; omega)
    have hb:a ++ pad (n+1) y ++ b=(a ++ pad n y) ++ y.getD n 0 :: b:=by
      simp [pad,List.range_succ]
    rw [hb,ha,he,he,pow_succ,mul_two,sum_range_add]
    have ha0:(∑ j∈range (2^n),c.f (a ++ cube (n+1) j ++ b) * eqBitsF (n+1) j y) =
        (∑ j∈range (2^n),c.f (a ++ cube n j ++ 0::b) * eqBitsF n j y) * (1-y.getD n 0):=by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have hj':=mem_range.mp hj
      have:cube (n+1) j=cube n j ++ [0]:=by
        simpa [cube] using cube_split 1 j 0 hj'
      rw [this,eqBitsF,prodLF_snoc',← eqBitsF,Nat.testBit_lt_two_pow hj',mul_assoc]
      simp
    have ha1:(∑ j∈range (2^n),c.f (a ++ cube (n+1) (2^n+j) ++ b) * eqBitsF (n+1) (2^n+j) y) =
        (∑ j∈range (2^n),c.f (a ++ cube n j ++ 1::b) * eqBitsF n j y) * y.getD n 0:=by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have hj':=mem_range.mp hj
      have:cube (n+1) (2^n+j)=cube n j ++ [1]:=by
        simpa [cube,Nat.add_comm j] using cube_split 1 j 1 hj'
      rw [this,eqBitsF,prodLF_snoc',← eqBitsF,eqBitsF_two_pow_add,
        Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hj',mul_assoc]
      simp
    rw [ha0,ha1]
    rw [mul_sub,mul_sub,mul_one, mul_comm (y.getD n 0),mul_comm (y.getD n 0)]
    abel
def sliced (c:FClaim) (u:Fin 16) (i:Fin 64) (y:List FE2) :=
  c.f (cube 4 u.val ++ pad 12 y ++ cube 6 i.val)
theorem sliced_eq (c:FClaim) (hc:c.dec.Multiaffine 22)
    (u:Fin 16) (i:Fin 64) (y:List FE2) :
    sliced c u i y = ∑ j:Fin 4096,front c (coord j u) i * eqBitsF 12 j.val y:=by
  rw [sliced,slice c hc _ _ _ _ (by simp [cube]),← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have hs:cube 22 ((coord j u).val + 65536*i.val) =
      cube 4 u.val ++ cube 12 j.val ++ cube 6 i.val:=by
    exact (cube_split (a:=16) 6 (coord j u).val i.val (coord j u).isLt).trans
      (congrArg (· ++ cube 6 i.val) (cube_split (a:=4) 12 u.val j.val u.isLt))
  exact congrArg (fun z => c.f z * eqBitsF 12 j.val y) hs.symm
end Lvm6.ProjectedWorker
end

/- Pack each pair of row values into one field element -/
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2)
open Finset ProjectedRun
open Lvm6.V (FClaim eqBitsF prodLF_snoc')
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
def bar:FE2 →+* FE2 where
  toFun:=conjugate
  map_zero':=FE2.toE2_injective (by rw [conjugate_eq,FE2.toE2_zero,star_zero])
  map_one':=FE2.toE2_injective (by rw [conjugate_eq,FE2.toE2_one,star_one])
  map_add' x y:=FE2.toE2_injective (by simp only [conjugate_eq,FE2.toE2_add,star_add])
  map_mul' x y:=FE2.toE2_injective (by simp only [conjugate_eq,FE2.fe2_mul_eq,star_mul,mul_comm])
theorem bar_bar (x:FE2):bar (bar x)=x:=by
  change conjugate (conjugate x)=x
  exact FE2.toE2_injective (by rw [conjugate_eq,conjugate_eq,star_star])
theorem bar_weight (n j:Nat) (y:List FE2) :
    bar (eqBitsF n j (y.map bar))=eqBitsF n j y:=by
  induction n with
  | zero => exact map_one bar
  | succ n ih =>
    have hy:(y.map bar).getD n 0=bar (y.getD n 0):=by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
      cases y[n]? <;> simp
    conv_rhs => rw [eqBitsF,prodLF_snoc',← eqBitsF]
    rw [eqBitsF,prodLF_snoc',← eqBitsF,map_mul,ih,hy]
    split <;> simp only [bar_bar,map_sub,map_one]
def pairSlice (c:FClaim) (u k:Fin 16) (y:List FE2) :=
  sliced c u (ProjectedRun.slot k 1) y + unit * sliced c u (ProjectedRun.slot k 0) y
theorem pairSlice_eq (c:FClaim) (hc:c.dec.Multiaffine 22)
    (u k:Fin 16) (y:List FE2) :
    pairSlice c u k y = ∑ j:Fin 4096,
      (front c (coord j u) (ProjectedRun.slot k 1) + unit * front c (coord j u) (ProjectedRun.slot k 0)) *
        eqBitsF 12 j.val y:=by
  simp only [pairSlice,sliced_eq c hc,mul_sum,add_mul,sum_add_distrib,mul_assoc]
def packedSlice (c:FClaim) (η:FE2) (u k:Fin 16) (y:List FE2) :=
  let e:=sliced c u (ProjectedRun.slot k 0) y
  let o:=sliced c u (ProjectedRun.slot k 1) y
  (e + (o + unit * e)) + η * bar (pairSlice c u k (y.map bar))
theorem packedSlice_eq (c:FClaim) (hc:c.dec.Multiaffine 22)
    (η:FE2) (u k:Fin 16) (y:List FE2) :
    packedSlice c η u k y = ∑ j:Fin 4096,
      packed c η (coord j u) k * eqBitsF 12 j.val y:=by
  change (sliced c u (ProjectedRun.slot k 0) y + pairSlice c u k y) +
    η * bar (pairSlice c u k (y.map bar))=_
  rw [sliced_eq c hc,pairSlice_eq c hc,pairSlice_eq c hc,map_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul bar,bar_weight]
  simp only [packed,store_id,add_mul,mul_assoc]
  rfl
def inherited (c:FClaim) (η:FE2) (x z:Vec 16) (y:List FE2) :=
  contract x fun u => contract z fun k => packedSlice c η u k y
def dense (c:FClaim) (η:FE2) (x z:Vec 16) (j:Fin 4096) :=
  contract x fun u => contract z (packed c η (coord j u))
theorem inherited_eq (c:FClaim) (hc:c.dec.Multiaffine 22)
    (η:FE2) (x z:Vec 16) (y:List FE2) :
    inherited c η x z y = ∑ j:Fin 4096,dense c η x z j * eqBitsF 12 j.val y:=by
  simp only [inherited,dense,contract_eq,packedSlice_eq c hc,mul_sum,sum_mul,mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  exact sum_comm
end Lvm6.ProjectedWorker
end

/- Transport the restricted claim across a fold -/
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2)
open Finset ProjectedRun ProjectedParser
open Lvm6.V (FClaim eqBitsF)
open ProjectedTerminal (fromProjected readProjected fromProjected_eq carryLoop carryRows)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {b:ℕ}
def start (q:Parsed) (c:FClaim):Claim 65536 :=
  ⟨probePart (Terms.outer q),(first q c).v⟩
theorem summand (a t z:FE2) (y:Vec b) (v:FE2 × FE2) :
    batch z (series (a+t) y v)=batch z (series t y v) + a:=by
  simp only [batch,series,total_sum]
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,mul_one]
  abel
theorem fast_second_adjust (q:Parsed) (c:FClaim) (rs:Fin b→OpenRow)
    (j:Fin 4096) :
    (fast_second q (first q c) rs).w j=(fast_second q (start q c) rs).w j +
      dense c (packDraw q) (dual (Terms.middle q)) (dual (Terms.outer q)) j:=by
  rw [fast_second_eq,fast_second_eq]
  simp only [second,carry,first,start,weight_linear,store_id,summand,dense,contract_eq]
  conv_lhs =>
    lhs
    simp only [mul_add,sum_add_distrib]
  rw [add_right_comm]
  rfl
theorem old_value (q:Parsed) (c:FClaim) (rs:Fin b→OpenRow) :
    (fast_second q (first q c) rs).v=(fast_second q (start q c) rs).v:=by
  simp only [fast_second,start]
def decodedRow (a:ProjectedTerminal.WireRows) (β:FE2) (b:ℕ) (j:Fin 4096) :=
  fromProjected (carryLoop (fun i => a i j) β b).1
theorem decodedRow_eq (d:Claim 4096) (A:Fin b→Vec 4096) (β:FE2) (j:Fin 4096) :
    FE2.toE2 (decodedRow (table d A) β b j) =
    FE2.toE2 (d.w j) + ∑ i:Fin b,FE2.toE2 (A i j) * readProjected β ^ i.succ.val:=by
  rw [decodedRow,fromProjected_eq,(ProjectedTerminal.carryLoop_eq _ _ _).1,
    ProjectedTerminal.batch,Fin.sum_univ_succ]
  have he (i:Fin (b+1)) :
      readProjected (table d A i.val j)=FE2.toE2 ((Fin.cons d.w A:Fin (b+1)→Vec 4096) i j):=by
    simp only [table,store_id,dite_eq_left i.isLt,Fin.eta,wire_eq,ProjectedSwitch.Last.read_wire]
  rw [he 0]
  simp only [he,Fin.cons_succ,Fin.cons_zero,Fin.val_zero,pow_zero,mul_one]
theorem decodedRow_adjust (q:Parsed) (c:FClaim) {p:ℕ} (rs:Fin p→OpenRow)
    (A:Fin b→Vec 4096) (β:FE2) (j:Fin 4096) :
    decodedRow (table (fast_second q (first q c) rs) A) β b j =
      decodedRow (table (fast_second q (start q c) rs) A) β b j +
      dense c (packDraw q) (dual (Terms.middle q)) (dual (Terms.outer q)) j:=by
  apply FE2.toE2_injective
  rw [FE2.toE2_add,decodedRow_eq,decodedRow_eq,fast_second_adjust,FE2.toE2_add]
  rw [add_right_comm]
theorem scalar_sum (a:ProjectedTerminal.WireRows) (β:FE2) (b:ℕ) (y:List FE2) :
    ProjectedTerminal.fastWeight (carryRows a β b) y =
      ∑ j:Fin 4096,decodedRow a β b j * eqBitsF 12 j.val y:=by
  rw [ProjectedTerminal.fastWeight,Subfield32.Fast.mleFoldA_eq,List.drop_zero,
    V.mleFoldB_eq,V.sumR_eq_sum',← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [carryRows,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),List.getElem_ofFn]
  rfl
end Lvm6.ProjectedWorker
end

/- Evaluate the carried weight -/
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2 FK)
open RecursionFast Finset ProjectedRun ProjectedParser
open Lvm6.V (FClaim)
open ProjectedTerminal (fromProjected carryLoop carryRows carryPair)
open ProjectedTerminalWire (suffixBytes suffixTape answers)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
def reducedWeight (q:Parsed) (c:FClaim) {p b:ℕ} (rs:Fin p→OpenRow)
    (A:Fin b→Vec 4096) (β:FE2):List FE2→FE2 :=
  let d:=fast_second q (start q c) rs
  let rows:=carryRows (table d A) β b
  let x:=dual (Terms.middle q)
  let z:=dual (Terms.outer q)
  fun y => ProjectedTerminal.fastWeight rows y + inherited c (packDraw q) x z y
theorem reducedWeight_eq (q:Parsed) (c:FClaim) (hc:c.dec.Multiaffine 22)
    {p b:ℕ} (rs:Fin p→OpenRow) (A:Fin b→Vec 4096) (β:FE2) :
    reducedWeight q c rs A β =
    ProjectedTerminal.fastWeight (carryRows (table (fast_second q (first q c) rs) A) β b):=by
  funext y
  simp only [reducedWeight,scalar_sum,inherited_eq c hc,decodedRow_adjust,add_mul,sum_add_distrib]
end Lvm6.ProjectedWorker
end

/- Evaluate the projected rows from the opening points -/
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2 FK)
open RecursionFast Finset ProjectedRun ProjectedParser
open Lvm6.V (FClaim eqBitsF prodLF_snoc' eqBitsF_two_pow_add)
open SuffixCheckBridge.Matrix (expandRow size_expand grow)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
-- Evaluate the last variables of one tap without expanding its 4096 entries.
private def tapAt (a:FK) (z:List FK) (y:List FE2) :=
  FE2.ofK a * V.prodLF (fun i X => (1-X) + FE2.ofK (z.getD i 0) * X) z.length y

private theorem tapAt_sum (a:FK) (z:List FK) (y:List FE2) :
    tapAt a z y = ∑ i∈range (2^z.length),
      FE2.ofK ((expandRow z a)[i]?.getD 0) * eqBitsF z.length i y := by
  induction z using List.reverseRecOn with
  | nil => simp [tapAt,expandRow,V.prodLF,eqBitsF]
  | append_singleton z b ih =>
    have step : expandRow (z ++ [b]) a = grow (expandRow z a) b := by
      rw [expandRow,List.foldl_append]; rfl
    have ht : tapAt a (z ++ [b]) y =
        tapAt a z y * ((1-y.getD z.length 0) + FE2.ofK b * y.getD z.length 0) := by
      unfold tapAt
      rw [List.length_append,List.length_singleton,prodLF_snoc',←mul_assoc]
      have hh (i:Nat) (hi:i<z.length) (X:FE2) :
          (1-X)+FE2.ofK ((z++[b]).getD i 0)*X=(1-X)+FE2.ofK (z.getD i 0)*X := by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
      rw [V.prodLF_congr' z.length _ _ hh]
      simp [List.getD_eq_getElem?_getD]
    rw [ht,ih,List.length_append,List.length_singleton,pow_succ,mul_two,sum_range_add,
      step,sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h:=mem_range.mp hi
    have he : (expandRow z a).length=2^z.length := size_expand _ _
    have hl : i < (expandRow z a).length := he.symm ▸ h
    have hr : (expandRow z a).length ≤ 2^z.length+i := by omega
    rw [grow,List.getElem?_append_left hl,List.getElem?_append_right hr,he,
      Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem hl]
    have hs (u:Nat) : eqBitsF (z.length+1) u y = eqBitsF z.length u y *
        (if u.testBit z.length then y.getD z.length 0 else 1-y.getD z.length 0) := by
      rw [eqBitsF,prodLF_snoc']; rfl
    rw [hs,hs,eqBitsF_two_pow_add]
    simp only [Option.map_some,Option.getD_some,scalarProd,Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow h,Bool.false_eq_true,ite_false,ite_true,Bool.not_false]
    simp only [add_mul,mul_add,mul_assoc,mul_comm,mul_left_comm]
private theorem tapAt_eq (a:FK) (z:List FK) (hz:z.length=12) (y:List FE2) :
    tapAt a z y = ∑ j:Fin 4096,FE2.ofK ((expand z a)[j.val]?.getD 0) * eqBitsF 12 j.val y := by
  rw [tapAt_sum,hz,← Fin.sum_univ_eq_sum_range]
  simp only [←array_expansion,Array.getElem?_toList]
  rfl
-- Use the same nine-product kernel as the row contractions. The reversed
-- product supplies the high limb of the carryless product.
@[inline] private def kmul (a b:FK) : FK :=
  let lo:=V.Nine.fast a.val b.val
  let hi:=V.rev64 (V.Nine.fast (V.rev64 a.val) (V.rev64 b.val)) >>> 1
  ⟨FK.reduce lo hi⟩
private theorem kmul_eq (a b:FK) : kmul a b=a*b := by
  change _=FK.mul a b
  simp only [kmul,FK.mul,V.Nine.fast_eq,V.bmul64_eq_lo,V.clmul64_hi_eq]

@[inline] private def scaleK (a:FE2) (b:FK) : FE2 :=
  ⟨kmul a.re b,kmul a.im b⟩
private theorem scaleK_eq (a:FE2) (b:FK) : scaleK a b=FE2.mulK a b := by
  simp only [scaleK,kmul_eq]
  rfl

-- Read both lists in a single pass. A missing coordinate has value zero.
private def tapProduct : List FK → List FE2 → FE2
  | [], _ => 1
  | _ :: _, [] => 1
  | a :: as, v :: vs =>
    V.m2B ((1-v) + scaleK v a) (tapProduct as vs)

private theorem tapProduct_eq (z:List FK) (y:List FE2) :
    tapProduct z y =
      V.prodLF (fun i X => (1-X) + FE2.ofK (z.getD i 0) * X) z.length y := by
  induction z generalizing y with
  | nil => rfl
  | cons a z ih =>
    cases y with
    | nil =>
      rw [tapProduct,List.length_cons,V.prodLF,List.headD_nil,List.tail_nil,mul_zero,sub_zero,add_zero,one_mul]
      simp only [List.getD_cons_succ]
      rw [← ih]; cases z <;> rfl
    | cons v vs =>
      rw [tapProduct,List.length_cons,V.prodLF,List.headD_cons,List.tail_cons,V.m2B_mul,scaleK_eq,scalarMul,ih]
      simp only [List.getD_cons_zero,List.getD_cons_succ,mul_comm v]

private def evalTap (a:FK) (z:List FK) (y:List FE2) :=
  scaleK (tapProduct z y) a

private theorem evalTap_eq (a:FK) (z:List FK) (y:List FE2) :
    evalTap a z y=tapAt a z y := by
  rw [evalTap,scaleK_eq,scalarMul,tapProduct_eq,tapAt,mul_comm]

-- The 32-bit short encoding is linear. Each byte contributes one
-- value from a fixed table for its position in the word.
open Quad.Tasks.V15.Restore
private def bytesTable (k:Nat) := Array.ofFn (n:=256) fun i => short (i.val <<< k).toUInt32
private def bytes0:=bytesTable 0
private def bytes8:=bytesTable 8
private def bytes16:=bytesTable 16
private def bytes24:=bytesTable 24
private def byteAt (t:Array UInt64) (n k:Nat) := t.getD ((n >>> k) % 256) 0
private theorem byteAt_eq (n k:Nat) : byteAt (bytesTable k) n k=short (((n >>> k) % 256) <<< k).toUInt32:=by
  simp [byteAt,bytesTable,Array.getD_eq_getD_getElem?,Nat.mod_lt _ (by decide:0<256)]
private def shortBytes (n:UInt32) :=
  byteAt bytes0 n.toNat 0 ^^^ byteAt bytes8 n.toNat 8 ^^^
    byteAt bytes16 n.toNat 16 ^^^ byteAt bytes24 n.toNat 24
private theorem splitBytes (n:UInt32) :
    (((n.toNat >>> 0) % 256) <<< 0).toUInt32 ^^^
      (((n.toNat >>> 8) % 256) <<< 8).toUInt32 ^^^
      (((n.toNat >>> 16) % 256) <<< 16).toUInt32 ^^^
      (((n.toNat >>> 24) % 256) <<< 24).toUInt32 = n := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_xor,BitVec.getLsbD_xor,Nat.toUInt32_eq,UInt32.toBitVec_ofNat',BitVec.getLsbD_ofNat,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight,show 256=2^8 from rfl,Nat.testBit_mod_two_pow]
  have he (j:Nat) : n.toNat.testBit j=n.toBitVec.getLsbD j := by
    rw [← UInt32.toNat_toBitVec, BitVec.testBit_toNat]
  simp only [he]
  interval_cases i <;> simp
private theorem shortBytes_eq (n:UInt32) : shortBytes n=short n := by
  simp only [shortBytes,bytes0,bytes8,bytes16,bytes24,byteAt_eq,←short_xor,splitBytes]
private def powerList (z a:FK) : Nat → List FK
  | 0 => []
  | n+1 => a :: powerList z (kmul a z) n

private theorem powerList_get (z a:FK) (n i:Nat) (hi:i<n) :
    (powerList z a n).getD i 0=a*z^i := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [powerList]
    | succ i =>
      rw [powerList,kmul_eq,List.getD_cons_succ,ih _ i (by omega)]
      rw [pow_succ',mul_assoc]

-- Accumulate the nonzero denominators on the way down. On the way
-- back, one inverse supplies all the quotients, including zero slots.
open Quad.Tasks.V15.Restore
@[inline] private def doubleK (a:Ratio):Ratio :=
  let n:=a.n.sq
  let d:=a.d.sq
  ⟨n.sq + kmul beta d.sq,kmul n d⟩
@[inline] private def adjacentK (a b:Ratio):Ratio :=
  let t:=kmul a.n b.d
  let u:=kmul a.d b.n
  let d:=(t+u).sq
  ⟨kmul curveX d + kmul t u,d⟩
private theorem doubleK_eq (a:Ratio):doubleK a=twice a := by
  simp only [doubleK,twice,kmul_eq]
private theorem adjacentK_eq (a b:Ratio):adjacentK a b=adjacent a b := by
  simp only [adjacentK,adjacent,kmul_eq]
private def stepK (t m:Nat) (p:Pair) : Id (ForInStep Pair) :=
  let mid:=adjacentK p.1 p.2
  if t.testBit (t.log2 - 1 - m) then
    pure (.yield (mid,doubleK p.2))
  else
    pure (.yield (doubleK p.1,mid))
private theorem stepK_eq (t:Nat):stepK t=advance t := by
  funext m p
  simp only [stepK,advance,adjacentK_eq,doubleK_eq]
private def siteK (bits pos:Nat):Ratio :=
  let t:=1 + (pos <<< (32-bits))
  if t=1 then startPoint else
    let p:=(forIn [0:t.log2 - 1] (startPoint,twice startPoint) (stepK t)).run
    adjacentK p.1 p.2
private theorem siteK_eq (bits pos:Nat):siteK bits pos=site bits pos := by
  rw [site_eq]
  simp only [siteK,stepK_eq,adjacentK_eq,run]

@[inline] private def forwardK (p:Ratio) (j:Nat):Ratio :=
  ⟨p.n.sq + kmul (rootAt j).1 p.d.sq,kmul p.n p.d⟩
private theorem forwardK_eq (p:Ratio) (j:Nat):forwardK p j=forward p j := by
  simp only [forwardK,forward,kmul_eq]
-- Points in an outer window differ by 1024 times the base point.
-- Differential addition uses the x-coordinates of the two previous
-- points and the fixed step. Only the initial pair needs scalar ladders.
open SuffixCheckBridge SuffixCheckBridge.Matrix
open Quad.Tasks.Inner.Physical (curve order)
open Quad.Tasks.OuterSetup.Geometry.EC

private def deltaPoint : Nat → Ratio
  | 0 => startPoint
  | k+1 => doubleK (deltaPoint k)

private theorem delta_spec (k:Nat) (h:k≤10) : represents (deltaPoint k) (2^k) := by
  induction k with
  | zero => exact one_point
  | succ k ih =>
    rw [deltaPoint,doubleK_eq,pow_succ']
    apply doubled (ih (by omega)) (by positivity)
    have := Nat.pow_le_pow_right (n:=2) (by decide) h
    rw [pow_succ'] at this
    omega

private def deltaX : FK := (deltaPoint 10).n / (deltaPoint 10).d
private theorem deltaX_eq : base deltaX=abscissa 1024 := by
  have h:represents (deltaPoint 10) 1024:=delta_spec 10 le_rfl
  rw [deltaX,map_div₀,h.1,mul_div_cancel_right₀ _ ((map_ne_zero_iff base base.injective).mpr h.2)]

private def stride (p q:Ratio) : Ratio :=
  let t:=kmul q.n deltaX
  let u:=q.d
  let d:=(q.n + kmul q.d deltaX).sq
  ⟨kmul p.n d + kmul p.d (kmul t u),kmul p.d d⟩

private theorem stride_identity (j:Nat) (hj:1024<j) (ht:j+1024<4294967296) :
    abscissa j + abscissa 1024 ≠ 0 ∧
    (abscissa j + abscissa 1024)^2 * (abscissa (j+1024) + abscissa (j-1024)) =
      abscissa j * abscissa 1024 := by
  have ha:=order.finite (n:=j) (by omega) (by omega)
  have hb:=order.finite (n:=1024) (by decide) (by decide)
  have hx:abscissa j ≠ abscissa 1024:=by
    intro he
    rcases curve.equal _ _ ha hb he with h|h
    · have:=order.eq j 1024 h
      omega
    · have:=order.finite (n:=j+1024) (by omega) ht
      apply this
      rw [add_nsmul,h,neg_add_cancel]
  have hn:abscissa j + abscissa 1024 ≠ 0 :=
    fun h => hx (add_right_cancel (h.trans (Quad.Tasks.OuterSetup.Geometry.EC.twice _).symm))
  refine ⟨hn,?_⟩
  have hh:=(chord_pair (curve.curve _ ha) (curve.curve _ hb) hn).1
  obtain ⟨h₁,h₂⟩:=curve.neg _ hb
  have hl:=curve.add _ _ ha (neg_ne_zero.mpr hb) (by rw [h₁]; exact hx)
  rw [h₁,h₂] at hl
  have hp:j • Quad.Tasks.Inner.Physical.base + -(1024 • Quad.Tasks.Inner.Physical.base)=
      (j-1024) • Quad.Tasks.Inner.Physical.base:=by
    conv_lhs => lhs; rw [show j=j-1024+1024 by omega,add_nsmul]
    rw [add_assoc,add_neg_cancel,add_zero]
  rw [hp] at hl
  unfold abscissa
  rw [add_nsmul,curve.add _ _ ha hb hx,hl]
  exact hh

private theorem stride_ok {p q:Ratio} {j:Nat} (hp:represents p (j-1024)) (hq:represents q j)
    (hj:1024<j) (ht:j+1024<4294967296) : represents (stride p q) (j+1024) := by
  obtain ⟨hne,he⟩:=stride_identity j hj ht
  have hp':base p.d≠0:=(map_ne_zero_iff base base.injective).mpr hp.2
  have hq':base q.d≠0:=(map_ne_zero_iff base base.injective).mpr hq.2
  have hd:base (stride p q).d=base p.d*((abscissa j+abscissa 1024)^2*(base q.d)^2):=by
    simp only [stride,kmul_eq,base_sq,map_add,map_mul,hq.1,deltaX_eq]
    rw [mul_comm (base q.d) (abscissa 1024),←add_mul, mul_pow,←mul_assoc,mul_comm (base p.d),mul_assoc]
  constructor
  · rw [hd]
    simp only [stride,kmul_eq,base_sq,map_add,map_mul,hp.1,hq.1,deltaX_eq]
    rw [show abscissa (j-1024) = -abscissa (j-1024) from eq_neg_of_add_eq_zero_left (Quad.Tasks.OuterSetup.Geometry.EC.twice _)]
    linear_combination -(base p.d*(base q.d)^2) * he
  · apply (map_ne_zero_iff base base.injective).mp
    rw [hd]
    exact mul_ne_zero hp' (mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ hq'))

private def startAt (i:Nat):Ratio:=siteK 22 (i%2^22)
private theorem startAt_ok (i:Nat) : represents (startAt i) (addr 22 (i%2^22)) := by
  have h: i%2^22<2^22:=Nat.mod_lt _ (by decide)
  rw [startAt,siteK_eq,addr,mul_comm,←Nat.shiftLeft_eq]
  apply site_represents <;> rw [Nat.shiftLeft_eq] <;> omega

private def walkWindow (j:Nat) : Nat→Ratio×Ratio
  | 0 => (startAt j,startAt (j+1))
  | n+1 =>
    let p:=walkWindow j n
    let i:=(j+n+2)%2^22
    (p.2,if i<2 then startAt i else stride p.1 p.2)

private theorem walkWindow_ok (j n:Nat) :
    represents (walkWindow j n).1 (addr 22 ((j+n)%2^22)) ∧
    represents (walkWindow j n).2 (addr 22 ((j+n+1)%2^22)) := by
  induction n with
  | zero => exact ⟨startAt_ok _,startAt_ok _⟩
  | succ n ih =>
    rw [walkWindow]
    dsimp only
    rw [show j+(n+1)=j+n+1 by omega,show j+n+1+1=j+n+2 by omega]
    refine ⟨ih.2,?_⟩
    split
    · have hh:=startAt_ok ((j+n+2)%2^22)
      rw [Nat.mod_mod] at hh
      exact hh
    · rename_i h
      have ha:(j+n+2)%2^22<2^22:=Nat.mod_lt _ (by decide)
      have hm:addr 22 ((j+n+1)%2^22) - 1024=addr 22 ((j+n)%2^22):=by
        unfold addr; omega
      have hn:addr 22 ((j+n+1)%2^22) + 1024=addr 22 ((j+n+2)%2^22):=by
        unfold addr; omega
      rw [←hn]
      exact stride_ok (hm.symm ▸ ih.1) ih.2 (by unfold addr; omega) (by unfold addr; omega)

-- Walk the window once, recording the preceding point at each step.
private def pointsK (j:Nat) : Nat→(Ratio×Ratio) × List Ratio
  | 0 => ((startAt j,startAt (j+1)),[])
  | n+1 =>
    let v:=pointsK j n
    let i:=(j+n+2)%2^22
    ((v.1.2,if i<2 then startAt i else stride v.1.1 v.1.2),v.1.1::v.2)

private theorem pointsK_eq (j n:Nat) :
    pointsK j n=(walkWindow j n,(List.range n).reverse.map (fun i => (walkWindow j i).1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pointsK,ih,walkWindow,List.range_succ,List.reverse_append,List.map_append]
    rfl

private def rowsK (j n:Nat) := (pointsK j n).2.reverse
-- The same product runs across all the denominators of an opening.
-- The return value includes the inverse of the product on entry.
-- The forward sweep records each denominator and its numerator
-- multiplied by the product on entry. The backward sweep needs only
-- these two field elements, even when a denominator is zero.
private def gatherDen (p:Ratio) (j:Nat) (a:FK) : Nat→List (FK × FK)→FK × List (FK × FK)
  | 0,acc => (a,acc)
  | d+1,acc =>
    let b:=p.n + kmul p.d (rootAt j).2
    let u:=if b=0 then 1 else b
    let z:=if b=0 then 0 else kmul p.n a
    gatherDen (forwardK p j) (j+1) (kmul a u) d ((u,z)::acc)

private def recoverDen : List (FK × FK)→FK→List FK→FK × List FK
  | [],v,out => (v,out)
  | (u,z)::rest,v,out => recoverDen rest (kmul v u) (kmul v z::out)

private theorem gatherDen_ok (p:Ratio) (j d:Nat) (a:FK) (ha:a≠0)
    (acc:List (FK × FK)) (out:List FK) :
    let g:=gatherDen p j a d acc
    g.1≠0 ∧ recoverDen g.2 g.1⁻¹ out = recoverDen acc a⁻¹ ((scan p j d).reverse ++ out) := by
  induction d generalizing p j a acc with
  | zero => exact ⟨ha,rfl⟩
  | succ d ih =>
    rw [gatherDen,scan,List.reverse_append,List.reverse_singleton,List.append_assoc]
    simp only [kmul_eq,forwardK_eq,gain]
    split
    · rename_i hz
      simp only [hz,mul_one,inv_zero,mul_zero]
      refine (ih _ _ _ ha _).imp_right ?_
      intro h
      rw [h,recoverDen,kmul_eq,kmul_eq,mul_one,mul_zero]
      rfl
    · rename_i hz
      refine (ih _ _ _ (mul_ne_zero ha hz) _).imp_right ?_
      intro h
      rw [h,recoverDen,kmul_eq,kmul_eq]
      simp only [List.singleton_append]
      have hx : (a*(p.n + p.d*(rootAt j).2))⁻¹*(p.n + p.d*(rootAt j).2)=a⁻¹ := by field_simp
      have hy : (a*(p.n + p.d*(rootAt j).2))⁻¹*(p.n*a)=p.n*(p.n + p.d*(rootAt j).2)⁻¹ := by field_simp
      rw [hx,hy]

private def batchRows (d:Nat) : List Ratio→FK→FK × List (List FK)
  | [],a => (a⁻¹,[])
  | p::ps,a =>
    let g:=gatherDen p 0 a d []
    let r:=batchRows d ps g.1
    let v:=recoverDen g.2 r.1 []
    (v.1,v.2.reverse::r.2)

private theorem batchRows_eq (d:Nat) (ps:List Ratio) (a:FK) (ha:a≠0) :
    batchRows d ps a=(a⁻¹,ps.map fun p => scan p 0 d) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    have h:=gatherDen_ok p 0 d a ha [] []
    rw [batchRows,ih _ h.1,h.2,recoverDen,List.append_nil,List.reverse_reverse,List.map_cons]

-- Evaluate the whole tap as one fraction. This keeps the numerator
-- in the extension field and the denominator in the base field.
private def tapFactor (p:Ratio) (j:Nat) (y:FE2) : FK × FE2 :=
  let d:=p.n + kmul p.d (rootAt j).2
  if d=0 then (1,1-y)
  else (d,FE2.ofK d + scaleK y (p.n + d))

private theorem tapFactor_eq (p:Ratio) (j:Nat) (y:FE2) :
    let v:=tapFactor p j y
    v.1 ≠ 0 ∧ v.2 = ((1-y)+scaleK y (gain p j)) * FE2.ofK v.1 := by
  unfold tapFactor
  dsimp only
  rw [kmul_eq]
  split
  · rename_i hz
    simp [gain,hz,scaleK_eq,scalarMul,show FE2.ofK 0=0 from rfl,show FE2.ofK 1=1 from rfl]
  · rename_i hz
    let d:=p.n + p.d*(rootAt j).2
    have h : gain p j * d=p.n:=by
      unfold gain d
      rw [mul_assoc,inv_mul_cancel₀ hz,mul_one]
    refine ⟨hz,?_⟩
    simp only [scaleK_eq,scalarMul]
    change FE2.ofK d + y * FE2.ofK (p.n + d) =
      ((1-y) + y * FE2.ofK (gain p j)) * FE2.ofK d
    rw [show FE2.ofK (p.n+d)=FE2.ofK p.n+FE2.ofK d from FE2.ofKRingHom.map_add _ _,
      ← h,show FE2.ofK (gain p j*d)=FE2.ofK (gain p j)*FE2.ofK d from FE2.ofKRingHom.map_mul _ _,
      sub_eq_add_neg,CharTwo.neg_eq]
    ring

private def tapFraction (p:Ratio) (j:Nat) : Nat→List FE2→FK × FE2
  | 0,_ => (1,1)
  | d+1,ys =>
    let f:=tapFactor p j (ys.headD 0)
    let g:=tapFraction (forwardK p j) (j+1) d ys.tail
    (kmul f.1 g.1,V.m2B f.2 g.2)

private theorem tapFraction_eq (p:Ratio) (j d:Nat) (ys:List FE2) (hy:ys.length=d) :
    let v:=tapFraction p j d ys
    v.1 ≠ 0 ∧ v.2 = tapProduct (scan p j d).reverse ys * FE2.ofK v.1 := by
  induction d generalizing p j ys with
  | zero => simp [tapFraction,scan,tapProduct,show FE2.ofK 1=1 from rfl]
  | succ d ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      have h:=ih (forward p j) (j+1) ys (by simpa using hy)
      have h' := tapFactor_eq p j y
      rw [tapFraction,forwardK_eq,scan,List.reverse_append,List.reverse_singleton,List.singleton_append,tapProduct]
      simp only [List.headD_cons,List.tail_cons,kmul_eq,V.m2B_mul]
      refine ⟨mul_ne_zero h'.1 h.1,?_⟩
      rw [h'.2,h.2,show FE2.ofK ((tapFactor p j y).1*(tapFraction (forward p j) (j+1) d ys).1)=
        FE2.ofK (tapFactor p j y).1 * FE2.ofK (tapFraction (forward p j) (j+1) d ys).1 from FE2.ofKRingHom.map_mul _ _]
      simp only [mul_assoc,mul_left_comm,mul_comm]

-- The root used in the numerator of the next point is the square
-- of the root used in the current denominator. Compute that denominator
-- once and square it to obtain the next numerator.
private theorem root_square (j:Nat) : (rootAt j).1 = (rootAt j).2.sq := by
  by_cases h : j < 16
  · have a := rootAt_image 16 j (15-j) le_rfl (by omega)
    apply base.injective
    rw [a.1,base_sq,a.2]
  · have hz : roots.size = 16 := by
      let f (b:FK × Array (FK × FK)) (_:Nat) :=
        (FK.frob 31 b.1,b.2.push (FK.frob 31 b.1, FK.frob 31 (FK.frob 31 b.1)))
      have aux (l:List Nat) (b:FK × Array (FK × FK)) : (l.foldl f b).2.size = b.2.size + l.length := by
        induction l generalizing b with
        | nil => simp
        | cons a l ih => simp only [List.foldl_cons,ih,f,Array.size_push,List.length_cons]; omega
      have he : roots = ((List.range' 0 16).foldl f (beta,#[])).2 := by simp [roots,f]
      rw [he,aux]
      rfl
    simp [rootAt,Array.getElem?_eq_none (show roots.size ≤ j by omega)]
    rfl

private structure TapInput where
  point : FE2
  real : UInt64
  imag : UInt64

@[inline] private def prepareTap (y:FE2) : TapInput :=
  ⟨y,V.rev64 y.re.val,V.rev64 y.im.val⟩

@[inline] private def tapScale (y:TapInput) (b:FK) : FE2 :=
  let r:=V.rev64 b.val
  let prod:=fun (z v:UInt64) =>
    FK.mk (FK.reduce (V.Nine.fast z b.val) (V.rev64 (V.Nine.fast v r) >>> 1))
  ⟨prod y.point.re.val y.real,prod y.point.im.val y.imag⟩

private theorem tapScale_eq (y:FE2) (b:FK) :
    tapScale (prepareTap y) b = scaleK y b := rfl

@[inline] private def tapStep (p:Ratio) (j:Nat) (y:TapInput) : (FK × FE2) × Ratio :=
  let u:=kmul p.d (rootAt j).2
  let d:=p.n + u
  let f:=if d=0 then (1,1-y.point) else (d,FE2.ofK d + tapScale y u)
  (f,⟨d.sq,kmul p.n p.d⟩)

private theorem tapStep_eq (p:Ratio) (j:Nat) (y:FE2) :
    tapStep p j (prepareTap y) = (tapFactor p j y,forwardK p j) := by
  simp only [tapStep,tapFactor,forwardK,tapScale_eq,kmul_eq,root_square,FK.sq_eq_mul]
  have h : p.n + (p.n + p.d * (rootAt j).2) = p.d * (rootAt j).2 := by
    rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw [h]
  congr 2
  rw [add_mul,mul_add,mul_add,mul_comm (p.d * (rootAt j).2) p.n,
    ←add_assoc,add_assoc (p.n*p.n),CharTwo.add_self_eq_zero,add_zero]
  ring

-- Keep both curve limbs in the loop arguments. There is no need
-- to allocate a point or a pair of factors for each coordinate.
private structure TapProduct where
  den : UInt64
  num : FE2

@[inline] private def productWords (x y rx ry:UInt64) : UInt64 :=
  FK.reduce (V.Nine.fast x y) (V.rev64 (V.Nine.fast rx ry) >>> 1)

private theorem productWords_eq (x y:FK) :
    productWords x.val y.val (V.rev64 x.val) (V.rev64 y.val) = (kmul x y).val := rfl

private def rootWords := roots.map fun z => (z.2.val,V.rev64 z.2.val)

private theorem rootWords_eq (j:Nat) :
    rootWords.getD j (0,0) = ((rootAt j).2.val,V.rev64 (rootAt j).2.val) := by
  simp only [rootWords,rootAt,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases roots[j]? <;> rfl

private def fractionWords (n d:UInt64) (j:Nat) : Nat→List TapInput→TapProduct
  | 0,_ => ⟨1,1⟩
  | k+1,ys =>
    let y:=ys.headD (prepareTap 0)
    let w:=rootWords.getD j (0,0)
    let rd:=V.rev64 d
    let u:=productWords d w.1 rd w.2
    let z:=n ^^^ u
    let h:=productWords n d (V.rev64 n) rd
    let g:=fractionWords (FK.sq ⟨z⟩).val h (j+1) k ys.tail
    if z=0 then ⟨g.den,V.m2B (1-y.point) g.num⟩
    else
      let v:=V.rev64 u
      let a:=productWords y.point.re.val u y.real v
      let b:=productWords y.point.im.val u y.imag v
      let c:=productWords z g.den (V.rev64 z) (V.rev64 g.den)
      ⟨c,V.m2B ⟨⟨z ^^^ a⟩,⟨b⟩⟩ g.num⟩

private theorem fractionWords_eq (p:Ratio) (j k:Nat) (ys:List FE2) :
    fractionWords p.n.val p.d.val j k (ys.map prepareTap) =
      ⟨(tapFraction p j k ys).1.val,(tapFraction p j k ys).2⟩ := by
  induction k generalizing p j ys with
  | zero => rfl
  | succ k ih =>
    have hh : (ys.map prepareTap).headD (prepareTap 0) = prepareTap (ys.headD 0) := by cases ys <;> rfl
    have ht : (ys.map prepareTap).tail = ys.tail.map prepareTap := by cases ys <;> rfl
    rw [fractionWords,hh,ht,rootWords_eq,productWords_eq p.d (rootAt j).2,productWords_eq p.n p.d]
    let u:=kmul p.d (rootAt j).2
    let z:=p.n+u
    let q:Ratio:=⟨z.sq,kmul p.n p.d⟩
    have he: q=forwardK p j := congrArg Prod.snd (tapStep_eq p j (ys.headD 0))
    have hp: tapFactor p j (ys.headD 0) =
        if z=0 then (1,1-ys.headD 0) else (z,FE2.ofK z + tapScale (prepareTap (ys.headD 0)) u) :=
      (congrArg Prod.fst (tapStep_eq p j (ys.headD 0))).symm
    have hi:=ih q (j+1) ys.tail
    change fractionWords (FK.sq ⟨p.n.val ^^^ u.val⟩).val (kmul p.n p.d).val (j+1) k (ys.tail.map prepareTap) = _ at hi
    rw [hi,tapFraction,←he,hp]
    dsimp only
    change (if z.val=0 then _ else _) = _
    by_cases hz:z=0
    · have h0:z.val=0:=congrArg FK.val hz
      simp only [h0,hz,↓reduceIte,kmul_eq,one_mul]
      rfl
    · have h0:z.val≠0:=fun e => hz (congrArg FK.mk e)
      simp only [h0,hz,↓reduceIte]
      apply congrArg₂ TapProduct.mk rfl
      apply congrArg (fun x => V.m2B x (tapFraction q (j+1) k ys.tail).2)
      apply V.fe2_ext_val
      · rfl
      · rw [V.fe2_add_im_val]
        change _ = (0:UInt64) ^^^ _
        rw [UInt64.zero_xor]
        rfl

private def preparedFraction (p:Ratio) (j k:Nat) (ys:List TapInput) : FK × FE2 :=
  let t:=fractionWords p.n.val p.d.val j k ys
  (⟨t.den⟩,t.num)

private theorem preparedFraction_eq (p:Ratio) (j k:Nat) (ys:List FE2) :
    preparedFraction p j k (ys.map prepareTap) = tapFraction p j k ys := by
  rw [preparedFraction,fractionWords_eq]

-- One inverse serves all the taps in the opening. At the return step
-- the product of preceding denominators recovers the current reciprocal.
private def tapRows (d:Nat) (ys:List TapInput) : List Ratio→FK→FK × List FE2
  | [],a => (a⁻¹,[])
  | p::ps,a =>
    let f:=preparedFraction p 0 d ys
    let r:=tapRows d ys ps (kmul a f.1)
    (kmul r.1 f.1,scaleK f.2 (kmul r.1 a)::r.2)

private theorem tapRows_correct (d:Nat) (ys:List FE2) (hy:ys.length=d) (ps:List Ratio) (a:FK) (ha:a≠0) :
    tapRows d (ys.map prepareTap) ps a =
      (a⁻¹,ps.map fun p => tapProduct (scan p 0 d).reverse ys) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    have h:=tapFraction_eq p 0 d ys hy
    rw [tapRows,preparedFraction_eq]
    simp only [kmul_eq]
    rw [ih _ (mul_ne_zero ha h.1),List.map_cons]
    simp only [scaleK_eq,scalarMul,h.2]
    have h0 : (a * (tapFraction p 0 d ys).1)⁻¹ * (tapFraction p 0 d ys).1 = a⁻¹ := by
      have hd:=h.1
      field_simp
    have h1 : (a * (tapFraction p 0 d ys).1)⁻¹ * a = (tapFraction p 0 d ys).1⁻¹ := by
      have hd:=h.1
      field_simp
    rw [h0,h1,mul_assoc,← show FE2.ofK ((tapFraction p 0 d ys).1 * (tapFraction p 0 d ys).1⁻¹) =
      FE2.ofK (tapFraction p 0 d ys).1 * FE2.ofK (tapFraction p 0 d ys).1⁻¹ from FE2.ofKRingHom.map_mul _ _,
      mul_inv_cancel₀ h.1,show FE2.ofK 1=1 from rfl,mul_one]

private theorem tap_split (z:List FK) (x y:List FE2) :
    tapProduct z (x++y)=tapProduct (z.take x.length) x * tapProduct (z.drop x.length) y := by
  induction x generalizing z with
  | nil => simp [tapProduct]
  | cons a x ih =>
    cases z with
    | nil => simp [tapProduct]
    | cons b z =>
      simp only [List.cons_append,List.length_cons,List.take_succ_cons,List.drop_succ_cons,
        tapProduct,V.m2B_mul,ih,mul_assoc]

private theorem tapProduct_reverse (a:List FK) (b:List FE2) (h:a.length=b.length) :
    tapProduct a.reverse b.reverse = tapProduct a b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [tapProduct]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have hl:a.length=b.length:=by simpa using h
      rw [List.reverse_cons,List.reverse_cons,tap_split]
      rw [show b.reverse.length=a.reverse.length by simpa using hl.symm,List.take_left,List.drop_left,ih _ hl]
      simp only [tapProduct,V.m2B_mul]
      rw [mul_one,mul_comm]

private theorem scan_length (p:Ratio) (j d:Nat) : (scan p j d).length=d := by
  induction d generalizing p j with
  | zero => rfl
  | succ d ih => simp [scan,ih]

-- All the rows in a round use the same evaluation point. Keep its
-- reversed word pairs outside the loop over openings.
private structure TapPoint where
  coords : List FE2
  inputs : List TapInput
  same : inputs = coords.reverse.map prepareTap

@[noinline] private def tapPoint (y:List FE2) : TapPoint :=
  ⟨y,y.reverse.map prepareTap,rfl⟩

private def evalRows (d:Nat) (ys:TapPoint) (ps:List Ratio) :=
  if ys.coords.length=d then (tapRows d ys.inputs ps 1).2
  else (batchRows d ps 1).2.map fun z => tapProduct z ys.coords

private theorem evalRows_eq (d:Nat) (ys:List FE2) (ps:List Ratio) :
    evalRows d (tapPoint ys) ps=(batchRows d ps 1).2.map fun z => tapProduct z ys := by
  unfold evalRows tapPoint
  dsimp only
  by_cases h : ys.length=d
  · rw [ite_eq_left h]
    rw [tapRows_correct _ _ (by simpa using h) _ _ one_ne_zero,batchRows_eq _ _ _ one_ne_zero,List.map_map]
    simp only [Function.comp_def]
    apply List.map_congr_left
    intro p _
    exact tapProduct_reverse _ _ ((scan_length _ _ _).trans h.symm)
  · rw [ite_eq_right h]

private theorem tap_at (ys:List FE2) (zs:List (List FK)) (i:Nat) :
    (zs.map fun z => tapProduct z ys).getD i 1=tapProduct (zs.getD i []) ys := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases zs[i]? <;> rfl

private def outerBatch (j:Nat) := (batchRows 16 (rowsK j 25) 1).2
private theorem outerBatch_eq (j:Fin (2^22)) (i:Fin 25) :
    (outerBatch j.val).getD i.val []=outerFactors j i := by
  have h:represents ((walkWindow j.val i.val).1) (addr 22 ((j.val+i.val)%2^22)):=
    (walkWindow_ok _ _).1
  have hr:((rowsK j.val 25).map fun p => scan p 0 16).getD i.val []=
      scan (walkWindow j.val i.val).1 0 16:=by
    simp only [rowsK,pointsK_eq,List.map_reverse,List.reverse_reverse,List.getD_eq_getElem?_getD,
      List.getElem?_map,List.getElem?_range,i.isLt,Option.map_some,Option.getD_some]
  rw [outerBatch,batchRows_eq _ _ _ one_ne_zero,hr,outerFactors]
  apply List.map_injective_iff.mpr base.injective
  rw [X.Geo.scan_eq 16 (by decide) _ _ h (X.Geo.regular (by decide) (by decide) _),
      localFactors_eq (.inl rfl) (by decide) (Nat.mod_lt _ (by decide))]

private def middleBatch (z:Nat) :=
  (batchRows 12 (List.ofFn fun i:Fin 8 => siteK 20 ((z >>> (20*i.val)) % 2^20)) 1).2
private theorem middleBatch_eq (z:Nat) (i:Fin 8) :
    (middleBatch z).getD i.val []=localFactors 20 12 ((z >>> (20*i.val)) % 2^20) := by
  simp only [middleBatch,batchRows_eq _ _ _ one_ne_zero,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.map_some,Option.getD_some,
    siteK_eq,localFactors]

-- Accumulate the four active product limbs of the weighted taps
-- and perform the field reduction once per opening.
@[specialize] private def weightedTaps (n:Nat) (values:List FE2) (w:Fin n→FK) : FE2 :=
  V.sumU (fun j =>
    if hj:j<n then V.m2UK (w ⟨j,hj⟩).val (values.getD j 1)
    else V.U6.zero) 0 n

private theorem weightedTaps_eq (n:Nat) (values:List FE2) (w:Fin n→FK) :
    weightedTaps n values w = total fun i => scaleK (values.getD i.val 1) (w i) := by
  rw [weightedTaps,V.sumU_eq,Nat.sub_zero,←List.range_eq_range',total_sum]
  rw [← Lvm.E2V.sumF_eq_sum,Lvm.E2V.sumF_map_range,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [i.isLt,↓reduceDIte,Fin.eta,V.fin_m2UK_eq,scaleK_eq,scalarMul]
  rw [mul_comm]
  rfl

private def midAt (r:OpenRow) (y:TapPoint) :=
  let d:=r.setup.headD default
  let z:=RecursionFast.ofLE d.toList
  let seed:FK:=⟨(z >>> 192).toUInt64⟩
  let ws:=powerList seed seed 8
  let values:=evalRows 12 y (List.ofFn fun i:Fin 8 => siteK 20 ((z >>> (20*i.val)) % 2^20))
  weightedTaps 8 values (fun i => ws.getD i.val 0)
private theorem midAt_eq (r:OpenRow) (y:List FE2) :
    midAt r (tapPoint y) = ∑ j:Fin 4096, config.middle (rowIndex 21 r) r.setup j * eqBitsF 12 j.val y := by
  have len (i:Fin 8) : (middleFactors (r.setup.headD default) i).length=12 := by
    have h:=congrArg List.length (middleFactors_eq (r.setup.headD default) i)
    simpa only [List.length_map,SuffixCheckBridge.Matrix.size_factors] using h
  have weight (i:Fin 8) (b:Digest) :
      let seed:FK:=⟨(RecursionFast.ofLE b.toList >>> 192).toUInt64⟩
      (powerList seed seed 8).getD i.val 0=middleWeight b i := by
    dsimp only
    rw [powerList_get _ _ _ _ i.isLt,middleWeight,pow_succ']
  simp only [midAt,weightedTaps_eq,evalRows_eq,tap_at,weight]
  change total (fun i:Fin 8 => evalTap (middleWeight (r.setup.headD default) i)
    ((middleBatch (RecursionFast.ofLE (r.setup.headD default).toList)).getD i.val []) y)=_
  simp only [evalTap_eq,middleBatch_eq]
  change total (fun i => tapAt (middleWeight (r.setup.headD default) i) (middleFactors (r.setup.headD default) i) y)=_
  simp only [total_sum,tapAt_eq _ _ (len _),config,middleEval,gather_sum,scalarSum,sum_mul]
  rw [sum_comm]
-- Use the index directly. Fin.cases traverses all previous indices at run time.
private def weightAt (ds : Fin 3 → Nat) (i : Fin 25) : FK :=
  if h : i.val = 0 then 1 else
    let a := (finProdFinEquiv (m:=3) (n:=8)).symm (⟨i.val - 1, by omega⟩ : Fin 24)
    ⟨shortBytes (((ds a.1) >>> (32*a.2.val)).toUInt32)⟩
private theorem weightAt_eq (ds : List Digest) : weightAt (fun i => RecursionFast.ofLE (ds[i.val]?.getD default).toList) = outerWeight ds := by
  funext i
  cases i using Fin.cases with
  | zero => simp [weightAt, outerWeight, chunk]
  | succ i => simp only [weightAt, outerWeight, chunk,Fin.cases_succ,Fin.val_succ,Nat.succ_ne_zero,↓reduceDIte,Nat.add_sub_cancel,Fin.eta,shortBytes_eq]

-- A scalar fold gives four one-variable factors. Check the factorization once
-- for each block. Zero normalizers can always use the general formula.
open Lvm6.V (eqBitsF)
private structure Tensor4 where
  scale : FE2
  point : List FE2
private def tensor4 (x:Vec 16) : Tensor4 :=
  let r := fun t : FE2 => t / (1 + t)
  ⟨total x,[r (x 1),r (x 2),r (x 4),r (x 8)]⟩
-- The entries of the four-variable equality table share their
-- intermediate products. Build the table once for all sixteen lanes.
private theorem tableBits (s:List FE2) (j:Nat) :
    Lvm.E2V.eqAtF s j=eqBitsF s.length j s := by
  induction s generalizing j with
  | nil => rfl
  | cons x s ih =>
    rw [Lvm.E2V.eqAtF_succ, ih, List.length_cons]
    simp only [eqBitsF,V.prodLF,List.headD_cons,List.tail_cons,Nat.testBit_zero,
      Nat.testBit_succ,decide_eq_true_eq,sub_eq_add_neg,CharTwo.neg_eq]

private def represents (q:Tensor4) (x:Vec 16) : Bool :=
  let table:=V.eqKernelAFB q.point
  let coeff:=V.prepareField q.scale
  q.point.length == 4 && (List.ofFn fun i:Fin 16 =>
    decide (x i = V.m2Prepared coeff (table.getD i.val 0))).all id

private theorem represents_eq {q:Tensor4} {x:Vec 16} (hx:represents q x) (i:Fin 16) :
    x i = q.scale * eqBitsF 4 i.val q.point := by
  simp only [represents,Bool.and_eq_true,beq_iff_eq] at hx
  have h := List.all_eq_true.mp hx.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hi : i.val < 2 ^ q.point.length := by rw [hx.1]; exact i.isLt
  have ht : x i = V.m2Prepared (V.prepareField q.scale)
      ((V.eqKernelAFB q.point).getD i.val 0) := of_decide_eq_true h
  rw [ht,V.m2Prepared_eq,V.m2B_mul,V.eqKernelAFB_eq,V.eqKernelAF_getD,
    ite_eq_left hi,tableBits,hx.1]
-- A scalar fold lets us evaluate the four low coordinates of each tap
-- directly at the same point. Keep the original sum for arbitrary weights.
private def lowTap (x:Vec 16) (q:Tensor4) (ok:Bool) (z:List FK) (a:FK) :=
  if ok then V.m2B q.scale (evalTap a z q.point)
  else
    let lo:=expand z a
    total fun u:Fin 16 => (x u).mulK (lo[u.val]?.getD 0)

private theorem lowTap_eq (x:Vec 16) (q:Tensor4) (z:List FK) (a:FK) (hz:z.length=4) :
    lowTap x q (represents q x) z a =
      total fun u:Fin 16 => x u * FE2.ofK ((expand z a)[u.val]?.getD 0) := by
  unfold lowTap
  split
  · next h =>
    rw [V.m2B_mul,evalTap_eq,tapAt_sum,hz,←Fin.sum_univ_eq_sum_range,mul_sum,total_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [represents_eq h,←array_expansion,Array.getElem?_toList]
    simp only [mul_assoc,mul_left_comm,mul_comm]
  · simp only [scalarMul]

private def outerAt (r:OpenRow) (x:Vec 16) (q:Tensor4) (ok:Bool) (y:List FE2) (point:TapPoint) :=
  let words:=capture (fun i:Fin 3 => RecursionFast.ofLE (r.setup[i.val]?.getD default).toList)
  let a:=weightAt words.get
  let j:=(rowIndex 22 r).val
  if ok then
    let values:=evalRows 16 point (rowsK j 25)
    V.m2B q.scale (weightedTaps 25 values a)
  else
    let points:=outerBatch j
    total fun i:Fin 25 =>
      let z:=points.getD i.val []
      V.m2B (lowTap x q ok (z.take 4) (a i)) (evalTap 1 (z.drop 4) y)
private theorem outerAt_direct (r:OpenRow) (x:Vec 16) (q:Tensor4) (ok:Bool) (y:List FE2)
    (hq:q.point.length=4) :
    outerAt r x q ok y (tapPoint (q.point ++ y)) =
      let words:=capture (fun i:Fin 3 => RecursionFast.ofLE (r.setup[i.val]?.getD default).toList)
      let a:=weightAt words.get
      let points:=outerBatch (rowIndex 22 r).val
      total fun i:Fin 25 =>
        let z:=points.getD i.val []
        V.m2B (lowTap x q ok (z.take 4) (a i)) (evalTap 1 (z.drop 4) y) := by
  simp only [outerAt,weightedTaps_eq]
  split
  · rename_i h
    simp only [evalRows_eq,tap_at]
    simp only [outerBatch,lowTap,h,ite_true,evalTap,scaleK_eq,scalarMul,
      V.m2B_mul,tap_split,hq,show FE2.ofK 1=1 from rfl,mul_one]
    simp only [total_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [mul_assoc,mul_left_comm,mul_comm]
  · rfl
private theorem outerAt_eq (r:OpenRow) (x:Vec 16) (y:List FE2) :
    outerAt r x (tensor4 x) (represents (tensor4 x) x) y (tapPoint ((tensor4 x).point ++ y)) = ∑ j:Fin 4096,lowContract (rowIndex 22 r) r.setup x j * eqBitsF 12 j.val y := by
  have len (i:Fin 25) : (outerFactors (rowIndex 22 r) i).length=16 := by
    have h:=congrArg List.length (outerFactors_eq (rowIndex 22 r) i)
    simpa only [List.length_map,SuffixCheckBridge.Matrix.size_factors] using h
  have small (i:Fin 25) : 4≤(outerFactors (rowIndex 22 r) i).length := (len i).symm ▸ (by decide:4≤16)
  have high (i:Fin 25) : ((outerFactors (rowIndex 22 r) i).drop 4).length=12 := by
    rw [List.length_drop,len]
  rw [outerAt_direct _ _ _ _ _ (by rfl)]
  simp only [capture_eq,weightAt_eq,outerBatch_eq,evalTap_eq,V.m2B_mul]
  have low (i:Fin 25) := lowTap_eq x (tensor4 x) ((outerFactors (rowIndex 22 r) i).take 4)
    (outerWeight r.setup i) (by rw [List.length_take,Nat.min_eq_left (small i)])
  simp only [low]
  change total (fun i => (total fun u:Fin 16 => x u * FE2.ofK ((expand ((outerFactors (rowIndex 22 r) i).take 4) (outerWeight r.setup i))[u.val]?.getD 0)) * tapAt 1 ((outerFactors (rowIndex 22 r) i).drop 4) y)=_
  simp only [total_sum,tapAt_eq _ _ (high _),lowContract,prep_eq _ _ _ small,
    gather_sum,scalarSum,split_at _ _ (small _),scalarProd,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]

private theorem bits_product (n j:Nat) (v:List FE2) :
    eqBitsF n j v=∏ i:Fin n,(if j.testBit i.val then v.getD i.val 0 else 1-v.getD i.val 0) := by
  induction n with
  | zero => simp [eqBitsF,V.prodLF]
  | succ n ih =>
    rw [eqBitsF,prodLF_snoc',←eqBitsF,ih,Fin.prod_univ_castSucc]
    rfl
private theorem probe_sum (n:Nat) (v y:List FE2) :
    V.eqLF n v y = ∑ j∈range (2^n),eqBitsF n j v * eqBitsF n j y := by
  induction n with
  | zero => simp [V.eqLF,V.prodLF,eqBitsF]
  | succ n ih =>
    have hs (u:Nat) (x:List FE2) : eqBitsF (n+1) u x = eqBitsF n u x *
        (if u.testBit n then x.getD n 0 else 1-x.getD n 0) := by
      rw [eqBitsF,prodLF_snoc']; rfl
    rw [V.eqLF,prodLF_snoc',←V.eqLF,ih,pow_succ,mul_two,sum_range_add,sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h:=mem_range.mp hi
    simp only [hs,eqBitsF_two_pow_add,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow h,
      Bool.false_eq_true,ite_false,ite_true,Bool.not_false]
    simp only [add_mul,mul_add,mul_assoc,mul_comm,mul_left_comm,add_comm]
-- The low and high parts of a probe are both equality polynomials.
-- In characteristic two the local factor is 1 + a + b.
private theorem probeEval_eq : ∀ (n:Nat) (a b:List FE2),
    Subfield32.Fast.eqLFB n a b=V.eqLF n a b
  | 0,_,_ => rfl
  | n+1,a,b => by
    unfold Subfield32.Fast.eqLFB V.eqLF
    rw [V.prodLF,V.m2B_mul,probeEval_eq n a.tail b.tail]
    have hd:a.headD 0=a.getD 0 0:=by cases a <;> rfl
    have ht : ∀ i,a.tail.getD i 0=a.getD (i+1) 0:=fun i => by cases a <;> rfl
    have hs (x:FE2) : 1-x=1+x:=by
      rw [sub_eq_add_neg,CharTwo.neg_eq]
    rw [hd,hs,hs,←V.eqPt_term]
    refine congrArg₂ (· * ·) rfl ?_
    exact V.prodLF_congr' n _ _ (fun i _ _ => by rw [ht i]) b.tail

private def probeAt (v:Vec 12) (y:List FE2) :=
  Subfield32.Fast.eqLFB 12 (List.ofFn v) y

private theorem probeAt_eq (v:Vec 12) (y:List FE2) :
    probeAt v y = ∑ j:Fin 4096,mle v j * eqBitsF 12 j.val y := by
  rw [probeAt,probeEval_eq,probe_sum,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [bits_product,mle_unfold]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left (Fin.isLt _),Fin.eta,Option.getD_some]

private def probeLow (x:Vec 16) (q:Tensor4) (ok:Bool) (v:Vec 4) :=
  if ok then V.m2B q.scale (Subfield32.Fast.eqLFB 4 (List.ofFn v) q.point)
  else contract x (mle v)

private theorem probeLow_eq (x:Vec 16) (q:Tensor4) (v:Vec 4) :
    probeLow x q (represents q x) v=contract x (mle v) := by
  unfold probeLow
  split
  · next h =>
    rw [V.m2B_mul,probeEval_eq,probe_sum,←Fin.sum_univ_eq_sum_range,mul_sum,contract_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [represents_eq h,bits_product 4 i.val (List.ofFn v),mle_unfold]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left (Fin.isLt _),Fin.eta,Option.getD_some]
    simp only [mul_assoc,mul_left_comm,mul_comm]
  · rfl

private def pairAt (x:Vec 16) (q:Tensor4) (ok:Bool) (v:Vec 16) (y:List FE2) :=
  V.m2B (probeLow x q ok (lo v)) (probeAt (hi v) y)

private theorem pairAt_eq (x v:Vec 16) (q:Tensor4) (y:List FE2) :
    pairAt x q (represents q x) v y=∑ j:Fin 4096,bindPart x v j * eqBitsF 12 j.val y := by
  simp only [pairAt,V.m2B_mul,probeLow_eq,probeAt_eq,bindPart,store_id,mul_sum,mul_assoc]

private theorem batchAt {b:Nat} (h:Vec 4096) (a:Fin b→Vec 4096)
    (v:Fin 4096→FE2 × FE2) (z:FE2) (y:List FE2) :
    batch z (series (∑ j,h j * eqBitsF 12 j.val y)
      (fun i => ∑ j,a i j * eqBitsF 12 j.val y)
      (∑ j,(v j).1 * eqBitsF 12 j.val y,∑ j,(v j).2 * eqBitsF 12 j.val y)) =
    ∑ j,batch z (series (h j) (fun i => a i j) (v j)) * eqBitsF 12 j.val y := by
  have hs : series (∑ j,h j * eqBitsF 12 j.val y)
      (fun i => ∑ j,a i j * eqBitsF 12 j.val y)
      (∑ j,(v j).1 * eqBitsF 12 j.val y,∑ j,(v j).2 * eqBitsF 12 j.val y) =
     fun k => ∑ j,series (h j) (fun i => a i j) (v j) k * eqBitsF 12 j.val y := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [series,Fin.cons_zero]
    · simp only [series,Fin.cons_succ]
      refine Fin.addCases (fun a => ?_) (fun c => ?_) i
      · simp only [Fin.append_left]
      · fin_cases c <;> simp [Fin.append_right]
  rw [hs]
  simp only [batch,total_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_right_comm _ _ _

private theorem combineProbes (c:Vec 18) (f:Fin 18→Vec 4096) (y:List FE2) :
    total (fun i => c i * (∑ j,f i j * eqBitsF 12 j.val y)) =
    ∑ j:Fin 4096, total (fun i => c i * f i j) * eqBitsF 12 j.val y := by
  simp only [total_sum,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
-- A single Horner pass evaluates the batch of openings. The original
-- specification uses the power of the challenge for each position.
private def horner (z:FE2) : List FE2 → FE2
  | [] => 0
  | x::xs => x + V.m2B z (horner z xs)

private theorem horner_eq (z:FE2) (n:Nat) (d:Vec n) :
    horner z (List.ofFn d) = total fun i => d i * z^i.val := by
  induction n with
  | zero => simp [horner,ProjectedRun.total]
  | succ n ih =>
    rw [List.ofFn_succ,horner,ih,V.m2B_mul]
    simp only [total_sum]
    rw [Fin.sum_univ_succ,mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ']
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_assoc,mul_left_comm,mul_comm]

private def fastBatch {n:Nat} (z:FE2) (d:Vec (n+1)) := horner z (List.ofFn d)

private theorem fastBatch_eq {n:Nat} (z:FE2) (d:Vec (n+1)) : fastBatch z d = batch z d :=
  horner_eq z _ d

private def secondAt (q:Parsed) {p:Nat} (rs:Fin p→OpenRow) (x:Vec 16) (y:List FE2) :=
  let v:=capture (probeValues q)
  let t:=Terms.outer q
  let f:=Terms.middle q
  let ot:=capture t.probes
  let mt:=capture f.probes
  let low:=tensor4 x
  let ok:=represents low x
  let point:=tapPoint (low.point ++ y)
  let firstProbes:=total fun i:Fin 18 => V.m2B (ot.get i).1 (pairAt x low ok (ot.get i).2 y)
  fastBatch (direct q.first.carry.draw) (series firstProbes
    (capture (fun i => outerAt (rs i) x low ok y point)).get
    (pairAt x low ok (fun i => v.get (Fin.castAdd 16 i)) y,
     pairAt x low ok (fun i => v.get (Fin.natAdd 16 i)) y)) +
    total (fun i:Fin 18 => V.m2B (mt.get i).1 (probeAt (mt.get i).2 y))
private theorem probes_sum (x:Vec 16) (f:Terms 60 16) (j:Fin 4096) :
    total (fun i:Fin 18 => f.probeCoeff i*bindPart x (f.probePoint i) j) =
      contract x (fun u => probePart f (coord j u)) := by
  simp only [bindPart_eq,contract_eq,probePart,total_sum,coord,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
private theorem secondAt_eq (q:Parsed) (c:FClaim) {p:Nat} (rs:Fin p→OpenRow) (y:List FE2) :
    secondAt q rs (dual (Terms.middle q)) y =
    ∑ j:Fin 4096,(fast_second q (start q c) rs).w j * eqBitsF 12 j.val y := by
  let x:=dual (Terms.middle q)
  let v:=probeValues q
  let h:=fun j => contract x (fun u => probePart (Terms.outer q) (coord j u))
  have coeff {p m:Nat} (f:Terms p m) (i:Fin 18) : (f.probes i).1=f.probeCoeff i:=rfl
  have point {p m:Nat} (f:Terms p m) (i:Fin 18) : (f.probes i).2=f.probePoint i:=rfl
  simp only [secondAt,V.m2B_mul,fastBatch_eq,capture_eq,coeff,point,pairAt_eq,probeAt_eq,outerAt_eq,combineProbes,probes_sum]
  have hb:=batchAt h (contracted rs x) (bindPair x v) (direct q.first.carry.draw) y
  simp only [bindPair,contracted,store_id,v,x,h] at hb
  rw [hb,←sum_add_distrib]
  simp only [fast_second,fastWeight,store_id,start,contracted,bindPair,probePart,add_mul]
  rfl

open ProjectedTerminal (fromProjected carryRows)
private theorem unpackRow (d:Claim 4096) {b:Nat} (A:Fin b→Vec 4096) (β:FE2) (j:Fin 4096) :
    decodedRow (table d A) β b j =
      d.w j + ∑ i:Fin b,A i j * (fromProjected β)^i.succ.val := by
  apply FE2.ringEquivE2.injective
  rw [map_add,map_sum]
  change FE2.toE2 _ = FE2.toE2 _ + _
  rw [decodedRow_eq]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_pow]
  simp only [←ProjectedTerminal.fromProjected_eq]
  rfl
private theorem shiftedHorner (z:FE2) (n:Nat) (d:Vec n) :
    V.m2B (horner z (List.ofFn d)) z = total fun i => d i * z^i.succ.val := by
  simp only [horner_eq,V.m2B_mul,total_sum,sum_mul,Fin.val_succ,pow_succ,mul_assoc]

private def directAt (q:Parsed) (β:FE2) (x:Vec 16) (y:List FE2) :=
  let point:=tapPoint y
  secondAt q q.first.rows.get x y +
    V.m2B (horner (fromProjected β) (List.ofFn fun i => midAt (q.second.rows.get i) point)) (fromProjected β)
private theorem directAt_eq (q:Parsed) (c:FClaim) (β:FE2) (y:List FE2) :
    directAt q β (dual (Terms.middle q)) y =
      ProjectedTerminal.fastWeight
        (carryRows (table (fast_second q (start q c) q.first.rows.get)
          (middleTable config q.second.rows.get)) β q.second.rows.length) y := by
  simp only [directAt,shiftedHorner,secondAt_eq q c,midAt_eq,total_sum,scalar_sum,unpackRow,add_mul,sum_add_distrib,
    middleTable,store_id,sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_right_comm _ _ _

end Lvm6.ProjectedWorker
end

/- Combine affine evaluations sharing a row -/
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2)
open Finset ProjectedRun
open Lvm6.V (FClaim)
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

-- A weighted pair of values of an affine function needs just one evaluation
-- when the weights have nonzero sum. The other branch is exact as well.
private def mixPair (a b:FE2) (f:FE2→FE2) :=
  if a+b=0 then a*f 0+b*f 1 else (a+b)*f (b/(a+b))
private theorem mixPair_eq (a b:FE2) (f:FE2→FE2)
    (h:∀ x,f x=f 0 + x * (f 1-f 0)) :
    mixPair a b f=a*f 0+b*f 1 := by
  unfold mixPair
  split
  · rfl
  · next hn =>
    rw [h (b/(a+b)),mul_add,←mul_assoc,mul_div_cancel₀ _ hn]
    ring

private def dbl (i:Fin 8) (b:Fin 2) : Fin 16 := ⟨2*i.val+b.val,by omega⟩
private theorem split16 (f:Vec 16) :
    (∑ j,f j) = ∑ i:Fin 8,(f (dbl i 0)+f (dbl i 1)) := by
  have he:=Equiv.sum_comp (finProdFinEquiv (m:=8) (n:=2)) f
  rw [←he,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  have h (b:Fin 2) : finProdFinEquiv (i,b)=dbl i b := by
    apply Fin.ext
    change b.val + 2*i.val=2*i.val+b.val
    omega
  rw [h,h]
private def address (k:Fin 16) : Nat := if k.val=7 then 16 else k.val
private theorem slot_bits (k:Fin 16) (s:Fin 2) :
    cube 6 (ProjectedRun.slot k s).val =
      (if s.val=0 then 0 else 1) :: cube 5 (address k) := by
  have hv:(ProjectedRun.slot k s).val=s.val+2^1*address k := by
    simp only [ProjectedRun.slot,address]
    split <;> omega
  rw [hv,cube_split (a:=1) 5 s.val _ s.isLt]
  fin_cases s <;> rfl
private theorem dbl_bits (i:Fin 8) (b:Fin 2) :
    cube 4 (dbl i b).val=(if b.val=0 then 0 else 1)::cube 3 i.val := by
  rw [show (dbl i b).val=b.val+2^1*i.val by simp [dbl,Nat.add_comm],
    cube_split (a:=1) 3 b.val _ b.isLt]
  fin_cases b <;> rfl
private theorem address_bits (i:Fin 8) (hi:i.val≠3) (b:Fin 2) :
    cube 5 (address (dbl i b))=(if b.val=0 then 0 else 1)::cube 4 i.val := by
  have hv:address (dbl i b)=b.val+2^1*i.val := by
    rw [address,ite_eq_right (show (dbl i b).val≠7 by simp only [dbl]; omega)]
    simp only [dbl]; omega
  rw [hv,cube_split (a:=1) 4 b.val _ b.isLt]
  fin_cases b <;> rfl

private def upperAt (c:FClaim) (z:Vec 16) (L:List FE2) (s:FE2) :=
  total fun i:Fin 8 =>
    if i.val=3 then
      z (dbl i 0)*c.f (L++s::cube 5 (address (dbl i 0))) +
      z (dbl i 1)*c.f (L++s::cube 5 (address (dbl i 1)))
    else mixPair (z (dbl i 0)) (z (dbl i 1))
        (fun t => c.f (L++s::t::cube 4 i.val))
private theorem upperAt_eq (c:FClaim) (hc:c.dec.Multiaffine 22) (z:Vec 16)
    (L:List FE2) (hl:L.length=16) (s:FE2) :
    upperAt c z L s = ∑ k,z k * c.f (L++s::cube 5 (address k)) := by
  rw [upperAt,total_sum,split16]
  refine sum_congr rfl fun i _ => ?_
  split
  · rfl
  · next hi =>
    rw [mixPair_eq,address_bits i hi,address_bits i hi]
    · rfl
    · intro t
      simpa only [List.append_assoc,List.singleton_append] using
        of_ma c hc (L++[s]) (cube 4 i.val) t (by simp [hl,cube])

private def combined (c:FClaim) (z:Vec 16) (a b:FE2) (L:List FE2) :=
  mixPair a b (upperAt c z L)
private theorem combined_eq (c:FClaim) (hc:c.dec.Multiaffine 22) (z:Vec 16)
    (a b:FE2) (L:List FE2) (hl:L.length=16) :
    combined c z a b L = ∑ k,z k *
      (a*c.f (L++0::cube 5 (address k)) + b*c.f (L++1::cube 5 (address k))) := by
  have aff (s:FE2) : upperAt c z L s = upperAt c z L 0 + s*(upperAt c z L 1-upperAt c z L 0) := by
    simp only [upperAt_eq c hc z L hl,←sum_sub_distrib,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [of_ma c hc L (cube 5 (address k)) s (by simp [hl,cube])]
    ring
  rw [combined,mixPair_eq _ _ _ aff,upperAt_eq c hc z L hl,upperAt_eq c hc z L hl,
    mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring
private def compressed (c:FClaim) (x z:Vec 16) (a b:FE2) (y:List FE2) :=
  total fun i:Fin 8 =>
    mixPair (x (dbl i 0)) (x (dbl i 1))
      (fun t => combined c z a b (t::(cube 3 i.val ++ pad 12 y)))
private theorem compressed_eq (c:FClaim) (hc:c.dec.Multiaffine 22) (x z:Vec 16) (a b:FE2)
    (y:List FE2) :
    compressed c x z a b y =
      ∑ u,x u * ∑ k,z k * (a*sliced c u (ProjectedRun.slot k 0) y +
        b*sliced c u (ProjectedRun.slot k 1) y) := by
  rw [compressed,total_sum,split16]
  refine sum_congr rfl fun i _ => ?_
  let R:=cube 3 i.val ++ pad 12 y
  have len (t:FE2) : (t::R).length=16 := by simp [R,cube,pad]
  have aff (s:FE2) : combined c z a b (s::R) = combined c z a b (0::R) +
      s*(combined c z a b (1::R)-combined c z a b (0::R)) := by
    simp only [combined_eq c hc _ _ _ _ (len _),←sum_sub_distrib,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have ht (v:FE2) : c.f ((s::R)++v::cube 5 (address k)) =
        c.f ((0::R)++v::cube 5 (address k)) +
          s*(c.f ((1::R)++v::cube 5 (address k))-c.f ((0::R)++v::cube 5 (address k))) :=
      of_ma c hc [] (R++v::cube 5 (address k)) s (by simp [R,cube,pad])
    rw [ht,ht]
    ring
  rw [mixPair_eq _ _ _ aff,combined_eq c hc _ _ _ _ (len 0),combined_eq c hc _ _ _ _ (len 1)]
  simp only [sliced,slot_bits,dbl_bits,Fin.val_zero,Fin.val_one,one_ne_zero,
    ite_true,ite_false,List.cons_append,List.append_assoc]
  rfl
private def compactClaim (c:FClaim) (η:FE2) (x z:Vec 16) (y:List FE2) :=
  compressed c x z (1+unit) 1 y +
    η * bar (compressed c (fun i => bar (x i)) (fun i => bar (z i)) unit 1 (y.map bar))
private theorem compactClaim_eq (c:FClaim) (hc:c.dec.Multiaffine 22)
    (η:FE2) (x z:Vec 16) (y:List FE2) :
    compactClaim c η x z y = inherited c η x z y := by
  simp only [compactClaim,compressed_eq c hc,map_sum,map_mul,bar_bar,inherited,contract_eq,
    packedSlice,pairSlice,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [map_add,map_mul,one_mul]
  exact sum_congr rfl fun k _ => by ring

-- The same eight high pairs are used for each low choice. Store their
-- two interpolation coordinates and coefficients once, including the
-- zero-sum case where the original calculation uses both endpoints.
private structure Blend where
  a : FE2
  b : FE2
  x : FE2
  y : FE2

private def blend (a b:FE2) : Blend :=
  if a+b=0 then ⟨a,b,0,1⟩ else ⟨a+b,0,b/(a+b),0⟩

private def Blend.applyTo (p:Blend) (f:FE2→FE2) : FE2 :=
  if p.b=0 then p.a*f p.x else p.a*f p.x+p.b*f p.y

private theorem blend_eq (a b:FE2) (f:FE2→FE2) :
    (blend a b).applyTo f=mixPair a b f:=by
  by_cases h:a+b=0
  · simp only [blend,mixPair,h,↓reduceIte,Blend.applyTo]
    by_cases hb:b=0 <;> simp [hb]
  · simp [blend,Blend.applyTo,mixPair,h]

private def highSum (t0:ProjectedFront.Tail) (z:Vec 16) (s:FE2) :=
  total fun i:Fin 8 =>
    if i.val=3 then
      z (dbl i 0)*t0.run (s::cube 5 (address (dbl i 0))) +
      z (dbl i 1)*t0.run (s::cube 5 (address (dbl i 1)))
    else mixPair (z (dbl i 0)) (z (dbl i 1))
        (fun t => t0.run (s::t::cube 4 i.val))

open ProjectedFront (Nodes High compressHigh applyNodes)
private def highPair (z:Vec 16) (s:FE2) (i:Fin 8) : Nodes :=
  if i.val=3 then
    [(z (dbl i 0),s::cube 5 (address (dbl i 0))),(z (dbl i 1),s::cube 5 (address (dbl i 1)))]
  else
    let p:=blend (z (dbl i 0)) (z (dbl i 1))
    let tail:=cube 4 i.val
    if p.b=0 then [(p.a,s::p.x::tail)] else [(p.a,s::p.x::tail),(p.b,s::p.y::tail)]

private theorem highPair_len (z:Vec 16) (s:FE2) (i:Fin 8) :
    ∀ p∈highPair z s i, p.2.length=6 := by
  unfold highPair
  split
  · simp [cube]
  · dsimp only
    split <;> simp [cube]

private theorem highPair_eq (t:ProjectedFront.Tail) (z:Vec 16) (s:FE2) (i:Fin 8) :
    applyNodes (highPair z s i) t.run =
      if i.val=3 then
        z (dbl i 0)*t.run (s::cube 5 (address (dbl i 0))) +
        z (dbl i 1)*t.run (s::cube 5 (address (dbl i 1)))
      else mixPair (z (dbl i 0)) (z (dbl i 1)) (fun u => t.run (s::u::cube 4 i.val)) :=by
  unfold highPair
  split
  · simp [applyNodes,V.m2B_mul]
  · rw [← blend_eq]
    dsimp only [Blend.applyTo]
    split <;> simp [applyNodes,V.m2B_mul]

private def cacheHigh (z:Vec 16) (s:FE2) : High :=
  compressHigh ((List.finRange 8).flatMap (highPair z s)) (by
    intro p hp
    obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hp
    exact highPair_len z s i p hi)

private theorem cacheHigh_eq (t:ProjectedFront.Tail) (z:Vec 16) (s:FE2) :
    t.fold (cacheHigh z s)=highSum t z s :=by
  have split (l:List (Fin 8)) :
      applyNodes (l.flatMap (highPair z s)) t.run =
        (l.map fun i => applyNodes (highPair z s i) t.run).sum :=by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.flatMap_cons,List.map_cons,List.sum_cons,applyNodes,List.map_append,
        List.sum_append] at ih ⊢
      rw [ih]
  rw [ProjectedFront.Tail.fold_eq]
  change applyNodes ((List.finRange 8).flatMap (highPair z s)) t.run=_
  rw [split]
  simp only [highPair_eq,highSum,total,List.ofFn_eq_map]

private def weightedUpper (z:Vec 16) (a b:FE2) : ProjectedFront.Tail→FE2 :=
  let p:=blend a b
  let first:=cacheHigh z p.x
  if p.b=0 then fun t => p.a*t.fold first
  else
    let other:=cacheHigh z p.y
    fun t => p.a*t.fold first + p.b*t.fold other

private theorem weightedUpper_eq (z:Vec 16) (a b:FE2) (t:ProjectedFront.Tail) :
    weightedUpper z a b t=mixPair a b (highSum t z) := by
  rw [← blend_eq]
  simp only [weightedUpper,Blend.applyTo]
  split <;> simp only [cacheHigh_eq]

-- A low pair represents the same functional on any two inputs, including
-- the case where a zero sum prevents interpolation at a single point.
private def lowPair (x:Vec 16) (i:Fin 8) : Nodes :=
  let p:=blend (x (dbl i 0)) (x (dbl i 1))
  let tail:=cube 3 i.val
  if p.b=0 then [(p.a,p.x::tail)] else [(p.a,p.x::tail),(p.b,p.y::tail)]

private theorem lowPair_eq (x:Vec 16) (i:Fin 8) (f:List FE2→FE2) :
    applyNodes (lowPair x i) f=mixPair (x (dbl i 0)) (x (dbl i 1)) (fun t => f (t::cube 3 i.val)):=by
  rw [← blend_eq]
  simp only [lowPair,Blend.applyTo]
  split <;> simp [applyNodes,V.m2B_mul]

private def lowNodes (x:Vec 16) := (List.finRange 8).flatMap (lowPair x)
private theorem lowNodes_eq (x:Vec 16) (f:List FE2→FE2) :
    applyNodes (lowNodes x) f=total fun i:Fin 8 =>
      mixPair (x (dbl i 0)) (x (dbl i 1)) (fun t => f (t::cube 3 i.val)):=by
  have split (l:List (Fin 8)) :
      applyNodes (l.flatMap (lowPair x)) f =
        (l.map fun i => applyNodes (lowPair x i) f).sum :=by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.flatMap_cons,List.map_cons,List.sum_cons,applyNodes,List.map_append,
        List.sum_append] at ih ⊢
      rw [ih]
  simp only [lowNodes,split,lowPair_eq,total,List.ofFn_eq_map]

private def joinedUpper (lower:ProjectedFront.Block) (ps:Nodes) (z:Vec 16) (a b:FE2) :=
  let p:=blend a b
  let first:=cacheHigh z p.x
  if p.b=0 then p.a*lower.fold ps first
  else p.a*lower.fold ps first + p.b*lower.fold ps (cacheHigh z p.y)

private theorem joinedUpper_eq (lower:ProjectedFront.Block) (ps:Nodes) (z:Vec 16) (a b:FE2) :
    joinedUpper lower ps z a b =
      applyNodes ps (fun u => weightedUpper z a b (lower.atLo u)) :=by
  have scale (c:FE2) (h:High) :
      c*lower.fold ps h=applyNodes ps (fun u => c*(lower.atLo u).fold h) :=by
    rw [ProjectedFront.Block.fold_eq]
    induction ps with
    | nil => simp [applyNodes]
    | cons p ps ih =>
      simp only [applyNodes,List.map_cons,List.sum_cons,V.m2B_mul] at ih ⊢
      rw [mul_add,ih,mul_left_comm c]
  have add (f g:List FE2→FE2) :
      applyNodes ps (fun x => f x + g x)=applyNodes ps f + applyNodes ps g:=by
    clear scale
    induction ps with
    | nil => simp [applyNodes]
    | cons p ps ih =>
      simp only [applyNodes,List.map_cons,List.sum_cons,V.m2B_mul] at ih ⊢
      rw [ih,mul_add]
      ac_rfl
  simp only [joinedUpper,weightedUpper]
  split <;> simp only [add,scale]

@[noinline] private def pairedLow (lower:ProjectedFront.Block) (x z:Vec 16) (a b:FE2) :=
  joinedUpper lower (lowNodes x) z a b
private def fastLow (c:ProjectedFront.Armed) (x z:Vec 16) (a b:FE2) (y:List FE2) :=
  pairedLow (c.lowerPart (pad 12 y)) x z a b
private theorem block4 (c:FClaim) (hc:c.dec.Multiaffine 22)
    (a b:List FE2) (h:a.length+4+b.length=22)
    {q:Tensor4} {x:Vec 16} (hx:represents q x) :
    q.scale * c.f (a ++ pad 4 q.point ++ b) =
      ∑ i:Fin 16, x i * c.f (a ++ cube 4 i.val ++ b) := by
  rw [slice c hc a 4 b q.point h,← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [represents_eq hx i]
  simp only [mul_assoc,mul_left_comm,mul_comm]

-- The compressed layout uses slot 16 for pair 7. Evaluate the full block
-- once, then replace the single term that changed position.
private def scalarSelector (q:Tensor4) (z:Vec 16) (s:FE2) : High :=
  compressHigh [(q.scale,s::(pad 4 q.point ++ [0])),
    (z 7,s::cube 5 16),(-z 7,s::cube 5 7)] (by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> simp [pad,cube])

private def scalarHigh (t:ProjectedFront.Tail) (q:Tensor4) (z:Vec 16) (s:FE2) :=
  t.fold (scalarSelector q z s)
private theorem scalarHigh_eq (c:ProjectedFront.Armed) (hc:c.claim.dec.Multiaffine 22)
    (L Y:List FE2) (hl:L.length+Y.length=16) (q:Tensor4) (z:Vec 16)
    (hz:represents q z) (s:FE2) :
    scalarHigh ((c.lowerPart Y).atLo L) q z s =
      ∑ i:Fin 16,z i * c.claim.f ((L++Y)++s::cube 5 (address i)) := by
  let g := fun k => c.claim.f ((L++Y)++s::cube 5 k)
  have eq : q.scale * c.claim.f ((L++Y)++s::(pad 4 q.point ++ [0])) =
      ∑ i:Fin 16, z i * g i.val := by
    have split (i:Fin 16) : cube 5 i.val = cube 4 i.val ++ [0] := by
      simpa [show cube 1 0 = [0] by rfl] using cube_split (a:=4) 1 i.val 0 i.isLt
    simpa only [g,split,List.append_assoc,List.cons_append,List.nil_append] using
      block4 c.claim hc ((L++Y)++[s]) [0] (by simp; omega) hz
  have combine (t:ProjectedFront.Tail) : scalarHigh t q z s =
      q.scale * t.run (s::(pad 4 q.point ++ [0])) +
        z 7 * (t.run (s::cube 5 16) - t.run (s::cube 5 7)) := by
    rw [scalarHigh,ProjectedFront.Tail.fold_eq]
    simp only [scalarSelector,compressHigh,applyNodes,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,V.m2B_mul]
    ring
  rw [combine,ProjectedFront.Armed.run_eq,ProjectedFront.Armed.run_eq,
    ProjectedFront.Armed.run_eq,eq]
  change (∑ i:Fin 16,z i * g i.val) + z 7 * (g 16 - g 7) =
    ∑ i:Fin 16,z i * g (address i)
  symm
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single (7 : Fin 16)]
  · change z 7 * g 16 - z 7 * g 7 = _
    rw [← mul_sub]
  · intro i _ hi
    rw [address,ite_eq_right (show i.val ≠ 7 from fun h => hi (Fin.ext h)),sub_self]
  · simp

private def scalarLow (c:ProjectedFront.Armed) (x z:Vec 16) (a b:FE2) (y:List FE2) :=
  let l:=tensor4 x
  let h:=tensor4 z
  if represents l x && represents h z then
    let t:=(c.lowerPart (pad 12 y)).atLo (pad 4 l.point)
    l.scale * mixPair a b (scalarHigh t h z)
  else fastLow c x z a b y
private theorem scalarLow_eq (c:ProjectedFront.Armed) (hc:c.claim.dec.Multiaffine 22)
    (x z:Vec 16) (a b:FE2) (y:List FE2) :
    scalarLow c x z a b y = compressed c.claim x z a b y := by
  unfold scalarLow
  dsimp only
  split
  · next h =>
    obtain ⟨hx,hz⟩ := Bool.and_eq_true_iff.mp h
    let L := pad 4 (tensor4 x).point
    let Y := pad 12 y
    have hh : L.length+Y.length=16 := by simp [L,Y,pad]
    have eh : scalarHigh ((c.lowerPart Y).atLo L) (tensor4 z) z =
        upperAt c.claim z (L++Y) := by
      funext s
      rw [scalarHigh_eq c hc L Y hh _ z hz,upperAt_eq c.claim hc _ _ (by simp [hh])]
    change (tensor4 x).scale * mixPair a b (scalarHigh ((c.lowerPart Y).atLo L) (tensor4 z) z) = _
    rw [eh, ← combined, combined_eq c.claim hc _ _ _ _ (by simp [hh]),compressed_eq c.claim hc]
    have low (v:List FE2) (hv:v.length=6) :
        (tensor4 x).scale * c.claim.f ((L++Y)++v) =
        ∑ i:Fin 16,x i * c.claim.f ((cube 4 i.val++Y)++v) := by
      simpa only [L,List.nil_append,List.append_assoc] using
        block4 c.claim hc [] (Y++v) (by simp [hv,Y,pad]) hx
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [sliced,slot_bits,Fin.val_zero,Fin.val_one,one_ne_zero,ite_true,ite_false]
    rw [mul_left_comm, mul_add, mul_left_comm, low _ (by simp [cube]),
        mul_left_comm (tensor4 x).scale b, low _ (by simp [cube])]
    simp only [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by dsimp [Y]; ring
  · have h (Y Q:List FE2) : highSum ((c.lowerPart Y).atLo Q) z=upperAt c.claim z (Q++Y):=by
      funext t
      simp only [highSum,upperAt,ProjectedFront.Armed.run_eq]
    simp only [fastLow,pairedLow,joinedUpper_eq,lowNodes_eq,weightedUpper_eq,h,compressed,combined,List.cons_append]

private def stagedClaim (c:ProjectedFront.Armed) (η:FE2) (x z:Vec 16) (y:List FE2) :=
  scalarLow c x z (1+unit) 1 y +
    η * bar (scalarLow c (fun i => bar (x i)) (fun i => bar (z i)) unit 1 (y.map bar))
private theorem stagedClaim_eq (c:ProjectedFront.Armed) (hc:c.claim.dec.Multiaffine 22) (η:FE2) (x z:Vec 16) (y:List FE2):
    stagedClaim c η x z y=compactClaim c.claim η x z y:=by
  simp only [stagedClaim,compactClaim,scalarLow_eq c hc]

end Lvm6.ProjectedWorker
end

/- Decode the opened values and check the reduced claim -/
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2 FK)
open RecursionFast Finset ProjectedRun ProjectedParser
open Lvm6.V (FClaim)
open ProjectedTerminal (fromProjected carryRows)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open ProjectedTerminal (carryLoop carryPair)
open ProjectedTerminalWire (suffixBytes suffixTape answers)
@[inline] private def wordAt (b:Bytes) (off:Nat) : Lvm.FK :=
  let v:=b.drop off
  ⟨(v.getD 0 0).toUInt64 + ((v.getD 1 0).toUInt64 <<< 8) +
   ((v.getD 2 0).toUInt64 <<< 16) + ((v.getD 3 0).toUInt64 <<< 24) +
   ((v.getD 4 0).toUInt64 <<< 32) + ((v.getD 5 0).toUInt64 <<< 40) +
   ((v.getD 6 0).toUInt64 <<< 48) + ((v.getD 7 0).toUInt64 <<< 56)⟩

private theorem wordAt_eq (b:Bytes) (off:Nat) :
    wordAt b off = Lvm.FK.ofBytes (word8 b off) := by
  simp only [wordAt,word8,Lvm.FK.ofBytes,Vector.getElem_ofFn,List.getD_eq_getElem?_getD,
    List.getElem?_drop,Nat.add_zero]

-- Division by the base-field element X shifts a word to the right.
-- The constant adds the reduction term when the low bit is set.
@[inline] private def unscaleWord (v:UInt64) : UInt64 :=
  (v >>> 1) ^^^ ((v &&& 1) * 0x800000000000000d)

private theorem unscaleMulX (v:UInt64) :
    Lvm.Typed.KT.mulXw (unscaleWord v)=v := by
  have h : (v >>> 1 <<< 1) ^^^ (v &&& 1) = v := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_xor,UInt64.toBitVec_shiftLeft,UInt64.toBitVec_shiftRight,
      UInt64.toBitVec_and,BitVec.getLsbD_xor,BitVec.getLsbD_and]
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · simp
    · simp [hi,show i≠0 by omega,show 1+(i-1)=i by omega]
  have hi : (v >>> 1) >>> 63 = 0 := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [UInt64.toBitVec_shiftRight,BitVec.getLsbD_ushiftRight]
    simp [show ¬(1+(63+i)<64) by omega]
  have hb : v &&& 1 = 0 ∨ v &&& 1 = 1 := by
    cases e : v.toBitVec.getLsbD 0
    · left
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · simp [e] <;> exact e
      · simp [show i≠0 by omega]
    · right
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · simp [e]
      · simp [show i≠0 by omega]
  unfold Lvm.Typed.KT.mulXw unscaleWord
  rw [UInt64.shiftLeft_xor,UInt64.shiftRight_xor,hi]
  rcases hb with t | t
  · rw [t] at h ⊢
    simpa using h
  · rw [t] at h ⊢
    simpa [show (0x800000000000000d:UInt64) <<< 1=26 by decide,
      show (0x800000000000000d:UInt64) >>> 63=1 by decide,
      UInt64.xor_assoc,show (26:UInt64) ^^^ 27=1 by decide] using h

private theorem unscaleWord_eq (b:FK) :
    FK.mk (unscaleWord b.val)=b * ⟨0x800000000000000d⟩ := by
  have hu : FK.x * FK.mk (unscaleWord b.val)=b := by
    apply Lvm.Typed.KT.kt_FK_eq
    rw [FK.Q_mul,← Lvm.Typed.KT.mulXw_eq,unscaleMulX]
  have hc : (⟨0x800000000000000d⟩ : FK) * FK.x = 1 := by decide
  calc
    FK.mk (unscaleWord b.val) = ((⟨0x800000000000000d⟩ : FK) * FK.x) *
        FK.mk (unscaleWord b.val) := by rw [hc,one_mul]
    _ = b * ⟨0x800000000000000d⟩ := by rw [mul_assoc,hu,mul_comm]

@[inline] private def fromRaw (a b:FK) : FE2 :=
  ⟨a,⟨unscaleWord b.val⟩⟩

private theorem fromRaw_eq (a b:FK) : fromRaw a b = fromProjected ⟨a,b⟩ := by
  simp only [fromRaw,unscaleWord_eq,fromProjected]

-- Read a row through one byte array. Every lane of the
-- scalar fold uses the same row.
@[inline] private def wordArray (v:Array UInt8) (off:Nat) : FK :=
  ⟨(v.getD off 0).toUInt64 +
    ((v.getD (off+1) 0).toUInt64 <<< 8) +
    ((v.getD (off+2) 0).toUInt64 <<< 16) +
    ((v.getD (off+3) 0).toUInt64 <<< 24) +
    ((v.getD (off+4) 0).toUInt64 <<< 32) +
    ((v.getD (off+5) 0).toUInt64 <<< 40) +
    ((v.getD (off+6) 0).toUInt64 <<< 48) +
    ((v.getD (off+7) 0).toUInt64 <<< 56)⟩

private theorem wordArray_eq (b:Bytes) (off:Nat) : wordArray b.toArray off=wordAt b off := by
  simp [wordArray,wordAt,Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD,
    List.getElem?_drop,Nat.add_comm]

private def readAt (v:Array UInt8) : Vec 16 :=
  fun i => fromRaw (wordArray v (16*i.val)) (wordArray v (16*i.val+8))

private theorem readAt_eq (b:Bytes) : readAt b.toArray=fun i => ProjectedRun.read b i.val:=by
  funext i
  simp only [readAt,fromRaw_eq,wordArray_eq,wordAt_eq,ProjectedRun.read,word8]

private def limbAt (v:Array UInt8) (s:Fin 64):FK :=
  if s.val < 13 then wordArray v (8*s.val)
  else if 22≤s.val∧s.val < 32 then wordArray v (8*(s.val-9))
  else if s.val=32 then wordArray v (8*23) else 0

private def leafAt (v:Array UInt8):Vec 16 :=
  fun i => fromRaw (limbAt v (ProjectedRun.slot i 0)) (limbAt v (ProjectedRun.slot i 1))

private theorem leafAt_eq (r:OpenRow) : leafAt r.body.toArray=leaf r:=by
  funext i
  simp only [leafAt,fromRaw_eq,leaf,store_id,limbAt,limb,wordArray_eq,wordAt_eq]

-- Both the opening and the dual weight use the same scalar fold.
@[inline] private def qfold {b:Nat} (v:Vec (b*2)) (x:FE2) : Vec b :=
  fun i => v (elt i 0) + V.m2B x (v (elt i 1))

private theorem qfold_eq {b:Nat} (v:Vec (b*2)) (x:FE2) :
    qfold v x = Terms.foldScalar v x := by
  funext i
  simp only [qfold,Terms.foldScalar,store_id,V.m2B_mul]

private def qscalar {p m:Nat} (f:Terms p m) (v:Vec 16) : FE2 :=
  let a:=qfold (b:=8) v f.x₀
  let b:=qfold (b:=4) a f.x₁
  let c:=qfold (b:=2) b f.x₂
  c 0 + V.m2B f.x (c 1)

private theorem sparse_zero {p b:Nat} (v:Vec (p+4*b))
    (h:∀ i:Fin (4*b),v (i.natAdd p)=0) (x:FE2) (i j:Fin b) :
    sparse p b v x i j = if i=j then x else 0 := by
  unfold sparse
  split
  · next hi =>
    have s := h ⟨i.val*b+j.val, by
      have h' := Nat.mul_le_mul_right b hi
      rw [Nat.succ_mul] at h'
      omega⟩
    simp only [Fin.natAdd] at s
    rw [s,zero_add]
  · rw [zero_add]
private theorem trace_diag {p m:Nat} (f:Terms p m) (i j:Fin 2) :
    traceMatrix f.t₂ i j = if i=j then f.x₂ else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
private theorem fold_diag {b:Nat} (x:FE2) (M:Mat b) (v:Vec (b*2))
    (h:∀ i j, M i j=if i=j then x else 0) :
    ProjectedRun.fold M v = Terms.foldScalar v x := by
  funext i
  simp [ProjectedRun.fold,Terms.foldScalar,store_id,total,List.sum_ofFn,h,ite_mul]
private theorem queryValue_eq {p m:Nat} (f:Terms p m) (v:Vec 16) :
    qscalar f v=f.query v:=by
  simp only [Terms.query,qscalar,qfold_eq,V.m2B_mul]
  rw [fold_diag _ _ _ (sparse_zero (p:=p) (b:=8) f.t₀ f.early_zero f.x₀),
      fold_diag _ _ _ (sparse_zero (p:=0) (b:=4) f.t₁ (fun _ => rfl) f.x₁),
      fold_diag _ _ _ (trace_diag f)]
private theorem shear_simple {p b:Nat} (v:Vec (p+4*b))
    (h:∀ i:Fin (4*b),v (i.natAdd p)=0) (x:FE2) (w:Vec (b*2)) :
    shear p b v x w=Terms.foldScalar w x := by
  funext i
  simp [shear,sparse_zero v h,Terms.foldScalar,store_id,total]
private theorem trace_simple {p m:Nat} (f:Terms p m) (w:Vec 4) :
    ProjectedRun.trace f.t₂ w=Terms.foldScalar (b:=2) w f.x₂ := by
  funext i
  fin_cases i <;> simp [ProjectedRun.trace,trace_diag f,Terms.foldScalar,store_id,total,mul_comm]

-- A basis vector contributes the product of the fold scalars at its
-- set bits. Build the sixteen products by extending the previous half.
private def dualWeights {p m:Nat} (f:Terms p m) : Array FE2 :=
  let a:=f.x₀
  let b:=f.x₁
  let c:=f.x₂
  let d:=f.x
  let ab:=V.m2B b a
  let ac:=V.m2B c a
  let bc:=V.m2B c b
  let abc:=V.m2B c ab
  #[1,a,b,ab,c,ac,bc,abc,d,V.m2B d a,V.m2B d b,V.m2B d ab,
    V.m2B d c,V.m2B d ac,V.m2B d bc,V.m2B d abc]

private def dualVector {p m:Nat} (f:Terms p m) : Vec 16 :=
  let a:=dualWeights f
  fun i => a.getD i.val 0

private theorem dualVector_eq {p m:Nat} (f:Terms p m) : dualVector f=dual f:=by
  funext i
  trans qscalar f (fun j => if i=j then 1 else 0)
  · fin_cases i <;> simp [dualVector,dualWeights,Array.getD_eq_getD_getElem?,qscalar,qfold,elt,V.m2B_mul]
  simp only [qscalar,qfold_eq,V.m2B_mul,capture_eq,dual,columnValue,store_id,trace_simple f,
    shear_simple (p:=p) (b:=8) f.t₀ f.early_zero,
    shear_simple (p:=0) (b:=4) f.t₁ (fun _ => rfl)]

-- Each opening has sixteen lanes. Prepare the four shared fold
-- coefficients once and fuse the addition into each multiplication.
private structure ScalarWeights where
  a : V.PreparedField
  b : V.PreparedField
  c : V.PreparedField
  d : V.PreparedField

private def scalarWeights {p m:Nat} (f:Terms p m) : ScalarWeights :=
  ⟨V.prepareField f.x₀,V.prepareField f.x₁,V.prepareField f.x₂,V.prepareField f.x⟩

@[noinline] private def foldPairWord (x:V.PreparedField) (a b:FE2) : FE2 :=
  V.m2PreparedAddLeft a x b

private theorem foldPairWord_eq (x a b:FE2) :
    foldPairWord (V.prepareField x) a b = a + V.m2B x b := by
  rw [foldPairWord,V.m2PreparedAddLeft_eq,V.m2Prepared_eq]
  rfl

private def foldedLanes (u:ScalarWeights) (v:Vec 16) : FE2 :=
  let a0:=foldPairWord u.a (v 0) (v 1)
  let a1:=foldPairWord u.a (v 2) (v 3)
  let a2:=foldPairWord u.a (v 4) (v 5)
  let a3:=foldPairWord u.a (v 6) (v 7)
  let a4:=foldPairWord u.a (v 8) (v 9)
  let a5:=foldPairWord u.a (v 10) (v 11)
  let a6:=foldPairWord u.a (v 12) (v 13)
  let a7:=foldPairWord u.a (v 14) (v 15)
  let b0:=foldPairWord u.b a0 a1
  let b1:=foldPairWord u.b a2 a3
  let b2:=foldPairWord u.b a4 a5
  let b3:=foldPairWord u.b a6 a7
  let c0:=foldPairWord u.c b0 b1
  let c1:=foldPairWord u.c b2 b3
  foldPairWord u.d c0 c1

private theorem foldedLanes_eq {p m:Nat} (f:Terms p m) (v:Vec 16) :
    foldedLanes (scalarWeights f) v = qscalar f v := by
  simp only [foldedLanes,scalarWeights,foldPairWord_eq,qscalar,qfold]
  rfl

open Lvm6.V Lvm6.Subfield32.Fast
open Quad.Tasks.V15.Restore

-- The response coefficients and all nine evaluation points are in
-- the base field. The lifted response has zero imaginary component.
private def shortK (x:Nat) : FK := ⟨shortBytes x.toUInt32⟩

private theorem shortK_eq (x:Nat) (hx:x<2^32) : shortK x = Subfield32.Fast.kOfNat x := by
  simp only [shortK,shortBytes_eq,short,Nat.toUInt32_eq,UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt hx,Subfield32.Fast.kOfNat]

private def coeffK (rv:List FE2) :=
  (Array.range 255).map fun c => shortK (codeF rv c)

private theorem coeffK_eq (rv:List FE2) : (coeffK rv).map FE2.ofK = respCoef rv := by
  rw [coeffK,respCoef,Array.map_map]
  apply congrArg (fun f => (Array.range 255).map f)
  funext c
  dsimp only [Function.comp_apply]
  rw [shortK_eq]
  unfold codeF
  split <;> apply Nat.mod_lt <;> decide

private def evalK (a:Array FK) (nw:List FK) (start:Nat) : Nat→FK
  | 0 => a.getD start 0
  | n+1 => evalK a nw start n + kmul (nw.getD n 0) (evalK a nw (start+2^n) n)

private theorem evalK_eq (a:Array FK) (nw:List FK) (start n:Nat) :
    FE2.ofK (evalK a nw start n) =
      ∑ c∈range (2^n), (a.map FE2.ofK).getD (start+c) 0 *
        (∏ i∈range n,if c.testBit i then FE2.ofK (nw.getD i 0) else 1) := by
  induction n generalizing start with
  | zero =>
    simp only [evalK,pow_zero,sum_range_one,prod_range_zero,add_zero,mul_one,
      Array.getD_eq_getD_getElem?,Array.getElem?_map]
    cases a[start]? <;> rfl
  | succ n ih =>
    have add (x y:FK) : FE2.ofK (x+y) = FE2.ofK x + FE2.ofK y := map_add FE2.ofKRingHom x y
    have mul (x y:FK) : FE2.ofK (x*y) = FE2.ofK x * FE2.ofK y := map_mul FE2.ofKRingHom x y
    rw [evalK,kmul_eq,add,mul,ih,ih,pow_succ,mul_two,sum_range_add,mul_sum]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro c hc
      simp only [prod_range_succ,Nat.testBit_lt_two_pow (mem_range.mp hc),Bool.false_eq_true,ite_false,mul_one]
    · apply sum_congr rfl
      intro c hc
      have hp : ∏ i∈range n, (if (2^n+c).testBit i then FE2.ofK (nw.getD i 0) else 1) =
          ∏ i∈range n, (if c.testBit i then FE2.ofK (nw.getD i 0) else 1) := by
        exact prod_congr rfl fun i hi => by rw [Nat.testBit_two_pow_add_gt (mem_range.mp hi)]
      rw [prod_range_succ,hp,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (mem_range.mp hc)]
      simp only [Nat.add_assoc,Bool.not_false,ite_true]
      simp only [mul_assoc,mul_left_comm,mul_comm]

private theorem evalResponse (rv:List FE2) (x:Nat) :
    FE2.ofK (evalK (coeffK rv) (Subfield32.Fast.nwF (Subfield32.Fast.kOfNat x)) 0 8) =
      respJ (respCoef rv) (Subfield32.Fast.nwF (Subfield32.Fast.kOfNat x)) := by
  rw [evalK_eq,coeffK_eq,respJ_eq,show (2:Nat)^8=255+1 from rfl,sum_range_succ]
  have h : (respCoef rv).getD 255 0=0 := by simp [respCoef,Array.getD_eq_getD_getElem?]
  simp only [respI,sumRangeFE2_eq,V.m2B_mul,prodR_eq,zero_add,h,zero_mul,add_zero]

private def polyFast (c:Nat→FE2) (n:Nat) :=
  sumRangeFE2 16 fun u => m2B (c u) ((novTab.getD n #[]).getD u 0)

private def nodeFast (g v:Nat→FE2) :=
  (Array.range 32).map fun n => m2B (polyFast g n) (polyFast v n)

private def quotientFast (a:Array FE2) :=
  (Array.range 16).map fun l =>
    m2B (a.getD (16+l) 0 - sumRangeFE2 16 (fun i => m2B (a.getD i 0) ((basQ.getD l #[]).getD i 0)))
      (w4Inv.getD l 0)

private theorem nodes_eq (g v:Nat→FE2) : nodeFast g v = nodeP g v := by
  simp only [nodeFast,polyFast,nodeP,polyT,sumRangeFE2_eq,m2B_mul]

private theorem quotient_eq (a:Array FE2) : quotientFast a = nodeQ a := by
  simp only [quotientFast,nodeQ,sumRangeFE2_eq,m2B_mul]

private def fastTerm (sv v:List FE2) (bo:OutDF):VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 95) fun γv => VF.bind (fE2ReadsB 128) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT (2 ^ 49) 1) fun qv => VF.bind (fQuery 2 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A:=coeffK rv
    let PWA:=(powTabA sv).map fun a =>
      Batched.packPairs 8 fun i => prepareGatherFactor (a.getD i 0)
    let NP:=nodeFast (fun u => γv.getD (80 + u) 0) (fun u => bo.V.getD u 0)
    let NQ:=quotientFast NP
    let z:=W4F 16 * bo.ζ
    let eT:=(Array.range 16).map (eqAtF (bo.rs.take 4))
    let svA:=sv.toArray
    let vA:=v.toArray
    let γA:=γv.toArray
    if (List.finRange 9).all (fun k =>
        let xK:=shortK (posNF 22 5 qv k)
        let nw:=Subfield32.Fast.nwF xK
        tauF (GEFH PWA NP NQ z eT π svA vA γA r k xK nw bo.ζ) == FE2.ofK (evalK A nw 0 8))
    then some (true,tr) else none

private theorem fastTerm_eq (sv v:List FE2) (bo:OutDF) : fastTerm sv v bo = fTermPQH sv v bo := by
  have hx (qv:List FE2) (k:Fin 9) : posNF 22 5 qv k < 2^32 := by
    exact lt_trans (Nat.mod_lt _ (by decide : 0 < 2^22)) (by decide)
  have hk (qv:List FE2) (k:Fin 9) : shortK (posNF 22 5 qv k) =
      Subfield32.Fast.kOfNat (posNF 22 5 qv k) := shortK_eq _ (hx qv k)
  simp only [fastTerm,fTermPQH,nodes_eq,quotient_eq,hk,evalResponse]
  rfl

-- The four normalized factors are shared by all sixteen monomials.
-- The spans and their normalizing denominators are independent of the proof.
private def spanTable :=
  Array.ofFn (n:=4) fun i => Array.ofFn (n:=2^i.val) fun j => spanPtF i.val j.val

private def inverseTable :=
  Array.ofFn (n:=4) fun i =>
    (∏ v∈range (2^i.val), (FE2.ofK (gamF i.val) + spanPtF i.val v))⁻¹

private def pointFactors (z:FE2) :=
  Array.ofFn (n:=4) fun i =>
    let tab := spanTable.getD i.val #[]
    m2B (prodR (fun j => z + tab.getD j 0) (2^i.val)) (inverseTable.getD i.val 0)

private theorem pointFactors_eq (z:FE2) (i:Nat) (hi:i < 4) :
    (pointFactors z).getD i 0 = PkF i z := by
  simp only [pointFactors,spanTable,inverseTable,PkF,Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn,hi,↓reduceDIte,Option.getD_some,m2B_mul,prodR_eq]
  apply congrArg (· * _)
  apply prod_congr rfl
  intro j hj
  simp only [Array.getElem?_ofFn,mem_range.mp hj,↓reduceDIte,Option.getD_some]

private def pointValue (h:List FE2) (z:FE2) :=
  let a := pointFactors z
  sumRangeFE2 16 fun c => m2B (h.getD c 0)
    (prodR (fun i => if c.testBit i then a.getD i 0 else 1) 4)

private theorem pointValue_eq (h:List FE2) (z:FE2) : pointValue h z = hAtF h z := by
  simp only [pointValue,hAtF,XpF,sumRangeFE2_eq,m2B_mul,prodR_eq]
  apply sum_congr rfl
  intro c _
  apply congrArg (h.getD c 0 * ·)
  apply prod_congr rfl
  intro i hi
  rw [pointFactors_eq _ _ (mem_range.mp hi)]

private def finalCoordinate (rs h V:List FE2) (z:FE2) :=
  m2B (pointValue h z + sumRangeFE2 15 fun i => m2B (Subfield32.Fast.eqAtF ((rs.drop 4).take 4) i) (V.getD i 0))
    (r58F rs)⁻¹

private theorem finalCoordinate_eq (rs h V:List FE2) (z:FE2) :
    finalCoordinate rs h V z = v15F rs h V z := by
  simp only [finalCoordinate,v15F,pointValue_eq,sumRangeFE2_eq,m2B_mul]

private def fastInner (φ:List FE2→FE2) (σ:FE2):VF OutDF :=
  VF.bind (fRoundsD 12 (σ,[])) fun st =>
  VF.bind (fE2Reads 16) fun h =>
  VF.guard (decide (st.1=φ st.2 * ∑ c∈range 16,Subfield32.Fast.eqAtF (st.2.drop 8) c * h.getD c 0)) <|
  VF.bind (fGrpT (2 ^ 59) 0) fun zv =>
  VF.guard (decide ((zv.getD 0 0).im≠0)) <|
  VF.bind (fE2Reads 15) fun V =>
  VF.guard (decide (r58F st.2≠0)) <|
  VF.pure ⟨st.2,h,zv.getD 0 0,V ++ [finalCoordinate st.2 h V (zv.getD 0 0)]⟩

private theorem fastInner_eq (φ:List FE2→FE2) (σ:FE2) :
    fastInner φ σ = fInnerD φ σ := by
  simp only [fastInner,fInnerD,finalCoordinate_eq]

private def fastFinal (φ:List FE2→FE2) (σ:FE2) (sv v:List FE2) : VF Bool :=
  VF.bind (fastInner φ σ) fun bo => fastTerm sv v bo

private theorem fastFinal_eq (φ:List FE2→FE2) (σ:FE2) (sv v:List FE2) :
    fastFinal φ σ sv v = fFinPQH φ σ sv v := by
  simp only [fastFinal,fastInner_eq,fFinPQH,fastTerm_eq]

def reducedVerify (o:Opening) (t:ProjectedFront.Armed) :=
  let c:=t.claim
  let q:=o.core
  let outer:=Terms.outer q
  let middle:=Terms.middle q
  let coeffOuter:=scalarWeights outer
  let coeffMiddle:=scalarWeights middle
  let d:=middle.target (fastBatch (direct q.first.carry.draw)
    (series (first q c).v (capture (fun i:Fin q.first.rows.length => foldedLanes coeffOuter (leafAt (q.first.rows.get i).body.toArray))).get (probeReplies q)))
  let a:=fun i:Fin q.second.rows.length => foldedLanes coeffMiddle (readAt (q.second.rows.get i).body.toArray)
  let β:=carryPair q.second.carry.draw
  let σ:=fromProjected (carryLoop (values ⟨fun _ => 0,d⟩ a) β q.second.rows.length).1
  let x:=capture (dualVector middle)
  let z:=capture (dualVector outer)
  let φ:=fun y => directAt q β x.get y + stagedClaim t (packDraw q) x.get z.get y
  fastFinal φ σ (ProjectedTerminalWire.values q.samples)
    (answers q.samples) (suffixBytes o) (suffixTape o)
theorem reducedVerify_eq (o:Opening) (t:ProjectedFront.Armed) (hc:t.claim.dec.Multiaffine 22) :
    reducedVerify o t =
      ProjectedTerminalWire.verifySuffix o
        (table (fast_second o.core (first o.core t.claim) o.core.first.rows.get)
          (middleTable config o.core.second.rows.get))
        (values (fast_second o.core (first o.core t.claim) o.core.first.rows.get)
          (lastAnswers (Terms.middle o.core) o.core.second.rows.get)) o.core.second.rows.length:=by
  have he := reducedWeight_eq o.core t.claim hc o.core.first.rows.get
    (middleTable config o.core.second.rows.get) (carryPair o.core.second.carry.draw)
  unfold reducedWeight at he
  simp only [reducedVerify,fastFinal_eq,foldedLanes_eq,fastBatch_eq,readAt_eq,leafAt_eq,queryValue_eq,dualVector_eq,capture_eq,directAt_eq _ t.claim,stagedClaim_eq t hc,compactClaim_eq t.claim hc,ProjectedTerminalWire.verifySuffix,
    ProjectedTerminal.terminalVerifier,he,values,old_value]
  rfl
def reduced (x:ProjectedFront.Input):Bool :=
  match reducedVerify x.opening x.front.toArmed with
  | some (true,[]) => true
  | _ => false
theorem reduced_eq (x:ProjectedFront.Input) (hc:x.front.claim.dec.Multiaffine 22) :
    reduced x=fast_accept x:=by
  rw [reduced,reducedVerify_eq _ _ hc]
  rfl
end Lvm6.ProjectedWorker
end

/- Dispatch the verifier and extractor on the proof format -/
section
namespace Lvm6.ProjectedWorker
open RecursionFast Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Cert (DD VSc6 VScU3 isB)
open CompactB Whir.PQ.VS
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
def shape:SProg:=fun vk c π =>
  if V.guard6=true∧0 < π.size∧π.size < pz6F then
    ProjectedFront.verifyWith (fun x => reduced x && ProjectedFront.location π x)
      vk c (ProjectedFront.restoreMagic π)
  else .ret false
def projection:SProg:=VScU3 shape
def verifier:SProg:=VTw.VwithS projection
theorem shape_off (h : ¬ V.guard6=true):shape=W.VSoff:=by
  funext vk c π
  simp only [shape,h]
  rfl
theorem projection_off (h : ¬ V.guard6=true):projection=W.VSoff :=
  Cert.VScU3_off shape h (shape_off h)
theorem verifier_eq:verifier=Vwith projection :=
  (VTw.VwithS_eq _).trans (VTw.VwithT_eq _)
theorem shape_queries (H:Proof→Digest) (vk c:Digest) (π:Proof) :
    ((shape vk c π).queries H).length≤2167:=by
  unfold shape
  split
  · exact ProjectedFront.queries_verifyWith _ _ _ _ _
  · exact Nat.zero_le _
theorem projection_queries (H:Proof→Digest) (vk c:Digest) (π:Proof) :
    ((projection vk c π).queries H).length≤qVlvm :=
  Cert.queries_VScU3 shape (fun h x y z =>
    (shape_queries h x y z).trans (by decide +kernel)) H vk c π
theorem verifier_queries (H:Proof→Digest) (vk c:Digest) (π:Proof) :
    ((verifier vk c π).queries H).length≤qVlvm:=by
  rw [verifier_eq]
  exact V_queries_le _ H (fun v z p _ => projection_queries H v z p) vk c π
theorem shape_logged {L:Log} {vk c:Digest} {π:Proof}
    (h:(shape vk c π).runLog L=some true) :
    0 < π.size∧π.size < pz6F ∧ ∃ x,
      ProjectedFront.Verified L vk c (ProjectedFront.restoreMagic π) x ∧
      fast_accept x=true∧ProjectedFront.location π x=true:=by
  unfold shape at h
  split at h
  · rename_i hs
    obtain ⟨x,hx,ha⟩:=ProjectedFront.verifyWith_logged h
    obtain ⟨h₀,h₁⟩:=Bool.and_eq_true_iff.mp ha
    exact ⟨hs.2.1,hs.2.2,x,hx,(reduced_eq x hx.front.multiaffine).symm.trans h₀,h₁⟩
  · simp [OProg.runLog] at h
theorem projection_logged {L:Log} {vk c:Digest} {π:Proof}
    (h:(projection vk c π).runLog L=some true) :
    (isB π=false∧(VSc6 vk c π).runLog L=some true) ∨
    (isB π=true∧0 < π.size∧π.size < pz6F ∧ ∃ x,
      ProjectedFront.Verified L vk c (ProjectedFront.restoreMagic π) x ∧
      fast_accept x=true∧ProjectedFront.location π x=true):=by
  unfold projection at h
  cases hb:isB π
  · rw [Cert.VScU3_not_isB _ _ _ _ hb] at h
    exact .inl ⟨rfl,h⟩
  · rw [Cert.VScU3_isB _ _ _ _ hb] at h
    exact .inr ⟨rfl,shape_logged h⟩
def key (π:Proof):Digest :=
  if isB π then Lvm.digestAt (ProjectedFront.header (ProjectedFront.expanded π)) 88
  else hdrKey6C π
theorem key_eq {vk c:Digest} {π:Proof} {L:Log} {x:ProjectedFront.Input}
    (hb:isB π=true) (h:ProjectedFront.Verified L vk c (ProjectedFront.restoreMagic π) x):key π=vk:=by
  rw [key,ite_eq_left hb,← ProjectedFront.expanded_eq π,h.front.statement.1]
def extract (d:XIR) (c:Digest) (π:Proof) (L:Log):Option Wit :=
  if isS π=true then
    if W.InDomW c π L then Eden XB.mem6B mpwX (extIRU2C DD d) c π L
    else search (accV projection) (key π) c
  else WitnessSending.decode π
theorem original (d:XIR) (c:Digest) {π:Proof} (L:Log) (hb:isB π=false) :
    extract d c π L=EXU2C (accV projection) DD d c π L:=by
  simp only [extract,EXU2C,key,hb,Bool.false_eq_true,ite_false]
def assembled (d:XIR):Submission:={ submissionPQ shape d with E:=extract d }
theorem assembled_verifier (d:XIR):(assembled d).V=verifier:=rfl
theorem assembled_complete (d:XIR) (vk:Digest) :
    CompleteWithError (Rel ((assembled d).acc vk)) ((assembled d).P vk)
      ((assembled d).V vk) 0 :=
  Lvm.T.complete projection _ ((assembled_verifier d).trans verifier_eq) rfl rfl _
theorem assembled_acc (d:XIR):(assembled d).acc=accV projection :=
  acc_eq projection _ ((assembled_verifier d).trans verifier_eq) rfl
end Lvm6.ProjectedWorker
end
