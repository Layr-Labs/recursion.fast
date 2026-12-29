import HPQ2Matrix
import HPQ2VS
import HPQ2Scan
import Subfield32GlueXBClose
import LvmFieldE2Correct
import Subfield32TwinVTwBFast
import Subfield32Wok
import LvmWhirCounting
section
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.VS
open RecursionFast Lvm.X Lvm6.Whir.PQ.Rep Lvm6.Whir.PQ.BLD
theorem descOkGB_bldD:XB.DescOkGB (descPQB (bldOf Scan.Dsl.scan wr matB)):=by
  have hs:=descPQB_bldOf_size Scan.Dsl.scan_ok.2 wr_checked matB_checked
  obtain ⟨b1,b2,b3,-,-⟩:=checked_scan Scan.Dsl.scan_ok.2
  obtain ⟨f1,f2,f3,-,-⟩:=fillPQ_checked
  obtain ⟨x1,x2,x3,-,-⟩:=Lvm6.Whir.PQ.Int.x2Fuel_D
  have sw : ∀ p q,Lvm6.Subfield32.Static.wellFormed (.seq p q) =
      (Lvm6.Subfield32.Static.wellFormed p && Lvm6.Subfield32.Static.wellFormed q):=fun _ _ => rfl
  have sf : ∀ p q,Lvm6.Subfield32.Static.fixed (.seq p q) =
      (Lvm6.Subfield32.Static.fixed p && Lvm6.Subfield32.Static.fixed q):=fun _ _ => rfl
  have sh : ∀ p q,Lvm6.FD.hasOutF (.seq p q)=(Lvm6.FD.hasOutF p || Lvm6.FD.hasOutF q):=fun _ _ => rfl
  rw [sw,Bool.and_eq_true] at x1
  rw [sf,Bool.and_eq_true] at x2
  rw [sh,Bool.or_eq_false_iff] at x3
  have hw:Lvm6.Subfield32.Static.wellFormed (descPQB (bldOf Scan.Dsl.scan wr matB))=true:=by
    unfold descPQB; rw [sw,sw,f1,b1,x1.2]; rfl
  have hf:Lvm6.Subfield32.Static.fixed (descPQB (bldOf Scan.Dsl.scan wr matB))=true:=by
    unfold descPQB; rw [sf,sf,f2,b2,x2.2]; rfl
  have hh:Lvm6.FD.hasOutF (descPQB (bldOf Scan.Dsl.scan wr matB))=false:=by
    unfold descPQB; rw [sh,sh,f3,b3,x3.2]; rfl
  exact { wf:=(Lvm6.Subfield32.Static.wellFormed_iff _).mp hw
          noLoopT:=(Lvm6.Subfield32.Static.fixed_iff _).mp hf
          outs:=fun t => Lvm6.Subfield32.Static.outs_zero _ t hh
          cost:=fun t => by
            rw [Lvm6.Subfield32.Static.cost_fixed _ _ ((Lvm6.Subfield32.Static.fixed_iff _).mp hf)]
            exact hs.2 }
def submissionHPQ2:Submission:=submissionPQ VSPQ (decBPQ (descPQB (bldOf Scan.Dsl.scan wr matB)))
theorem certifiedHPQ2:CertificateR XB.declared6B submissionHPQ2 :=
  certifiedHPQ2Fmt _ (buildOK_scan Scan.Dsl.scan_ok.1) descOkGB_bldD
    (descPQB_bldOf_size Scan.Dsl.scan_ok.2 wr_checked matB_checked).1
end Lvm6.Whir.PQ.VS
end
end
namespace Lvm6.ProjectedTerminal
open LeanVM.Parameters Lvm6.Whir.PQ Lvm6.Subfield32.Deployed Finset
open Lvm6.Whir (Tup Wd)
open scoped Classical
noncomputable section
def weight (a:(Fin 12→Bool)→E2):WtE.Wt (0 + 4):=(8,mleL a)
theorem admitted (a:(Fin 12→Bool)→E2):wokE 8 4 (weight a) :=
  ⟨rfl,MA_mleL a⟩
theorem weight_value (a:(Fin 12→Bool)→E2) (U:Tup E2 (0 + 4)) :
    WtE.den (weight a) U =
      ∑ w:Fin 12→Bool,a w * Lvm6.Subfield32.Deployed.keyE 8 4 11 rfl U w:=by
  change denE (m:=0 + 4) 8 (mleL a) U=_
  rw [denE_eq_sum_key 8 4 11 rfl]
  simp only [mleL_bl]
variable {V:Type} {n:ℕ}
def batch (d:Fin (n + 1)→E2) (z:E2):E2 :=
  ∑ i:Fin (n + 1),d i * z ^ i.val
def failures (U:Finset V) (d:V→Fin (n + 1)→E2):Finset E2 :=
  U.biUnion fun x => if d x=0 then ∅ else univ.filter fun z => batch (d x) z=0
theorem batch_count (U:Finset V) (d:V→Fin (n + 1)→E2) :
    (failures U d).card≤U.card * n:=by
  unfold failures
  refine card_biUnion_le_card_mul U _ n ?_
  intro x _
  by_cases h:d x=0
  · simp [h]
  · rw [ite_eq_right h]
    exact LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le (d x) (Function.ne_iff.mp h)
theorem batch_sound {U:Finset V} {d:V→Fin (n + 1)→E2} {x:V} {z:E2}
    (hz:z∉failures U d) (hx:x∈U) (he:batch (d x) z=0) :
    ∀ i,d x i=0:=by
  have h:d x=0:=by
    by_contra hn
    apply hz
    unfold failures
    refine mem_biUnion.mpr ⟨x,hx,?_⟩
    rw [ite_eq_right hn]
    exact mem_filter.mpr ⟨mem_univ _,he⟩
  exact fun i => congrFun h i
theorem outer_count (U:Finset V) (d:V→Fin (n + 1)→E2)
    (hU:U.card≤3367) (hn:n≤27) :
    (failures U d).card≤3367 * 27 :=
  (batch_count U d).trans (Nat.mul_le_mul hU hn)
variable (b:Module.Basis (Fin 4) Lvm6.PQFields.B32 E2)
  (g:Wd E2 (2 ^ 22) (0 + 4)) (s:Fin (159 + 1)→E2) (v:List E2)
theorem middle_count (d:Tup E2 (0 + 4)→Fin (n + 1)→E2) (hn:n≤15) :
    (failures (PT.namedU (CNPD2.V2 b) g s v) d).card≤15:=by
  exact (batch_count _ d).trans
    ((Nat.mul_le_mul (PT.card_namedU_le (CNPD2.V2 b) g s v) hn).trans (by decide))
def cutoff (roots:ℕ):ℕ :=
  (min (2 ^ 64 - 1) (2046 * 2 ^ 64 / (2048 * roots))) * 1840 / 2046
theorem carry_cutoffs :
    cutoff (27 * 3367)=182305895221852∧cutoff 15=1104883108581561684:=by
  decide +kernel
/-- With a separate uniform 64-bit gate limb, divide these inequalities
    by 2048 times 2^64 times the field size to get the per-ticket errors. -/
theorem outer_budget (U:Finset V) (d:V→Fin (n + 1)→E2)
    (hU:U.card≤3367) (hn:n≤27) :
    2048 * (failures U d).card * cutoff (27 * 3367)≤1840 * 2 ^ 64:=by
  exact (Nat.mul_le_mul_right (cutoff (27 * 3367))
    (Nat.mul_le_mul_left 2048 (outer_count U d hU hn))).trans (by decide +kernel)
theorem middle_budget (d:Tup E2 (0 + 4)→Fin (n + 1)→E2) (hn:n≤15) :
    2048 * (failures (PT.namedU (CNPD2.V2 b) g s v) d).card * cutoff 15≤1840 * 2 ^ 64:=by
  exact (Nat.mul_le_mul_right (cutoff 15)
    (Nat.mul_le_mul_left 2048 (middle_count b g s v d hn))).trans (by decide +kernel)
open Polynomial
abbrev Table:=(Fin 12→Bool)→E2
abbrev Reading:=Tup E2 (0 + 4)
def linear (a:Table) (U:Reading):E2 :=
  ∑ w:Fin 12→Bool,a w * keyE 8 4 11 rfl U w
def combine (A:Fin (n + 1)→Table) (z:E2):Table :=
  fun w => batch (fun i => A i w) z
def residual (A:Fin (n + 1)→Table) (y:Fin (n + 1)→E2) (U:Reading) :
    Fin (n + 1)→E2 :=
  fun i => linear (A i) U - y i
theorem combine_residual (A:Fin (n + 1)→Table) (y:Fin (n + 1)→E2)
    (U:Reading) (z:E2) :
    batch (residual A y U) z=WtE.den (weight (combine A z)) U - batch y z:=by
  rw [weight_value]
  simp only [residual,linear,combine,batch,sub_mul,sum_sub_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring
theorem recover_claims {A:Fin (n + 1)→Table} {y:Fin (n + 1)→E2}
    {U:Reading} {z:E2} {candidates:Finset Reading}
    (hz:z∉failures candidates (residual A y)) (hU:U∈candidates)
    (hq:WtE.den (weight (combine A z)) U=batch y z) :
    ∀ i,linear (A i) U=y i:=by
  have h:batch (residual A y U) z=0:=by rw [combine_residual,hq,sub_self]
  exact fun i => sub_eq_zero.mp (batch_sound hz hU h i)
open Lvm6.Subfield32.Whir (bitsEquiv bitsEquiv_symm_apply)
abbrev Vector4096:=Fin (2 ^ 12)→E2
def flatKey (U:Reading) (i:Fin (2 ^ 12)):E2 :=
  lowMsgF 8 (U fun j => i.val.testBit j.val) fun j => (i.val / 2 ^ 4).testBit j.val
def asTable (a:Vector4096):Table:=fun w => a (bitsEquiv 12 w)
theorem flatKey_eq (U:Reading) (i:Fin (2 ^ 12)) :
    keyE 8 4 11 rfl U ((bitsEquiv 12).symm i)=flatKey U i:=by
  simp only [keyE,LinearMap.coe_mk,AddHom.coe_mk,flatKey,bitsEquiv_symm_apply,
    finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,finCongr_apply,Fin.val_cast,
    Fin.val_castAdd,Fin.val_natAdd,Nat.testBit_div_two_pow,Nat.zero_add,Nat.add_comm]
theorem flat_value (a:Vector4096) (U:Reading) :
    linear (asTable a) U = ∑ i:Fin (2 ^ 12),a i * flatKey U i:=by
  unfold linear
  rw [← (bitsEquiv 12).symm.sum_comp]
  simp only [asTable,Equiv.apply_symm_apply,flatKey_eq]
theorem honest_value (a:Table) (m:(Fin (0 + 4)→Bool)→(Fin 8→Bool)→E2) :
    linear a (fun u => msgPolyF 8 (m u)) =
      ∑ u:Fin (0 + 4)→Bool,∑ c:Fin 8→Bool,a (splitE 8 4 11 rfl (u,c)) * m u c:=by
  unfold linear
  rw [← (splitE 8 4 11 rfl).sum_comp,Fintype.sum_prod_type]
  simp only [keyE_splitE,lowMsgF_msgPolyF (by decide:8≤64)]
open LeanVM.Protocol.Verifier
open scoped NNReal
theorem generator_ne_zero:LeanVM.Parameters.g≠0:=by decide +kernel
theorem bridge_constant:K.ofBits 0x800000000000000d=LeanVM.Parameters.g⁻¹:=by
  have he:K.ofBits 0x800000000000000d * LeanVM.Parameters.g=1:=by decide +kernel
  rw [← mul_inv_cancel_right₀ generator_ne_zero (K.ofBits 0x800000000000000d),he,one_mul]
def carryValue (c:E):E2:=⟨c.limb 1,LeanVM.Parameters.g⁻¹ * c.limb 2⟩
theorem carry_value_wire (c:E) :
    carryValue c=⟨c.limb 1,c.limb 2 * K.ofBits 0x800000000000000d⟩:=by
  rw [bridge_constant,mul_comm]
  rfl
def carrySplit:E ≃ E2 × K where
  toFun c:=(carryValue c,c.limb 0)
  invFun p:=E.ofLimbs p.2 p.1.re (LeanVM.Parameters.g * p.1.im)
  left_inv c:=E.ext fun i => by fin_cases i <;> simp [carryValue,generator_ne_zero]
  right_inv p:=by
    obtain ⟨⟨a,d⟩,e⟩:=p
    simp [carryValue,generator_ne_zero]
theorem carry_limbs {T:ℕ} (ht:T≤2 ^ 64) (B:Finset E2) :
    (univ.filter fun c:E => kToNat (c.limb 0) < T∧carryValue c∈B).card=B.card * T:=by
  have he:B.card * T=(B ×ˢ (univ.filter fun a:K => kToNat a < T)).card:=by
    rw [card_product,Lvm6.card_kToNat_ltT ht]
  rw [he,← Finset.card_map carrySplit.toEmbedding]
  congr 1
  ext ⟨y,a⟩
  have hs:=carrySplit.apply_symm_apply (y,a)
  have h1:carryValue (carrySplit.symm (y,a))=y:=congrArg Prod.fst hs
  have h2:(carrySplit.symm (y,a)).limb 0=a:=congrArg Prod.snd hs
  simp only [mem_map_equiv,mem_filter,mem_product,mem_univ,true_and,h1,h2]
  exact and_comm
def carryBad (T:ℕ) (B:Finset E2):Finset RecursionFast.Digest :=
  univ.filter fun a => kToNat ((Lvm.FS.chalOf a).limb 0) < T∧carryValue (Lvm.FS.chalOf a)∈B
theorem carry_card {T:ℕ} (ht:T≤2 ^ 64) (B:Finset E2) :
    (carryBad T B).card=2 ^ 64 * (B.card * T):=by
  have h:=Lvm.FS.chalOf_sum (fun c =>
    if kToNat (c.limb 0) < T∧carryValue c∈B then (1:ℝ≥0) else 0)
  simp only [Finset.sum_boole,carry_limbs ht] at h
  unfold carryBad
  exact_mod_cast h
theorem gate_card {T:ℕ} (ht:T≤2 ^ 64) :
    (univ.filter fun a:RecursionFast.Digest =>
      kToNat ((Lvm.FS.chalOf a).limb 0) < T).card=2 ^ 192 * T:=by
  have h:=carry_card ht univ
  simp only [carryBad,mem_univ,and_true,card_univ,card_E2] at h
  rw [h,← mul_assoc,← pow_add]
/-- Per fresh 256-bit answer this is 1840 / (2048 · 2^128).
    Rejected nonces are included in the denominator. -/
theorem carry_charge {T:ℕ} (ht:T≤2 ^ 64) (B:Finset E2)
    (hb:2048 * B.card * T≤1840 * 2 ^ 64) :
    2048 * (carryBad T B).card≤1840 * 2 ^ 128:=by
  rw [carry_card ht]
  calc
    _=2 ^ 64 * (2048 * B.card * T):=by ring
    _≤2 ^ 64 * (1840 * 2 ^ 64):=Nat.mul_le_mul_left _ hb
    _=_:=by decide +kernel
open Lvm (FE2 FK)
def fromProjected (x:FE2):FE2:=⟨x.re,x.im * ⟨0x800000000000000d⟩⟩
def readProjected (x:FE2):E2 :=
  ⟨FK.toBF64 x.re,LeanVM.Parameters.g⁻¹ * FK.toBF64 x.im⟩
theorem fromProjected_eq (x:FE2):FE2.toE2 (fromProjected x)=readProjected x:=by
  apply QuadraticAlgebra.ext
  · rfl
  · change FK.toBF64 (x.im * ⟨0x800000000000000d⟩)=_
    rw [FK.toBF64_mul]
    change FK.toBF64 x.im * K.ofBits 0x800000000000000d =
      LeanVM.Parameters.g⁻¹ * FK.toBF64 x.im
    rw [bridge_constant,mul_comm]
theorem carry_value_eq (c:E) :
    FE2.toE2 (fromProjected ⟨FK.ofBF64 (c.limb 1),FK.ofBF64 (c.limb 2)⟩)=carryValue c:=by
  rw [fromProjected_eq]
  rfl
def projectedProd (x y:FE2):FE2 :=
  let h:FK:=⟨0x800000000000000d⟩
  let p:=x.re * y.re
  ⟨p + (x.im * y.im) * (h * h),(x.re + x.im) * (y.re + y.im) + p⟩
theorem readProjected_add (x y:FE2) :
    readProjected (x + y)=readProjected x + readProjected y:=by
  apply QuadraticAlgebra.ext
  · exact FK.toBF64_add x.re y.re
  · change LeanVM.Parameters.g⁻¹ * FK.toBF64 (x.im + y.im)=_
    rw [FK.toBF64_add,mul_add]
    rfl
theorem readProjected_prod (x y:FE2) :
    readProjected (projectedProd x y)=readProjected x * readProjected y:=by
  have hh:FK.toBF64 ⟨0x800000000000000d⟩=LeanVM.Parameters.g⁻¹:=bridge_constant
  apply QuadraticAlgebra.ext
  · simp only [readProjected,projectedProd,Lvm.Quad.re_mul,FK.toBF64_add,FK.toBF64_mul,hh]
    ring
  · simp only [readProjected,projectedProd,Lvm.Quad.im_mul,FK.toBF64_add,FK.toBF64_mul,hh]
    rw [mul_inv_cancel_left₀ generator_ne_zero]
    have htwo:(2:K)=0:=CharP.cast_eq_zero K 2
    linear_combination (LeanVM.Parameters.g⁻¹ * FK.toBF64 x.re * FK.toBF64 y.re) * htwo
def carryLoop (d:ℕ→FE2) (β:FE2):ℕ→FE2 × FE2
  | 0 => (d 0,β)
  | j + 1 =>
    let p:=carryLoop d β j
    (p.1 + projectedProd p.2 (d (j + 1)),projectedProd p.2 β)
theorem carryLoop_eq (d:ℕ→FE2) (β:FE2) (j:ℕ) :
    readProjected (carryLoop d β j).1 =
      batch (fun i:Fin (j + 1) => readProjected (d i.val)) (readProjected β) ∧
    readProjected (carryLoop d β j).2=readProjected β ^ (j + 1):=by
  induction j with
  | zero => simp [carryLoop,batch]
  | succ j ih =>
    simp only [carryLoop,readProjected_add,readProjected_prod,ih.1,ih.2]
    constructor
    · unfold batch
      rw [Fin.sum_univ_castSucc (n:=j + 1)]
      simp only [Fin.val_castSucc,Fin.val_last,mul_comm (readProjected β ^ (j + 1))]
    · exact (pow_succ _ _).symm
abbrev WireRows:=ℕ→Fin (2 ^ 12)→FE2
def carryRows (a:WireRows) (β:FE2) (j:ℕ):List FE2 :=
  List.ofFn fun x:Fin (2 ^ 12) => fromProjected (carryLoop (fun i => a i x) β j).1
def wireTables (a:WireRows) (j:ℕ):Fin (j + 1)→Table :=
  fun i => asTable (fun x => readProjected (a i.val x))
theorem carryRows_eq (a:WireRows) (β:FE2) (j:ℕ) :
    msgOf 12 ((carryRows a β j).map FE2.toE2)=combine (wireTables a j) (readProjected β):=by
  funext w
  have hw:=Lvm6.Subfield32.Whir.bitsToNat_lt w
  rw [msgOf,carryRows,List.map_ofFn,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hw),
    List.getElem_ofFn,Function.comp_apply,fromProjected_eq,(carryLoop_eq _ _ _).1]
  have hpos:(⟨Lvm6.Subfield32.Whir.bitsToNat w,hw⟩:Fin (2 ^ 12))=bitsEquiv 12 w :=
    Fin.ext (Lvm6.Subfield32.Whir.bitsEquiv_val w).symm
  rw [hpos]
  rfl
open Lvm6.Subfield32.Fast (WR mleFoldA mleFoldA_eq toE2_mleLF)
def fastWeight (w:List FE2) (y:List FE2):FE2:=mleFoldA y 12 0 w.toArray
theorem fastWeight_ok (w:List FE2) :
    WR 8 4 (weight (msgOf 12 (w.map FE2.toE2))) (fastWeight w):=by
  refine ⟨admitted _,fun point => ?_⟩
  rw [fastWeight,mleFoldA_eq,List.drop_zero,Lvm6.V.mleFoldB_mleLF,toE2_mleLF]
  rfl
theorem wireWeight_ok (a:WireRows) (β:FE2) (j:ℕ) :
    WR 8 4 (weight (combine (wireTables a j) (readProjected β))) (fastWeight (carryRows a β j)):=by
  rw [← carryRows_eq]
  exact fastWeight_ok _
open LeanVM.Protocol.Compile VerifierProgram Lvm6.Params17BS
open Lvm6.Whir (ASpecFam chalE2T gv le_commits_append take_commits_append)
open scoped ENNReal
theorem quotient_key (D:E2[X]) (P:Reading) (u:Fin (0 + 4)→Bool) (c:Fin 8→Bool) :
    keyE 8 4 11 rfl (readT D P) (splitE 8 4 11 rfl (u,c))=lowMsgF 8 (P u /ₘ D) c :=
  keyE_splitE 8 4 11 rfl (readT D P) (u,c)
theorem quotient_value (a:Table) (D:E2[X]) (P:Reading) :
    WtE.den (weight a) (readT D P) =
      ∑ u:Fin (0 + 4)→Bool,∑ c:Fin 8→Bool,
        a (splitE 8 4 11 rfl (u,c)) * lowMsgF 8 (P u /ₘ D) c:=by
  rw [weight_value,← (splitE 8 4 11 rfl).sum_comp,Fintype.sum_prod_type]
  simp only [quotient_key]
theorem word_of_third (cs:List (ℕ × ℕ × Word)) (wd:ℕ) (W:Word)
    (hw:cs[2]? = some (22,wd,W)) :
    (CNPD2.V2 b).word (cs.take 3) =
      fun u p => laneVal false (W p.val) (Lvm6.Subfield32.Whir.bitsToNat u):=by
  funext u p
  change wordE false 2 (0 + 4) 22 (cs.take 3) u p=_
  have ht:(cs.take 3)[2]? = some (22,wd,W):=by
    rw [List.getElem?_take_of_lt (by decide:2 < 3)]
    exact hw
  simp only [wordE,ht,Nat.mod_eq_of_lt p.isLt]
theorem terminal_ok:FinOKPQ εIB_enn (CNPD2.V2 b) :=
  Lvm6.PQM1.finOK_V2 b (CNP18.innerASpec_V2 b) (CNP18.innerASpecU_V2 b)
    Lvm6.PQM1.finHX_holds
theorem sample_count:SmpCount (CNPD2.V2 b).N:=(terminal_ok b).hsmp
theorem sample_budget:eSmpT E2 (2 ^ 64) 159 (CNPD2.V2 b).N.N₁≤εIB_enn :=
  CNPD.smp_esc_le
theorem named_unique {U U':Reading} (h:U∈PT.namedU (CNPD2.V2 b) g s v)
    (h':U'∈PT.namedU (CNPD2.V2 b) g s v):U=U' :=
  Finset.card_le_one_iff.mp (PT.card_namedU_le (CNPD2.V2 b) g s v) h h'
theorem kernel_reading (D:E2[X]) (P:Reading) (hD:D.Monic)
    {K:Set (E2[X] × Reading)} (hm : ∀ χ∈K,IsMul χ D P)
    {χ:E2[X] × Reading} (hχ:χ∈Submodule.span E2 K) (hn:χ≠0) :
    readT (C χ.1.leadingCoeff⁻¹ * χ.1) (fun u => C χ.1.leadingCoeff⁻¹ * χ.2 u) =
      readT D P:=by
  have hc:=isMul_of_mem_span hm hχ
  refine readT_normalize hc hD ?_
  obtain ⟨f,rfl⟩:=hc
  have hf:f≠0:=by
    rintro rfl
    exact hn (by ext <;> simp)
  exact mul_ne_zero hf hD.ne_zero
variable {cs:List (ℕ × ℕ × Word)} {l:List Ev}
  (A:Fin (n + 1)→Table) (y:Fin (n + 1)→E2) (z:E2)
theorem sem_named
    (hg:(CNPD2.V2 b).word (cs.take 3)=g)
    (hz:z∉failures (PT.namedU (CNPD2.V2 b) g s v) (residual A y))
    (hs:FinSemPQ (CNPD2.V2 b) (weight (combine A z)) (batch y z) s v cs l) :
    ∃ D P,(CNPD2.V2 b).N.nm g s v=some (D,P)∧D.Monic∧PinBounds 255 3 D P ∧
      readT D P∈PT.namedU (CNPD2.V2 b) g s v ∧
      ∀ i,linear (A i) (readT D P)=y i:=by
  obtain ⟨bo,γv,rv,hΘ,hread⟩ :=
    finSemRead (CNPD2.V2 b) _ _ s v cs l (admitted (combine A z)) hs
  obtain ⟨S,hS,hc⟩:=Finset.exists_subset_card_eq hΘ
  obtain ⟨D,P,hnm,hD,he,-,-⟩:=hread S hS hc
  change (CNPD2.V2 b).N.nm ((CNPD2.V2 b).word (cs.take 3)) s v=some (D,P) at hnm
  rw [hg] at hnm
  have hU:readT D P∈PT.namedU (CNPD2.V2 b) g s v :=
    PT.mem_namedU.mpr ⟨D,P,hnm,rfl⟩
  exact ⟨D,P,hnm,hD,((CNPD2.V2 b).N.nm_bd _ _ _ D P hnm).2,
    hU,recover_claims hz hU he⟩
theorem outer_digest_charge (U:Finset V) (d:V→Fin (n + 1)→E2)
    (hU:U.card≤3367) (hn:n≤27) :
    2048 * (carryBad (cutoff (27 * 3367)) (failures U d)).card≤1840 * 2 ^ 128 :=
  carry_charge (by decide +kernel) _ (outer_budget U d hU hn)
theorem middle_digest_charge (hn:n≤15) :
    2048 * (carryBad (cutoff 15)
      (failures (PT.namedU (CNPD2.V2 b) g s v) (residual A y))).card≤1840 * 2 ^ 128 :=
  carry_charge (by decide +kernel) _ (middle_budget b g s v (residual A y) hn)
open Lvm6.Whir (grpTE_mono grpTE_eq noQuery_grp6T noGrind_grp6T reach_noGrind_zero)
theorem sample_spec (J:List (ℕ × ℕ × Word)→Prop) :
    Nonempty (ASpecFam (chalE2T.grpT (2 ^ 64) 159)
      (fun h => J (commits h))
      (fun sv h => J (commits h) ∧
        ((CNPD2.V2 b).N.smpOK (gv sv)=true →
          SmpGood (CNPD2.V2 b).N ((CNPD2.V2 b).word (commits h)) (gv sv))) εIB_enn):=by
  refine ⟨ASpecFam.ofNoQuery (noQuery_grp6T (2 ^ 64) 159)
    (reach_noGrind_zero (noGrind_grp6T (2 ^ 64) 159))
    (chalE2T.grpSpecT (2 ^ 64) 159 le_rfl J
      (fun u c => J c∧((CNPD2.V2 b).N.smpOK u=true →
        SmpGood (CNPD2.V2 b).N ((CNPD2.V2 b).word c) u)) εIB_enn εIB_lt_one ?_)⟩
  intro c hJ
  refine le_trans (grpTE_mono E2
    (Q:=fun u => (CNPD2.V2 b).N.smpOK u=true ∧
      ¬ SmpGood (CNPD2.V2 b).N ((CNPD2.V2 b).word c) u) ?_) ?_
  · intro u hu
    by_contra hc
    exact hu ⟨hJ,fun hk => by by_contra hs; exact hc ⟨hk,hs⟩⟩
  · refine le_trans ?_ (sample_budget b)
    rw [grpTE_eq]
    unfold eSmpT
    gcongr
    exact sample_count b ((CNPD2.V2 b).word c)
def frozen (h:List Ev):Prop :=
  3≤(commits h).length∧(CNPD2.V2 b).word ((commits h).take 3)=g
theorem frozen_append (h l':List Ev) (hf:frozen b g h):frozen b g (h ++ l') :=
  ⟨le_commits_append hf.1 l',by rw [take_commits_append hf.1 l']; exact hf.2⟩
theorem frozen_names (h l':List Ev) (hf:frozen b g h) :
    PT.namedU (CNPD2.V2 b) ((CNPD2.V2 b).word ((commits (h ++ l')).take 3)) s v =
      PT.namedU (CNPD2.V2 b) g s v:=by
  rw [(frozen_append b g h l' hf).2]
theorem terminal_spec (Nl:ℕ)
    (hz:z∉failures (PT.namedU (CNPD2.V2 b) g s v) (residual A y)) :
    Nonempty (ASpecFam
      (finPQP chalE2T (CNPD2.V2 b) (weight (combine A z)) (batch y z) s v)
      (fun h => (commits h).length=3 ∧
        (∃ wd W,(commits h)[2]? = some (22,wd,W)) ∧
        h.length=Nl∧(CNPD2.V2 b).word (commits h)=g∧SmpGood (CNPD2.V2 b).N g s)
      (fun ok h => ok=true →
        frozen b g h ∧
        FinSemPQ (CNPD2.V2 b) (weight (combine A z)) (batch y z) s v
          (commits h) (h.drop Nl) ∧
        ∃ U∈PT.namedU (CNPD2.V2 b) g s v,∀ i,linear (A i) U=y i) εIB_enn):=by
  obtain ⟨spec⟩:=finASpecUPQ εIB_enn (CNPD2.V2 b) (terminal_ok b)
    (weight (combine A z)) (batch y z) s v Nl
  refine ⟨(spec.frameAll (frozen b g) (frozen_append b g)).mono ?_ ?_ le_rfl⟩
  · rintro h ⟨hl,hw,hn,hg,hs⟩
    refine ⟨⟨hl,hw,hn,?_⟩,hl.ge,?_⟩
    · rw [hg]
      exact hs
    · rw [List.take_of_length_le hl.le]
      exact hg
  · rintro ok h ⟨hsem,hf⟩ hok
    obtain ⟨D,P,-,-,-,hU,he⟩:=sem_named b g s v A y z hf.2 hz (hsem hok)
    exact ⟨hf,hsem hok,readT D P,hU,he⟩
open Lvm.X
open Lvm6.Whir.PQ.Int (layD x2PD)
open Lvm6.X (basisE2)
open LeanVM.Protocol.Whir (bitsToNat bitsToNat_lt)
def keyCells (M:Mem) (U:Reading):Prop :=
  ∀ (u:Fin (0 + 4)→Bool) (i:Fin 2) (c:Fin 8→Bool),
    rdK M (layD.L2.colB + layD.L2.str * (2 * bitsToNat u + i) + bitsToNat c) =
      basisE2.coord i (keyE 8 4 11 rfl U (splitE 8 4 11 rfl (u,c)))
theorem keyCells_of_rep {M:Mem} {U:Reading}
    (hr:Lvm6.Subfield32.X.RepAt M layD.L2 259 (2 * 2 ^ 4) U):keyCells M U:=by
  obtain ⟨tc,hr,hc⟩:=hr
  intro u i c
  rw [keyE_splitE,Lvm6.Subfield32.X.lowMsg_rep (κ':=8) (ℓ':=4)
    (by decide) (by decide) hr u c]
  exact Lvm6.X.ColsRepN.full (by decide:2 * 2 ^ (0 + 4)≤2 * 2 ^ 4) hc u i
    (bitsToNat c) ((bitsToNat_lt c).trans_le (by decide))
theorem terminal_machine (I:Array RecursionFast.Word) :
    X2StepF I x2PD layD.L2 259 (2 * 2 ^ 4) layD.lo (CNPD2.V2 b) (In2PQ (CNPD2.V2 b) layD) :=
  Lvm6.Whir.PQ.Int.x2StepF_D (CNPD2.V2 b) rfl (by decide:255 + 3≤259) rfl I
theorem machine_named (I:Array RecursionFast.Word) (st:St)
    (hg:(CNPD2.V2 b).word (cs.take 3)=g)
    (hz:z∉failures (PT.namedU (CNPD2.V2 b) g s v) (residual A y))
    (hs:FinSemPQ (CNPD2.V2 b) (weight (combine A z)) (batch y z) s v cs l)
    (hsys:SysOKPQ (CNPD2.V2 b) layD st cs s v l) :
    ∃ U∈PT.namedU (CNPD2.V2 b) g s v,(∀ i,linear (A i) U=y i) ∧
      keyCells (semXIR I x2PD st).M U∧Inv (semXIR I x2PD st).M ∧
      (semXIR I x2PD st).o=st.o ∧
      ∀ x,regs≤x→x < layD.lo→ rd (semXIR I x2PD st).M x=rd st.M x:=by
  obtain ⟨bo,l₁,l₂,e,hin,-,hden,γv,rv,l₃,l₄,l₅,e',hγ,hr,hgood,hΘ⟩:=hs
  obtain ⟨S,hS,hc,hIn⟩:=hsys _ _ bo γv rv
    ⟨l₁,l₃,l₄,l₅,by rw [e,e'],hin,hγ,hr⟩ hΘ
  obtain ⟨D,P,hnm,-,hcl,hnz,hm⟩:=hgood rv S hS hc
  have hw:=hden (admitted (combine A z)) D P hnm hcl
  have hbd:=(CNPD2.V2 b).N.nm_bd _ _ _ D P hnm
  obtain ⟨hrep,hI,ho,hframe⟩ :=
    terminal_machine b I st _ S _ hIn hIn.1 hc hnz D P hbd.1 hbd.2 hm
  change (CNPD2.V2 b).N.nm ((CNPD2.V2 b).word (cs.take 3)) s v=some (D,P) at hnm
  rw [hg] at hnm
  have hU:readT D P∈PT.namedU (CNPD2.V2 b) g s v :=
    PT.mem_namedU.mpr ⟨D,P,hnm,rfl⟩
  exact ⟨readT D P,hU,recover_claims hz hU hw,keyCells_of_rep hrep,hI,ho,hframe⟩
open Lvm6.Whir.PQ.BLD (bFmt bldOf wr matB buildOK_scan)
open Lvm6.Whir.PQ.Rep (bV bL2 EvCell)
open Lvm6.Subfield32.Fast (smpOKF fFinPQH fFinPQH_eq pvF respF tw_finPQ pvOK respOK)
def terminalVerifier (a:WireRows) (values:ℕ→FE2) (β:FE2) (j:ℕ)
    (sv replies:List FE2):Lvm6.V.VF Bool :=
  fFinPQH (fastWeight (carryRows a β j)) (fromProjected (carryLoop values β j).1)
    sv replies
theorem terminalVerifier_eq (a:WireRows) (values:ℕ→FE2) (β:FE2) (j:ℕ)
    (sv replies:List FE2) (hok:smpOKF sv=true) :
    Lvm6.V.TwinF id
      (finPQP chalE2T (CNPD2.V2 bFmt) (weight (combine (wireTables a j) (readProjected β)))
        (batch (fun i:Fin (j + 1) => readProjected (values i.val)) (readProjected β))
        (gv (sv.map FE2.toE2)) (replies.map FE2.toE2))
      (terminalVerifier a values β j sv replies):=by
  unfold terminalVerifier
  rw [fFinPQH_eq]
  have he:=tw_finPQ bFmt pvF respF pvOK (respOK _) _ _
    (fromProjected (carryLoop values β j).1) sv replies (wireWeight_ok a β j) hok
  rw [fromProjected_eq,(carryLoop_eq values β j).1] at he
  exact he
structure Prepared (M:Mem) (c:List (ℕ × ℕ × Word)) (s:Fin (159 + 1)→E2)
    (v:List E2) (l:List Ev):Prop where
  word:Lvm6.X.HoldsW M (Lvm6.XGB.wB6 2) 22 (0 + 4) ((CNPD2.V2 bFmt).word (c.take 3))
  smp : ∀ k:Fin (159 + 1),Lvm6.X.rdE2 M (Rep.bS + 2 * k.val)=s k
  ans : ∀ k < 80,Lvm6.X.rdE2 M (bV + 2 * k)=v.getD k 0
  evs : ∀ k < 306,∀ e,l[k]? = some e→EvCell M (bL2 + 2 * k) e
theorem prepared_of_rows {M:Mem} (hi:2 < cs.length) (hc:(cs.getD 2 default).1=22)
    (hw : ∀ p < 2 ^ 22,∀ t < 32,rdK M (Lvm6.XGB.wB6 2 + 32 * p + t) =
      ((cs.getD 2 default).2.2 p).getD t 0)
    (hs : ∀ k:Fin (159 + 1),Lvm6.X.rdE2 M (Rep.bS + 2 * k.val)=s k)
    (ha : ∀ k < 80,Lvm6.X.rdE2 M (bV + 2 * k)=v.getD k 0)
    (he : ∀ k < 306,∀ e,l[k]? = some e→EvCell M (bL2 + 2 * k) e) :
    Prepared M cs s v l:=by
  refine ⟨Lvm6.Subfield32.XB.holdsW_rowsB (ℓ:=4) hi hc rfl rfl ?_,hs,ha,he⟩
  intro p hp t ht
  rw [show Lvm6.XB.zpB 2=0 from rfl,Nat.zero_add]
  exact hw p hp t ht
def builder:XIR:=bldOf Lvm6.Whir.PQ.BLD.Scan.Dsl.scan wr matB
theorem builder_spec (I:Array RecursionFast.Word) (st:St) (hi:Inv st.M)
    (hsize:2 ^ 34≤st.M.size) (hp:Prepared st.M cs s v l) :
    SysOKPQ (CNPD2.V2 bFmt) layD (semXIR I builder st) cs s v l ∧
      (semXIR I builder st).o=st.o ∧
      ∀ x,regs≤x→x < layD.mA→ rd (semXIR I builder st).M x=rd st.M x:=by
  have h:=buildOK_scan Lvm6.Whir.PQ.BLD.Scan.Dsl.scan_ok.1 I st cs
    ⟨[],s,v,fun _ => 0,0,0⟩ l hi hsize ⟨hp.word,hp.smp,hp.ans,hp.evs⟩
  refine ⟨h.1,h.2.2.1,fun x hx hma => h.2.2.2 x hx ?_ ?_ ?_ ?_⟩
  · exact hma.trans_le (by decide +kernel)
  · exact fun hc => (Nat.not_le.mpr hma) hc.1
  · exact fun hc => (Nat.not_le.mpr (hma.trans_le (by decide +kernel))) hc.1
  · exact fun hc => (Nat.not_le.mpr (hma.trans_le (by decide +kernel))) hc.1
def terminalExtractor:XIR := .seq builder x2PD
theorem terminalExtractor_spec (I:Array RecursionFast.Word) (st:St) (hi:Inv st.M)
    (hsize:2 ^ 34≤st.M.size) (hp:Prepared st.M cs s v l)
    (hg:(CNPD2.V2 bFmt).word (cs.take 3)=g)
    (hz:z∉failures (PT.namedU (CNPD2.V2 bFmt) g s v) (residual A y))
    (hs:FinSemPQ (CNPD2.V2 bFmt) (weight (combine A z)) (batch y z) s v cs l) :
    ∃ U∈PT.namedU (CNPD2.V2 bFmt) g s v,(∀ i,linear (A i) U=y i) ∧
      keyCells (semXIR I terminalExtractor st).M U∧Inv (semXIR I terminalExtractor st).M ∧
      (semXIR I terminalExtractor st).o=st.o ∧
      ∀ x,regs≤x→x < layD.mA→ rd (semXIR I terminalExtractor st).M x=rd st.M x:=by
  rw [terminalExtractor,semXIR]
  obtain ⟨hsys,hb,frame⟩:=builder_spec s v I st hi hsize hp
  obtain ⟨U,hU,he,hkeys,hInv,ho,hframe⟩ :=
    machine_named bFmt g s v A y z I (semXIR I builder st) hg hz hs hsys
  refine ⟨U,hU,he,hkeys,hInv,ho.trans hb,fun x hx hlt => ?_⟩
  exact (hframe x hx (hlt.trans_le (by decide +kernel))).trans (frame x hx hlt)
open Lvm6.Whir.PQ.BLD (Checked checked_seq checked_scan)
open Lvm6.Whir.PQ.Int (sBD)
theorem solver_checked:Checked x2PD 500000000000 47492 :=
  ⟨X13.wellFormed_x2P layD 696 32 259 sBD,
    X13.fixed_x2P layD 696 32 259 sBD,
    X13.hasOutF_x2P layD 696 32 259 sBD,
    X13.cost_x2P layD sBD rfl le_rfl,(X13.size_x2P layD sBD rfl).le⟩
private theorem cost_pair {P Q:XIR} {i j:ℕ} (hp:cost P 0=i) (hq:cost Q 0=j) :
    cost (.seq P Q) 0=i+j+1 := by rw [X13.cost_seq0,hp,hq]

private theorem solver_exact : cost x2PD 0=43424148403 := by
  obtain ⟨a,b,c,d,e,f,g,-⟩:=X13.x2P_numbers
  have first (m u:ℕ) : cost (X13.gaussIR 441 512 m u) 0=9011686849 := by
    rw [X13.cost_gaussIR _ _ _ _ (by decide),a,b]
  have last (m u:ℕ) : cost (X13.gaussIR 732 696 m u) 0=33680665075 := by
    rw [X13.cost_gaussIR _ _ _ _ (by decide),e,f]
  exact cost_pair (first layD.mA (X13.g1B 440 sBD))
    (cost_pair ((X13.cost_kerIR 441 (X13.g1B 440 sBD) (X13.dBB 440 sBD)).trans c)
      (cost_pair ((X13.cost_buildIR 696 259 440 32 (X13.dBB 440 sBD) layD.mX layD.mY
        (X13.a2BB 440 sBD) (X13.tabBB 696 440 732 sBD)).trans d)
        (cost_pair (last (X13.a2BB 440 sBD) (X13.g2B 696 440 732 sBD))
          ((X13.cost_outIR 732 (X13.g2B 696 440 732 sBD) 700 259 32 layD.L2.colB layD.L2.str).trans g))))

section
open Lvm6.Whir.PQ.BLD (len_addE2C len_mulE2C len_invE2C)
open RecursionFast Lvm6.X Lvm6.Subfield32
open Lvm6.Whir.PQ.BLD.Scan Lvm6.Whir.PQ.BLD.Scan.Dsl
private def seqPrice (a b:ℕ) : ℕ := Nat.add (Nat.add a b) 1
private def loopPrice (n a k:ℕ) : ℕ :=
  seqPrice 5 (Nat.add 8 (Nat.mul (toWord n).toNat (Nat.add (seqPrice 1 (seqPrice a k)) 3)))

private def price (e:EE) : ℕ :=
  EE.rec (motive := fun _ => ℕ)
    (fun _ _ => 3)
    (fun a => seqPrice (wcost a) (seqPrice 1 (seqPrice 1 1)))
    (fun a => seqPrice (wcost a) (seqPrice 1875 1))
    (fun _ => 3)
    (fun _ _ a b => seqPrice a (seqPrice b 3))
    (fun _ _ a b => seqPrice a (seqPrice b 69))
    (fun _ a => seqPrice a 1109)
    (fun n _ a => loopPrice n a 3)
    (fun n _ a => loopPrice n a 69)
    (fun c _ _ a b => seqPrice (wcost c) (Nat.add (max a b) 1))
    (fun _ _ a b => seqPrice a (seqPrice b 3))
    (fun _ a => seqPrice a (seqPrice 1 (seqPrice 1873 (seqPrice 3 (seqPrice 1875 1))))) e

private theorem price_eq (e:EE) (d:ℕ) : cost (comp e d) 0 = price e := by
  have wc_eq (a:WE) (i:ℕ) := (wc_cost 0 a i).1
  have copy_eq (d b:ℕ) := (copy_cost d b 0).1
  have basis_eq (r:ℕ) := (basis_cost r 0 gates.reverse).1
  induction e generalizing d <;>
    simp only [Lvm6.Whir.PQ.BLD.Scan.Dsl.comp,cost,List.length_reverse,gates_len,
      len_addE2C,len_mulE2C,len_invE2C,blk2,blk35,blk555, *] <;>
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem scan_exact : cost scan 0 = 37440861503508 := by
  have ec : cost (comp eCol 1) 0 = 8926564 := by
    rw [price_eq]
    decide +kernel
  have h (x:XIR) (hx:cost x 0 = 8926564) :
      cost (mkScan (.blk []) (colOf (.seq x (.blk [.const (D 2) 0,.const (D 2 + 1) 0])) (D 1) (D 2))) 0 =
      37440861503508 := by
    simp only [mkScan,colOf,cost,hx]
    decide +kernel
  exact h _ ec
end

open Lvm6.Whir.PQ.BLD in
theorem terminalExtractor_cost_zero:cost terminalExtractor 0=37496401587879:=by
  have hz : cost zeroZ 0 = 508046 := by decide +kernel
  exact cost_pair (cost_pair scan_exact (cost_pair cost_wr_exact (cost_pair cost_phW_exact
    (cost_pair MQ.cost_sf_exact (cost_pair cost_convC_exact hz))))) solver_exact
theorem terminalExtractor_checked:Checked terminalExtractor 37496401587879 223495:=by
  have h:=checked_seq (checked_scan Lvm6.Whir.PQ.BLD.Scan.Dsl.scan_ok.2) solver_checked
  exact ⟨h.1,h.2.1,h.2.2.1,terminalExtractor_cost_zero.le,h.2.2.2.2⟩
theorem terminalExtractor_cost (t:ℕ):cost terminalExtractor t≤37496401587879:=by
  have h:=terminalExtractor_checked
  rw [Lvm6.Subfield32.Static.cost_fixed _ _
    ((Lvm6.Subfield32.Static.fixed_iff _).mp h.2.1)]
  exact h.2.2.2.1
def carryPair (a:RecursionFast.Digest):FE2 :=
  ⟨FK.ofBF64 (Lvm.FS.kOfBytes (a.toList.drop 8)),
    FK.ofBF64 (Lvm.FS.kOfBytes (a.toList.drop 16))⟩
theorem carryPair_eq (a:RecursionFast.Digest) :
    readProjected (carryPair a)=carryValue (Lvm.FS.chalOf a):=by
  rw [carryValue,Lvm6.chalOf_limb,Lvm6.chalOf_limb]
  rfl
theorem admitted_carry {T:ℕ} {B:Finset E2} {a:RecursionFast.Digest}
    (hp:kToNat (Lvm.FS.kOfBytes a.toList) < T) (hb:a∉carryBad T B) :
    readProjected (carryPair a)∉B:=by
  rw [carryPair_eq]
  intro h
  apply hb
  simp only [carryBad,mem_filter,mem_univ,true_and]
  exact ⟨by simpa [Lvm6.chalOf_limb] using hp,h⟩
def wireValues (values:ℕ→FE2) (j:ℕ):Fin (j + 1)→E2 :=
  fun i => readProjected (values i.val)
def terminalBad (a:WireRows) (values:ℕ→FE2) (j:ℕ):Finset RecursionFast.Digest :=
  carryBad (cutoff 15) (failures (PT.namedU (CNPD2.V2 bFmt) g s v)
    (residual (wireTables a j) (wireValues values j)))
theorem terminalBad_bound (a:WireRows) (values:ℕ→FE2) (j:ℕ) (hj:j≤15) :
    2048 * (terminalBad g s v a values j).card≤1840 * 2 ^ 128 :=
  middle_digest_charge bFmt g s v (wireTables a j) (wireValues values j) hj
def Readout (a:WireRows) (values:ℕ→FE2) (j Nl:ℕ) (h:List Ev):Prop :=
  ∃ U∈PT.namedU (CNPD2.V2 bFmt) g s v,
    (∀ i:Fin (j + 1),∑ x:Fin (2 ^ 12),readProjected (a i.val x) * flatKey U x =
      readProjected (values i.val)) ∧
    ∀ (I:Array RecursionFast.Word) (st:St),Inv st.M→2 ^ 34≤st.M.size →
      Prepared st.M (commits h) s v (h.drop Nl) →
      keyCells (semXIR I terminalExtractor st).M U∧Inv (semXIR I terminalExtractor st).M ∧
      (semXIR I terminalExtractor st).o=st.o ∧
      ∀ x,regs≤x→x < layD.mA→ rd (semXIR I terminalExtractor st).M x=rd st.M x
theorem readout_spec (a:WireRows) (values:ℕ→FE2) (j Nl:ℕ)
    (d:RecursionFast.Digest) (hp:kToNat (Lvm.FS.kOfBytes d.toList) < cutoff 15)
    (hb:d∉terminalBad g s v a values j) :
    Nonempty (ASpecFam
      (finPQP chalE2T (CNPD2.V2 bFmt)
        (weight (combine (wireTables a j) (readProjected (carryPair d))))
        (batch (wireValues values j) (readProjected (carryPair d))) s v)
      (fun h => (commits h).length=3 ∧
        (∃ wd W,(commits h)[2]? = some (22,wd,W)) ∧
        h.length=Nl∧(CNPD2.V2 bFmt).word (commits h)=g∧SmpGood (CNPD2.V2 bFmt).N g s)
      (fun ok h => ok=true→frozen bFmt g h∧Readout g s v a values j Nl h) εIB_enn):=by
  have hz:=admitted_carry hp hb
  obtain ⟨spec⟩:=terminal_spec bFmt g s v (wireTables a j) (wireValues values j)
    (readProjected (carryPair d)) Nl hz
  refine ⟨spec.mono (fun _ h => h) ?_ le_rfl⟩
  intro ok h ha hok
  obtain ⟨hf,hs,U,hU,he⟩:=ha hok
  refine ⟨hf,U,hU,?_,?_⟩
  · intro i
    rw [← flat_value]
    exact he i
  · intro I st hi hsize hprep
    obtain ⟨U',hU',-,hdone⟩:=terminalExtractor_spec g s v (wireTables a j)
      (wireValues values j) (readProjected (carryPair d)) I st hi hsize hprep hf.2 hz hs
    rw [named_unique bFmt g s v hU hU']
    exact hdone
open Lvm6.Whir (noQuery_commit noQuery_ret noGrind_commit noGrind_ret
  noQuery_sep_chalE2T noGrind_sep_chalE2T readFs chalE2)
open Lvm6.V (VF TwinP tw_bindG twP_pure fCommit fSep fE2Reads fGrpT tw_commit tw_sep tw_grpT tw_readFs)
open Lvm6.Subfield32.Fast (tw_guardP smpOKF_eq)
open Lvm6.Whir (commits_append_commit)
def header:VerifierProgram (List E2 × List E2) :=
  VerifierProgram.readCommitment 22 32 >>= fun _ => chalE2T.sep >>= fun _ =>
  chalE2T.grpT (2 ^ 64) 159 >>= fun sv =>
  VerifierProgram.require (CNPD2.smpOKD (gv sv)=true) >>= fun _ =>
  readFs chalE2 80 >>= fun replies => chalE2T.sep >>= fun _ =>
  pure (sv,replies)
def fastHeader:VF (List FE2 × List FE2) :=
  VF.bind (fCommit 22 32) fun _ => VF.bind fSep fun _ =>
  VF.bind (fGrpT (2 ^ 64) 159) fun sv => VF.guard (smpOKF sv) <|
  VF.bind (fE2Reads 80) fun replies => VF.bind fSep fun _ => VF.pure (sv,replies)
theorem fastHeader_eq:TwinP (fun u => smpOKF u.1=true)
    (fun u => (u.1.map FE2.toE2,u.2.map FE2.toE2)) header fastHeader:=by
  unfold header fastHeader
  refine tw_bindG (tw_commit 22 32) fun _ => tw_bindG tw_sep fun _ =>
    tw_bindG (tw_grpT (2 ^ 64) 159) fun sv =>
    tw_guardP (CNPD2.smpOKD (gv (sv.map FE2.toE2))=true) (smpOKF sv)
      (by rw [smpOKF_eq]) fun hok => ?_
  exact tw_bindG (tw_readFs 80) fun replies => tw_bindG tw_sep fun _ => twP_pure rfl hok
def hasThird (c:List (ℕ × ℕ × Word)):Prop :=
  c.length=3 ∧ ∃ W,c[2]? = some (22,32,W)
def headerPost (u:List E2 × List E2) (h:List Ev):Prop :=
  hasThird (commits h)∧u.1.length=160∧u.2.length=80 ∧
    CNPD2.smpOKD (gv u.1)=true ∧
    SmpGood (CNPD2.V2 bFmt).N ((CNPD2.V2 bFmt).word (commits h)) (gv u.1)
theorem header_spec:Nonempty (ASpecFam header (fun h => (commits h).length=2)
    headerPost εIB_enn):=by
  obtain ⟨spec⟩:=sample_spec bFmt hasThird
  have hl : ∀ l sv,(chalE2T.grpT (2 ^ 64) 159).after l=some (.ret sv)→sv.length=160:=by
    intro l sv h
    obtain ⟨-,_,_,cs,hc,-,-,rfl⟩:=Lvm6.BipBridge.grp6T_after_ret _ _ h
    simp [hc]
  unfold header
  refine ⟨?_⟩
  refine (ASpecFam.ofNoQuery (noQuery_commit (noQuery_ret _))
    (reach_noGrind_zero (noGrind_commit (noGrind_ret _)))
    (Spec.commitP (Post:=fun _ h => hasThird (commits h)) 22 32 (fun h word hp _ => by
      rw [commits_append_commit]
      exact ⟨by simp [hp],word,by rw [List.getElem?_append_right hp.le,hp,Nat.sub_self]; rfl⟩)
      bot_le)).bind' fun _ => ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec hasThird εIB_enn 0)).bind' fun _ => ?_
  refine (spec.retInv (fun sv => sv.length=160) hl).bind' fun sv => ?_
  let J:=fun c => hasThird c∧sv.length=160∧CNPD2.smpOKD (gv sv)=true ∧
    SmpGood (CNPD2.V2 bFmt).N ((CNPD2.V2 bFmt).word c) (gv sv)
  refine (ASpecFam.require (c:=CNPD2.smpOKD (gv sv)=true)
    (Post:=fun _ h => J (commits h)) fun _ h hc =>
      ⟨h.1.1,h.2,hc,h.1.2 hc⟩).bind' fun _ => ?_
  refine (CNP18.readsL J 80).bind' fun replies => ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec (fun c => J c∧replies.length=80) εIB_enn 0)).bind' fun _ => ?_
  exact (ASpecFam.ret (Post:=headerPost) (sv,replies)).mono
    (fun _ h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2⟩) (fun _ _ h => h) le_rfl
end
end Lvm6.ProjectedTerminal
