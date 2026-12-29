import ProjectedContractRows
import ProjectedSwitchRun
import ProjectedScalarWeight

-- ProjectedRowDual.lean
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2 FK)
open Finset ProjectedRun
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
variable {p b m:Nat}
theorem total_sum (v:Vec b):total v = ∑ i,v i:=List.sum_ofFn
noncomputable def shearMap (p b:ℕ) (R:Vec (p+4*b)) (x:FE2) :
    Vec (b*2) →ₗ[FE2] Vec b where
  toFun:=shear p b R x
  map_add' u v:=by
    funext i
    simp only [shear,store_id,total_sum,Pi.add_apply,add_mul,sum_add_distrib]
    ring
  map_smul' a u:=by
    funext i
    simp only [shear,store_id,total_sum,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
      mul_assoc,← mul_sum]
    ring
noncomputable def traceMap (t:Vec 3):Vec 4 →ₗ[FE2] Vec 2 where
  toFun:=trace t
  map_add' u v:=by
    funext i
    simp only [trace,store_id,total_sum,Pi.add_apply,add_mul,sum_add_distrib]
    ring
  map_smul' a u:=by
    funext i
    simp only [trace,store_id,total_sum,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
      mul_assoc,← mul_sum]
    ring
noncomputable def finishMap (x:FE2):Vec 2 →ₗ[FE2] FE2 where
  toFun v:=v 0 + x * v 1
  map_add' u v:=by simp only [Pi.add_apply]; ring
  map_smul' a u:=by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring
noncomputable def columnMap (f:Terms p m):Vec 16 →ₗ[FE2] FE2 :=
  (finishMap f.x).comp ((traceMap f.t₂).comp
    ((shearMap 0 4 f.t₁ f.x₁).comp (shearMap p 8 f.t₀ f.x₀)))
def columnValue (f:Terms p m) (v:Vec 16) :=
  let a:=shear p 8 f.t₀ f.x₀ v
  let b:=shear 0 4 f.t₁ f.x₁ a
  let c:=trace f.t₂ b
  c 0 + f.x * c 1
def dual (f:Terms p m):Vec 16 :=
  store fun i => columnValue f (fun j => if i=j then 1 else 0)
def probePart (f:Terms p m) (j:Fin (2^m)) :=
  total fun i : Fin 18 => f.probeCoeff i * mle (f.probePoint i) j
theorem column_linear (f:Terms p m) (w:Vec 16) :
    columnValue f w = ∑ i,dual f i * w i:=by
  let e:=fun i j:Fin 16 => if i=j then (1:FE2) else 0
  have decomp:w = ∑ i,w i • e i:=by
    funext j
    simp [e]
  change columnMap f w=_
  conv_lhs => rw [decomp,map_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm,dual,store_id]
  rfl
theorem weight_linear (f:Terms p m) (w:Vec 16) (j:Fin (2^m)) :
    f.weight w j=(∑ i,dual f i * w i) + probePart f j :=
  (f.weight_eq_column w j).trans (congrArg (· + probePart f j) (column_linear f w))
def contract (x c:Vec 16):=total fun u => x u * c u
theorem contract_eq (x c:Vec 16):contract x c = ∑ u,x u * c u:=total_sum _
theorem contract_series (x y:Vec 16) (v:Fin 16→Vec b) (s:Fin 16→FE2 × FE2) :
    (fun k => ∑ u,x u * series (y u) (v u) (s u) k) =
    series (contract x y) (fun i => contract x (fun u => v u i))
      (contract x (fun u => (s u).1),contract x (fun u => (s u).2)):=by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [series,Fin.cons_zero,contract_eq]
  · simp only [series,Fin.cons_succ]
    refine Fin.addCases (fun a => ?_) (fun c => ?_) i
    · simp only [Fin.append_left,contract_eq]
    · fin_cases c <;> simp [Fin.append_right,contract_eq]
theorem contract_batch (x:Vec 16) (z:FE2) (y:Fin 16→Vec (b+1)) :
    (∑ u,x u * batch z (y u))=batch z (fun k => ∑ u,x u * y u k):=by
  simp only [batch,total_sum,mul_sum,sum_mul,mul_assoc]
  exact sum_comm
theorem merged_batch (x y:Vec 16) (v:Fin 16→Vec b) (s:Fin 16→FE2 × FE2) (z:FE2) :
    (∑ u,x u * batch z (series (y u) (v u) (s u))) =
    batch z (series (contract x y) (fun i => contract x (fun u => v u i))
      (contract x (fun u => (s u).1),contract x (fun u => (s u).2))):=by
  rw [contract_batch,contract_series]
end Lvm6.ProjectedWorker
end

-- ProjectedSplitBind.lean
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2 FK)
open Finset ProjectedRun
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
variable {m:Nat}
theorem lo_bit (j:Fin 4096) (u:Fin 16) (k:Fin 4) :
    (finProdFinEquiv (m:=4096) (n:=16) (j,u)).val.testBit k.val=u.val.testBit k.val:=by
  change (u.val + 16*j.val).testBit _=_
  have he:(u.val + 16*j.val) % 2^4=u.val:=by omega
  have hf:=congrArg (fun n => n.testBit k.val) he
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true k.isLt,Bool.true_and] using hf
theorem hi_bit (j:Fin 4096) (u:Fin 16) (k:Fin 12) :
    (finProdFinEquiv (m:=4096) (n:=16) (j,u)).val.testBit (4 + k.val)=j.val.testBit k.val:=by
  change (u.val + 16*j.val).testBit _=_
  rw [← Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow,
    show (u.val + 16*j.val) / 2^4=j.val by omega]
def lo (v:Vec 16):Vec 4:=fun i => v (Fin.castAdd 12 i)
def hi (v:Vec 16):Vec 12:=fun i => v (Fin.natAdd 4 i)
theorem mle_unfold (v:Vec m) (i:Fin (2^m)) :
    mle v i = ∏ j,(if i.val.testBit j.val then v j else 1-v j):=List.prod_ofFn
theorem mle_split (v:Vec 16) (j:Fin 4096) (u:Fin 16) :
    mle v (finProdFinEquiv (m:=4096) (n:=16) (j,u))=mle (lo v) u * mle (hi v) j:=by
  rw [mle_unfold,mle_unfold,mle_unfold,Fin.prod_univ_add (a:=4) (b:=12)]
  simp only [Fin.val_castAdd,Fin.val_natAdd,lo_bit,hi_bit,lo,hi]
def bindPart (x:Vec 16) (v:Vec 16):Vec 4096 :=
  let t:=contract x (mle (lo v))
  let h:=store (hi v)
  fun i => t * mle h i
theorem bindPart_eq (x:Vec 16) (v:Vec 16) (j:Fin 4096) :
    bindPart x v j=contract x (fun u => mle v (finProdFinEquiv (m:=4096) (n:=16) (j,u))):=by
  simp only [bindPart,contract_eq,store_id,mle_split,sum_mul,mul_assoc]
def bindPair (x:Vec 16) (v:Vec 32) :=
  let left:=bindPart x (fun i => v (Fin.castAdd 16 i))
  let right:=bindPart x (fun i => v (Fin.natAdd 16 i))
  fun j => (left j,right j)
theorem bindPair_eq (x:Vec 16) (v:Vec 32) (j:Fin 4096) :
    bindPair x v j =
    (contract x (fun u => (ProjectedRun.bind v (finProdFinEquiv (m:=4096) (n:=16) (j,u))).1),
     contract x (fun u => (ProjectedRun.bind v (finProdFinEquiv (m:=4096) (n:=16) (j,u))).2)):=by
  simp only [bindPair,bindPart_eq,ProjectedRun.bind]
end Lvm6.ProjectedWorker
end

-- ProjectedFastAccept.lean
section
namespace Lvm6.ProjectedWorker
open Lvm (FE2)
open RecursionFast Finset ProjectedRun ProjectedParser
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
variable {b:Nat}
def coord (j:Fin 4096) (u:Fin 16):Fin 65536 :=
  finProdFinEquiv (m:=4096) (n:=16) (j,u)
theorem lowContract_field (r:OpenRow) (x:Vec 16) (j:Fin 4096) :
    lowContract (rowIndex 22 r) r.setup x j =
    contract x (fun u => config.outer (rowIndex 22 r) r.setup (coord j u)):=by
  apply FE2.toE2_injective
  rw [lowContract_eq,contract,total_eq]
  exact sum_congr rfl fun u _ => (FE2.fe2_mul_eq _ _).symm
def contracted (rs:Fin b→OpenRow) (x:Vec 16) :=
  store fun i => lowContract (rowIndex 22 (rs i)) (rs i).setup x
theorem contracted_eq (rs:Fin b→OpenRow) (x:Vec 16) (j:Fin 4096) :
    (fun i => contracted rs x i j) =
    (fun i => contract x (fun u => outerTable config rs i (coord j u))):=by
  simp only [contracted,outerTable,store_id,lowContract_field]
def fastWeight (f:Terms 0 12) (c:Claim 65536)
    (rs:Fin b→OpenRow) (v:Vec 32) (z:FE2):Vec 4096 :=
  let x:=dual f
  let A:=contracted rs x
  let B:=bindPair x v
  let powers:Vec (b+2+1):=store fun i => z^i.val
  fun j =>
    let inherited:=contract x (fun u => c.w (coord j u))
    let S:=series inherited (fun i => A i j) (B j)
    total (fun i => S i * powers i) + probePart f j
theorem fastWeight_eq (f:Terms 0 12) (c:Claim 65536)
    (rs:Fin b→OpenRow) (v:Vec 32) (z:FE2) (j:Fin 4096) :
    fastWeight f c rs v z j =
      f.weight (fun u => batch z (series (c.w (coord j u))
        (fun i => outerTable config rs i (coord j u))
        (ProjectedRun.bind v (coord j u)))) j:=by
  rw [weight_linear]
  have h:=merged_batch (dual f) (fun u => c.w (coord j u))
    (fun u i => outerTable config rs i (coord j u))
    (fun u => ProjectedRun.bind v (coord j u)) z
  simp only [fastWeight,store_id]
  rw [h,contracted_eq,bindPair_eq]
  rfl
def fast_second (q:Parsed) (c:Claim 65536) (rs:Fin b→OpenRow):Claim 4096 :=
  let f:=Terms.middle q
  let z:=direct q.first.carry.draw
  let y:=firstAnswers (Terms.outer q) rs
  ⟨fastWeight f c rs (probeValues q) z,
    f.target (batch z (series c.v y (probeReplies q)))⟩
theorem fast_second_eq (q:Parsed) (c:Claim 65536) (rs:Fin b→OpenRow) :
    fast_second q c rs=second q (carry c (probeValues q) (probeReplies q)
      (direct q.first.carry.draw) (outerTable config rs) (firstAnswers (Terms.outer q) rs)):=by
  simp only [fast_second,second,carry,store_id]
  congr 1
  funext j
  exact fastWeight_eq _ _ _ _ _ _
def fast_check (o:Opening) (c:Claim 65536):Bool :=
  let q:=o.core
  finish config o (fast_second q c q.first.rows.get) q.second.rows.get
def fast_accept (x:ProjectedFront.Input):Bool :=
  fast_check x.opening (first x.opening.core x.front.claim)
theorem fast_accept_eq (x:ProjectedFront.Input) :
    fast_accept x=ProjectedRun.accept config x:=by
  simp only [fast_accept,fast_check,fast_second_eq,ProjectedRun.accept,switched]
end Lvm6.ProjectedWorker
end
