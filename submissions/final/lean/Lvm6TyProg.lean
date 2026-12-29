import LvmTypedLHolds
import LvmAccSpec
import LvmKeccakLayerSum
import Lvm6MbProg
import LvmE2TWiring
import Lvm6Inline

-- LvmTypedAcc.lean
section
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open Lvm.Acc Polynomial Finset
open scoped ENNReal
theorem lineDeg_sparse (es:List (ℕ × E)) (a b:List E) :
    ∃ g:E[X],g.natDegree≤a.length ∧
      ∀ t,g.eval t=(es.map fun p ↦ p.2 * eqAt (line a b t) p.1).sum:=by
  induction es with
  | nil => exact ⟨0,by simp,fun t ↦ by simp⟩
  | cons p es ih =>
    obtain ⟨g,hg,hgv⟩:=ih
    refine ⟨C p.2 * eqPoly a b p.1 + g,?_,fun t ↦ ?_⟩
    · exact (natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans (natDegree_eqPoly a b p.1)) hg)
    · rw [eval_add,eval_mul,eval_C,eval_eqPoly,hgv,List.map_cons,List.sum_cons]
theorem toExt3_eqW' : ∀ (l:List E) (w:ℕ),FE.toExt3 (eqW (l.map FE.ofExt3) w)=eqAt l w
  | [],_ => by simp [eqW]
  | r :: l,w => by
    simp only [List.map_cons,eqW,eqAt_cons,FE.toExt3_mul,toExt3_eqW' l]
    split_ifs
    · simp
    · rw [FE.toExt3_sub,FE.toExt3_one,FE.toExt3_ofExt3,CharTwo.sub_eq_add]
def yOwnQ (vs:List E) (κ:List E):E:=Verifier.dot (Verifier.eqKernel κ) vs
def bOfQ (rxy:List E) (κ:List E):List E:=κ ++ rxy
def accProgQ (Q:Program) (lay:Lay) (ok:Bool) (yIn:E) (a rxy vs:List E):VerifierProgram Unit :=
  accProg 2 phiVars ok yIn a (yOwnQ vs) (bOfQ rxy) (PhiQ Q lay)
theorem toExt3_foldr_ents (l:List Ent) (g:Ent→FE) :
    FE.toExt3 (l.foldr (fun e acc ↦ g e + acc) 0)=(l.map fun e ↦ FE.toExt3 (g e)).sum:=by
  induction l with
  | nil => simp
  | cons e l ih => rw [List.foldr_cons,FE.toExt3_add,ih,List.map_cons,List.sum_cons]
end Lvm.Typed
end

-- LvmTypedSpecP.lean
section
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakGkr
open Polynomial Finset
open scoped ENNReal NNReal
theorem roundError_eq (L₀ d:ℕ):roundError L₀ d=L₀ * errE d:=by
  unfold roundError errE
  rw [Nat.card_eq_fintype_card]
  have h0:(Fintype.card E:ℝ≥0)≠0:=by
    rw [card_E]; positivity
  rw [ENNReal.coe_div h0,ENNReal.coe_natCast,ENNReal.coe_natCast,div_eq_mul_inv]
section Eq
variable {β:Type} {C:List Ev→Set β} {εmax T:ℝ≥0∞}
theorem eqf_escape {F:β→List E→E} {r:List E} {d:ℕ} (hF:EqFamily F r d) (R:β→Prop)
    {acc msg:List E} (hacc:acc.length < r.length) (hd:msg.length - 1≤d) (q:β)
    (hq : ¬ ((∀ x,polyEval msg x=F q (acc ++ [x]))∧R q)) :
    avgE (fun c ↦ indE (polyEval msg c=F q (acc ++ [c])∧R q))≤errE d:=by
  by_cases hR:R q
  · have hne : ¬ ∀ x,polyEval msg x=F q (acc ++ [x]):=fun h ↦ hq ⟨h,hR⟩
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
      (msg_escape hd (hF q acc hacc).1 hne (fun _ ↦ 1) (PolyLE.const 0 1) ⟨0,one_ne_zero⟩)
    simp only [one_mul]
    exact hc.1
  · refine (avgE_mono fun c ↦ indE_mono (q:=False) fun h ↦ hR h.2).trans ?_
    exact (avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le
variable [Finite β] {L₀:ℕ}
noncomputable def eqSumcheckSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀)
    (R:β→Prop) {F:β→List E→E} {r:List E} {d:ℕ} (hF:EqFamily F r d) {count:ℕ}
    (hc:2≤count) (hcd:count - 1≤d) (hT:T≤εmax)
    (he:(L₀:ℝ≥0∞) * errE d + T≤εmax) :
    (rs:List E)→(acc:List E)→(claim:E)→ rs=r.drop acc.length →
      Spec (sumcheck claim count (rs.map some))
        (Doomed C (fun q ↦ claim=F q acc∧R q))
        (fun res h ↦ res.1.length=rs.length∧Doomed C (fun q ↦ res.2=F q (acc ++ res.1)∧R q) h)
        εmax T T
  | [],acc,claim,_ =>
    (Spec.ret (Post:=fun (res:List E × E) h ↦ res.1.length=0 ∧
        Doomed C (fun q ↦ res.2=F q (acc ++ res.1)∧R q) h) ([],claim)).mono
      (fun _ h ↦ ⟨rfl,by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | rk :: rs,acc,claim,hrs => by
    have hlt:acc.length < r.length:=by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hrs
      exact List.cons_ne_nil _ _ hrs
    have hrk:r[acc.length]=rk:=by
      have:=congrArg List.head? hrs
      rw [List.head?_drop,List.getElem?_eq_getElem hlt] at this
      simpa using this.symm
    refine ((roundSpec (T:=(L₀:ℝ≥0∞) * errE d + T) hst _ he count hc claim (some rk)).mono
      (fun _ h ↦ h) (fun msg h (hm:msg.length=count∧_∧_) ↦ hm) le_rfl zero_le
      le_rfl).bind' fun msg ↦ ?_
    by_cases hm:msg.length=count
    · refine ((doomSample (εmax:=εmax) (T:=T) hst hcard
        (fun q ↦ (∀ x,polyEval msg x=F q (acc ++ [x]))∧R q)
        (fun c q ↦ polyEval msg c=F q (acc ++ [c])∧R q) (errE d)
        (fun q hq ↦ eqf_escape hF R hlt (by omega) q hq)).mono
          (fun h (hh:msg.length=count ∧
              RoundSplit (some rk) claim (polyEval msg 0) (polyEval msg 1) ∧
              Doomed C (fun q ↦ claim=F q acc∧R q) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall,hR⟩ ↦ ⟨by
              have hs:=hh.2.1
              rw [RoundSplit,hall,hall,← hrk] at hs
              rw [← hs,(hF q acc hlt).2],hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      · refine (eqSumcheckSpec hst hcard R hF hc hcd hT he rs (acc ++ [c]) (polyEval msg c)
          ?_).bind' fun res ↦ ?_
        · rw [List.length_append,List.length_singleton,← List.drop_drop,← hrs]
          rfl
        · exact (Spec.ret (c :: res.1,res.2)).mono
            (fun _ h ↦ ⟨by simp [h.1],by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Eq
noncomputable def tCubeSum (n:ℕ) (g:List E→E) (acc:List E):E :=
  ∑ u∈range (2 ^ (n - acc.length)),g (acc ++ bitsE u (n - acc.length))
noncomputable def eqCubeSum (r:List E) (n:ℕ) (g:List E→E) (acc:List E):E :=
  ∑ u∈range (2 ^ (n - acc.length)),eqAt (r.drop acc.length) u * g (acc ++ bitsE u (n - acc.length))
theorem tCubeSum_nil (n:ℕ) (g:List E→E) :
    tCubeSum n g [] = ∑ u∈range (2 ^ n),g (bitsE u n):=by
  simp [tCubeSum]
theorem tCubeSum_full (n:ℕ) (g:List E→E) {acc:List E} (h:acc.length=n) :
    tCubeSum n g acc=g acc:=by
  simp [tCubeSum,h,bitsE]
theorem eqCubeSum_nil (r:List E) (n:ℕ) (g:List E→E) :
    eqCubeSum r n g [] = ∑ u∈range (2 ^ n),eqAt r u * g (bitsE u n):=by
  simp [eqCubeSum]
theorem eqCubeSum_full (r:List E) (n:ℕ) (g:List E→E) {acc:List E} (h:acc.length=n)
    (hr:r.length=n):eqCubeSum r n g acc=g acc:=by
  simp only [eqCubeSum,h,Nat.sub_self,pow_zero,Finset.range_one,Finset.sum_singleton,bitsE,
    List.append_nil]
  rw [List.drop_eq_nil_of_le (by (clear * - hr; omega)),eqAt_nil,one_mul]
theorem tCubeSum_plainFamily {β:Type} (n d:ℕ) (G:β→List E→E)
    (hG : ∀ q pre post,PolyLE d fun x ↦ G q (pre ++ x :: post)) :
    PlainFamily (fun q acc ↦ tCubeSum n (G q) acc) d n:=by
  intro q acc hacc
  have hm:n - acc.length=(n - (acc.length + 1)) + 1:=by (clear * - hacc; omega)
  refine ⟨?_,?_⟩
  · refine PolyLE.congr (f:=fun x ↦ ∑ u∈range (2 ^ (n - (acc.length + 1))),
      G q (acc ++ x :: bitsE u (n - (acc.length + 1)))) ?_ fun x ↦ ?_
    · exact PolyLE.sum _ fun u _ ↦ hG q acc _
    · simp only [tCubeSum,List.length_append,List.length_singleton,List.append_assoc,
        List.singleton_append]
  · simp only [tCubeSum,List.length_append,List.length_singleton]
    rw [hm,sum_cube_succ,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsE_two_mul,bitsE_two_mul_add_one]
    simp only [List.append_assoc,List.singleton_append]
theorem eqCubeSum_eqFamily {β:Type} (r:List E) (n d:ℕ) (hr:r.length=n) (G:β→List E→E)
    (hG : ∀ q pre post,PolyLE d fun x ↦ G q (pre ++ x :: post)) :
    EqFamily (fun q acc ↦ eqCubeSum r n (G q) acc) r d:=by
  intro q acc hacc
  have hm:n - acc.length=(n - (acc.length + 1)) + 1:=by (clear * - hr hacc; omega)
  have hdrop:r.drop acc.length=r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_,?_⟩
  · refine PolyLE.congr (f:=fun x ↦ ∑ u∈range (2 ^ (n - (acc.length + 1))),
      eqAt (r.drop (acc.length + 1)) u * G q (acc ++ x :: bitsE u (n - (acc.length + 1)))) ?_ fun x ↦ ?_
    · exact PolyLE.sum _ fun u _ ↦ PolyLE.const_mul (hG q acc _) _
    · simp only [eqCubeSum,List.length_append,List.length_singleton,List.append_assoc,
        List.singleton_append]
  · simp only [eqCubeSum,List.length_append,List.length_singleton]
    rw [hm,sum_cube_succ,hdrop,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [eqAt_cons,eqAt_cons,bitsE_two_mul,bitsE_two_mul_add_one]
    have h1:2 * u % 2=0:=by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)
    have h2:(2 * u + 1) % 2=1:=by (clear * - h1; omega)
    have h3:2 * u / 2=u:=by (clear * - h1; omega)
    have h4:(2 * u + 1) / 2=u:=by (clear * - h1 h2; omega)
    simp only [h1,h2,h3,h4,ite_true,zero_ne_one,ite_false,List.append_assoc,
      List.singleton_append]
    ring
theorem polyLE_listSum {γ:Type} (d:ℕ) (l:List γ) (F:γ→E→E) (h : ∀ a∈l,PolyLE d (F a)) :
    PolyLE d fun x ↦ (l.map fun a ↦ F a x).sum:=by
  induction l with
  | nil => exact (PolyLE.const d 0).congr fun x ↦ by simp
  | cons a l ih =>
    refine (PolyLE.add (h a (List.mem_cons_self ..)) (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))).congr
      fun x ↦ ?_
    simp
noncomputable def mleZ (n:ℕ) (f:ℕ→E) (pt:List E):E := ∑ x∈range (2 ^ n),eqAt pt x * f x
noncomputable def zwE (z:ℕ→FK) (y:ℕ):E:=FE.toExt3 (FE.ofK (z y))
noncomputable def matE (Q:Program) (lay:Lay) (z:ℕ→FK) (o x:ℕ):E:=FE.toExt3 (matZ Q lay o z x)
noncomputable def relE (Q:Program) (lay:Lay) (z:ℕ→FK) (x:ℕ):E :=
  matE Q lay z 0 x * matE Q lay z 1 x + (matE Q lay z 2 x + matE Q lay z 3 x)
def wG (γ:E) (o:ℕ):E:=if o=0 then 1 else if o=1 then γ else γ * γ
noncomputable def zeroGT (Q:Program) (lay:Lay) (z:ℕ→FK) (pt:List E):E :=
  mleZ xVars (matE Q lay z 0) pt * mleZ xVars (matE Q lay z 1) pt +
    mleZ xVars (fun x ↦ matE Q lay z 2 x + matE Q lay z 3 x) pt
noncomputable def wireM (Q:Program) (lay:Lay) (γ:E) (rx pt:List E):E :=
  ((ents Q lay).map fun e ↦ wG γ e.o * FE.toExt3 e.c * eqAt rx e.x * eqAt pt e.y).sum
noncomputable def wireGT (Q:Program) (lay:Lay) (z:ℕ→FK) (γ:E) (rx pt:List E):E :=
  wireM Q lay γ rx pt * mleZ yVars (zwE z) pt
theorem mle_filter (n o:ℕ) (r:List E) (f:Ent→E) :
    ∀ l:List Ent,(∀ e∈l,e.x < 2 ^ n) →
      ∑ x∈range (2 ^ n),eqAt r x * ((l.filter fun e ↦ e.o == o && e.x == x).map f).sum =
        ((l.filter fun e ↦ e.o == o).map fun e ↦ eqAt r e.x * f e).sum
  | [],_ => by simp
  | e :: l,hl => by
    have ih:=mle_filter n o r f l fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')
    have he:e.x < 2 ^ n:=hl e (List.mem_cons_self ..)
    rw [Finset.sum_congr rfl fun x _ ↦ show eqAt r x * (((e :: l).filter fun e ↦ e.o == o && e.x == x).map f).sum =
        (if e.x=x then (if e.o=o then eqAt r e.x * f e else 0) else 0) +
          eqAt r x * ((l.filter fun e ↦ e.o == o && e.x == x).map f).sum by
      by_cases hx:e.x=x
      · subst hx
        by_cases ho:e.o=o
        · simp [ho,mul_add]
        · simp [ho]
      · simp [hx]]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr he),ih]
    by_cases ho:e.o=o
    · simp [ho]
    · simp [ho]
theorem sum_list_swap {α ι:Type} (s:Finset ι) (l:List α) (f:α→ι→E) :
    ∑ u∈s,(l.map fun a ↦ f a u).sum=(l.map fun a ↦ ∑ u∈s,f a u).sum:=by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]
theorem zero_nil (Q:Program) (lay:Lay) (z:ℕ→FK) (τ:List E) :
    eqCubeSum τ xVars (zeroGT Q lay z) [] = ∑ w∈range (2 ^ xVars),eqAt τ w * relE Q lay z w:=by
  rw [eqCubeSum_nil]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu':=Finset.mem_range.mp hu
  unfold zeroGT mleZ relE
  rw [sum_eqAt_bitsE hu',sum_eqAt_bitsE hu',sum_eqAt_bitsE hu']
theorem polyLE_mleZ (n:ℕ) (f:ℕ→E) (pre post:List E) :
    PolyLE 1 fun x ↦ mleZ n f (pre ++ x :: post) :=
  polyLE_mle pre post _ f
theorem polyLE_zeroG (Q:Program) (lay:Lay) (z:ℕ→FK) (pre post:List E) :
    PolyLE 2 fun x ↦ zeroGT Q lay z (pre ++ x :: post) :=
  PolyLE.add (PolyLE.mul (polyLE_mleZ _ _ pre post) (polyLE_mleZ _ _ pre post))
    ((polyLE_mleZ _ _ pre post).mono (by norm_num))
theorem boolPoint_eq_bitsE : ∀ (m x:ℕ),LeanVM.Protocol.EndToEnd.boolPoint m x=bitsE x m
  | 0,_ => rfl
  | m + 1,x => by
    have h:LeanVM.Protocol.EndToEnd.boolPoint (m + 1) x =
        (if x.testBit 0 then 1 else 0) :: LeanVM.Protocol.EndToEnd.boolPoint m (x / 2):=by
      simp only [LeanVM.Protocol.EndToEnd.boolPoint,List.range_succ_eq_map,List.map_cons,List.map_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp [Nat.testBit_succ]
    rw [h,boolPoint_eq_bitsE m (x / 2),bitsE,Nat.testBit_zero]
    simp
theorem sum_fin_eqAt (μ n:ℕ) (hn:n < 2 ^ μ) (g:ℕ→E) :
    ∑ x:Fin (2 ^ μ),eqAt (LeanVM.Protocol.EndToEnd.boolPoint μ x) n * g x=g n:=by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqAt (LeanVM.Protocol.EndToEnd.boolPoint μ x) n * g x)]
  rw [Finset.sum_congr rfl fun x hx ↦ by
    rw [boolPoint_eq_bitsE,eqAt_bitsE_lt (Finset.mem_range.mp hx) hn]]
  simp only [ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq (range (2 ^ μ)) n,ite_eq_left (Finset.mem_range.mpr hn)]
theorem sum_range_eqAt (μ n:ℕ) (hn:n < 2 ^ μ) (g:ℕ→E) :
    ∑ u∈range (2 ^ μ),eqAt (bitsE u μ) n * g u=g n:=by
  rw [Finset.sum_congr rfl fun u hu ↦ by rw [eqAt_bitsE_lt (Finset.mem_range.mp hu) hn]]
  simp only [ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq (range (2 ^ μ)) n,ite_eq_left (Finset.mem_range.mpr hn)]
theorem listRange_sum (n:ℕ) (f:ℕ→E):((List.range n).map f).sum = ∑ i∈range n,f i:=by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp
theorem zE_ofBF64 (k:K):FE.toExt3 (FE.ofK (Lvm.FK.ofBF64 k))=ofK k:=by
  rw [FE.toExt3_ofK]; rfl
abbrev YReg.Has (r:YReg) (y:ℕ):Prop:=r.base≤y∧y < r.base + 2 ^ r.log
noncomputable def regSumL (L:List YReg) (S:YSrc→Bool) (f:ℕ→E) (r:List E):E :=
  (L.map fun reg ↦ if S reg.src then
    ((List.range (2 ^ reg.log)).map fun i ↦ eqAt r (reg.base + i) * f (reg.base + i)).sum else 0).sum
def ysrcL (L:List YReg) (y:ℕ):Option YSrc :=
  (L.find? fun r ↦ decide (r.base≤y∧y < r.base + 2 ^ r.log)).map (·.src)
theorem yregsSorted_pairwise : ∀ L:List YReg,yregsSorted L=true →
    L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log≤r'.base) ∧ ∀ r∈L,r.base + 2 ^ r.log≤2 ^ yVars
  | [],_ => ⟨List.Pairwise.nil,by simp⟩
  | [r],h => by
    simp only [yregsSorted,decide_eq_true_eq] at h
    exact ⟨List.pairwise_singleton _ _,by simpa using h.2⟩
  | r :: r' :: rs,h => by
    simp only [yregsSorted,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hp,hb⟩:=yregsSorted_pairwise (r' :: rs) h.2
    have hr' : ∀ r''∈r' :: rs,r'.base≤r''.base:=by
      intro r'' hr''
      rcases List.mem_cons.mp hr'' with rfl | hr''
      · exact le_rfl
      · have:=List.rel_of_pairwise_cons hp hr''
        have:=Nat.two_pow_pos r'.log
        (clear h hb hp hr''; omega)
    refine ⟨List.Pairwise.cons (fun r'' hr'' ↦ (h.1.2.trans (hr' r'' hr''))) hp,fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · have:=hb r' (List.mem_cons_self ..)
      have:=Nat.two_pow_pos r'.log
      (clear hb hp hr' hx; omega)
    · exact hb x hx
theorem ysrcL_of_mem {L:List YReg} (hP:L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log≤r'.base))
    {reg:YReg} (hreg:reg∈L) {i:ℕ} (hi:i < 2 ^ reg.log) :
    ysrcL L (reg.base + i)=some reg.src:=by
  induction L with
  | nil => simp at hreg
  | cons r rs ih =>
    unfold ysrcL
    by_cases hr:reg=r
    · subst hr
      rw [List.find?_cons_of_pos (by simp; omega)]
      rfl
    · have hreg':reg∈rs:=(List.mem_cons.mp hreg).resolve_left hr
      have hle:=List.rel_of_pairwise_cons hP hreg'
      rw [List.find?_cons_of_neg (by simp; (clear * - hle; omega))]
      exact ih (List.Pairwise.of_cons hP) hreg'
theorem ysrcL_none {L:List YReg} {y:ℕ} (h : ∀ reg∈L,¬ reg.Has y):ysrcL L y=none:=by
  unfold ysrcL
  rw [List.find?_eq_none.mpr fun r hr ↦ by simpa [YReg.Has] using h r hr]
  rfl
theorem sum_regions (N:ℕ) : ∀ (L:List YReg),L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log≤r'.base) →
    (∀ r∈L,r.base + 2 ^ r.log≤N) → ∀ (f:ℕ→E),(∀ y,(∀ reg∈L,¬ reg.Has y)→f y=0) →
    ∑ y∈range N,f y=(L.map fun reg ↦ ∑ i∈range (2 ^ reg.log),f (reg.base + i)).sum
  | [],_,_,f,hf => by
    simp only [List.map_nil,List.sum_nil]
    exact Finset.sum_eq_zero fun y _ ↦ hf y (by simp)
  | r :: rs,hP,hN,f,hf => by
    have hrN:=hN r (List.mem_cons_self ..)
    have hsplit : ∑ y∈range N,f y = ∑ y∈range N,(if r.Has y then f y else 0) +
        ∑ y∈range N,(if r.Has y then 0 else f y):=by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    have h1 : ∑ y∈range N,(if r.Has y then f y else 0) = ∑ i∈range (2 ^ r.log),f (r.base + i):=by
      rw [← Finset.sum_filter]
      have hset:(range N).filter (fun y ↦ r.Has y)=Finset.Ico r.base (r.base + 2 ^ r.log):=by
        ext y; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,YReg.Has]; (clear * - hrN; omega)
      rw [hset,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    have h2:=sum_regions N rs (List.Pairwise.of_cons hP) (fun x hx ↦ hN x (List.mem_cons_of_mem _ hx))
      (fun y ↦ if r.Has y then 0 else f y) (fun y hy ↦ by
        split_ifs with hr
        · rfl
        · exact hf y fun reg hreg ↦ by
            rcases List.mem_cons.mp hreg with rfl | hreg
            · exact hr
            · exact hy reg hreg)
    rw [hsplit,h1,h2,List.map_cons,List.sum_cons]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ Finset.sum_congr rfl fun i hi ↦ ?_)
    have hle:=List.rel_of_pairwise_cons hP hreg
    rw [ite_eq_right (by simp only [YReg.Has]; (clear * - hle; omega))]
theorem regSumL_sources (L:List YReg) (f:ℕ→E) (r:List E) :
    regSumL L (· == .com) f r + regSumL L (· == .sflat) f r + regSumL L (· == .sigma) f r +
        regSumL L (· == .ks) f r + (regSumL L (· == .pub) f r + regSumL L (· == .qlt) f r +
          regSumL L (· == .one) f r) =
      (L.map fun reg ↦ ∑ i∈range (2 ^ reg.log),eqAt r (reg.base + i) * f (reg.base + i)).sum:=by
  induction L with
  | nil => simp [regSumL]
  | cons reg L ih =>
    simp only [regSumL,List.map_cons,List.sum_cons] at ih ⊢
    rw [← ih,listRange_sum]
    cases reg.src <;> simp <;> ring
theorem regSumL_congr (L:List YReg) (S:YSrc→Bool) {f g:ℕ→E} (r:List E)
    (h : ∀ reg∈L,S reg.src=true → ∀ i < 2 ^ reg.log,f (reg.base + i)=g (reg.base + i)) :
    regSumL L S f r=regSumL L S g r:=by
  unfold regSumL
  refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ ?_)
  split_ifs with hS
  · refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [h reg hreg hS i (List.mem_range.mp hi)]
  · rfl
theorem holds_regClaim (μ:ℕ) (L:List YReg) (S:YSrc→Bool) (w:ℕ→ℕ) (r:List E) (v:E) (q:Column μ)
    (hw : ∀ reg∈L,S reg.src=true → ∀ i < 2 ^ reg.log,w (reg.base + i) < 2 ^ μ) :
    LeanVM.Protocol.EndToEnd.StackClaim.Holds μ (fun X ↦ regSumL L S (fun y ↦ eqAt X (w y)) r,v) q ↔
      regSumL L S (fun y ↦ ofK (q.values.getD (w y) 0)) r=v:=by
  unfold LeanVM.Protocol.EndToEnd.StackClaim.Holds
  refine Eq.congr_left ?_
  simp only [regSumL]
  simp only [← List.sum_map_mul_right]
  rw [sum_list_swap]
  refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ ?_)
  split_ifs with hS
  · simp only [← List.sum_map_mul_right]
    rw [sum_list_swap]
    refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [← sum_fin_eqAt μ (w (reg.base + i)) (hw reg hreg hS i (List.mem_range.mp hi))
      (fun x ↦ ofK (q.values.getD x 0)),Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  · simp
noncomputable def relayKernL (L:List YReg) (sw:ℕ→ℕ) (ry pt:List E):E :=
  regSumL L (· == .sflat) (fun y ↦ eqAt pt (sw y)) ry
noncomputable def relayGT (L:List YReg) (sw:ℕ→ℕ) (ry:List E) (μ:ℕ) (f:ℕ→E) (pt:List E):E :=
  relayKernL L sw ry pt * mleZ μ f pt
theorem polyLE_regSumL (L:List YReg) (S:YSrc→Bool) (ry:List E) (g:ℕ→ℕ) (pre post:List E) :
    PolyLE 1 fun x ↦ regSumL L S (fun y ↦ eqAt (pre ++ x :: post) (g y)) ry:=by
  unfold regSumL
  refine polyLE_listSum 1 _ _ fun reg _ ↦ ?_
  by_cases hS:S reg.src=true
  · simp only [hS,ite_true]
    exact polyLE_listSum 1 _ _ fun i _ ↦ PolyLE.const_mul (polyLE_eqAt pre post _) _
  · simp only [hS,Bool.false_eq_true,ite_false]
    exact PolyLE.const 1 0
theorem polyLE_relayG (L:List YReg) (sw:ℕ→ℕ) (ry:List E) (μ:ℕ) (f:ℕ→E) (pre post:List E) :
    PolyLE 2 fun x ↦ relayGT L sw ry μ f (pre ++ x :: post) :=
  PolyLE.mul (polyLE_regSumL L _ ry sw pre post) (polyLE_mleZ μ f pre post)
theorem relay_nil (L:List YReg) (sw:ℕ→ℕ) (ry:List E) (μ:ℕ) (f:ℕ→E)
    (hw : ∀ reg∈L,reg.src = .sflat → ∀ i < 2 ^ reg.log,sw (reg.base + i) < 2 ^ μ) :
    tCubeSum μ (relayGT L sw ry μ f) []=regSumL L (· == .sflat) (fun y ↦ f (sw y)) ry:=by
  rw [tCubeSum_nil]
  have hz : ∀ u < 2 ^ μ,mleZ μ f (bitsE u μ)=f u:=fun u hu ↦ by
    unfold mleZ; exact sum_eqAt_bitsE hu _
  unfold relayGT relayKernL regSumL
  rw [Finset.sum_congr rfl fun u hu ↦ by rw [hz u (Finset.mem_range.mp hu),← List.sum_map_mul_right],
    sum_list_swap]
  refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ ?_)
  split_ifs with hS
  · simp only [← List.sum_map_mul_right]
    rw [sum_list_swap]
    refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [← sum_range_eqAt μ _ (hw reg hreg (by simpa using hS) i (List.mem_range.mp hi)) f,Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  · simp
end Lvm.Typed
end

-- Lvm6TyProg.lean
section
-- New for lvm6 Y1 (2026-11-22): the typed phases at `E = GF(2^128)` (zerocheck, wiring, A23),
-- re-parameterised from season 1's S2GT/S2GL (`LvmE2TProg`, `LvmS2GLMid`): one `E` relation per slot (two `K`
-- coordinates, no `ω`), `Φ_Q` in 43 variables, claims at `E` (no re/im split); and the frozen
-- statement `TypedSpecEStmt` (docs/lvm6/stages/Y1-typed.md §2.1). Definitions only; proofs in `Lvm6Ty*`.




set_option autoImplicit false
namespace Lvm6.Ty
open Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front
open Lvm6.Mb (ClaimE kG)
open scoped ENNReal
abbrev gTau:ℕ:=1
abbrev gZero:ℕ:=2
abbrev gGamma:ℕ:=2
abbrev gWire:ℕ:=2
abbrev gKappa:ℕ:=1
abbrev gT:ℕ:=6
structure TInst6 where
  Q:Program
  lay:Lay
  comW:ℕ→ℕ
  ksW:ℕ→ℕ
  sflatW:ℕ→ℕ
  sigmaW:ℕ→ℕ
  qltV:ℕ→Lvm.FK
namespace TInst6
variable (Ti:TInst6)
def src? (y:ℕ):Option YSrc :=
  (Ti.lay.yregs.find? fun r ↦ decide (r.base≤y∧y < r.base + 2 ^ r.log)).map (·.src)
def comCell (L:Lvm.M3.Lay) (qm:Column L.nuMain) (qr:Column L.nuRec) (rec:Bool) (n:ℕ):K :=
  if rec then (if h:n < 2 ^ L.nuRec then qr.values[n] else 0)
  else (if h:n < 2 ^ L.nuMain then qm.values[n] else 0)
def zOf (L:Lvm.M3.Lay) (pw:ℕ→Lvm.FK) (qm:Column L.nuMain) (qr:Column L.nuRec) (y:ℕ):Lvm.FK :=
  match Ti.src? y with
  | some .com => Lvm.FK.ofBF64 (comCell L qm qr false (Ti.comW y))
  | some .ks => Lvm.FK.ofBF64 (comCell L qm qr false (Ti.ksW y))
  | some .sflat => Lvm.FK.ofBF64 (comCell L qm qr true (Ti.sflatW y))
  | some .sigma => Lvm.FK.ofBF64 (comCell L qm qr true (Ti.sigmaW y))
  | some .pub => pw y
  | some .qlt => Ti.qltV y
  | some .one => 1
  | none => 0
def Ok:Prop:=Ti.lay.Ok Ti.Q∧Ti.src? Ti.lay.one=some .one
def MapsFit (L:Lvm.M3.Lay):Prop :=
  ∀ y,match Ti.src? y with
    | some .com => Ti.comW y < 2 ^ L.nuMain
    | some .ks => Ti.ksW y < 2 ^ L.nuMain
    | some .sflat => Ti.sflatW y < 2 ^ L.nuRec
    | some .sigma => Ti.sigmaW y < 2 ^ L.nuRec
    | _ => True
end TInst6
abbrev relayRounds:ℕ:=16
def entsE0 (Q:Program) (lay:Lay):List EntT:=(entsT Q lay).filter fun e ↦ decide (e.o < 4)
def entsR (Q:Program) (lay:Lay):List EntT :=
  (rowsOf Q lay).flatMap fun s ↦ (List.range (2 ^ srcL Q lay s)).flatMap fun jf ↦
    ((rawX Q lay s jf).flatMap splitEnt).filter fun e ↦ decide (e.o < 4)
def entsE (Q:Program) (lay:Lay):List EntT:=Inl.inlineEnts (entsR Q lay) (ysrcL lay.yregs) lay.inl
def extE (Q:Program) (lay:Lay) (z:ℕ→Lvm.FK):ℕ→Lvm.FK :=
  Inl.extendE (entsR Q lay) (ysrcL lay.yregs) lay.inl z
def TInst6.zX (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→Lvm.FK) (qm:Column L.nuMain) (qr:Column L.nuRec) :
    ℕ→Lvm.FK :=
  extE Ti.Q Ti.lay (Ti.zOf L pw qm qr)
def matZE (Q:Program) (lay:Lay) (o:ℕ) (z:ℕ→Lvm.FK) (x:ℕ):Lvm.FE2:=Inl.matL (entsE Q lay) o z x
def relE (Q:Program) (lay:Lay) (z:ℕ→Lvm.FK) (x:ℕ):Lvm.FE2 :=
  matZE Q lay 0 z x * matZE Q lay 1 z x + (matZE Q lay 2 z x + matZE Q lay 3 z x)
def WiringRelE (Q:Program) (lay:Lay) (z:ℕ→Lvm.FK):Prop := ∀ x,relE Q lay z x=0
def relE0 (Q:Program) (lay:Lay) (z:ℕ→Lvm.FK) (x:ℕ):Lvm.FE2 :=
  matZT Q lay 0 z x * matZT Q lay 1 z x + (matZT Q lay 2 z x + matZT Q lay 3 z x)
def WiringRelE0 (Q:Program) (lay:Lay) (z:ℕ→Lvm.FK):Prop := ∀ x,relE0 Q lay z x=0
def NoE3 (Q:Program) (lay:Lay):Prop := ∀ e∈entsX Q lay,e.c.c₁=0∧e.c.c₂=0
abbrev selBitsE:ℕ:=2
abbrev phiVarsE:ℕ:=selBitsE + xVars + yVars
def EntT.idxE (e:EntT):ℕ:=e.o + 4 * (e.x + 2 ^ xVars * e.y)
def PhiQFE (Q:Program) (lay:Lay) (pt:List Lvm.FE2):Lvm.FE2 :=
  (entsE Q lay).foldr (fun e acc ↦ e.c * eqWT pt (EntT.idxE e) + acc) 0
def PhiQE (Q:Program) (lay:Lay) (pt:List E2):E2:=Lvm.FE2.toE2 (PhiQFE Q lay (pt.map ofE2))
def regSumW {α:Type} [Add α] [Zero α] (Ti:TInst6) (S:YSrc→Bool) (f:ℕ→α):α :=
  (Ti.lay.yregs.map fun reg ↦ if S reg.src then
    ((List.range (2 ^ reg.log)).map fun i ↦ f (reg.base + i)).sum else 0).sum
def regSumT (Ti:TInst6) (S:YSrc→Bool) (f:ℕ→E2) (r:List E2):E2 :=
  regSumW Ti S fun y ↦ eqAtF r y * f y
def virtE (Ti:TInst6) (pw:ℕ→Lvm.FK) (ry:List E2):E2 :=
  regSumT Ti (fun s ↦ s == .pub) (fun y ↦ kG (pw y)) ry +
    regSumT Ti (fun s ↦ s == .qlt) (fun y ↦ kG (Ti.qltV y)) ry +
    regSumT Ti (fun s ↦ s == .one) (fun _ ↦ 1) ry
def zeroProgE:VerifierProgram (List E2 × List E2) :=
  e2Samples gTau xVars >>= fun τ ↦ sumcheckE2 gZero 0 3 (τ.map some) >>= fun rf ↦ e2Reads 3 >>= fun v ↦
    VerifierProgram.require (rf.2=v.getD 0 0 * v.getD 1 0 + v.getD 2 0) >>= fun _ ↦ pure (rf.1,v)
def wBatchE (γ:E2) (v:List E2):E2:=v.getD 0 0 + γ * v.getD 1 0 + γ ^ 2 * v.getD 2 0
def wGE (γ:E2) (vs:List E2):E2:=vs.getD 0 0 + γ * vs.getD 1 0 + γ ^ 2 * (vs.getD 2 0 + vs.getD 3 0)
def wireProgE (Ti:TInst6) (pw:ℕ→Lvm.FK) (v:List E2):VerifierProgram (List E2 × List E2 × List E2) :=
  e2Sample gGamma >>= fun γ ↦ sumcheckE2 gWire (wBatchE γ v) 3 (List.replicate yVars none) >>= fun rf ↦
    e2Reads 4 >>= fun vs ↦ e2Reads 4 >>= fun rv ↦
      VerifierProgram.require (rf.2=wGE γ vs * (sumF rv + virtE Ti pw rf.1)) >>= fun _ ↦ pure (rf.1,vs,rv)
def lineE (a b:List E2) (t:E2):List E2:=List.zipWith (fun x y ↦ x + t * (x + y)) a b
def hEvalE (hs:List E2) (t:E2):E2:=hs.foldr (fun c acc ↦ c + t * acc) 0
def yOwnE (vs κ:List E2):E2:=dotF (eqKernelF κ) vs
def accProgE (Q:Program) (lay:Lay) (yIn:E2) (a rxy vs:List E2):VerifierProgram Unit :=
  e2Samples gKappa selBitsE >>= fun κ ↦ e2Reads (phiVarsE + 1) >>= fun hs ↦ e2Sample gT >>= fun t ↦
    VerifierProgram.require (hEvalE hs 0=yIn∧hEvalE hs 1=yOwnE vs κ ∧
      PhiQE Q lay (lineE a (κ ++ rxy) t)=hEvalE hs t)
def regClaimE (Ti:TInst6) (s:YSrc) (w:ℕ→ℕ) (r:List E2) (v:E2):ClaimE :=
  (fun X ↦ regSumT Ti (fun s' ↦ s' == s) (fun y ↦ eqAtF X (w y)) r,v)
abbrev OpenClaimsE:Type:=List ClaimE × List ClaimE
def typedClaimsE (Ti:TInst6) (ry rv:List E2):OpenClaimsE :=
  ([regClaimE Ti .sflat Ti.sflatW ry (rv.getD 1 0),regClaimE Ti .sigma Ti.sigmaW ry (rv.getD 2 0)],
    [regClaimE Ti .com Ti.comW ry (rv.getD 0 0),regClaimE Ti .ks Ti.ksW ry (rv.getD 3 0)])
@[irreducible] noncomputable def typedProgE (Ti:TInst6) (_L:Lvm.M3.Lay) (pw:ℕ→Lvm.FK)
    (acc:List E2 × E2):VerifierProgram OpenClaimsE :=
  zeroProgE >>= fun z ↦ wireProgE Ti pw z.2 >>= fun w ↦
    accProgE Ti.Q Ti.lay acc.2 acc.1 (z.1 ++ w.1) w.2.1 >>= fun _ ↦
      pure (typedClaimsE Ti w.1 w.2.2)
def TGoodE (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→Lvm.FK)
    (p:Column L.nuMain × Column L.nuRec):Prop :=
  WiringRelE Ti.Q Ti.lay (Ti.zOf L pw p.1 p.2)
def AccOkE (Ti:TInst6) (acc:List E2 × E2):Prop:=PhiQE Ti.Q Ti.lay acc.1=acc.2
def TClaimsHoldE (L:Lvm.M3.Lay) (out:OpenClaimsE) (p:Column L.nuMain × Column L.nuRec):Prop :=
  (∀ c∈out.1,ClaimE.Holds L.nuRec c p.2)∧(∀ c∈out.2,ClaimE.Holds L.nuMain c p.1)
structure TErrsE (L₀:ℕ) (εmax:ℝ≥0∞):Prop where
  tau:(L₀:ℝ≥0∞) * errG gTau 1≤εmax
  zero:(L₀:ℝ≥0∞) * errG gZero 3≤εmax
  gamma:(L₀:ℝ≥0∞) * errG gGamma 2≤εmax
  wire:(L₀:ℝ≥0∞) * errG gWire 2≤εmax
  kappa:errG gKappa 1≤εmax
  t:errG gT phiVarsE≤εmax
noncomputable def εI:ℝ≥0∞ := 25 * (2:ℝ≥0∞)⁻¹ ^ 133
def TypedSpecEStmt:Prop :=
  ∀ (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→Lvm.FK) (acc:List E2 × E2)
    (C:List Ev→Set (Column L.nuMain × Column L.nuRec)) (R:Column L.nuMain × Column L.nuRec→Prop)
    {L₀:ℕ} {εmax:ℝ≥0∞} (G:List Ev→Prop),
    Ti.Ok→Ti.MapsFit L→acc.1.length=phiVarsE →
    (∀ h₀ l,G h₀→C (h₀ ++ l)=C h₀)→(∀ h,(C h).Finite)→(∀ h,(C h).ncard≤L₀) →
    TErrsE L₀ εmax →
    Nonempty (Spec (typedProgE Ti L pw acc)
      (fun h ↦ G h∧Doomed C (fun p ↦ TGoodE Ti L pw p∧R p∧AccOkE Ti acc) h)
      (fun out h ↦ Doomed C (fun p ↦ TClaimsHoldE L out p∧R p) h) εmax 0 0)
end Lvm6.Ty
end
