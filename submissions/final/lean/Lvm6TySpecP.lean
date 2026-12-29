import LvmE2VWireAlg
import Lvm6MbProg
import Lvm6TyProg
import LvmE2VPhiTEqC
import Lvm6Inline
import LvmE2TSum
import LvmE2VZero
import LvmAccSpec
import Lvm6Params

-- Lvm6MbSample.lean
section
-- New for lvm6 Y1 (2026-11-22): merged module (build cost: one import load), parts:
--   Lvm6EqKernel: `eq_kernel` and `dot` over any field (copies of `LvmE2VGkrBase`'s generic lemmas,
--   Lvm6MbSample: the multi-draw grinding rule at `E2`, written once: averages over `n` challenges,


section
set_option autoImplicit false
namespace Lvm6
open Lvm.E2V Finset
section
variable {F:Type} [Field F]
theorem eqKernelF_append (pt:List F) (r:F) :
    eqKernelF (pt ++ [r])=(eqKernelF pt).map (· * (1 + r)) ++ (eqKernelF pt).map (· * r):=by
  unfold eqKernelF
  rw [List.foldl_concat]
theorem eqKernelF_length : ∀ pt:List F,(eqKernelF pt).length=2 ^ pt.length:=by
  intro pt
  induction pt using List.reverseRecOn with
  | nil => rfl
  | append_singleton pt r ih =>
    rw [eqKernelF_append,List.length_append,List.length_map,List.length_map,ih,
      List.length_append,List.length_singleton,pow_succ]
    ring
theorem getD_map_mulF (l:List F) (c:F) (w:ℕ) :
    (l.map (· * c)).getD w 0=l.getD w 0 * c:=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases l[w]? <;> simp
theorem eqKernelF_getD : ∀ (pt:List F) (w:ℕ),
    (eqKernelF pt).getD w 0=if w < 2 ^ pt.length then eqAtF pt w else 0:=by
  intro pt
  induction pt using List.reverseRecOn with
  | nil =>
    intro w
    rcases w with _ | w
    · rfl
    · simp [eqKernelF,List.getD_eq_getElem?_getD]
  | append_singleton pt r ih =>
    intro w
    have hlen:=eqKernelF_length pt
    rw [eqKernelF_append,List.length_append,List.length_singleton,eqAtF_append]
    by_cases hw:w < 2 ^ pt.length
    · rw [List.getD_append _ _ _ _ (by simpa [hlen] using hw),getD_map_mulF,ih,
        ite_eq_left hw,ite_eq_left (by rw [pow_succ]; omega),Nat.div_eq_of_lt hw]
      simp [eqAtF]
    · rw [List.getD_append_right _ _ _ _ (by simp [hlen]; omega),List.length_map,hlen,
        getD_map_mulF,ih]
      by_cases hw2:w < 2 ^ (pt.length + 1)
      · have hq:w / 2 ^ pt.length=1 :=
          Nat.div_eq_of_lt_le (by rw [pow_succ] at hw2; omega) (by omega)
        rw [ite_eq_left hw2,hq,ite_eq_left (by rw [pow_succ] at hw2; omega),eqAtF_mod pt w,
          eqAtF_mod pt (w - 2 ^ pt.length),← Nat.mod_eq_sub_mod (by omega)]
        simp [eqAtF]
      · rw [ite_eq_right hw2,ite_eq_right (by rw [pow_succ] at hw2; omega),zero_mul]
theorem dotF_eq : ∀ (a b:List F),a.length=b.length →
    dotF a b = ∑ j∈range a.length,a.getD j 0 * b.getD j 0:=by
  intro a b h
  unfold dotF
  rw [← sumF,sumF_eq_sum]
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    rcases b with _ | ⟨y,b⟩
    · simp at h
    · simp only [List.zipWith_cons_cons,List.sum_cons,List.length_cons,Finset.sum_range_succ']
      rw [ih b (by simpa using h)]
      simp [add_comm]
theorem dot_eqKernelF (pt w:List F) (hn:w.length≤2 ^ pt.length) :
    dotF ((eqKernelF pt).take w.length) w = ∑ j∈range w.length,eqAtF pt j * w.getD j 0:=by
  rw [dotF_eq _ _ (by simp [eqKernelF_length,hn]),List.length_take,eqKernelF_length,
    min_eq_left hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj':=Finset.mem_range.1 hj
  rw [List.getD_eq_getElem?_getD,List.getElem?_take,ite_eq_left hj',← List.getD_eq_getElem?_getD,
    eqKernelF_getD,ite_eq_left (by omega)]
end
section
variable {F:Type} [Field F] [CharP F 2]
theorem sum_eqAtF : ∀ pt:List F,∑ w∈range (2 ^ pt.length),eqAtF pt w=1
  | [] => by simp
  | r :: rs => by
    rw [List.length_cons,sum_cube_succW,← sum_eqAtF rs,Finset.sum_congr rfl fun w _ ↦ ?_]
    rw [eqAtF_succ,eqAtF_succ]
    have h1:2 * w % 2=0:=by omega
    have h2:(2 * w + 1) % 2=1:=by omega
    have h3:2 * w / 2=w:=by omega
    have h4:(2 * w + 1) / 2=w:=by omega
    simp only [h1,h2,h3,h4,ite_true,zero_ne_one,ite_false]
    rw [← add_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero,one_mul]
end
end Lvm6
end
section
set_option autoImplicit false
namespace Lvm6.Mb
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V
open Finset
open scoped ENNReal
noncomputable def avgEN (n:ℕ) (f:(Fin n→E)→ℝ≥0∞):ℝ≥0∞ :=
  ((Fintype.card E:ℝ≥0∞) ^ n)⁻¹ * ∑ c,f c
theorem avgEN_mono {n:ℕ} {f f':(Fin n→E)→ℝ≥0∞} (h : ∀ c,f c≤f' c):avgEN n f≤avgEN n f':=by
  unfold avgEN
  gcongr with c
  exact h c
theorem avgEN_indE_exists_le {n:ℕ} {β:Type} {C:Set β} (hfin:C.Finite) {L₀:ℕ} (hcard:C.ncard≤L₀)
    {P:β→(Fin n→E)→Prop} {e:ℝ≥0∞} (h : ∀ q∈C,avgEN n (fun c ↦ indE (P q c))≤e) :
    avgEN n (fun c ↦ indE (∃ q∈C,P q c))≤L₀ * e:=by
  classical
  let s:=hfin.toFinset
  have hpt : ∀ c,indE (∃ q∈C,P q c) ≤ ∑ q∈s,indE (P q c):=fun c ↦ by
    by_cases hc : ∃ q∈C,P q c
    · obtain ⟨q,hq,hP⟩:=hc
      rw [indE_of ⟨q,hq,hP⟩,← indE_of hP]
      exact Finset.single_le_sum (f:=fun q ↦ indE (P q c)) (fun _ _ ↦ zero_le) (hfin.mem_toFinset.mpr hq)
    · rw [indE_of_not hc]
      exact zero_le
  calc avgEN n (fun c ↦ indE (∃ q∈C,P q c))
      ≤ avgEN n (fun c ↦ ∑ q∈s,indE (P q c)):=avgEN_mono hpt
    _ = ∑ q∈s,avgEN n (fun c ↦ indE (P q c)):=by
        unfold avgEN
        rw [Finset.sum_comm,Finset.mul_sum]
    _ ≤ ∑ _q∈s,e:=Finset.sum_le_sum fun q hq ↦ h q (hfin.mem_toFinset.mp hq)
    _=s.card * e:=by rw [Finset.sum_const,nsmul_eq_mul]
    _≤L₀ * e:=by
        gcongr
        rw [← Set.ncard_eq_toFinset_card C hfin]
        exact_mod_cast hcard
theorem sum_indE_eq_card {α:Type} [Fintype α] (p:α→Prop) [DecidablePred p] :
    ∑ c,indE (p c)=((univ.filter p).card:ℝ≥0∞):=by
  rw [Finset.card_filter,Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  unfold indE
  by_cases h:p c <;> simp [h]
def eSplitN (n:ℕ):(Fin n→E) ≃ (Fin n→E2) × (Fin n→K) where
  toFun c:=(fun i ↦ e2OfE (c i),fun i ↦ (c i).limb 2)
  invFun p:=fun i ↦ eSplit.symm (p.1 i,p.2 i)
  left_inv c:=funext fun i ↦ eSplit.symm_apply_apply (c i)
  right_inv p:=Prod.ext (funext fun i ↦ congrArg Prod.fst (eSplit.apply_symm_apply (p.1 i,p.2 i)))
    (funext fun i ↦ congrArg Prod.snd (eSplit.apply_symm_apply (p.1 i,p.2 i)))
theorem card_lane0 {g m:ℕ} (hg:g≤64) :
    (univ.filter fun k:Fin (m + 1)→K ↦ kToNat (k 0) < 2 ^ (64 - g)).card=2 ^ (64 - g) * (2 ^ 64) ^ m:=by
  rw [← Finset.card_map (Fin.consEquiv fun _:Fin (m + 1) ↦ K).symm.toEmbedding]
  have h:(univ.filter fun k:Fin (m + 1)→K ↦ kToNat (k 0) < 2 ^ (64 - g)).map
      (Fin.consEquiv fun _:Fin (m + 1) ↦ K).symm.toEmbedding =
      (univ.filter fun a:K ↦ kToNat a < 2 ^ (64 - g)) ×ˢ (univ:Finset (Fin m→K)):=by
    ext ⟨a,v⟩
    simp [Finset.mem_map_equiv,Fin.consEquiv]
  rw [h,Finset.card_product,card_kToNat_lt (by omega),Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    BF64.card_bf64]
theorem errG_eq (g N:ℕ):errG g N=N * ((2:ℝ≥0∞) ^ (128 + g))⁻¹:=by
  rw [errG,pow_add,ENNReal.mul_inv (by simp) (by simp)]
  simp only [ENNReal.inv_pow]
  ring
theorem inv_two_pow_add_mul (a b:ℕ) (x:ℝ≥0∞) :
    ((2:ℝ≥0∞) ^ (a + b))⁻¹ * (x * 2 ^ a)=x * ((2:ℝ≥0∞) ^ b)⁻¹:=by
  have h:((2:ℝ≥0∞) ^ a)⁻¹ * 2 ^ a=1:=ENNReal.inv_mul_cancel (by simp) (by simp)
  rw [pow_add,ENNReal.mul_inv (by simp) (by simp)]
  calc ((2:ℝ≥0∞) ^ a)⁻¹ * (2 ^ b)⁻¹ * (x * 2 ^ a)=x * (2 ^ b)⁻¹ * (((2:ℝ≥0∞) ^ a)⁻¹ * 2 ^ a):=by ring
    _=x * (2 ^ b)⁻¹:=by rw [h,mul_one]
theorem avgEN_powOK_le {g m N:ℕ} (hg:g≤64) (Q:(Fin (m + 1)→E2)→Prop)
    (hQ:Nat.card {y // Q y}≤N * Fintype.card E2 ^ m) :
    avgEN (m + 1) (fun c ↦ indE (powOK g (c 0)∧Q (fun i ↦ e2OfE (c i))))≤errG g N:=by
  classical
  have hcount:(univ.filter fun c:Fin (m + 1)→E ↦ powOK g (c 0)∧Q (fun i ↦ e2OfE (c i))).card =
      (univ.filter Q).card * (2 ^ (64 - g) * (2 ^ 64) ^ m):=by
    rw [← card_lane0 (m:=m) hg,← Finset.card_product,← Finset.card_map (eSplitN (m + 1)).toEmbedding]
    congr 1
    ext ⟨y,k⟩
    have h1:(fun i ↦ e2OfE ((eSplitN (m + 1)).symm (y,k) i))=y :=
      congrArg Prod.fst ((eSplitN (m + 1)).apply_symm_apply (y,k))
    have h2:(fun i ↦ ((eSplitN (m + 1)).symm (y,k) i).limb 2)=k :=
      congrArg Prod.snd ((eSplitN (m + 1)).apply_symm_apply (y,k))
    simp only [Finset.mem_map_equiv,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product]
    rw [powOK_iff_lane2 hg,h1,congrFun h2 0,and_comm]
  have hQ':(univ.filter Q).card≤N * (2 ^ 128) ^ m:=by
    rw [← natCard_subtype_eq_card_filter,← card_E2]
    exact hQ
  have hle:(univ.filter fun c:Fin (m + 1)→E ↦ powOK g (c 0)∧Q (fun i ↦ e2OfE (c i))).card ≤
      N * 2 ^ (128 * m + 64 * m + (64 - g)):=by
    rw [hcount]
    calc (univ.filter Q).card * (2 ^ (64 - g) * (2 ^ 64) ^ m)
        ≤ N * (2 ^ 128) ^ m * (2 ^ (64 - g) * (2 ^ 64) ^ m):=Nat.mul_le_mul_right _ hQ'
      _=N * 2 ^ (128 * m + 64 * m + (64 - g)):=by
        rw [pow_add,pow_add,pow_mul,pow_mul]
        ring
  unfold avgEN
  rw [sum_indE_eq_card,card_E,errG_eq]
  have hD:(((2 ^ 192:ℕ):ℝ≥0∞) ^ (m + 1))=(2:ℝ≥0∞) ^ ((128 * m + 64 * m + (64 - g)) + (128 + g)):=by
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    congr 1
    omega
  rw [hD,← inv_two_pow_add_mul (128 * m + 64 * m + (64 - g)) (128 + g) (N:ℝ≥0∞)]
  gcongr
  exact_mod_cast hle
theorem szN_escape_grind {n g d:ℕ} (hg:g≤64) {P:MvPolynomial (Fin (n + 1)) E2} (hP:P≠0)
    (hd:P.totalDegree≤d) :
    avgEN (n + 1) (fun c ↦ indE (powOK g (c 0)∧MvPolynomial.eval (fun i ↦ e2OfE (c i)) P=0))≤errG g d:=by
  classical
  refine avgEN_powOK_le hg (fun y ↦ MvPolynomial.eval y P=0) ?_
  rw [natCard_subtype_eq_card_filter]
  have h:=card_zeros_le_of_totalDegree_le_fin P hP hd
  simp only [Nat.add_sub_cancel] at h
  convert h using 2
def e2SampleNTail (g n:ℕ):VerifierProgram (List E2) :=
  VerifierProgram.sampleChallenge >>= fun c ↦ VerifierProgram.require (powOK g c) >>= fun _ ↦
    VerifierProgram.sampleChallenges n >>= fun cs ↦ pure ((c :: cs).map e2OfE)
theorem e2SampleN_succ (g n:ℕ) :
    e2SampleN g (n + 1)=VerifierProgram.readScalar >>= fun _ ↦ e2SampleNTail g n:=rfl
theorem sampleOnly_sampleChallenges_bind {β:Type} :
    ∀ (n:ℕ) (k:List E→VerifierProgram β),(∀ l,SampleOnly (k l)) →
      SampleOnly ((VerifierProgram.sampleChallenges n).bind k)
  | 0,k,hk => hk []
  | n + 1,k,hk => by
    show SampleOnly (VerifierProgram.sample fun x ↦
      ((VerifierProgram.sampleChallenges n).bind fun xs ↦ VerifierProgram.ret (x :: xs)).bind k)
    refine .sample fun x ↦ ?_
    rw [VerifierProgram.bind_assoc]
    exact sampleOnly_sampleChallenges_bind n _ fun l ↦ hk _
theorem sampleOnly_e2SampleNTail (g n:ℕ):SampleOnly (e2SampleNTail g n):=by
  refine .sample fun c ↦ ?_
  by_cases hp:powOK g c
  · show SampleOnly ((VerifierProgram.require (powOK g c)).bind _)
    rw [VerifierProgram.require,ite_eq_left_of_eq_true _ _ (eq_true hp),VerifierProgram.ret_bind]
    exact sampleOnly_sampleChallenges_bind n _ fun _ ↦ .ret _
  · show SampleOnly ((VerifierProgram.require (powOK g c)).bind _)
    rw [VerifierProgram.require,ite_eq_right_of_eq_false _ _ (eq_false hp)]
    exact .fail
theorem retExp_sampleChallenges_bind {β:Type} (G:β→List Ev→ℝ≥0∞) (h₀:List Ev) :
    ∀ (n:ℕ) (k:List E→VerifierProgram β) (l:List Ev),
      VerifierProgram.retExp G h₀ l ((VerifierProgram.sampleChallenges n).bind k) =
        ((Fintype.card E:ℝ≥0∞) ^ n)⁻¹ * ∑ v:Fin n→E,
          VerifierProgram.retExp G h₀ (l ++ (List.ofFn v).map Ev.sample) (k (List.ofFn v))
  | 0,k,l => by simp [VerifierProgram.sampleChallenges]
  | n + 1,k,l => by
    show (Fintype.card E:ℝ≥0∞)⁻¹ * ∑ x:E,VerifierProgram.retExp G h₀ (l ++ [Ev.sample x])
        (((VerifierProgram.sampleChallenges n).bind fun xs ↦ VerifierProgram.ret (x :: xs)).bind k)=_
    have ih : ∀ x:E,VerifierProgram.retExp G h₀ (l ++ [Ev.sample x])
        (((VerifierProgram.sampleChallenges n).bind fun xs ↦ VerifierProgram.ret (x :: xs)).bind k) =
        ((Fintype.card E:ℝ≥0∞) ^ n)⁻¹ * ∑ v:Fin n→E,VerifierProgram.retExp G h₀
          (l ++ (List.ofFn (Fin.cons x v:Fin (n + 1)→E)).map Ev.sample)
          (k (List.ofFn (Fin.cons x v:Fin (n + 1)→E))):=fun x ↦ by
      rw [VerifierProgram.bind_assoc]
      rw [retExp_sampleChallenges_bind G h₀ n (fun xs ↦ (VerifierProgram.ret (x :: xs)).bind k)]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [List.ofFn_succ]
    simp_rw [ih]
    rw [sum_fin_succ_fun (n:=n) (fun w ↦ VerifierProgram.retExp G h₀ (l ++ (List.ofFn w).map Ev.sample)
      (k (List.ofFn w))),← Finset.mul_sum,← mul_assoc,pow_succ,ENNReal.mul_inv (by simp) (by simp),
      mul_comm ((Fintype.card E:ℝ≥0∞)⁻¹)]
theorem escRet_e2SampleNTail (Post:List E2→List Ev→Prop) (h₀:List Ev) (g n:ℕ) :
    VerifierProgram.escRet Post h₀ [] (e2SampleNTail g n) =
      avgEN (n + 1) (fun c ↦ indE (powOK g (c 0) ∧
        ¬ Post ((List.ofFn c).map e2OfE) (h₀ ++ (List.ofFn c).map Ev.sample))):=by
  classical
  unfold VerifierProgram.escRet
  show (Fintype.card E:ℝ≥0∞)⁻¹ * ∑ c:E,VerifierProgram.retExp _ h₀ ([] ++ [Ev.sample c])
      ((VerifierProgram.require (powOK g c)).bind fun _ ↦ (VerifierProgram.sampleChallenges n).bind fun cs ↦
        VerifierProgram.ret ((c :: cs).map e2OfE))=_
  have hc : ∀ c:E,VerifierProgram.retExp (fun a h ↦ if Post a h then 0 else 1) h₀ ([] ++ [Ev.sample c])
      ((VerifierProgram.require (powOK g c)).bind fun _ ↦ (VerifierProgram.sampleChallenges n).bind fun cs ↦
        VerifierProgram.ret ((c :: cs).map e2OfE)) =
      ((Fintype.card E:ℝ≥0∞) ^ n)⁻¹ * ∑ v:Fin n→E,
        indE (powOK g ((Fin.cons c v:Fin (n + 1)→E) 0) ∧
          ¬ Post ((List.ofFn (Fin.cons c v:Fin (n + 1)→E)).map e2OfE)
            (h₀ ++ (List.ofFn (Fin.cons c v:Fin (n + 1)→E)).map Ev.sample)):=by
    intro c
    by_cases hp:powOK g c
    · rw [VerifierProgram.require,ite_eq_left_of_eq_true _ _ (eq_true hp),VerifierProgram.ret_bind,retExp_sampleChallenges_bind]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [VerifierProgram.retExp,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.map_cons,
        List.nil_append,List.cons_append,hp,true_and]
      unfold indE
      split_ifs <;> simp
    · rw [VerifierProgram.require,ite_eq_right_of_eq_false _ _ (eq_false hp)]
      simp [VerifierProgram.bind,VerifierProgram.retExp,Fin.cons_zero,hp,indE]
  simp_rw [hc]
  unfold avgEN
  rw [sum_fin_succ_fun (n:=n) (fun w ↦ indE (powOK g (w 0) ∧
      ¬ Post ((List.ofFn w).map e2OfE) (h₀ ++ (List.ofFn w).map Ev.sample))),← Finset.mul_sum,← mul_assoc,
    pow_succ,ENNReal.mul_inv (by simp) (by simp),mul_comm ((Fintype.card E:ℝ≥0∞)⁻¹)]
theorem commits_map_sample (l:List E):commits (l.map Ev.sample)=[]:=by
  induction l with
  | nil => rfl
  | cons c l ih => simpa [commits] using ih
section Rule
variable {εmax T:ℝ≥0∞}
noncomputable def e2SampleNSpecP {Pre:List Ev→Prop} {Post:List E2→List Ev→Prop} {g n:ℕ} {e:ℝ≥0∞}
    (hread : ∀ h x,Pre h→Pre (h ++ [Ev.read x]))
    (hesc : ∀ h₀,Pre h₀→avgEN (n + 1) (fun c ↦ indE (powOK g (c 0) ∧
      ¬ Post ((List.ofFn c).map e2OfE) (h₀ ++ (List.ofFn c).map Ev.sample)))≤e)
    (he:e + T≤εmax) (he1:e < 1) :
    Spec (e2SampleN g (n + 1)) Pre Post εmax 0 T :=
  Spec.congr (e2SampleN_succ g n).symm <|
    (Spec.readE (Post:=fun _ h ↦ Pre h) (fun h x hp ↦ hread h x hp) he).bind' fun _ ↦
      Spec.ofNoMove (fun _ ha ↦ ((sampleOnly_e2SampleNTail g n).after ha).not_isMove) he1
        fun h₀ hp ↦ (escRet_e2SampleNTail Post h₀ g n).trans_le (hesc h₀ hp)
noncomputable def e2SampleNSpec {β:Type} {C:List Ev→Set β} (hst:Stable C) (hfin : ∀ h,(C h).Finite)
    {L₀:ℕ} (hcard : ∀ h,(C h).ncard≤L₀) {g n:ℕ} (A:β→Prop) (A':List E2→β→Prop) (e:ℝ≥0∞)
    (hesc : ∀ q,¬ A q →
      avgEN (n + 1) (fun c ↦ indE (powOK g (c 0)∧A' ((List.ofFn c).map e2OfE) q))≤e)
    (he:(L₀:ℝ≥0∞) * e + T≤εmax) (hε:εmax < 1) :
    Spec (e2SampleN g (n + 1)) (Doomed C A) (fun ys h ↦ ys.length=n + 1∧Doomed C (A' ys) h) εmax 0 T :=
  e2SampleNSpecP (fun h x hd ↦ (Doomed.append hst rfl).mpr hd)
    (fun h₀ hd ↦ by
      refine (avgEN_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
        (avgEN_indE_exists_le (hfin h₀) (hcard h₀) (P:=fun q c ↦ powOK g (c 0) ∧
          A' ((List.ofFn c).map e2OfE) q) fun q hq ↦ hesc q (hd q hq))
      obtain ⟨hp,hn⟩:=hc
      have hn' : ¬ Doomed C (A' ((List.ofFn c).map e2OfE)) h₀:=fun hd' ↦
        hn ⟨by simp,(Doomed.append hst (commits_map_sample _)).mpr hd'⟩
      by_contra hno
      exact hn' fun q hq ha ↦ hno ⟨q,hq,hp,ha⟩)
    he (lt_of_le_of_lt (le_trans le_self_add he) hε)
noncomputable def e2SampleNSpecPoly {β:Type} {C:List Ev→Set β} (hst:Stable C) (hfin : ∀ h,(C h).Finite)
    {L₀:ℕ} (hcard : ∀ h,(C h).ncard≤L₀) {g n d:ℕ} (hg:g≤64) (A:β→Prop) (A':List E2→β→Prop)
    (hpoly : ∀ q,¬ A q → ∃ P:MvPolynomial (Fin (n + 1)) E2,P≠0∧P.totalDegree≤d ∧
      ∀ y:Fin (n + 1)→E2,A' (List.ofFn y) q→MvPolynomial.eval y P=0)
    (he:(L₀:ℝ≥0∞) * errG g d + T≤εmax) (hε:εmax < 1) :
    Spec (e2SampleN g (n + 1)) (Doomed C A) (fun ys h ↦ ys.length=n + 1∧Doomed C (A' ys) h) εmax 0 T :=
  e2SampleNSpec hst hfin hcard A A' (errG g d) (fun q hq ↦ by
    obtain ⟨P,hP,hd,hz⟩:=hpoly q hq
    refine (avgEN_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1,hz _ ?_⟩).trans (szN_escape_grind hg hP hd)
    have h2:=hc.2
    rw [List.map_ofFn] at h2
    exact h2) he hε
theorem hdoom_of_append {S:Type} {ι:Type} {O:ι→Type} {cands:Word→Set (∀ i,O i)}
    {R:Set ((S × ∀ i,O i) × Unit)} {x:S} {h₀:List Ev} {W:Word} (hW:firstWord h₀=some W) (l:List Ev)
    (hn : ¬ HDoom cands R x (h₀ ++ l)) : ∃ o∈cands W,((x,o),())∈R:=by
  by_contra hno
  exact hn ⟨W,firstWord_append hW l,fun o ho hin ↦ hno ⟨o,ho,hin⟩⟩
noncomputable def e2SampleNSpecH {S S':Type} {ι:Type} {O:ι→Type} {cands:Word→Set (∀ i,O i)}
    (hfin : ∀ W,(cands W).Finite) {L₀:ℕ} (hcard : ∀ W,(cands W).ncard≤L₀)
    (R:Set ((S × ∀ i,O i) × Unit)) (x:S) (R':Set ((S' × ∀ i,O i) × Unit)) (f:List E2→S') {g n:ℕ}
    (e:ℝ≥0∞)
    (hesc : ∀ o,((x,o),())∉R →
      avgEN (n + 1) (fun c ↦ indE (powOK g (c 0)∧((f ((List.ofFn c).map e2OfE),o),())∈R'))≤e)
    (he:(L₀:ℝ≥0∞) * e + T≤εmax) (hε:εmax < 1) :
    Spec (e2SampleN g (n + 1)) (HDoom cands R x) (fun ys h ↦ ys.length=n + 1∧HDoom cands R' (f ys) h)
      εmax 0 T :=
  e2SampleNSpecP (fun h x hd ↦ hd.append _)
    (fun h₀ hd ↦ by
      obtain ⟨W,hW,hR⟩:=hd
      refine (avgEN_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
        (avgEN_indE_exists_le (hfin W) (hcard W) (P:=fun o c ↦ powOK g (c 0) ∧
          ((f ((List.ofFn c).map e2OfE),o),())∈R') fun o ho ↦ hesc o (hR o ho))
      obtain ⟨hp,hn⟩:=hc
      obtain ⟨o,ho,hin⟩:=hdoom_of_append hW _ fun hd' ↦ hn ⟨by simp,hd'⟩
      exact ⟨o,ho,hp,hin⟩)
    he (lt_of_le_of_lt (le_trans le_self_add he) hε)
noncomputable def e2SampleNSpecHCount {S S':Type} {ι:Type} {O:ι→Type} {cands:Word→Set (∀ i,O i)}
    (hfin : ∀ W,(cands W).Finite) {L₀:ℕ} (hcard : ∀ W,(cands W).ncard≤L₀)
    (R:Set ((S × ∀ i,O i) × Unit)) (x:S) (R':Set ((S' × ∀ i,O i) × Unit)) (f:List E2→S') {g n N:ℕ}
    (hg:g≤64)
    (hcnt : ∀ o,((x,o),())∉R →
      Nat.card {y:Fin (n + 1)→E2 // ((f (List.ofFn y),o),())∈R'}≤N * Fintype.card E2 ^ n)
    (he:(L₀:ℝ≥0∞) * errG g N + T≤εmax) (hε:εmax < 1) :
    Spec (e2SampleN g (n + 1)) (HDoom cands R x) (fun ys h ↦ ys.length=n + 1∧HDoom cands R' (f ys) h)
      εmax 0 T :=
  e2SampleNSpecH hfin hcard R x R' f (errG g N) (fun o ho ↦ by
    refine le_of_eq_of_le ?_ (avgEN_powOK_le hg (fun y ↦ ((f (List.ofFn y),o),())∈R') (hcnt o ho))
    simp only [List.map_ofFn]
    rfl) he hε
end Rule
section One
variable {εmax T:ℝ≥0∞}
noncomputable def e2SampleSpecP {Pre:List Ev→Prop} {Post:E2→List Ev→Prop} {g:ℕ} {e:ℝ≥0∞}
    (hread : ∀ h x,Pre h→Pre (h ++ [Ev.read x]))
    (hesc : ∀ h₀,Pre h₀→avgE (fun c ↦ indE (powOK g c ∧ ¬ Post (e2OfE c) (h₀ ++ [Ev.sample c])))≤e)
    (he:e + T≤εmax) :
    Spec (e2Sample g) Pre Post εmax 0 T :=
  (Spec.readE (Post:=fun _ h ↦ Pre h) (fun h x hp ↦ hread h x hp) he).bind' fun _ ↦
    (Spec.sampleE (Post:=fun c h ↦ powOK g c→Post (e2OfE c) h) e (fun h₀ hp ↦ by
      classical
      rw [card_filter_eq_avgE]
      refine le_trans (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_) (hesc h₀ hp)
      by_contra hno
      exact hc fun hpw ↦ by_contra fun hpost ↦ hno ⟨hpw,hpost⟩)).bind' fun c ↦
      (Spec.require (Post:=fun _ h ↦ Post (e2OfE c) h) (fun _ hp hpw ↦ hp hpw)).bind' fun _ ↦
        Spec.ret (Post:=Post) (e2OfE c)
noncomputable def e2SampleSpecH {S S':Type} {ι:Type} {O:ι→Type} {cands:Word→Set (∀ i,O i)}
    (hfin : ∀ W,(cands W).Finite) {L₀:ℕ} (hcard : ∀ W,(cands W).ncard≤L₀)
    (R:Set ((S × ∀ i,O i) × Unit)) (x:S) (R':Set ((S' × ∀ i,O i) × Unit)) (f:E2→S') {g d:ℕ}
    (hg:g≤64) (hcnt : ∀ o,((x,o),())∉R→Nat.card {y:E2 // ((f y,o),())∈R'}≤d)
    (he:(L₀:ℝ≥0∞) * errG g d + T≤εmax) :
    Spec (e2Sample g) (HDoom cands R x) (fun y h ↦ HDoom cands R' (f y) h) εmax 0 T :=
  e2SampleSpecP (fun h x hd ↦ hd.append _)
    (fun h₀ hd ↦ by
      classical
      obtain ⟨W,hW,hR⟩:=hd
      refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
        (avgE_indE_exists_le (hfin W) (hcard W) (P:=fun o c ↦ powOK g c∧((f (e2OfE c),o),())∈R')
          fun o ho ↦ ?_)
      · obtain ⟨o,ho,hin⟩:=hdoom_of_append hW _ hc.2
        exact ⟨o,ho,hc.1,hin⟩
      · rw [avgE_powOK_prod hg (fun y ↦ ((f y,o),())∈R'),errG]
        gcongr
        rw [← natCard_subtype_eq_card_filter]
        exact_mod_cast hcnt o (hR o ho))
    he
theorem e2SampleN_one (g:ℕ):e2SampleN g 1=e2Sample g >>= fun y ↦ pure [y]:=by
  simp only [e2SampleN,e2Sample,bind_assoc,pure_bind]
  rfl
noncomputable def e2SampleOneSpec {β:Type} {C:List Ev→Set β} [Finite β] (hst:Stable C) {L₀:ℕ}
    (hcard : ∀ h,(C h).ncard≤L₀) {g:ℕ} (A:β→Prop) (A':E2→β→Prop) (e:ℝ≥0∞)
    (hesc : ∀ q,¬ A q→avgE (fun c ↦ indE (powOK g c∧A' (e2OfE c) q))≤e)
    (he:(L₀:ℝ≥0∞) * e + T≤εmax) :
    Spec (e2SampleN g 1) (Doomed C A) (fun ys h ↦ ∃ y,ys=[y]∧Doomed C (A' y) h) εmax 0 T :=
  Spec.congr (e2SampleN_one g).symm <|
    (doomE2SampleSpec hst hcard A A' e hesc he).bind' fun y ↦
      (Spec.ret (Post:=fun ys h ↦ ∃ y,ys=[y]∧Doomed C (A' y) h) [y]).mono
        (fun _ hd ↦ ⟨y,rfl,hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end One
end Lvm6.Mb
end
end

-- Lvm6InlineR.lean
section
-- New for v4c R2 (2026-12-16): the row-ordered entry list `entsR` is a permutation of `entsE0`.



set_option autoImplicit false
namespace Lvm6.Ty
open Lvm Lvm.Typed Lvm.Loop
theorem aux_coe_flatMap {α β:Type} (l:List α) (f:α→List β) :
    (l.map fun a ↦ ((f a:List β):Multiset β)).sum=((l.flatMap f:List β):Multiset β):=by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons,ih]
theorem aux_coe_single {α:Type} (l:List α):(l.map fun a ↦ ({a}:Multiset α)).sum=(l:Multiset α):=by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Multiset.singleton_add]
theorem rawRows_perm (Q:Program) (lay:Lay) :
    ((rowsOf Q lay).flatMap fun s ↦ (List.range (2 ^ srcL Q lay s)).flatMap fun jf ↦ rawX Q lay s jf).Perm
      (entsX Q lay):=by
  rw [← Multiset.coe_eq_coe]
  have h:=Lvm.Typed.KT.w_ents_rows Q lay (fun e ↦ ({e}:Multiset Ent))
  rw [aux_coe_single] at h
  rw [h,← aux_coe_flatMap]
  congr 1
  refine List.map_congr_left fun s _ ↦ ?_
  rw [← aux_coe_flatMap]
  congr 1
  refine List.map_congr_left fun jf _ ↦ ?_
  exact (aux_coe_single _).symm
theorem entsR_perm (Q:Program) (lay:Lay):(entsR Q lay).Perm (entsE0 Q lay):=by
  have e1:entsR Q lay=((rowsOf Q lay).flatMap fun s ↦ (List.range (2 ^ srcL Q lay s)).flatMap fun jf ↦
      rawX Q lay s jf).flatMap fun e ↦ (splitEnt e).filter fun e ↦ decide (e.o < 4):=by
    simp only [entsR,List.flatMap_assoc,List.filter_flatMap]
  have e2:entsE0 Q lay=(entsX Q lay).flatMap fun e ↦ (splitEnt e).filter fun e ↦ decide (e.o < 4):=by
    simp only [entsE0,entsT,List.filter_flatMap]
  rw [e1,e2]
  exact (rawRows_perm Q lay).flatMap_right _
theorem mem_entsR {Q:Program} {lay:Lay} {e:EntT} (h:e∈entsR Q lay):e∈entsE0 Q lay :=
  (entsR_perm Q lay).subset h
def inlW (Q:Program) (lay:Lay):ℕ→Bool:=Inl.defW (entsR Q lay) (ysrcL lay.yregs) lay.inl
theorem inlW_item {Q:Program} {lay:Lay} {Da:Array (Option Inl.LinF)} {Sa:Array Bool}
    (h:Inl.plan (entsR Q lay) (ysrcL lay.yregs) lay.inl=some (Da,Sa)) {it:Inl.InlIt} (hit:it∈lay.inl) :
    inlW Q lay it.2.1=true :=
  Inl.plan_item_defW h hit
theorem entsE_undef {Q:Program} {lay:Lay} {e:EntT} (he:e∈entsE Q lay):inlW Q lay e.y=false :=
  Inl.inlineEnts_undef he
theorem wiringRelE_congr_inl {Q:Program} {lay:Lay} {z z':ℕ→FK}
    (h : ∀ y,inlW Q lay y=false→z y=z' y):WiringRelE Q lay z↔WiringRelE Q lay z':=by
  have hx : ∀ x,relE Q lay z x=relE Q lay z' x:=fun x ↦ Inl.relL_inline_congr h x
  exact forall_congr' fun x ↦ by rw [hx x]
theorem extE_congr_inl {Q:Program} {lay:Lay} {z z':ℕ→FK}
    (h : ∀ y,inlW Q lay y=false→z y=z' y):extE Q lay z=extE Q lay z' :=
  Inl.extendE_congr h
end Lvm6.Ty
end

-- Lvm6TySpecP.lean
section
-- New for lvm6 Y1 (2026-11-22): merged module (build cost: one import load), parts:
--   Lvm6TyZero: the zerocheck at `E2` (`zeroProgE`): the relation's table on 20 bits, `τ` by the
--   Lvm6TyRegion: the region facts of the typed phases at `E2` (season 1's `LvmE2TRegion` on
--   Lvm6TyAcc: A23 at `E2` over `Φ_Q` in 43 variables (`accProgE`): season 1's `LvmE2TAcc`
--   Lvm6TyWire: the wiring and the relayout at `E2` (`wireProgE`, `relayProgE`): season 1's
--   Lvm6TySpecP: the proof of `TypedSpecEStmt` from the mini-bus's frozen statement: the zerocheck,







section
set_option autoImplicit false
namespace Lvm6.Ty
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Verifier
open Finset
open scoped ENNReal
theorem instEntsX_mem (Q:Program) (lay:Lay) (i:Inst) {e:Ent} (he:e∈instEntsX Q lay i) :
    e.o < 8∧e.x=lay.slot i.blk i.t i.jf∧(e.y=lay.one ∨ ∃ τ n w,(e.y,e.c)∈lay.cellEnts τ n w):=by
  unfold instEntsX at he
  split at he
  · simp only [List.mem_append] at he
    rcases he with ((((((he | he) | he) | he) | he) | he) | he) | he <;> obtain ⟨h1,h2,h3⟩:=lh_mem_tagE he <;>
      exact ⟨by omega,h2,Or.inr ⟨_,_,_,h3⟩⟩
  · simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he <;> obtain ⟨h1,h2,h3⟩:=lh_mem_tagE he
    · refine ⟨by omega,h2,?_⟩
      simp only [List.mem_append,List.mem_singleton] at h3
      rcases h3 with (h3 | h3) | h3
      · exact Or.inr ⟨_,_,_,h3⟩
      · exact Or.inr ⟨_,_,_,h3⟩
      · exact Or.inl (Prod.mk.inj h3).1
    · refine ⟨by omega,h2,?_⟩
      simp only [List.mem_append,List.mem_singleton] at h3
      rcases h3 with (h3 | h3) | h3
      · exact Or.inr ⟨_,_,_,h3⟩
      · exact Or.inr ⟨_,_,_,h3⟩
      · exact Or.inl (Prod.mk.inj h3).1
    · exact ⟨by omega,h2,Or.inr ⟨_,_,_,h3⟩⟩
    · exact ⟨by omega,h2,Or.inr ⟨_,_,_,h3⟩⟩
  · exact absurd he List.not_mem_nil
  · obtain ⟨h1,h2,h3⟩:=lh_instEnts_mem Q lay i he
    exact ⟨by omega,h2,h3⟩
theorem entsX_fit (Q:Program) (lay:Lay) (hlay:lay.Ok Q) :
    ∀ e∈entsX Q lay,e.o < 8∧e.x < 2 ^ xVars∧e.y < 2 ^ yVars:=by
  have hone:=(lh_ok hlay).2.2.2.2.2.2.2.2.1
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨i,hi,he⟩:=List.mem_flatMap.mp he
    obtain ⟨b,hb,jf,hjf,t,-,rfl⟩:=lh_mem_insts hi
    obtain ⟨h1,h2,h3⟩:=instEntsX_mem Q lay _ he
    refine ⟨h1,h2 ▸ lh_slot_lt hlay hb hjf t,?_⟩
    rcases h3 with h3 | ⟨τ,n,w,h3⟩
    · rw [h3]; exact hone
    · exact lh_cellEnts_lt hlay τ n w _ h3
  · have:=ents_fit Q lay hlay e (List.mem_append_right _ he)
    exact ⟨by omega,this.2.1,this.2.2⟩
theorem entsT_o (Q:Program) (lay:Lay) : ∀ e∈entsT Q lay,e.o < 12:=by
  intro e he
  unfold entsT at he
  obtain ⟨e₀,-,he₀⟩:=List.mem_flatMap.mp he
  unfold splitEnt at he₀
  obtain ⟨j,hj,hje⟩:=List.mem_filterMap.mp he₀
  have hj3:j < 3:=List.mem_range.mp hj
  split at hje
  · exact absurd hje (by simp)
  · rw [Option.some.injEq] at hje
    rw [← hje]
    dsimp only
    (clear * - e₀ j hj3; omega)
theorem entsT_fit (Q:Program) (lay:Lay) (hlay:lay.Ok Q) :
    ∀ e∈entsT Q lay,e.o < 12∧e.x < 2 ^ xVars∧e.y < 2 ^ yVars:=by
  intro e he
  refine ⟨entsT_o Q lay e he,?_⟩
  obtain ⟨e₀,he₀,hs⟩:=List.mem_flatMap.mp he
  obtain ⟨j,-,hje⟩:=List.mem_filterMap.mp hs
  have hf:=entsX_fit Q lay hlay e₀ he₀
  split at hje
  · exact absurd hje (by simp)
  · rw [Option.some.injEq] at hje
    rw [← hje]
    exact ⟨hf.2.1,hf.2.2⟩
theorem matZT_out (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (z:ℕ→FK) {x:ℕ} (hx : ¬ x < 2 ^ xVars)
    (o:ℕ):matZT Q lay o z x=0:=by
  unfold matZT
  rw [List.filter_eq_nil_iff.mpr fun e he ↦ by
    have:=(entsT_fit Q lay hlay e he).2.1
    simp only [Bool.and_eq_true,beq_iff_eq,not_and]
    intro _ hex; omega]
  rfl
theorem entsE0_fit (Q:Program) (lay:Lay) (hlay:lay.Ok Q) :
    ∀ e∈entsE0 Q lay,e.o < 4∧e.x < 2 ^ xVars∧e.y < 2 ^ yVars:=fun e he ↦
  ⟨by simpa using (List.mem_filter.mp he).2,(entsT_fit Q lay hlay e (List.mem_filter.mp he).1).2⟩
theorem entsE_o (Q:Program) (lay:Lay) : ∀ e∈entsE Q lay,e.o < 4:=fun e he ↦ by
  obtain ⟨e₀,he₀,ho,-⟩:=Inl.mem_inlineEnts he
  rw [ho]
  simpa using (List.mem_filter.mp (mem_entsR he₀)).2
theorem entsE_fit (Q:Program) (lay:Lay) (hlay:lay.Ok Q) :
    ∀ e∈entsE Q lay,e.o < 4∧e.x < 2 ^ xVars∧e.y < 2 ^ yVars:=fun e he ↦ by
  obtain ⟨e₀,he₀,ho,hx,e₁,he₁,hy⟩:=Inl.mem_inlineEnts he
  have h₀:=entsE0_fit Q lay hlay e₀ (mem_entsR he₀)
  have h₁:=entsE0_fit Q lay hlay e₁ (mem_entsR he₁)
  exact ⟨ho ▸ h₀.1,hx ▸ h₀.2.1,hy ▸ h₁.2.2⟩
theorem matZE_out (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (z:ℕ→FK) {x:ℕ} (hx : ¬ x < 2 ^ xVars)
    (o:ℕ):matZE Q lay o z x=0:=by
  unfold matZE Inl.matL
  rw [List.filter_eq_nil_iff.mpr fun e he ↦ by
    have:=(entsE_fit Q lay hlay e he).2.1
    simp only [Bool.and_eq_true,beq_iff_eq,not_and]
    intro _ hex; omega]
  rfl
theorem matZT_eq_matL0 (Q:Program) (lay:Lay) {o:ℕ} (ho:o < 4) (z:ℕ→FK) (x:ℕ) :
    matZT Q lay o z x=Inl.matL (entsE0 Q lay) o z x:=by
  unfold matZT Inl.matL entsE0
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun e _ ↦ ?_
  by_cases h:e.o=o
  · simp [h,ho]
  · simp [h]
theorem matZT_eq_matL (Q:Program) (lay:Lay) {o:ℕ} (ho:o < 4) (z:ℕ→FK) (x:ℕ) :
    matZT Q lay o z x=Inl.matL (entsR Q lay) o z x:=by
  rw [matZT_eq_matL0 Q lay ho,Inl.matL_perm (entsR_perm Q lay).symm]
theorem relE0_eq_relL (Q:Program) (lay:Lay) (z:ℕ→FK) (x:ℕ) :
    relE0 Q lay z x=Inl.relL (entsR Q lay) z x:=by
  simp only [relE0,Inl.relL,matZT_eq_matL Q lay (by norm_num:0 < 4),matZT_eq_matL Q lay (by norm_num:1 < 4),
    matZT_eq_matL Q lay (by norm_num:2 < 4),matZT_eq_matL Q lay (by norm_num:3 < 4)]
theorem wiringRelE0_extE {Q:Program} {lay:Lay} {z:ℕ→FK} (h:WiringRelE Q lay z) :
    WiringRelE0 Q lay (extE Q lay z):=fun x ↦ by
  rw [relE0_eq_relL]
  exact Inl.relL_extendE (entsR Q lay) (ysrcL lay.yregs) lay.inl z h x
theorem extE_of_ne_com (Q:Program) (lay:Lay) (z:ℕ→FK) {y:ℕ} (hy:ysrcL lay.yregs y≠some .com) :
    extE Q lay z y=z y :=
  Inl.extendE_of_ne_com _ _ _ z hy
theorem TInst6.zX_eq_zOf (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK) (qm:Column L.nuMain)
    (qr:Column L.nuRec) {y:ℕ} (hy:Ti.src? y≠some .com):Ti.zX L pw qm qr y=Ti.zOf L pw qm qr y :=
  extE_of_ne_com Ti.Q Ti.lay _ hy
theorem TInst6.zX_one (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK) (qm:Column L.nuMain)
    (qr:Column L.nuRec) (hok:Ti.Ok):Ti.zX L pw qm qr Ti.lay.one=1:=by
  rw [Ti.zX_eq_zOf L pw qm qr (by rw [hok.2]; simp)]
  unfold TInst6.zOf
  rw [hok.2]
theorem TInst6.wiringRelE0_zX (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK) (p:Column L.nuMain × Column L.nuRec)
    (hg:TGoodE Ti L pw p):WiringRelE0 Ti.Q Ti.lay (Ti.zX L pw p.1 p.2) :=
  wiringRelE0_extE hg
def deltaZE (Q:Program) (lay:Lay) (z:ℕ→FK) (x:ℕ):E2:=FE2.toE2 (relE Q lay z x)
theorem wiringRelE_of_zeroOn (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (z:ℕ→FK)
    (h:ZeroOnF (deltaZE Q lay z) [] xVars):WiringRelE Q lay z:=by
  rw [zeroOnF_nil] at h
  intro x
  by_cases hx:x < 2 ^ xVars
  · exact FE2.toE2_injective ((h x hx).trans FE2.toE2_zero.symm)
  · simp [relE,matZE_out Q lay hlay z hx]
theorem entsT_o_noE3 (Q:Program) (lay:Lay) (h:NoE3 Q lay) : ∀ e∈entsT Q lay,e.o < 4:=by
  intro e he
  obtain ⟨e₀,he₀,hs⟩:=List.mem_flatMap.mp he
  obtain ⟨j,hj,hje⟩:=List.mem_filterMap.mp hs
  have hj3:j < 3:=List.mem_range.mp hj
  obtain ⟨h1,h2⟩:=h e₀ he₀
  split at hje
  · exact absurd hje (by simp)
  · rename_i hne
    rw [Option.some.injEq] at hje
    rw [← hje]
    dsimp only
    have hj0:j=0:=by
      rcases (by omega:j=0∨j=1∨j=2) with rfl | rfl | rfl
      · rfl
      · exact absurd (by simp [feCoord,h1]) hne
      · exact absurd (by simp [feCoord,h2]) hne
    subst hj0
    omega
theorem matZT_hi (Q:Program) (lay:Lay) (h:NoE3 Q lay) (z:ℕ→FK) (x:ℕ) {o:ℕ} (ho:4≤o) :
    matZT Q lay o z x=0:=by
  unfold matZT
  rw [List.filter_eq_nil_iff.mpr fun e he ↦ by
    have:=entsT_o_noE3 Q lay h e he
    simp only [Bool.and_eq_true,beq_iff_eq,not_and]
    intro heo; omega]
  rfl
theorem wiringRelE0_iff {Q:Program} {lay:Lay} {z:ℕ→FK} (_hlay:lay.Ok Q) (h:NoE3 Q lay) :
    WiringRelE0 Q lay z↔WiringRelT Q lay z:=by
  have hz : ∀ x o,4≤o→matZT Q lay o z x=0:=fun x o ho ↦ matZT_hi Q lay h z x ho
  have h0 : ∀ x,relT Q lay z x 0=relE0 Q lay z x:=fun x ↦ by
    simp [relT,mulY3,relE0,hz]
  constructor
  · intro hE x k hk
    rcases (by omega:k=0∨k=1∨k=2) with rfl | rfl | rfl
    · rw [h0]; exact hE x
    · simp [relT,mulY3,hz]
    · simp [relT,mulY3,hz]
  · intro hT x
    rw [← h0]; exact hT x 0 (by norm_num)
def colE (Q:Program) (lay:Lay) (z:ℕ→FK) (j x:ℕ):E2 :=
  if j=0 then FE2.toE2 (matZE Q lay 0 z x)
  else if j=1 then FE2.toE2 (matZE Q lay 1 z x)
  else FE2.toE2 (matZE Q lay 2 z x + matZE Q lay 3 z x)
def mleXE (pt:List E2) (f:ℕ→E2):E2 := ∑ w∈range (2 ^ pt.length),eqAtF pt w * f w
def vals3 (Q:Program) (lay:Lay) (z:ℕ→FK) (pt:List E2):List E2 :=
  [mleXE pt (colE Q lay z 0),mleXE pt (colE Q lay z 1),mleXE pt (colE Q lay z 2)]
def zfinE (v:List E2):E2:=v.getD 0 0 * v.getD 1 0 + v.getD 2 0
def zeroGE (Q:Program) (lay:Lay) (z:ℕ→FK) (pt:List E2):E2:=zfinE (vals3 Q lay z pt)
theorem polyLEF_mleXE (pre post:List E2) (f:ℕ→E2):PolyLEF 1 fun x ↦ mleXE (pre ++ x :: post) f :=
  (polyLEF_mle pre post (2 ^ (pre.length + post.length + 1)) f).congr fun x ↦ by
    rw [mleXE,List.length_append,List.length_cons,Nat.add_assoc]
theorem polyLEF_zeroGE (Q:Program) (lay:Lay) (z:ℕ→FK) (pre post:List E2) :
    PolyLEF 2 fun x ↦ zeroGE Q lay z (pre ++ x :: post) :=
  PolyLEF.add (PolyLEF.mul (polyLEF_mleXE pre post _) (polyLEF_mleXE pre post _))
    ((polyLEF_mleXE pre post _).mono (by norm_num))
theorem mleXE_bits {u:ℕ} (hu:u < 2 ^ xVars) (f:ℕ→E2):mleXE (bitsF u xVars) f=f u:=by
  rw [mleXE,bitsF_length]
  exact sum_eqAtF_bitsF hu f
theorem zeroGE_bits (Q:Program) (lay:Lay) (z:ℕ→FK) {u:ℕ} (hu:u < 2 ^ xVars) :
    zeroGE Q lay z (bitsF u xVars)=deltaZE Q lay z u:=by
  simp only [zeroGE,zfinE,vals3,List.getD_cons_zero,List.getD_cons_succ,mleXE_bits hu,colE,deltaZE,
    relE,FE2.toE2_add,FE2.fe2_mul_eq]
  simp
theorem zeroGE_cube (Q:Program) (lay:Lay) (z:ℕ→FK) {τ:List E2} (hτ:τ.length=xVars) :
    eqCubeSumF τ xVars (zeroGE Q lay z) []=foldTF (deltaZE Q lay z) τ 0:=by
  rw [eqCubeSumF_nil,foldTF,hτ]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [zeroGE_bits Q lay z (Finset.mem_range.mp hu),mul_zero,add_zero]
section Phase
variable {β:Type} [Finite β] {C:List Ev→Set β} {L₀:ℕ} {εmax T:ℝ≥0∞}
variable (Q:Program) (lay:Lay) (zq:β→ℕ→FK) (R:β→Prop)
noncomputable def zeroSpecE (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀)
    (hτ:(L₀:ℝ≥0∞) * errG gTau 1 + 0≤εmax) (hz:(L₀:ℝ≥0∞) * errG gZero 2 + 0≤εmax) (hT:T≤εmax) :
    Spec zeroProgE (Doomed C (fun q ↦ ZeroOnF (deltaZE Q lay (zq q)) [] xVars∧R q))
      (fun r h ↦ r.1.length=xVars∧r.2.length=3 ∧
        Doomed C (fun q ↦ r.2=vals3 Q lay (zq q) r.1∧R q) h) εmax 0 T:=by
  unfold zeroProgE
  refine (zeroSpecE2 (T:=0) hst hcard (g:=gTau) (by norm_num) (fun q ↦ deltaZE Q lay (zq q)) R
    (n:=xVars) (m:=xVars - 1) (by norm_num) hτ).bind' fun τ ↦ ?_
  exact if hτl:τ.length=xVars then
    ((eqSumcheckGSpec (T:=0) hst hcard R (Fm:=fun q acc ↦ eqCubeSumF τ xVars (zeroGE Q lay (zq q)) acc)
        (eqCubeSumF_eqFamily τ xVars 2 hτl _ fun q pre post ↦ polyLEF_zeroGE Q lay (zq q) pre post)
        (count:=3) (by norm_num) (by norm_num) (g:=gZero) (by norm_num) hz τ [] 0 (by simp)).mono
      (fun _ hp ↦ Doomed.mono hp.2 fun q hq ↦ ⟨fun v hv ↦ by
          rw [hτl,Nat.sub_self,pow_zero,Nat.lt_one_iff] at hv
          rw [hv,← zeroGE_cube Q lay (zq q) hτl]
          exact hq.1.symm,hq.2⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl zero_le).bind' fun rf ↦
    if hrf:rf.1.length=xVars then
      ((e2ReadsSpec hst (fun q ↦ rf.2=eqCubeSumF τ xVars (zeroGE Q lay (zq q)) ([] ++ rf.1)∧R q)
          hT 2).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl zero_le le_rfl).bind' fun v ↦
        (Spec.require (Pre:=fun h ↦ v.length=3∧Doomed C (fun q ↦
            rf.2=eqCubeSumF τ xVars (zeroGE Q lay (zq q)) ([] ++ rf.1)∧R q) h)
          (Post:=fun _ h ↦ v.length=3∧Doomed C (fun q ↦ v=vals3 Q lay (zq q) rf.1∧R q) h)
          fun _ hp hc ↦ ⟨hp.1,Doomed.mono hp.2 fun q hq ↦ ⟨by
            rw [List.nil_append,eqCubeSumF_full _ _ _ hrf hτl,hc,zeroGE,hq.1]; rfl,hq.2⟩⟩).bind' fun _ ↦
          (Spec.ret (Post:=fun r h ↦ r.1.length=xVars∧r.2.length=3 ∧
              Doomed C (fun q ↦ r.2=vals3 Q lay (zq q) r.1∧R q) h) (rf.1,v)).mono
            (fun _ hp ↦ ⟨hrf,hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hrf (hp.1.trans (by simp [hτl]))) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hτl (hp.1.trans (by norm_num))) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
end Phase
end Lvm6.Ty
end
section
set_option autoImplicit false
namespace Lvm6.Ty
open Lvm (FE2 FK)
open Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Finset
open Lvm6.Mb (ClaimE BClaimG eqAboveG kG)
section Gen
variable {M:Type} [AddCommMonoid M]
theorem listRange_sumW (n:ℕ) (f:ℕ→M):((List.range n).map f).sum = ∑ i∈range n,f i:=by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp
theorem sum_list_swapW {α ι:Type} (s:Finset ι) (l:List α) (F:α→ι→M) :
    ∑ u∈s,(l.map fun a ↦ F a u).sum=(l.map fun a ↦ ∑ u∈s,F a u).sum:=by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]
theorem sum_regionsW (N:ℕ) : ∀ (L:List YReg),L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log≤r'.base) →
    (∀ r∈L,r.base + 2 ^ r.log≤N) → ∀ (f:ℕ→M),(∀ y,(∀ reg∈L,¬ reg.Has y)→f y=0) →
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
        ext y; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,YReg.Has]; omega
      rw [hset,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    have h2:=sum_regionsW N rs (List.Pairwise.of_cons hP) (fun x hx ↦ hN x (List.mem_cons_of_mem _ hx))
      (fun y ↦ if r.Has y then 0 else f y) (fun y hy ↦ by
        split_ifs with hr
        · rfl
        · exact hf y fun reg hreg ↦ by
            rcases List.mem_cons.mp hreg with rfl | hreg
            · exact hr
            · exact hy reg hreg)
    rw [hsplit,h1,h2,List.map_cons,List.sum_cons]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
    have hle:=List.rel_of_pairwise_cons hP hreg
    rw [ite_eq_right (by simp only [YReg.Has]; omega)]
variable (Ti:TInst6)
theorem regSumW_sources (f:ℕ→M) :
    regSumW Ti (· == .com) f + regSumW Ti (· == .sflat) f + regSumW Ti (· == .sigma) f +
        regSumW Ti (· == .ks) f + (regSumW Ti (· == .pub) f + regSumW Ti (· == .qlt) f +
          regSumW Ti (· == .one) f) =
      (Ti.lay.yregs.map fun reg ↦ ∑ i∈range (2 ^ reg.log),f (reg.base + i)).sum:=by
  unfold regSumW
  generalize Ti.lay.yregs=L
  induction L with
  | nil => simp
  | cons reg L ih =>
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    rw [← ih,listRange_sumW]
    cases reg.src <;> simp <;> abel
theorem regSumW_congr (S:YSrc→Bool) {f g:ℕ→M}
    (h : ∀ reg∈Ti.lay.yregs,S reg.src=true → ∀ i < 2 ^ reg.log,f (reg.base + i)=g (reg.base + i)) :
    regSumW Ti S f=regSumW Ti S g:=by
  unfold regSumW
  refine congrArg List.sum (List.map_congr_left fun reg hreg ↦ ?_)
  split_ifs with hS
  · refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [h reg hreg hS i (List.mem_range.mp hi)]
  · rfl
theorem sum_regSumW {ι:Type} (S:YSrc→Bool) (s:Finset ι) (G:ι→ℕ→M) :
    ∑ u∈s,regSumW Ti S (G u)=regSumW Ti S fun y ↦ ∑ u∈s,G u y:=by
  unfold regSumW
  rw [sum_list_swapW]
  refine congrArg List.sum (List.map_congr_left fun reg _ ↦ ?_)
  split_ifs
  · exact sum_list_swapW s _ _
  · exact Finset.sum_const_zero
end Gen
theorem regSumW_mul {R:Type} [CommSemiring R] (Ti:TInst6) (S:YSrc→Bool) (f:ℕ→R) (c:R) :
    regSumW Ti S f * c=regSumW Ti S fun y ↦ f y * c:=by
  unfold regSumW
  rw [← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun reg _ ↦ ?_)
  split_ifs
  · rw [← List.sum_map_mul_right]
  · exact zero_mul c
theorem polyLEF_listSumE {F:Type} [Field F] {α:Type} (d:ℕ) (l:List α) (G:α→F→F)
    (h : ∀ a∈l,PolyLEF d (G a)):PolyLEF d fun x ↦ (l.map fun a ↦ G a x).sum:=by
  induction l with
  | nil => exact (PolyLEF.const d 0).congr fun _ ↦ rfl
  | cons a l ih =>
    exact (PolyLEF.add (h a (List.mem_cons_self ..))
      (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))).congr fun _ ↦ rfl
section Inst
variable (Ti:TInst6) (L:Lvm.M3.Lay)
theorem src?_eq (y:ℕ):Ti.src? y=ysrcL Ti.lay.yregs y:=rfl
theorem yregs_pairwise (hTi:Ti.Ok) :
    Ti.lay.yregs.Pairwise (fun r r' ↦ r.base + 2 ^ r.log≤r'.base) ∧
      ∀ r∈Ti.lay.yregs,r.base + 2 ^ r.log≤2 ^ yVars:=by
  have h:=hTi.1
  unfold Lay.Ok Lay.okB at h
  simp only [Bool.and_eq_true] at h
  exact yregsSorted_pairwise _ h.1.1.1.1.2
theorem src?_mem (hTi:Ti.Ok) {reg:YReg} (hreg:reg∈Ti.lay.yregs) {i:ℕ} (hi:i < 2 ^ reg.log) :
    Ti.src? (reg.base + i)=some reg.src :=
  ysrcL_of_mem (yregs_pairwise Ti hTi).1 hreg hi
theorem comCell_of_lt (qm:Column L.nuMain) (qr:Column L.nuRec) (rec:Bool) {n:ℕ}
    (hn:n < 2 ^ (if rec then L.nuRec else L.nuMain)) :
    TInst6.comCell L qm qr rec n=if rec then qr.values.getD n 0 else qm.values.getD n 0:=by
  cases rec
  · simp only [Bool.false_eq_true,ite_false] at hn ⊢
    simp [TInst6.comCell,hn,Vector.getD,Array.getD]
  · simp only [ite_true] at hn ⊢
    simp [TInst6.comCell,hn,Vector.getD,Array.getD]
end Inst
def zwE (z:ℕ→FK) (y:ℕ):E2:=kG (z y)
def mleYE (pt:List E2) (f:ℕ→E2):E2 := ∑ y∈range (2 ^ pt.length),eqAtF pt y * f y
theorem kG_ofBF64 (b:K):kG (FK.ofBF64 b)=algebraMap K E2 b:=by
  rw [kG,Lvm.FE2.toE2_ofK,FK.toBF64_ofBF64]; rfl
theorem kG_zero:kG 0=0:=by
  rw [kG,Lvm.FE2.toE2_ofK,FK.toBF64_zero,Lvm.Quad.C_eq_algebraMap,map_zero]
theorem kG_one:kG 1=1:=by
  rw [kG,Lvm.FE2.toE2_ofK,FK.toBF64_one,Lvm.Quad.C_eq_algebraMap,map_one]
theorem holds_regClaimE (Ti:TInst6) (μ:ℕ) (s:YSrc) (w:ℕ→ℕ) (r:List E2) (v:E2) (q:Column μ)
    (hw : ∀ reg∈Ti.lay.yregs,reg.src=s → ∀ i < 2 ^ reg.log,w (reg.base + i) < 2 ^ μ) :
    ClaimE.Holds μ (regClaimE Ti s w r v) q ↔
      regSumT Ti (fun s' ↦ s' == s) (fun y ↦ algebraMap K E2 (q.values.getD (w y) 0)) r=v:=by
  unfold ClaimE.Holds regClaimE
  refine Eq.congr_left ?_
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ regSumT Ti (fun s' ↦ s' == s) (fun y ↦ eqAtF (bitsF x μ) (w y)) r *
    algebraMap K E2 (q.values.getD x 0)) (2 ^ μ)]
  simp only [regSumT,regSumW_mul]
  rw [sum_regSumW]
  refine regSumW_congr Ti _ fun reg hreg hS i hi ↦ ?_
  have hwl:=hw reg hreg (by simpa using hS) i hi
  rw [Finset.sum_eq_single (w (reg.base + i))]
  · rw [eqAtF_bitsF_lt hwl hwl,ite_eq_left rfl,mul_one]
  · intro u hu hne
    rw [eqAtF_bitsF_lt (Finset.mem_range.mp hu) hwl,ite_eq_right (Ne.symm hne),mul_zero,zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hwl) h
section Facts
variable (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK)
theorem mleZ_zOfE (hTi:Ti.Ok) (qm:Column L.nuMain) (qr:Column L.nuRec) {ry:List E2}
    (hry:ry.length=yVars) :
    mleYE ry (zwE (Ti.zOf L pw qm qr)) =
      regSumT Ti (· == .com) (zwE (Ti.zOf L pw qm qr)) ry + regSumT Ti (· == .sflat) (zwE (Ti.zOf L pw qm qr)) ry +
        regSumT Ti (· == .sigma) (zwE (Ti.zOf L pw qm qr)) ry + regSumT Ti (· == .ks) (zwE (Ti.zOf L pw qm qr)) ry +
          virtE Ti pw ry:=by
  obtain ⟨hP,hfit⟩:=yregs_pairwise Ti hTi
  rw [mleYE,hry]
  rw [sum_regionsW (2 ^ yVars) _ hP hfit (fun y ↦ eqAtF ry y * zwE (Ti.zOf L pw qm qr) y) (fun y hy ↦ by
    simp only [zwE,TInst6.zOf,src?_eq,ysrcL_none hy,kG_zero,mul_zero])]
  rw [← regSumW_sources Ti fun y ↦ eqAtF ry y * zwE (Ti.zOf L pw qm qr) y]
  have hc : ∀ (s:YSrc) (f:ℕ→E2),(∀ y,Ti.src? y=some s→f y=zwE (Ti.zOf L pw qm qr) y) →
      regSumT Ti (· == s) f ry=regSumW Ti (· == s) (fun y ↦ eqAtF ry y * zwE (Ti.zOf L pw qm qr) y) :=
    fun s f hf ↦ regSumW_congr Ti (· == s) fun reg hreg hS i hi ↦ by
      rw [hf _ (by rw [src?_mem Ti hTi hreg hi]; simpa using hS)]
  have hv:virtE Ti pw ry =
      regSumW Ti (· == .pub) (fun y ↦ eqAtF ry y * zwE (Ti.zOf L pw qm qr) y) +
        regSumW Ti (· == .qlt) (fun y ↦ eqAtF ry y * zwE (Ti.zOf L pw qm qr) y) +
          regSumW Ti (· == .one) (fun y ↦ eqAtF ry y * zwE (Ti.zOf L pw qm qr) y):=by
    unfold virtE
    rw [hc .pub _ fun y hy ↦ by simp only [zwE,TInst6.zOf,hy],
      hc .qlt _ fun y hy ↦ by simp only [zwE,TInst6.zOf,hy],
      hc .one _ fun y hy ↦ by simp only [zwE,TInst6.zOf,hy,kG_one]]
  rw [hv]
  rfl
theorem holds_regTrueE (hTi:Ti.Ok) {μ:ℕ} (s:YSrc) (w:ℕ→ℕ) (q:Column μ) (z:ℕ→FK) (ry:List E2)
    (v:E2) (hz : ∀ y,Ti.src? y=some s→w y < 2 ^ μ∧zwE z y=algebraMap K E2 (q.values.getD (w y) 0)) :
    ClaimE.Holds μ (regClaimE Ti s w ry v) q↔regSumT Ti (· == s) (zwE z) ry=v:=by
  have hm : ∀ reg∈Ti.lay.yregs,reg.src=s → ∀ i < 2 ^ reg.log,Ti.src? (reg.base + i)=some s :=
    fun reg hreg hS i hi ↦ by rw [src?_mem Ti hTi hreg hi,hS]
  rw [holds_regClaimE Ti μ s w ry v q fun reg hreg hS i hi ↦ (hz _ (hm reg hreg hS i hi)).1]
  refine Eq.congr_left (regSumW_congr Ti _ fun reg hreg hS i hi ↦ ?_)
  rw [(hz _ (hm reg hreg (by simpa using hS) i hi)).2]
theorem holds_comE (hTi:Ti.Ok) (hmaps:Ti.MapsFit L) (qm:Column L.nuMain) (qr:Column L.nuRec)
    (ry:List E2) (v:E2) :
    ClaimE.Holds L.nuMain (regClaimE Ti .com Ti.comW ry v) qm ↔
      regSumT Ti (· == .com) (zwE (Ti.zOf L pw qm qr)) ry=v :=
  holds_regTrueE Ti hTi .com Ti.comW qm _ ry v fun y hy ↦ by
    have hb:Ti.comW y < 2 ^ L.nuMain:=by have:=hmaps y; simp only [hy] at this; exact this
    refine ⟨hb,?_⟩
    simp only [zwE,TInst6.zOf,hy,comCell_of_lt L qm qr false (by simpa using hb)]
    exact kG_ofBF64 _
theorem holds_ksE (hTi:Ti.Ok) (hmaps:Ti.MapsFit L) (qm:Column L.nuMain) (qr:Column L.nuRec)
    (ry:List E2) (v:E2) :
    ClaimE.Holds L.nuMain (regClaimE Ti .ks Ti.ksW ry v) qm ↔
      regSumT Ti (· == .ks) (zwE (Ti.zOf L pw qm qr)) ry=v :=
  holds_regTrueE Ti hTi .ks Ti.ksW qm _ ry v fun y hy ↦ by
    have hb:Ti.ksW y < 2 ^ L.nuMain:=by have:=hmaps y; simp only [hy] at this; exact this
    refine ⟨hb,?_⟩
    simp only [zwE,TInst6.zOf,hy,comCell_of_lt L qm qr false (by simpa using hb)]
    exact kG_ofBF64 _
theorem holds_sflatE (hTi:Ti.Ok) (hmaps:Ti.MapsFit L) (qm:Column L.nuMain) (qr:Column L.nuRec)
    (ry:List E2) (v:E2) :
    ClaimE.Holds L.nuRec (regClaimE Ti .sflat Ti.sflatW ry v) qr ↔
      regSumT Ti (· == .sflat) (zwE (Ti.zOf L pw qm qr)) ry=v :=
  holds_regTrueE Ti hTi .sflat Ti.sflatW qr _ ry v fun y hy ↦ by
    have hb:Ti.sflatW y < 2 ^ L.nuRec:=by have:=hmaps y; simp only [hy] at this; exact this
    refine ⟨hb,?_⟩
    simp only [zwE,TInst6.zOf,hy,comCell_of_lt L qm qr true (by simpa using hb)]
    exact kG_ofBF64 _
theorem holds_sigmaE (hTi:Ti.Ok) (hmaps:Ti.MapsFit L) (qm:Column L.nuMain) (qr:Column L.nuRec)
    (ry:List E2) (v:E2) :
    ClaimE.Holds L.nuRec (regClaimE Ti .sigma Ti.sigmaW ry v) qr ↔
      regSumT Ti (· == .sigma) (zwE (Ti.zOf L pw qm qr)) ry=v :=
  holds_regTrueE Ti hTi .sigma Ti.sigmaW qr _ ry v fun y hy ↦ by
    have hb:Ti.sigmaW y < 2 ^ L.nuRec:=by have:=hmaps y; simp only [hy] at this; exact this
    refine ⟨hb,?_⟩
    simp only [zwE,TInst6.zOf,hy,comCell_of_lt L qm qr true (by simpa using hb)]
    exact kG_ofBF64 _
end Facts
end Lvm6.Ty
end
section
set_option autoImplicit false
namespace Lvm6.Ty
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.Acc LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Polynomial Finset
open scoped ENNReal
theorem lineE_zero : ∀ (a b:List E2),a.length=b.length→lineE a b 0=a
  | [],_,_ => rfl
  | _ :: _,[],h => by simp at h
  | x :: a,v :: b,h => by
    have ih:=lineE_zero a b (by simpa using h)
    simp only [lineE,List.zipWith_cons_cons,zero_mul,add_zero] at ih ⊢
    rw [ih]
theorem lineE_one : ∀ (a b:List E2),a.length=b.length→lineE a b 1=b
  | [],[],_ => rfl
  | [],_ :: _,h => by simp at h
  | _ :: _,[],h => by simp at h
  | x :: a,v :: b,h => by
    have ih:=lineE_one a b (by simpa using h)
    simp only [lineE,List.zipWith_cons_cons,one_mul] at ih ⊢
    rw [ih,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
theorem hEvalE_cons (c:E2) (hs:List E2) (t:E2):hEvalE (c :: hs) t=c + t * hEvalE hs t:=rfl
noncomputable def hPolyE (hs:List E2):E2[X]:=hs.foldr (fun c acc ↦ C c + X * acc) 0
theorem eval_hPolyE (hs:List E2) (t:E2):(hPolyE hs).eval t=hEvalE hs t:=by
  induction hs with
  | nil => simp [hPolyE,hEvalE]
  | cons c hs ih =>
    simp only [hPolyE,List.foldr_cons,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_X] at ih ⊢
    rw [ih]; rfl
theorem natDegree_hPolyE : ∀ (hs:List E2) (n:ℕ),hs.length≤n + 1→(hPolyE hs).natDegree≤n
  | [],_,_ => by simp [hPolyE]
  | c :: hs,n,h => by
    simp only [hPolyE,List.foldr_cons]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    rcases hs with _ | ⟨c',hs'⟩
    · simp
    · have hn:1≤n:=by simp at h; (clear * - n hs' h; omega)
      refine (natDegree_mul_le).trans ?_
      have:=natDegree_hPolyE (c' :: hs') (n - 1) (by simp at h ⊢; (clear * - hs' n hn h; omega))
      have hX:(X:E2[X]).natDegree≤1:=natDegree_X_le
      simp only [hPolyE] at this
      (clear * - c' hs' n c hn this hX; omega)
noncomputable def eqPolyE:List E2→List E2→ℕ→E2[X]
  | x :: a,v :: b,w =>
    (if w % 2=1 then C x + X * C (x + v) else 1 + (C x + X * C (x + v))) * eqPolyE a b (w / 2)
  | _,_,_ => 1
theorem eval_eqPolyE : ∀ (a b:List E2) (w:ℕ) (t:E2),
    (eqPolyE a b w).eval t=eqAtF (lineE a b t) w
  | [],_,_,_ => by simp [eqPolyE,lineE]
  | _ :: _,[],_,_ => by simp [eqPolyE,lineE]
  | x :: a,v :: b,w,t => by
    simp only [eqPolyE,lineE,List.zipWith_cons_cons,eval_mul,eqAtF_succ]
    rw [← lineE,← eval_eqPolyE a b (w / 2) t]
    split_ifs <;> simp
theorem natDegree_eqPolyE : ∀ (a b:List E2) (w:ℕ),(eqPolyE a b w).natDegree≤a.length
  | [],_,_ => by simp [eqPolyE]
  | _ :: _,[],_ => by simp [eqPolyE]
  | x :: a,v :: b,w => by
    simp only [eqPolyE,List.length_cons]
    have ha:=natDegree_eqPolyE a b (w / 2)
    have hl:(C x + X * C (x + v):E2[X]).natDegree≤1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by
        have:=natDegree_X_le (R:=E2); simp only [natDegree_C]; (clear * - this; omega))))
    split_ifs
    · exact (natDegree_mul_le).trans (by (clear * - x v a b w ha hl; omega))
    · refine (natDegree_mul_le).trans ?_
      have:(1 + (C x + X * C (x + v)):E2[X]).natDegree≤1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) hl)
      (clear * - x v a b w ha this; omega)
theorem lineDeg_sparseE (es:List (ℕ × E2)) (a b:List E2) :
    ∃ g:E2[X],g.natDegree≤a.length ∧
      ∀ t,g.eval t=(es.map fun p ↦ p.2 * eqAtF (lineE a b t) p.1).sum:=by
  induction es with
  | nil => exact ⟨0,by simp,fun t ↦ by simp⟩
  | cons p es ih =>
    obtain ⟨g,hg,hgv⟩:=ih
    refine ⟨C p.2 * eqPolyE a b p.1 + g,?_,fun t ↦ ?_⟩
    · exact (natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans (natDegree_eqPolyE a b p.1)) hg)
    · rw [eval_add,eval_mul,eval_C,eval_eqPolyE,hgv,List.map_cons,List.sum_cons]
theorem toE2_ofE2E (y:E2):FE2.toE2 (ofE2 y)=y:=rfl
theorem toE2_eqWE : ∀ (l:List E2) (w:ℕ),FE2.toE2 (eqWT (l.map ofE2) w)=eqAtF l w
  | [],_ => by simp [eqWT,eqAtF]
  | r :: l,w => by
    simp only [List.map_cons,eqWT,eqAtF_succ,FE2.fe2_mul_eq,toE2_eqWE l]
    split_ifs
    · rw [toE2_ofE2E]
    · rw [FE2.toE2_add,FE2.toE2_one,toE2_ofE2E]
theorem toE2_foldrE {α:Type} (l:List α) (g:α→FE2) :
    FE2.toE2 (l.foldr (fun e acc ↦ g e + acc) 0)=(l.map fun e ↦ FE2.toE2 (g e)).sum:=by
  induction l with
  | nil => simp
  | cons e l ih => rw [List.foldr_cons,FE2.toE2_add,ih,List.map_cons,List.sum_cons]
theorem phiQE_eq_sum (Q:Program) (lay:Lay) (pt:List E2) :
    PhiQE Q lay pt=((entsE Q lay).map fun e ↦ FE2.toE2 e.c * eqAtF pt (EntT.idxE e)).sum:=by
  unfold PhiQE PhiQFE
  rw [toE2_foldrE]
  exact congrArg List.sum (List.map_congr_left fun e _ ↦ by rw [FE2.fe2_mul_eq,toE2_eqWE])
def matMleE (Q:Program) (lay:Lay) (o:ℕ) (rxy:List E2):E2 :=
  (((entsE Q lay).filter fun e ↦ e.o == o).map fun e ↦ FE2.toE2 e.c * eqAtF rxy (e.x + 2 ^ xVars * e.y)).sum
theorem sum_sel_filterE (g:ℕ→E2) (f:EntT→E2) :
    ∀ l:List EntT,(∀ e∈l,e.o < 4) →
      ∑ w∈range (2 ^ selBitsE),g w * ((l.filter fun e ↦ e.o == w).map f).sum =
        (l.map fun e ↦ g e.o * f e).sum
  | [],_ => by simp
  | e :: l,hl => by
    have ih:=sum_sel_filterE g f l fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')
    have he:e.o < 2 ^ selBitsE:=hl e (List.mem_cons_self ..)
    rw [List.map_cons,List.sum_cons,← ih]
    rw [Finset.sum_congr rfl fun w _ ↦ show g w * ((((e :: l).filter fun e ↦ e.o == w)).map f).sum =
        (if e.o=w then g e.o * f e else 0) + g w * ((l.filter fun e ↦ e.o == w).map f).sum by
      by_cases h:e.o=w
      · subst h; simp [mul_add]
      · simp [h]]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr he)]
def deltaE (Q:Program) (lay:Lay) (vs rxy:List E2) (o:ℕ):E2:=vs.getD o 0 - matMleE Q lay o rxy
def AccGoodE (yIn:E2) (a:List E2) (Q:Program) (lay:Lay) (vs rxy:List E2):Prop :=
  PhiQE Q lay a=yIn ∧ ∀ w < 2 ^ selBitsE,deltaE Q lay vs rxy w=0
theorem yOwnE_eq (vs κ:List E2) (hvs:vs.length=4) (hκ:κ.length=selBitsE) :
    yOwnE vs κ = ∑ w∈range (2 ^ selBitsE),eqAtF κ w * vs.getD w 0:=by
  have hn:vs.length≤2 ^ κ.length:=by rw [hvs,hκ]; norm_num
  have hk:(eqKernelF κ).take vs.length=eqKernelF κ:=by
    rw [List.take_of_length_le]
    rw [eqKernelF_length,hκ,hvs]; norm_num
  unfold yOwnE
  rw [← hk,dot_eqKernelF κ vs hn,hvs]
  rfl
theorem phiQE_fold (Q:Program) (lay:Lay) (rxy vs:List E2) (hvs:vs.length=4) (κ:List E2)
    (hκ:κ.length=selBitsE) :
    yOwnE vs κ - PhiQE Q lay (κ ++ rxy) = ∑ w∈range (2 ^ selBitsE),eqAtF κ w * deltaE Q lay vs rxy w:=by
  have hphi:PhiQE Q lay (κ ++ rxy) = ∑ w∈range (2 ^ selBitsE),eqAtF κ w * matMleE Q lay w rxy:=by
    simp only [matMleE]
    rw [sum_sel_filterE (eqAtF κ) _ _ (entsE_o Q lay),phiQE_eq_sum]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have ho:=entsE_o Q lay e he
    rw [eqAtF_append,hκ,eqAtF_mod κ,hκ,Lvm6.Ty.EntT.idxE,
      show (e.o + 4 * (e.x + 2 ^ xVars * e.y)) % 2 ^ selBitsE=e.o by
        rw [show (2:ℕ) ^ selBitsE=4 from rfl]; (clear * - e ho; omega),
      show (e.o + 4 * (e.x + 2 ^ xVars * e.y)) / 2 ^ selBitsE=e.x + 2 ^ xVars * e.y by
        rw [show (2:ℕ) ^ selBitsE=4 from rfl]; (clear * - e ho; omega)]
    ring
  rw [yOwnE_eq vs κ hvs hκ,hphi,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [deltaE,mul_sub]
theorem lineDegE (Q:Program) (lay:Lay) (a b:List E2) (ha:a.length=phiVarsE) :
    ∃ g:E2[X],g.natDegree≤phiVarsE ∧ ∀ t,g.eval t=PhiQE Q lay (lineE a b t):=by
  obtain ⟨g,hg,hgv⟩:=lineDeg_sparseE ((entsE Q lay).map fun e ↦ (EntT.idxE e,FE2.toE2 e.c)) a b
  refine ⟨g,ha ▸ hg,fun t ↦ ?_⟩
  rw [hgv,phiQE_eq_sum,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e _ ↦ rfl)
theorem length_bOfE (κ rxy:List E2) (a:List E2) (ha:a.length=phiVarsE)
    (hr:rxy.length=xVars + yVars) (hκ:κ.length=selBitsE):a.length=(κ ++ rxy).length:=by
  rw [List.length_append,ha,hr,hκ]
  rfl
section Bad
variable {Q:Program} {lay:Lay} {yIn:E2} {a rxy vs:List E2} {εmax T:ℝ≥0∞}
def PassE (Q:Program) (lay:Lay) (yIn:E2) (a rxy vs κ hs:List E2) (t:E2):Prop :=
  hEvalE hs 0=yIn∧hEvalE hs 1=yOwnE vs κ∧hEvalE hs t=PhiQE Q lay (lineE a (κ ++ rxy) t)
def AliveKE (Q:Program) (lay:Lay) (yIn:E2) (a rxy vs κ:List E2) (_:Unit):Prop :=
  κ.length=selBitsE→ZeroOnF (deltaE Q lay vs rxy) κ selBitsE∧PhiQE Q lay a=yIn
def AliveHE (Q:Program) (lay:Lay) (yIn:E2) (a rxy vs κ hs:List E2) (q:Unit):Prop :=
  hs.length=phiVarsE + 1→AliveKE Q lay yIn a rxy vs κ q
theorem escape_tE (ha:a.length=phiVarsE) (hr:rxy.length=xVars + yVars) (hvs:vs.length=4)
    (κ hs:List E2) (q:Unit) (hq : ¬ AliveHE Q lay yIn a rxy vs κ hs q) :
    avgE (fun c ↦ indE (powOK gT c∧PassE Q lay yIn a rxy vs κ hs (e2OfE c)))≤errG gT phiVarsE:=by
  unfold AliveHE AliveKE at hq
  have hhs:hs.length=phiVarsE + 1:=not_imp.mp hq |>.1
  have hκ:κ.length=selBitsE:=not_imp.mp (not_imp.mp hq).2 |>.1
  have hd:=not_imp.mp (not_imp.mp hq).2 |>.2
  by_cases hp:hEvalE hs 0=yIn∧hEvalE hs 1=yOwnE vs κ
  · obtain ⟨g,hg,hgv⟩:=lineDegE Q lay a (κ ++ rxy) ha
    have hlen:=length_bOfE κ rxy a ha hr hκ
    have hne:hPolyE hs≠g:=by
      intro he
      have e0:=hgv 0
      have e1:=hgv 1
      rw [← he,eval_hPolyE,lineE_zero _ _ hlen] at e0
      rw [← he,eval_hPolyE,lineE_one _ _ hlen] at e1
      refine hd ⟨(zeroOnF_full _ hκ).mpr ?_,by rw [← e0,hp.1]⟩
      rw [← phiQE_fold Q lay rxy vs hvs κ hκ,← e1,hp.2,sub_self]
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1,?_⟩).trans
      (sampleG_escape (by norm_num) hne (natDegree_hPolyE hs phiVarsE hhs.le) hg)
    rw [eval_hPolyE,hgv]
    exact hc.2.2.2
  · refine (avgE_mono fun c ↦ indE_mono (q:=False) fun hc ↦ ?_).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
    exact hp ⟨hc.2.1,hc.2.2.1⟩
noncomputable def accBadSpecE (ha:a.length=phiVarsE) (hr:rxy.length=xVars + yVars)
    (hvs:vs.length=4) (hκ:errG gKappa 1≤εmax) (ht:errG gT phiVarsE + T≤εmax) :
    Spec (accProgE Q lay yIn a rxy vs) (fun _ ↦ ¬ AccGoodE yIn a Q lay vs rxy) (fun _ _ ↦ False)
      εmax 0 T :=
  ((zeroSpecE2 (C:=unitC) (L₀:=1) (T:=0) (εmax:=εmax) stable_unitC ncard_unitC (g:=gKappa)
      (by norm_num) (fun _ ↦ deltaE Q lay vs rxy) (fun _ ↦ PhiQE Q lay a=yIn)
      (n:=selBitsE) (m:=1) le_rfl (by rw [Nat.cast_one,one_mul,add_zero]; exact hκ)).bind' fun κ ↦
    ((e2ReadsSpec (T:=0) (εmax:=εmax) stable_unitC (AliveKE Q lay yIn a rxy vs κ) zero_le
        phiVarsE).mono
      (fun _ ⟨hl,hd⟩ ↦ Doomed.mono hd fun _ hk ↦ hk hl) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun hs ↦
      ((doomE2SampleSpec (T:=T) (εmax:=εmax) stable_unitC ncard_unitC (g:=gT)
          (AliveHE Q lay yIn a rxy vs κ hs) (fun t _ ↦ PassE Q lay yIn a rxy vs κ hs t)
          (errG gT phiVarsE) (escape_tE ha hr hvs κ hs)
          (by rw [Nat.cast_one,one_mul]; exact ht)).mono
        (fun _ ⟨hl,hd⟩ ↦ Doomed.mono hd fun _ hk ↦ hk hl) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
        fun t ↦
          Spec.require (Pre:=Doomed unitC fun _ ↦ PassE Q lay yIn a rxy vs κ hs t)
            (Post:=fun _ _ ↦ False)
            fun _ hd hc ↦ doomed_unitC.mp hd ⟨hc.1,hc.2.1,hc.2.2.symm⟩).mono
    (fun _ hg ↦ by
      rw [doomed_unitC]
      rintro ⟨hz,hΦ⟩
      exact hg ⟨hΦ,(zeroOnF_nil _ _).mp hz⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Bad
noncomputable def accSpecQE (Q:Program) (lay:Lay) {yIn:E2} (a rxy vs:List E2) (ha:a.length=phiVarsE)
    (hr:rxy.length=xVars + yVars) (hvs:vs.length=4)
    (M:List Ev→Prop) (hM : ∀ h₀ l,(accProgE Q lay yIn a rxy vs).Reach h₀ l→M h₀→M (h₀ ++ l))
    {εmax:ℝ≥0∞} (hκ:errG gKappa 1≤εmax) (ht:errG gT phiVarsE≤εmax) :
    Spec (accProgE Q lay yIn a rxy vs) (fun h ↦ ¬ AccGoodE yIn a Q lay vs rxy∨M h)
      (fun _ h ↦ M h) εmax 0 0 :=
  ((accBadSpecE (T:=0) ha hr hvs hκ (by rw [add_zero]; exact ht)).orStable hM zero_le).mono (fun _ h ↦ h)
    (fun _ _ h ↦ h) le_rfl (max_le zero_le le_rfl) le_rfl
end Lvm6.Ty
end
section
set_option autoImplicit false
namespace Lvm6.Ty
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Verifier
open Polynomial Finset
open scoped ENNReal
def kE (o:ℕ):ℕ:=if o=0 then 0 else if o=1 then 1 else 2
def inOE (k o:ℕ):Prop:=(k=0∧o=0)∨(k=1∧o=1)∨(k=2∧(o=2∨o=3))
instance (k o:ℕ):Decidable (inOE k o):=by unfold inOE; infer_instance
theorem sum_inOE (γ:E2) {o:ℕ} (ho:o < 4) :
    ∑ k∈range 3,(if inOE k o then γ ^ k else 0)=γ ^ kE o:=by
  interval_cases o <;> simp [inOE,kE]
theorem toE2_foldr_filterE (l:List EntT) (p:EntT→Bool) (g:EntT→FE2) :
    FE2.toE2 ((l.filter p).foldr (fun e acc ↦ g e + acc) 0) =
      (l.map fun e ↦ if p e then FE2.toE2 (g e) else 0).sum:=by
  induction l with
  | nil => simp
  | cons e l ih =>
    by_cases hp:p e
    · simp [hp,FE2.toE2_add,ih]
    · simp [hp,ih]
theorem sum_map_filter_of {α:Type} (l:List α) (p:α→Bool) (F:α→E2)
    (h : ∀ e∈l,p e=false→F e=0):((l.filter p).map F).sum=(l.map F).sum:=by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih':=ih fun e he ↦ h e (List.mem_cons_of_mem _ he)
    by_cases hp:p a
    · simp [hp,ih']
    · simp [hp,ih',h a List.mem_cons_self (by simpa using hp)]
theorem toE2_matZE (Q:Program) (lay:Lay) (z:ℕ→FK) {o:ℕ} (_ho:o < 4) (x:ℕ) :
    FE2.toE2 (matZE Q lay o z x)=((entsE Q lay).map fun e ↦
      if e.o=o∧e.x=x then FE2.toE2 e.c * zwE z e.y else 0).sum:=by
  unfold matZE Inl.matL
  rw [toE2_foldr_filterE]
  refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
  simp only [Bool.and_eq_true,beq_iff_eq,FE2.fe2_mul_eq,zwE,Lvm6.Mb.kG]
theorem colE_sum (Q:Program) (lay:Lay) (z:ℕ→FK) {k:ℕ} (hk:k < 3) (x:ℕ) :
    colE Q lay z k x=((entsE Q lay).map fun e ↦
      if inOE k e.o∧e.x=x then FE2.toE2 e.c * zwE z e.y else 0).sum:=by
  rcases (by omega:k=0∨k=1∨k=2) with rfl | rfl | rfl
  · rw [colE,ite_eq_left rfl,toE2_matZE Q lay z (by norm_num)]
    exact congrArg List.sum (List.map_congr_left fun e _ ↦ by simp [inOE])
  · rw [colE,ite_eq_right (by norm_num),ite_eq_left rfl,toE2_matZE Q lay z (by norm_num)]
    exact congrArg List.sum (List.map_congr_left fun e _ ↦ by simp [inOE])
  · rw [colE,ite_eq_right (by norm_num),ite_eq_right (by norm_num),FE2.toE2_add,toE2_matZE Q lay z (by norm_num),
      toE2_matZE Q lay z (by norm_num),← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
    by_cases h2:e.o=2
    · simp [inOE,h2]
    · by_cases h3:e.o=3
      · simp [inOE,h3]
      · simp [inOE,h2,h3]
theorem sum_slot_collapseE (l:List EntT) (N:ℕ) (hl : ∀ e∈l,e.x < N) (P:EntT→Prop) [DecidablePred P]
    (w:ℕ→E2) (f:EntT→E2) :
    ∑ x∈range N,w x * (l.map fun e ↦ if P e∧e.x=x then f e else 0).sum =
      (l.map fun e ↦ if P e then w e.x * f e else 0).sum:=by
  induction l with
  | nil => simp
  | cons e l ih =>
    have he:=hl e (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,
      ih fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')]
    congr 1
    by_cases hP:P e
    · simp only [hP,true_and,ite_true]
      rw [Finset.sum_eq_single e.x (fun b _ hb ↦ by rw [ite_eq_right (Ne.symm hb),mul_zero])
        (fun h ↦ absurd (Finset.mem_range.mpr he) h),ite_eq_left rfl]
    · simp [hP]
theorem mleXE_colE (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (z:ℕ→FK) {k:ℕ} (hk:k < 3)
    {rx:List E2} (hrx:rx.length=xVars) :
    mleXE rx (colE Q lay z k)=((entsE Q lay).map fun e ↦
      if inOE k e.o then eqAtF rx e.x * (FE2.toE2 e.c * zwE z e.y) else 0).sum:=by
  have hb : ∀ e∈entsE Q lay,e.x < 2 ^ rx.length:=fun e he ↦ hrx ▸ (entsE_fit Q lay hlay e he).2.1
  rw [mleXE,← sum_slot_collapseE _ _ hb (fun e ↦ inOE k e.o) _ _]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [colE_sum Q lay z hk x]
theorem sum_k_collapseE (l:List EntT) (hl : ∀ e∈l,e.o < 4) (γ:E2) (a:EntT→E2) :
    ∑ k∈range 3,γ ^ k * (l.map fun e ↦ if inOE k e.o then a e else 0).sum =
      (l.map fun e ↦ γ ^ kE e.o * a e).sum:=by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,
      ih fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')]
    congr 1
    rw [← sum_inOE γ (hl e (List.mem_cons_self ..)),Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
theorem sum_pos_collapseE {α:Type} (l:List α) (pos:α→ℕ) (N:ℕ) (hl : ∀ e∈l,pos e < N)
    (f:α→E2) : ∑ u∈range N,(l.map fun e ↦ if pos e=u then f e else 0).sum=(l.map f).sum:=by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,
      ih fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')]
    rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr (hl e (List.mem_cons_self ..)))]
theorem wBatchE_eq (γ:E2) (v:List E2):wBatchE γ v = ∑ k∈range 3,γ ^ k * v.getD k 0:=by
  simp [wBatchE,Finset.sum_range_succ]
theorem vals3_batch (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (z:ℕ→FK) (γ:E2) {rx:List E2}
    (hrx:rx.length=xVars) :
    wBatchE γ (vals3 Q lay z rx)=((entsE Q lay).map fun e ↦
      γ ^ kE e.o * (eqAtF rx e.x * (FE2.toE2 e.c * zwE z e.y))).sum:=by
  have hb:wBatchE γ (vals3 Q lay z rx) = ∑ k∈range 3,γ ^ k * mleXE rx (colE Q lay z k):=by
    simp [wBatchE,vals3,Finset.sum_range_succ]
  rw [hb,Finset.sum_congr rfl fun k hk ↦ by rw [mleXE_colE Q lay hlay z (Finset.mem_range.mp hk) hrx]]
  exact sum_k_collapseE _ (entsE_o Q lay) γ _
def wireME (Q:Program) (lay:Lay) (γ:E2) (rx pt:List E2):E2 :=
  ((entsE Q lay).map fun e ↦ γ ^ kE e.o * (FE2.toE2 e.c * eqAtF (rx ++ pt) (e.x + 2 ^ xVars * e.y))).sum
def wireGE (Q:Program) (lay:Lay) (z:ℕ→FK) (γ:E2) (rx pt:List E2):E2 :=
  wireME Q lay γ rx pt * mleYE pt (zwE z)
theorem polyLEF_wireME (Q:Program) (lay:Lay) (γ:E2) (rx pre post:List E2) :
    PolyLEF 1 fun x ↦ wireME Q lay γ rx (pre ++ x :: post):=by
  refine polyLEF_listSumE 1 _ _ fun e _ ↦ PolyLEF.const_mul (PolyLEF.const_mul ?_ _) _
  have:=polyLEF_eqAtF (rx ++ pre) post (e.x + 2 ^ xVars * e.y)
  simpa only [List.append_assoc] using this
theorem polyLEF_mleYE (pre post:List E2) (f:ℕ→E2):PolyLEF 1 fun x ↦ mleYE (pre ++ x :: post) f :=
  (polyLEF_mle pre post (2 ^ (pre.length + post.length + 1)) f).congr fun x ↦ by
    rw [mleYE,List.length_append,List.length_cons,Nat.add_assoc]
theorem polyLEF_wireGE (Q:Program) (lay:Lay) (z:ℕ→FK) (γ:E2) (rx pre post:List E2) :
    PolyLEF 2 fun x ↦ wireGE Q lay z γ rx (pre ++ x :: post) :=
  PolyLEF.mul (polyLEF_wireME Q lay γ rx pre post) (polyLEF_mleYE pre post (zwE z))
theorem wire_nil_genE (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (z:ℕ→FK) (γ:E2) {rx:List E2}
    (hrx:rx.length=xVars) (n:ℕ) (hn:yVars=n) :
    tCubeSumF n (wireGE Q lay z γ rx) []=wBatchE γ (vals3 Q lay z rx):=by
  have hfit:=entsE_fit Q lay hlay
  have hy : ∀ e∈entsE Q lay,e.y < 2 ^ n:=fun e he ↦ hn ▸ (hfit e he).2.2
  rw [tCubeSumF_nil,vals3_batch Q lay hlay z γ hrx]
  have hpt : ∀ u < 2 ^ n,∀ e∈entsE Q lay,
      eqAtF (rx ++ bitsF u n) (e.x + 2 ^ xVars * e.y)=eqAtF rx e.x * (if e.y=u then 1 else 0) :=
    fun u hu e he ↦ by
      have hx:=(hfit e he).2.1
      rw [eqAtF_append,eqAtF_mod rx,hrx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add,eqAtF_bitsF_lt hu (hy e he)]
  have hmle : ∀ u < 2 ^ n,mleYE (bitsF u n) (zwE z)=zwE z u:=fun u hu ↦ by
    rw [mleYE,bitsF_length]
    exact sum_eqAtF_bitsF hu _
  have hu : ∀ u∈range (2 ^ n),wireGE Q lay z γ rx (bitsF u n) =
      ((entsE Q lay).map fun e ↦ if e.y=u then
        γ ^ kE e.o * (eqAtF rx e.x * (FE2.toE2 e.c * zwE z e.y)) else 0).sum:=fun u hu ↦ by
    have hu':=Finset.mem_range.mp hu
    rw [wireGE,wireME,hmle u hu',← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    rw [hpt u hu' e he]
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [Finset.sum_congr rfl hu]
  exact sum_pos_collapseE (entsE Q lay) EntT.y (2 ^ n) hy _
theorem wire_nilE (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (z:ℕ→FK) (γ:E2) {rx:List E2}
    (hrx:rx.length=xVars) :
    tCubeSumF yVars (wireGE Q lay z γ rx) []=wBatchE γ (vals3 Q lay z rx) :=
  wire_nil_genE Q lay hlay z γ hrx yVars rfl
theorem gamma_escapeE {g:ℕ} (hg:g≤64) {v w:List E2} (hv:v.length=3) (hw:w.length=3)
    (hne:v≠w) :
    avgE (fun c ↦ indE (powOK g c∧wBatchE (e2OfE c) v=wBatchE (e2OfE c) w))≤errG g 2:=by
  set p:E2[X] := ∑ k∈range 3,C (v.getD k 0 - w.getD k 0) * X ^ k with hp
  obtain ⟨k,hk,hvk⟩ : ∃ k < 3,v.getD k 0≠w.getD k 0:=by
    by_contra hall
    push Not at hall
    refine hne (List.ext_getElem (hv.trans hw.symm) fun i hi _ ↦ ?_)
    have:=hall i (by (clear * - i g v w hv hi; omega))
    rwa [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ (by omega)] at this
  have hp0:p≠0:=by
    intro h
    have hc:=congrArg (AddMonoidAlgebra.coeff · k) h
    simp only [hp,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,coeff_zero] at hc
    rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr hk)] at hc
    exact hvk (sub_eq_zero.mp hc)
  have hdeg:p.natDegree≤2:=by
    rw [hp]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1,?_⟩).trans (sampleG_escape hg hp0 (q:=0) hdeg (by simp))
  rw [eval_zero,hp,eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  have h2:=h.2
  rw [wBatchE_eq,wBatchE_eq] at h2
  rw [← sub_eq_zero,← Finset.sum_sub_distrib] at h2
  exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans h2
theorem wGE_eq (γ:E2) (vs:List E2):wGE γ vs = ∑ o∈range (2 ^ selBitsE),γ ^ kE o * vs.getD o 0:=by
  simp only [wGE,show (2:ℕ) ^ selBitsE=4 from rfl,Finset.sum_range_succ,Finset.sum_range_zero,kE]
  norm_num
  ring
theorem wireME_vs (Q:Program) (lay:Lay) (γ:E2) (rx ry vs:List E2)
    (hV : ∀ o < 4,vs.getD o 0=matMleE Q lay o (rx ++ ry)):wireME Q lay γ rx ry=wGE γ vs:=by
  rw [wGE_eq,Finset.sum_congr rfl fun o ho ↦ by
    rw [hV o (by simpa [selBitsE] using Finset.mem_range.mp ho)]]
  simp only [matMleE]
  rw [sum_sel_filterE (fun o ↦ γ ^ kE o) _ _ (entsE_o Q lay)]
  rfl
theorem sumF_fourE (rv:List E2) (h:rv.length=4) :
    sumF rv=rv.getD 0 0 + rv.getD 1 0 + rv.getD 2 0 + rv.getD 3 0:=by
  match rv,h with
  | [a,b,c,d],_ => simp [sumF_eq_sum,add_assoc]
section Phase
variable (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK) (R:Column L.nuMain × Column L.nuRec→Prop)
abbrev zE (q:Column L.nuMain × Column L.nuRec):ℕ→FK:=Ti.zOf L pw q.1 q.2
def VsTrueE (rxy vs:List E2):Prop := ∀ o < 4,vs.getD o 0=matMleE Ti.Q Ti.lay o rxy
def RegsE (ry rv:List E2) (q:Column L.nuMain × Column L.nuRec):Prop :=
  rv.getD 0 0=regSumT Ti (· == .com) (zwE (zE Ti L pw q)) ry ∧
    rv.getD 1 0=regSumT Ti (· == .sflat) (zwE (zE Ti L pw q)) ry ∧
    rv.getD 2 0=regSumT Ti (· == .sigma) (zwE (zE Ti L pw q)) ry ∧
    rv.getD 3 0=regSumT Ti (· == .ks) (zwE (zE Ti L pw q)) ry
variable {L₀:ℕ} {εmax T:ℝ≥0∞} {C:List Ev→Set (Column L.nuMain × Column L.nuRec)}
noncomputable def wireSpecE (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (hTi:Ti.Ok)
    (hγ:(L₀:ℝ≥0∞) * errG gGamma 2 + 0≤εmax) (hw:(L₀:ℝ≥0∞) * errG gWire 2 + 0≤εmax) (hT:T≤εmax)
    (rx v:List E2) :
    Spec (wireProgE Ti pw v)
      (fun h ↦ rx.length=xVars∧v.length=3 ∧
        Doomed C (fun q ↦ v=vals3 Ti.Q Ti.lay (zE Ti L pw q) rx∧R q) h)
      (fun w h ↦ w.1.length=yVars∧w.2.1.length=4∧w.2.2.length=4 ∧
        Doomed C (fun q ↦ VsTrueE Ti (rx ++ w.1) w.2.1∧RegsE Ti L pw w.1 w.2.2 q∧R q) h) εmax 0 T:=by
  exact if hz:rx.length=xVars∧v.length=3 then by
    unfold wireProgE
    refine ((doomE2SampleSpec (T:=0) hst hcard (fun q ↦ v=vals3 Ti.Q Ti.lay (zE Ti L pw q) rx∧R q)
      (fun γ q ↦ wBatchE γ v=tCubeSumF yVars (wireGE Ti.Q Ti.lay (zE Ti L pw q) γ rx) []∧R q)
      (errG gGamma 2) (fun q hq ↦ by
        by_cases hR:R q
        · have hne:v≠vals3 Ti.Q Ti.lay (zE Ti L pw q) rx:=fun h ↦ hq ⟨h,hR⟩
          refine (avgE_mono fun c ↦ indE_mono fun h ↦ ⟨h.1,?_⟩).trans
            (gamma_escapeE (by norm_num) hz.2 (by simp [vals3]) hne)
          rw [h.2.1,wire_nilE Ti.Q Ti.lay hTi.1 _ _ hz.1]
        · exact (avgE_mono fun c ↦ indE_mono (q:=False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hγ).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun γ ↦ ?_
    refine (sumcheckGSpec (T:=0) hst hcard R
      (Fm:=fun q acc ↦ tCubeSumF yVars (wireGE Ti.Q Ti.lay (zE Ti L pw q) γ rx) acc)
      (tCubeSumF_plainFamily yVars 2 _ fun q pre post ↦ polyLEF_wireGE _ _ _ γ rx pre post)
      (count:=3) (by norm_num) (by norm_num) (g:=gWire) (by norm_num) hw yVars [] _ (by simp)).bind'
      fun rf ↦ ?_
    exact if hry:rf.1.length=yVars then
      ((e2ReadsSpec hst (fun q ↦ rf.2=tCubeSumF yVars (wireGE Ti.Q Ti.lay (zE Ti L pw q) γ rx) ([] ++ rf.1) ∧
          R q) zero_le 3).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun vs ↦
      if hvs:vs.length=4 then
        ((e2ReadsSpec hst (fun q ↦ rf.2=tCubeSumF yVars (wireGE Ti.Q Ti.lay (zE Ti L pw q) γ rx) ([] ++ rf.1) ∧
            R q) hT 3).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rv ↦
        if hrv:rv.length=4 then
          (Spec.require (Pre:=fun h ↦ rv.length=3 + 1∧Doomed C (fun q ↦
              rf.2=tCubeSumF yVars (wireGE Ti.Q Ti.lay (zE Ti L pw q) γ rx) ([] ++ rf.1)∧R q) h)
            (Post:=fun _ h ↦ Doomed C (fun q ↦ VsTrueE Ti (rx ++ rf.1) vs∧RegsE Ti L pw rf.1 rv q∧R q) h)
            fun _ hp hc ↦ Doomed.mono hp.2 fun q ⟨hV,⟨h0,h1,h2,h3⟩,hR⟩ ↦ ⟨by
              rw [List.nil_append,tCubeSumF_full _ _ hry,wireGE,wireME_vs Ti.Q Ti.lay γ rx rf.1 vs hV,
                mleZ_zOfE Ti L pw hTi q.1 q.2 hry,hc,sumF_fourE rv hrv,h0,h1,h2,h3],hR⟩).bind' fun _ ↦
            (Spec.ret (Post:=fun w h ↦ w.1.length=yVars∧w.2.1.length=4∧w.2.2.length=4 ∧
                Doomed C (fun q ↦ VsTrueE Ti (rx ++ w.1) w.2.1∧RegsE Ti L pw w.1 w.2.2 q∧R q) h)
              (rf.1,vs,rv)).mono (fun _ hp ↦ ⟨hry,hvs,hrv,hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ hp ↦ hrv hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
      else Spec.dead.mono (fun _ hp ↦ hvs hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
    else Spec.dead.mono (fun _ hp ↦ hry hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else Spec.dead.mono (fun _ hp ↦ hz ⟨hp.1,hp.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
end Phase
end Lvm6.Ty
end
section
set_option autoImplicit false
namespace Lvm6.Ty
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Verifier
open Lvm6.Mb (ClaimE)
open Finset
open scoped ENNReal NNReal
theorem typedProgE_eq (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK) (acc:List E2 × E2) :
    typedProgE Ti L pw acc =
      (zeroProgE >>= fun z ↦ wireProgE Ti pw z.2 >>= fun w ↦
        accProgE Ti.Q Ti.lay acc.2 acc.1 (z.1 ++ w.1) w.2.1 >>= fun _ ↦
          pure (typedClaimsE Ti w.1 w.2.2)):=by
  rw [typedProgE]
theorem errG_mono_cE (g:ℕ) {c c':ℕ} (h:c≤c'):errG g c≤errG g c':=by
  unfold errG
  gcongr
theorem TErrsE.factsE {L₀:ℕ} {εmax:ℝ≥0∞} (h:TErrsE L₀ εmax) :
    (L₀:ℝ≥0∞) * errG gTau 1 + 0≤εmax∧(L₀:ℝ≥0∞) * errG gZero 2 + 0≤εmax ∧
      (L₀:ℝ≥0∞) * errG gGamma 2 + 0≤εmax∧(L₀:ℝ≥0∞) * errG gWire 2 + 0≤εmax ∧
      errG gKappa 1≤εmax∧errG gT phiVarsE≤εmax :=
  ⟨by rw [add_zero]; exact h.tau,
    by rw [add_zero]; exact le_trans (by gcongr; exact errG_mono_cE _ (by norm_num)) h.zero,
    by rw [add_zero]; exact h.gamma,by rw [add_zero]; exact h.wire,h.kappa,h.t⟩
section Phases
variable (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK) (acc:List E2 × E2)
  (R:Column L.nuMain × Column L.nuRec→Prop)
def aR0E (q:Column L.nuMain × Column L.nuRec):Prop :=
  R q∧AccOkE Ti acc
noncomputable def typedSpecInE {L₀:ℕ} {εmax:ℝ≥0∞}
    (S:Set (Column L.nuMain × Column L.nuRec)) (hS:S.ncard≤L₀)
    (hTi:Ti.Ok) (hmaps:Ti.MapsFit L) (hacc:acc.1.length=phiVarsE)
    (herr:TErrsE L₀ εmax) :
    Spec (typedProgE Ti L pw acc)
      (fun h ↦ Doomed (fun _ ↦ S) (fun p ↦ TGoodE Ti L pw p∧R p∧AccOkE Ti acc) h)
      (fun out h ↦ Doomed (fun _ ↦ S) (fun p ↦ TClaimsHoldE L out p∧R p) h) εmax 0 0:=by
  obtain ⟨hτ,hz,hγ,hwr,hκ,ht⟩:=herr.factsE
  have hst:Stable (fun _:List Ev ↦ S):=fun _ _ _ ↦ rfl
  have hcard : ∀ h:List Ev,((fun _:List Ev ↦ S) h).ncard≤L₀:=fun _ ↦ hS
  rw [typedProgE_eq]
  refine ((zeroSpecE (C:=fun _ ↦ S) (T:=0) Ti.Q Ti.lay (zE Ti L pw) (aR0E Ti L acc R) hst hcard
      hτ hz zero_le).mono
    (fun _ hp ↦ Doomed.mono hp fun q hq ↦ ⟨wiringRelE_of_zeroOn _ _ hTi.1 _ hq.1,hq.2.1,hq.2.2⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun z ↦ ?_
  by_cases hz':z.1.length=xVars∧z.2.length=3
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hz' ⟨hp.1,hp.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  refine (wireSpecE (C:=fun _ ↦ S) (T:=0) Ti L pw (aR0E Ti L acc R) hst hcard hTi hγ hwr zero_le
      z.1 z.2).bind' fun w ↦ ?_
  by_cases hw':w.1.length=yVars∧w.2.1.length=4∧w.2.2.length=4
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hw' ⟨hp.1,hp.2.1,hp.2.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  refine ((accSpecQE Ti.Q Ti.lay (yIn:=acc.2) acc.1 (z.1 ++ w.1) w.2.1 hacc
      (by rw [List.length_append,hz'.1,hw'.1]) hw'.2.1
      (Doomed (fun _ ↦ S) (fun q ↦ RegsE Ti L pw w.1 w.2.2 q∧R q))
      (fun _ _ _ h ↦ h) hκ ht).mono
    (fun _ hp ↦ by
      by_cases hg:AccGoodE acc.2 acc.1 Ti.Q Ti.lay w.2.1 (z.1 ++ w.1)
      · refine .inr (Doomed.mono hp.2.2.2 fun q ⟨hreg,hR⟩ ↦ ⟨fun o ho ↦ ?_,hreg,hR,hg.1⟩)
        have h0:=hg.2 o (by simp only [selBitsE]; omega)
        rw [deltaE,sub_eq_zero] at h0
        exact h0
      · exact .inl hg)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  exact (Spec.ret (Post:=fun out h ↦ Doomed (fun _ ↦ S) (fun p ↦ TClaimsHoldE L out p∧R p) h)
      (typedClaimsE Ti w.1 w.2.2)).mono
    (fun _ hp ↦ Doomed.mono hp fun q hq ↦ by
      obtain ⟨⟨h1,h2⟩,hR⟩:=hq
      refine ⟨⟨?_,?_,?_,?_⟩,hR⟩
      · exact ((holds_comE Ti L pw hTi hmaps q.1 q.2 w.1 _).mp
          (h2 _ List.mem_cons_self)).symm
      · exact ((holds_sflatE Ti L pw hTi hmaps q.1 q.2 w.1 _).mp
          (h1 _ List.mem_cons_self)).symm
      · exact ((holds_sigmaE Ti L pw hTi hmaps q.1 q.2 w.1 _).mp
          (h1 _ (List.mem_cons_of_mem _ List.mem_cons_self))).symm
      · exact ((holds_ksE Ti L pw hTi hmaps q.1 q.2 w.1 _).mp
          (h2 _ (List.mem_cons_of_mem _ List.mem_cons_self))).symm)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
end Phases
noncomputable def typedSpecGE (Ti:TInst6) (L:Lvm.M3.Lay) (pw:ℕ→FK)
    (acc:List E2 × E2)
    (C:List Ev→Set (Column L.nuMain × Column L.nuRec)) (R:Column L.nuMain × Column L.nuRec→Prop)
    {L₀:ℕ} {εmax:ℝ≥0∞} (G:List Ev→Prop)
    (hTi:Ti.Ok) (hmaps:Ti.MapsFit L) (hacc:acc.1.length=phiVarsE)
    (hCG : ∀ h₀ l,G h₀→C (h₀ ++ l)=C h₀) (hf : ∀ h,(C h).Finite) (hc : ∀ h,(C h).ncard≤L₀)
    (herr:TErrsE L₀ εmax) :
    Spec (typedProgE Ti L pw acc)
      (fun h ↦ G h∧Doomed C (fun p ↦ TGoodE Ti L pw p∧R p∧AccOkE Ti acc) h)
      (fun out h ↦ Doomed C (fun p ↦ TClaimsHoldE L out p∧R p) h) εmax 0 0 :=
  (Lvm.M3.Spec.glue (ι:={S:Set (Column L.nuMain × Column L.nuRec) // S.Finite∧S.ncard≤L₀})
      (fun h ↦ ⟨C h,hf h,hc h⟩) G (fun h₀ l hG ↦ Subtype.ext (hCG h₀ l hG))
      fun S ↦ typedSpecInE Ti L pw acc R S.1 S.2.2 hTi hmaps hacc herr).mono
    (fun _ hp ↦ ⟨hp.1,hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
theorem typedSpecE_direct:TypedSpecEStmt:=by
  intro Ti L pw acc C R L₀ εmax G hTi hmaps hacc hCG hf hc herr
  exact ⟨typedSpecGE Ti L pw acc C R G hTi hmaps hacc hCG hf hc herr⟩
theorem errG_le_εI {c g:ℕ} (h:Lvm6.Params.admits c g=true):errG g c≤εI:=by
  have h2:(((c:ℝ≥0) * (2:ℝ≥0)⁻¹ ^ (128 + g):ℝ≥0):ℝ≥0∞)≤((25 * (2:ℝ≥0)⁻¹ ^ 133:ℝ≥0):ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (Lvm6.Params.group_le_εI h)
  simp only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_natCast,ENNReal.coe_inv_two,ENNReal.coe_ofNat]
    at h2
  unfold errG εI
  rw [ENNReal.inv_pow]
  calc (2:ℝ≥0∞)⁻¹ ^ g * (c * (2:ℝ≥0∞)⁻¹ ^ 128)=c * (2:ℝ≥0∞)⁻¹ ^ (128 + g):=by rw [pow_add]; ring
    _≤_:=h2
set_option maxRecDepth 4000 in
theorem εI_lt_one:εI < 1:=by
  have h:(25 * (2:ℝ≥0)⁻¹ ^ 133:ℝ≥0) < 1:=by norm_num
  have h2:((25 * (2:ℝ≥0)⁻¹ ^ 133:ℝ≥0):ℝ≥0∞) < 1:=ENNReal.coe_lt_one_iff.mpr h
  simp only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_inv_two,ENNReal.coe_ofNat] at h2
  exact h2
theorem errsE_at:TErrsE 1 εI:=by
  have hg : ∀ {c g:ℕ},Lvm6.Params.admits c g=true→((1:ℕ):ℝ≥0∞) * errG g c≤εI:=fun h ↦ by
    rw [Nat.cast_one,one_mul]; exact errG_le_εI h
  exact ⟨hg (by decide),hg (by decide),hg (by decide),hg (by decide),errG_le_εI (by decide),
    errG_le_εI (by decide)⟩
end Lvm6.Ty
end
end
