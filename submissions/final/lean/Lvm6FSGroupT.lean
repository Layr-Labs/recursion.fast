import Lvm6WhirE2
set_option autoImplicit false
namespace Lvm6
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.EndToEnd.Front Lvm.E2V Finset
open scoped ENNReal
def powOKT (T:ℕ) (c:E):Prop:=kToNat (c.limb 2) < T
instance (T:ℕ):DecidablePred (powOKT T):=fun c ↦ inferInstanceAs (Decidable (kToNat (c.limb 2) < T))
theorem powOKT_two_pow {g:ℕ} (hg:g≤64) (c:E):powOKT (2 ^ (64 - g)) c↔powOK g c :=
  (powOK_iff_lane2 hg c).symm
def powOK6T (T:ℕ) (a:RecursionFast.Digest):Bool:=decide ((powLane a).toNat < T)
theorem powOK6T_iff (T:ℕ) (a:RecursionFast.Digest):powOK6T T a=true↔powOKT T (Lvm.FS.chalOf a):=by
  rw [powOK6T,decide_eq_true_iff,powOKT,← lane2_chalOf]
  rfl
theorem powOK6T_two_pow (g:ℕ) (a:RecursionFast.Digest):powOK6T (2 ^ (64 - g)) a=powOK6 g a:=rfl
theorem ans0_powT:powOK6T 0x1716151413121110 ans0=false∧powOK6T 0x1716151413121111 ans0=true:=by
  decide +kernel
theorem card_kToNat_ltT {T:ℕ} (hT:T≤2 ^ 64):(univ.filter fun a:K ↦ kToNat a < T).card=T:=by
  have h1:(univ.filter fun a:K ↦ kToNat a < T).card =
      (univ.filter fun x:Fin (2 ^ 64) ↦ (x:ℕ) < T).card:=by
    rw [← Finset.card_map BF64.equivFin.toEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map_equiv,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  rw [h1,Fin.card_filter_val_lt]
  exact min_eq_right hT
theorem card_powOKT_prod {T:ℕ} (hT:T≤2 ^ 64) (P:E2→Prop) [DecidablePred P] :
    (univ.filter fun c:E ↦ powOKT T c∧P (e2OfE c)).card=(univ.filter P).card * T:=by
  have e:(univ.filter P).card * T=((univ.filter P) ×ˢ (univ.filter fun a:K ↦ kToNat a < T)).card:=by
    rw [Finset.card_product,card_kToNat_ltT hT]
  rw [e,← Finset.card_map eSplit.toEmbedding]
  congr 1
  ext ⟨y,a⟩
  rw [Finset.mem_map_equiv,Finset.mem_filter,Finset.mem_product,Finset.mem_filter,Finset.mem_filter]
  have hs:=eSplit.apply_symm_apply (y,a)
  have h1:e2OfE (eSplit.symm (y,a))=y:=congrArg Prod.fst hs
  have h2:(eSplit.symm (y,a)).limb 2=a:=congrArg Prod.snd hs
  simp only [Finset.mem_univ,true_and,powOKT,h1,h2]
  exact and_comm
section P
variable (pw:E→Prop) [DecidablePred pw]
def draws6P (k:ℕ):VerifierProgram (List E2) :=
  .sample fun c ↦ if pw c then drawN k (fun cs ↦ .ret (e2OfE c :: cs.map e2OfE)) else .fail
def grp6P (k:ℕ):VerifierProgram (List E2):=VerifierProgram.readScalar >>= fun _ ↦ draws6P pw k
theorem draws6_eq_P (g k:ℕ):draws6 g k=draws6P (powOK g) k:=rfl
theorem grp6_eq_P (g k:ℕ):grp6 g k=grp6P (powOK g) k:=rfl
open VerifierProgram in
theorem noMove_draws6P (k:ℕ):NoMove (draws6P pw k):=fun c ↦ by
  by_cases h:pw c
  · simp only [h,ite_true]; exact noMove_drawN (f:=fun cs ↦ .ret (e2OfE c :: cs.map e2OfE))
      (fun _ ↦ trivial) k
  · simp only [h,ite_false]; trivial
noncomputable def grpEscP (k:ℕ) (P:List E2→Prop):ℝ≥0∞ :=
  avgE fun c ↦ if pw c then avgN k (fun cs ↦ indE (P (e2OfE c :: cs.map e2OfE))) else 0
theorem grpEsc_eq_P (g k:ℕ) (P:List E2→Prop):grpEsc g k P=grpEscP (powOK g) k P:=rfl
open Classical in
theorem grpEscP_eq_card (k:ℕ) (P:List E2→Prop) :
    grpEscP pw k P=((univ.filter fun w:Fin (k + 1)→E ↦
      pw (w 0)∧P (List.ofFn fun i ↦ e2OfE (w i))).card:ℝ≥0∞) *
      ((Fintype.card E:ℝ≥0∞) ^ (k + 1))⁻¹:=by
  rw [Finset.card_filter,Nat.cast_sum,← (Fin.consEquiv fun _:Fin (k + 1) ↦ E).sum_comp,
    Fintype.sum_prod_type,pow_succ',ENNReal.mul_inv
      (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))) (Or.inl (ENNReal.natCast_ne_top _)),
    grpEscP,avgE,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [avgN_eq_sum,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,List.ofFn_succ,
    Fin.cons_succ,List.map_ofFn,Function.comp_def]
  split_ifs with hw
  · simp only [hw,true_and,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hP:P (e2OfE c :: List.ofFn fun i ↦ e2OfE (v i)) <;> simp [indE,hP]
  · simp [hw]
section Doom
variable {β:Type} {C:List Ev→Set β} [Finite β] {L₀:ℕ} {εmax T₀:ℝ≥0∞}
open Classical in
theorem escRet_draws6P (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) {k:ℕ} (A:β→Prop)
    (A':List E2→β→Prop) (e:ℝ≥0∞) (hesc : ∀ q,¬ A q→grpEscP pw k (fun ys ↦ A' ys q)≤e)
    (h₀:List Ev) (hd:Doomed C A h₀) :
    LeanVM.Protocol.Compile.VerifierProgram.escRet
      (fun ys h ↦ ys.length=k + 1∧Doomed C (A' ys) h) h₀ [] (draws6P pw k)≤L₀ * e:=by
  have hfin:(C h₀).Finite:=Set.toFinite _
  set S:=hfin.toFinset
  have hS:(S.card:ℝ≥0∞)≤L₀:=by
    have:=hcard h₀
    rw [Set.ncard_eq_toFinset_card _ hfin] at this
    exact_mod_cast this
  have hpt : ∀ (c:E) (cs:List E),cs.length=k →
      (if (e2OfE c :: cs.map e2OfE).length=k + 1 ∧
          Doomed C (A' (e2OfE c :: cs.map e2OfE)) (h₀ ++ ([] ++ [Ev.sample c] ++ cs.map Ev.sample))
        then (0:ℝ≥0∞) else 1) ≤ ∑ q∈S,indE (A' (e2OfE c :: cs.map e2OfE) q):=by
    intro c cs hcs
    split_ifs with hp
    · exact zero_le
    · have hl:(e2OfE c :: cs.map e2OfE).length=k + 1:=by simp [hcs]
      have hcm:commits ([] ++ [Ev.sample c] ++ cs.map Ev.sample)=[]:=by
        simpa [commits] using commits_map_sample cs
      rw [Doomed.append hst hcm] at hp
      have : ¬ Doomed C (A' (e2OfE c :: cs.map e2OfE)) h₀:=fun h ↦ hp ⟨hl,h⟩
      simp only [Doomed,not_forall,not_not] at this
      obtain ⟨q,hq,ha⟩:=this
      have hqS:q∈S:=hfin.mem_toFinset.mpr hq
      calc (1:ℝ≥0∞)=indE (A' (e2OfE c :: cs.map e2OfE) q):=by simp [indE,ha]
        _≤_:=Finset.single_le_sum (f:=fun q ↦ indE (A' (e2OfE c :: cs.map e2OfE) q))
            (fun _ _ ↦ zero_le) hqS
  have hstep:LeanVM.Protocol.Compile.VerifierProgram.escRet
      (fun ys h ↦ ys.length=k + 1∧Doomed C (A' ys) h) h₀ [] (draws6P pw k) ≤
      avgE fun c ↦ if pw c then
        avgN k (fun cs ↦ ∑ q∈S,indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0:=by
    simp only [LeanVM.Protocol.Compile.VerifierProgram.escRet,draws6P,
      LeanVM.Protocol.Compile.VerifierProgram.retExp,avgE]
    gcongr with c
    split_ifs with hw
    · rw [retExp_drawN]
      refine avgN_mono fun cs hcs ↦ ?_
      simp only [LeanVM.Protocol.Compile.VerifierProgram.retExp]
      convert hpt c cs hcs
    · simp [LeanVM.Protocol.Compile.VerifierProgram.retExp]
  refine hstep.trans ?_
  have hsum:(avgE fun c ↦ if pw c then
      avgN k (fun cs ↦ ∑ q∈S,indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0) =
      ∑ q∈S,grpEscP pw k (fun ys ↦ A' ys q):=by
    have hfun:(fun c ↦ if pw c then
        avgN k (fun cs ↦ ∑ q∈S,indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0) =
        fun c ↦ ∑ q∈S,(if pw c then
          avgN k (fun cs ↦ indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0):=by
      funext c; split_ifs <;> simp [avgN_finsetSum]
    rw [hfun,avgE_finsetSum]
    rfl
  rw [hsum]
  calc ∑ q∈S,grpEscP pw k (fun ys ↦ A' ys q) ≤ ∑ _q∈S,e :=
        Finset.sum_le_sum fun q hq ↦ hesc q (hd q (hfin.mem_toFinset.mp hq))
    _=S.card * e:=by rw [Finset.sum_const,nsmul_eq_mul]
    _≤L₀ * e:=by gcongr
noncomputable def doomDraws6P (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) {k:ℕ}
    (A:β→Prop) (A':List E2→β→Prop) (e:ℝ≥0∞)
    (hesc : ∀ q,¬ A q→grpEscP pw k (fun ys ↦ A' ys q)≤e) (hε:εmax < 1)
    (he:(L₀:ℝ≥0∞) * e + T₀≤εmax) :
    Spec (draws6P pw k) (Doomed C A) (fun ys h ↦ ys.length=k + 1∧Doomed C (A' ys) h) εmax
      (L₀ * e + T₀) T₀ :=
  Spec.ofNoMove (fun _ ha ↦ VerifierProgram.NoMove.not_isMove
      (VerifierProgram.NoMove.after (noMove_draws6P pw k) ha))
    ((le_self_add.trans he).trans_lt hε)
    (fun h₀ hd ↦ escRet_draws6P pw hst hcard A A' e hesc h₀ hd)
noncomputable def doomGrp6P (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) {k:ℕ}
    (A:β→Prop) (A':List E2→β→Prop) (e:ℝ≥0∞)
    (hesc : ∀ q,¬ A q→grpEscP pw k (fun ys ↦ A' ys q)≤e) (hε:εmax < 1)
    (he:(L₀:ℝ≥0∞) * e + T₀≤εmax) :
    Spec (grp6P pw k) (Doomed C A) (fun ys h ↦ ys.length=k + 1∧Doomed C (A' ys) h) εmax 0 T₀ :=
  (doomRead hst A he).bind' fun _ ↦ doomDraws6P pw hst hcard A A' e hesc hε he
end Doom
end P
def grp6T (T k:ℕ):VerifierProgram (List E2):=grp6P (powOKT T) k
theorem grp6T_two_pow {g:ℕ} (hg:g≤64) (k:ℕ):grp6T (2 ^ (64 - g)) k=grp6 g k:=by
  rw [grp6_eq_P,grp6T]
  congr 1
  exact funext fun c ↦ propext (powOKT_two_pow hg c)
noncomputable def grpET (T k:ℕ) (P:(Fin (k + 1)→E2)→Prop):ℝ≥0∞ := by
  classical
  exact (T:ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 64 * ((univ.filter P).card:ℝ≥0∞) /
    (Fintype.card E2:ℝ≥0∞) ^ (k + 1)
theorem grpET_two_pow {g:ℕ} (hg:g≤64) (k:ℕ) (P:(Fin (k + 1)→E2)→Prop) :
    grpET (2 ^ (64 - g)) k P=Whir.grpE E2 g k P:=by
  classical
  have e:(2:ℝ≥0∞)⁻¹ ^ 64=(2:ℝ≥0∞)⁻¹ ^ (64 - g) * (2:ℝ≥0∞)⁻¹ ^ g:=by
    rw [← pow_add,Nat.sub_add_cancel hg]
  have h:((2 ^ (64 - g):ℕ):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 64=(2:ℝ≥0∞)⁻¹ ^ g:=by
    rw [e,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,one_mul]
  unfold grpET Whir.grpE
  rw [h]
open Classical in
theorem grpEscT_le {T:ℕ} (hT:T≤2 ^ 64) (k:ℕ) (P:(Fin (k + 1)→E2)→Prop) :
    grpEscP (powOKT T) k (fun ys ↦ P (Whir.gv ys))≤grpET T k P:=by
  rw [grpEscP_eq_card]
  have hsub:(univ.filter fun w:Fin (k + 1)→E ↦
      powOKT T (w 0)∧P (Whir.gv (List.ofFn fun i ↦ e2OfE (w i)))).map (splitEquiv k).toEmbedding =
      (univ.filter P) ×ˢ (univ.filter fun z:Fin (k + 1)→K ↦ kToNat (z 0) < T):=by
    ext ⟨y,z⟩
    simp only [Finset.mem_map_equiv,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,
      Whir.gv_ofFn,powOKT,splitEquiv_symm_fst,splitEquiv_symm_snd]
    exact and_comm
  have hB:(univ.filter fun z:Fin (k + 1)→K ↦ kToNat (z 0) < T).card=T * 2 ^ (64 * k):=by
    have hm:(univ.filter fun z:Fin (k + 1)→K ↦ kToNat (z 0) < T).map
        (Fin.consEquiv fun _ ↦ K).symm.toEmbedding =
        (univ.filter fun a:K ↦ kToNat a < T) ×ˢ (univ:Finset (Fin k→K)):=by
      ext ⟨a,t⟩
      simp [Finset.mem_map_equiv,Fin.consEquiv]
    rw [← Finset.card_map (Fin.consEquiv fun _ ↦ K).symm.toEmbedding,hm,Finset.card_product,
      card_kToNat_ltT hT,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,card_K6,← pow_mul]
  rw [← Finset.card_map (splitEquiv k).toEmbedding,hsub,Finset.card_product,hB]
  unfold grpET
  have hEn:(Fintype.card E) ^ (k + 1)=2 ^ 64 * (Fintype.card E2) ^ (k + 1) * 2 ^ (64 * k):=by
    rw [card_E,card_E2,← pow_mul,← pow_mul,← pow_add,← pow_add]
    congr 1
    ring
  have hc:(Fintype.card E:ℝ≥0∞) ^ (k + 1) =
      (2:ℝ≥0∞) ^ 64 * (Fintype.card E2:ℝ≥0∞) ^ (k + 1) * (2:ℝ≥0∞) ^ (64 * k):=by
    exact_mod_cast hEn
  rw [hc,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← ENNReal.inv_pow,← mul_assoc,
    ← div_eq_mul_inv,ENNReal.mul_div_mul_right _ _ (by simp) (by simp),div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),div_eq_mul_inv]
  exact le_of_eq (by ring)
noncomputable def grp6TSpec (T k:ℕ) (hT:T≤2 ^ 64) (Inv:List (ℕ × ℕ × Word)→Prop)
    (Good:(Fin (k + 1)→E2)→List (ℕ × ℕ × Word)→Prop) (e:ℝ≥0∞) (he:e < 1)
    (hesc : ∀ cs,Inv cs→grpET T k (fun u ↦ ¬ Good u cs)≤e) :
    Spec (grp6T T k) (fun h ↦ Inv (commits h)) (fun v h ↦ Good (Whir.gv v) (commits h)) e 0 0 :=
  (Spec.exPre (Pre:=fun cs₀ h ↦ Doomed (Whir.cmap cs₀) (Whir.onTrue (¬ Inv cs₀)) h) fun cs₀ ↦
    (doomGrp6P (powOKT T) (εmax:=e) (T₀:=0) (Whir.cmap_stable cs₀) (Whir.cmap_card cs₀)
      (Whir.onTrue (¬ Inv cs₀)) (fun ys ↦ Whir.onTrue (¬ Good (Whir.gv ys) cs₀)) e (fun q hq ↦ by
        cases q with
        | false => exact absurd trivial hq
        | true =>
          exact (grpEscT_le hT k (fun u ↦ ¬ Good u cs₀)).trans
            (hesc cs₀ (not_not.mp hq))) he (by simp)).mono (fun _ h ↦ h)
      (fun ys h hp ↦ by
        obtain ⟨hc,hG⟩:=Whir.doomed_onTrue.mp hp.2
        rw [hc]
        exact not_not.mp hG) le_rfl le_rfl le_rfl).mono
    (fun h hI ↦ ⟨commits h,Whir.doomed_onTrue.mpr ⟨rfl,not_not.mpr hI⟩⟩) (fun _ _ h ↦ h) le_rfl
    le_rfl le_rfl
theorem grpET_zero_full (k:ℕ) :
    grpET 0 k (fun _ ↦ True)=0∧grpET (2 ^ 64) k (fun _ ↦ True)=1:=by
  classical
  refine ⟨by simp [grpET],?_⟩
  unfold grpET
  have h1:((2 ^ 64:ℕ):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 64=1:=by
    rw [Nat.cast_pow,Nat.cast_ofNat,← mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow]
  rw [Finset.filter_true,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,h1,one_mul,Nat.cast_pow,
    ENNReal.div_self (by simp) (by simp)]
end Lvm6
